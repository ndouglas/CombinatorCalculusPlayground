"""Checkpoint / resume of the lazy-periodic census (stage416_verify.py).

A census that runs for days must survive a kill: the script writes `CKPT` lines as it goes and, given its own
output file as a fifth argument, restores the counters and skips the terms already processed. The test runs the
8-leaf census once end to end, then again stopped mid-way and resumed, and demands identical results.
"""
import os, re, subprocess, sys
HERE = os.path.dirname(os.path.abspath(__file__))
SCRIPT = os.path.join(HERE, "stage416_verify.py")
ARGS = ["8", "2", "300", "1000"]
SUMMARY = re.compile(r"^<= 8, .*no-hnf (\d+); literal repeats (\d+); coarse-periodic candidates (\d+); "
                     r"lazy-periodic survivors (\d+); over node budget \(unverified\) (\d+)")

def run(extra=(), env=None, timeout=300):
    e = dict(os.environ); e.update(env or {})
    return subprocess.run([sys.executable, SCRIPT, *ARGS, *extra], cwd=HERE, env=e, capture_output=True,
                          text=True, timeout=timeout).stdout

def result_lines(out):
    return sorted(l for l in out.splitlines() if l.startswith(("SURVIVOR ", "BUDGET ")))

def summary(out):
    m = [SUMMARY.match(l) for l in out.splitlines()]
    m = [x for x in m if x]
    assert len(m) == 1, out[-500:]
    return tuple(int(g) for g in m[0].groups())

def test_stopped_run_ends_with_a_checkpoint_short_of_the_end(tmp_path):
    out = run(env={"STAGE416_CKPT_EVERY": "50", "STAGE416_STOP_AFTER": "400"})
    ck = [l for l in out.splitlines() if l.startswith("CKPT ")]
    assert ck and out.splitlines()[-1] == ck[-1], out[-500:]
    assert int(re.search(r"done=(\d+)", ck[-1]).group(1)) == 400
    assert not any(SUMMARY.match(l) for l in out.splitlines())

def test_resumed_run_reproduces_the_one_shot_census(tmp_path):
    whole = run()
    first = run(env={"STAGE416_CKPT_EVERY": "50", "STAGE416_STOP_AFTER": "400"})
    partial = tmp_path / "partial.out"
    partial.write_text(first)
    second = run(extra=[str(partial)])
    assert any(l.startswith("RESUME ") for l in second.splitlines()), second[-500:]
    assert summary(second) == summary(whole)
    assert result_lines(first + second) == result_lines(whole)
    assert summary(whole)[0] > 0  # the 8-leaf census has no-hnf terms, so the counters are exercised

def test_resume_from_a_file_without_checkpoint_starts_over(tmp_path):
    empty = tmp_path / "empty.out"
    empty.write_text("")
    out = run(extra=[str(empty)])
    assert any(l.startswith("RESUME from 0") for l in out.splitlines()), out[-500:]
    assert summary(out) == summary(run())
