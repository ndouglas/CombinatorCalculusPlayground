"""Tests for poolguard: results unchanged, memory cap, no orphans, SIGTERM cleanup."""
import multiprocessing, os, signal, subprocess, sys, time
from pathlib import Path

import pytest

PROBES = Path(__file__).resolve().parent
sys.path.insert(0, str(PROBES))
from poolguard import MemoryCapExceeded, Pool  # noqa: E402


def square(i):
    return i * i


def hog(_):
    b = bytearray(600 * 2**20)
    for i in range(0, len(b), 4096):  # touch every page so it is resident
        b[i] = 1
    time.sleep(2)
    return len(b)


def test_results_unchanged():
    with Pool(2) as p:
        assert p.map(square, range(100), chunksize=7) == [i * i for i in range(100)]
        assert set(p.imap_unordered(square, range(100), 7)) == {i * i for i in range(100)}


def test_cap_raises_in_parent():
    with Pool(1, mem_cap=200 * 2**20) as p:
        with pytest.raises(MemoryCapExceeded):
            list(p.imap_unordered(hog, [0]))


def test_forkserver_rejected():
    with pytest.raises(ValueError):
        Pool(1, context=multiprocessing.get_context("forkserver"))


def trip_while_idle():  # initializer: cap trips between tasks
    import poolguard
    poolguard._tripped = True
    os.kill(os.getpid(), signal.SIGUSR1)


def test_trip_while_idle_refuses_next_task_instead_of_hanging():
    signal.alarm(10)  # a regression hangs Pool.map; fail instead
    try:
        with Pool(1, initializer=trip_while_idle) as p:
            with pytest.raises(MemoryCapExceeded):
                p.map(square, range(5))
    finally:
        signal.alarm(0)


PARENT = """
import sys, time
sys.path.insert(0, {probes!r})
from poolguard import Pool

def nap(_):
    time.sleep(60)

if __name__ == "__main__":
    with Pool(3) as p:
        p.map_async(nap, range(3))
        print(" ".join(str(w.pid) for w in p._pool), flush=True)
        time.sleep(120)
"""


def _gone(pid):
    try:
        os.kill(pid, 0)
    except ProcessLookupError:
        return True
    return False


def _kill_parent_and_check(tmp_path, sig):
    script = tmp_path / "parent.py"
    script.write_text(PARENT.format(probes=str(PROBES)))
    proc = subprocess.Popen([sys.executable, str(script)], stdout=subprocess.PIPE, text=True)
    pids = []
    try:
        pids = [int(x) for x in proc.stdout.readline().split()]
        assert len(pids) == 3
        proc.send_signal(sig)
        proc.wait(timeout=10)
        deadline = time.time() + 5
        while time.time() < deadline and not all(_gone(p) for p in pids):
            time.sleep(0.1)
        if sig == signal.SIGTERM:
            assert proc.returncode == 143  # our handler ran (default death would be -15)
        return [p for p in pids if not _gone(p)]
    finally:
        proc.kill()
        proc.wait()
        for p in pids:  # never leak sleepers if the assertion is about to fail
            try:
                os.kill(p, signal.SIGKILL)
            except ProcessLookupError:
                pass


def test_orphans_die_with_parent(tmp_path):
    assert _kill_parent_and_check(tmp_path, signal.SIGKILL) == []


def test_sigterm_terminates_workers(tmp_path):
    assert _kill_parent_and_check(tmp_path, signal.SIGTERM) == []


def test_import_from_probes_dir_and_repo_root():
    subprocess.run([sys.executable, "-c", "import poolguard"], cwd=PROBES, check=True)


def test_stage413_memo_bounded(monkeypatch):
    import stage413_inf as M
    monkeypatch.setattr(M, "MEMO_LIMIT", 1000)
    M.reset()
    allt = [t for n in range(1, 10) for t in M.terms(n)]
    peak = 0
    div = []
    for t in allt:
        if M.nf(t) is None: div.append(t)
        peak = max(peak, len(M._nf), len(M._h))
    for t in div[:40]:
        M.INF(t, 3)
        peak = max(peak, len(M._nf), len(M._h))
    assert len(allt) > 1000  # without clearing, _nf alone would exceed the limit
    assert peak <= 1000
    sample = allt[::97]
    cached = [(M.nf(t), M.hnf(t)) for t in sample]
    M.reset()
    assert cached == [(M.nf(t), M.hnf(t)) for t in sample]


def test_stage416_classify_resets():
    import stage416_hc as H
    H.init(7)
    ts = [t for n in range(1, 8) for t in H.terms(n)]
    for t in ts[::50]:
        H.classify(t)
    H.classify(H.S)  # allocates nothing, so what is left is what its reset() failed to drop
    assert len(H.L) == H.BASE[0]
    assert H.APPD == {}


class _ReentrantStderr:
    """Stand-in for sys.stderr while the main thread is mid-write: any write is a reentrant call."""

    def write(self, s):
        raise RuntimeError("reentrant call inside <_io.BufferedWriter name='<stderr>'>")

    def flush(self):
        raise RuntimeError("reentrant call inside <_io.BufferedWriter name='<stderr>'>")


def test_sigterm_handler_survives_reentrant_stderr(monkeypatch, capfd):
    """The SIGTERM handler must still exit 143 (unwinding the pool) if it interrupts a stderr write."""
    import poolguard

    monkeypatch.setattr(sys, "stderr", _ReentrantStderr())
    with pytest.raises(SystemExit) as exc:
        poolguard._term(signal.SIGTERM, None)
    assert exc.value.code == 143
    assert "received SIGTERM" in capfd.readouterr().err
