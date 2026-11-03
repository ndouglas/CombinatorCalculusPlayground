# Memory safety for probe runs

Investigated 2026-11-03. Three root causes behind the recurring macOS "out of application memory" dialogs:

1. **Orphaned workers.** Every probe builds a bare `multiprocessing.Pool`. When the parent is killed (TaskStop, SIGKILL,
   shell teardown) only the parent dies; workers reparent to launchd (PPID 1) and keep reducing forever. 2026-10-31: 16
   workers, 21 h, ~10 GB each, 150 GB of swap.
2. **Unbounded per-worker memory.** `probes/stage413_inf.py` memoises `nf`/`hnf` in module-level dicts `_nf`, `_h` that are
   never cleared; workers are never recycled (no `maxtasksperchild`); `conv` is combinatorial, so a long-lived worker
   retains every term it ever touched. `probes/stage416_hc.py` has `freeze()`/`reset()` but `classify` never calls `reset()`,
   and its `_hs`, `_lo`, `_nf`, `_h` caches are unbounded between resets.
3. **No ceiling.** Nothing stops a worker at any size. `resource.setrlimit` for RLIMIT_AS/DATA/RSS fails on this Mac
   ("current limit exceeds maximum limit"), so the ceiling must be a userland watchdog.

## Global Constraints

- Python 3.11 (lefford) and 3.12 (laptop venv); stdlib only (no psutil on either machine).
- `probes/` scripts are run as `python3 probes/<script>.py N W` from the repo root AND as `python3 <script>.py` from inside
  `probes/`; both must keep working (sibling imports like `import stage413_inf as I` rely on the script dir being on sys.path).
- Tests run with `python3 -m pytest probes/test_poolguard.py -q` from the repo root.
- Do not change any probe's mathematical output. Caches are pure memoisation; clearing them changes timing only.
- Keep the style of the existing probes: short modules, module-level helpers, comments that say why.

## Task 1: `probes/poolguard.py` — a drop-in guarded `Pool`

**Goal**: `from poolguard import Pool` replaces `from multiprocessing import Pool` with no other change at the call site.

Design (implement exactly this; it is the result of the investigation):

```python
# probes/poolguard.py
class MemoryCapExceeded(MemoryError): ...

def current_rss() -> int:
    # bytes. Linux: /proc/self/statm field 2 * page size. macOS: libproc proc_pidinfo(pid, PROC_PIDTASKINFO=4, 0, buf, size)
    # via ctypes; the struct's first two uint64 fields are pti_virtual_size, pti_resident_size (pad to 32 uint64s).
    # Verified on this Mac: returns 15 MB idle, 315 MB after a 300 MB bytearray.

def total_ram() -> int:  # os.sysconf('SC_PHYS_PAGES') * os.sysconf('SC_PAGE_SIZE')

def Pool(processes=None, initializer=None, initargs=(), maxtasksperchild=50, *, mem_cap=None, **kw):
    """multiprocessing.Pool whose workers (1) os._exit when their parent dies, (2) raise MemoryCapExceeded inside
    the running task when their RSS passes mem_cap bytes (default 0.6 * total_ram() / processes), (3) are recycled
    every maxtasksperchild chunks (default 50; pass None for never). Also installs a SIGTERM handler in the parent
    that raises SystemExit so `with Pool(...)` terminates the workers (the `timeout` wrapper sends SIGTERM)."""
```

Worker side (`_worker_init(parent_pid, cap, user_init, user_initargs)` is the Pool's real initializer):
- Install a SIGUSR1 handler in the worker's main thread that raises `MemoryCapExceeded(f"worker {pid} rss {rss/2**20:.0f} MB > cap {cap/2**20:.0f} MB")`.
- Start a daemon `threading.Thread` that every 0.5 s: if `os.getppid() != parent_pid` → `os._exit(1)` (nobody is
  listening, exiting is safe); elif `current_rss() > cap` and a task is running and the cap has not already tripped →
  set a tripped flag and `os.kill(os.getpid(), SIGUSR1)`.
- Then call `user_init(*user_initargs)` if given.
- "A task is running" must be known to the thread, so the pool wraps every task function: `Pool` is a subclass of
  `multiprocessing.pool.Pool` overriding `map`, `imap`, `imap_unordered`, `starmap`, `map_async`, `starmap_async`,
  `apply_async`, `apply` to wrap `func` in a picklable callable `_Guarded(func)` whose `__call__` sets a module-global
  in-task flag around the call and, if the tripped flag is already set when a new task starts, raises
  `MemoryCapExceeded` immediately (RSS never shrinks on macOS after a trip; the worker must not keep working).
- Why not `os._exit` on the cap: a worker that dies mid-task makes `Pool.map` hang forever. Raising inside the task
  returns the exception to the parent, which then fails loudly.

Parent side: in `Pool.__init__`, record `os.getpid()`, compute the cap, install the SIGTERM handler (only if the
current handler is the default), and call the superclass with the wrapped initializer.

**Tests** (`probes/test_poolguard.py`, pytest, each ≤ 15 s):
1. `test_results_unchanged`: `Pool(2).map(square, range(100))` with `chunksize=7` equals `[i*i ...]`; `imap_unordered` gives the same set.
2. `test_cap_raises_in_parent`: `Pool(1, mem_cap=200*2**20)`; a task that allocates and touches a 600 MB bytearray and sleeps 2 s → `pytest.raises(MemoryCapExceeded)` around `list(p.imap_unordered(...))`.
3. `test_orphans_die_with_parent`: write a tiny script to `tmp_path` that starts `Pool(3)` on a task that sleeps 60 s, prints the worker pids (from `p._pool`), and sleeps. Launch it with `subprocess.Popen`, read the pids, `SIGKILL` the parent, then poll up to 5 s until every pid is gone (`os.kill(pid, 0)` raises `ProcessLookupError`). Assert they are gone.
4. `test_sigterm_terminates_workers`: same script, send SIGTERM instead; assert workers gone within 5 s.
5. `test_import_from_probes_dir_and_repo_root`: `subprocess.run([sys.executable, "-c", "import poolguard"], cwd=probes_dir)` succeeds.

**Success Criteria**: all five tests pass on the laptop; `python3 -m pytest probes/test_poolguard.py -q` is green.
**Status**: Not Started

## Task 2: bounded memo caches in the two engines

**Goal**: no module-level cache in `probes/stage413_inf.py` or `probes/stage416_hc.py` can grow without bound.

Changes:
- `stage413_inf.py`: add `MEMO_LIMIT = 500_000` and a helper `_memo(d, k, v)` that does `if len(d) >= MEMO_LIMIT: d.clear()` then `d[k] = v` and returns `v`. Route every `_nf[t] = …` and `_h[t] = …` through it (there are five such assignments). Add a module-level `def reset(): _nf.clear(); _h.clear()`.
- `stage416_hc.py`: same `MEMO_LIMIT` + `_memo` helper for `_hs`, `_lo`, `_nf`, `_h` (clearing these is safe at any time: they map ids to ids and ids stay valid until `reset()`). Make `classify(t)` call `reset()` first, like `analyse` does.
- Keep `NF_STEPS, NF_SIZE, HCAP` unchanged.

**Tests** (append to `probes/test_poolguard.py`):
6. `test_stage413_memo_bounded`: monkeypatch `stage413_inf.MEMO_LIMIT = 1000`; call `nf` on all terms with ≤ 8 leaves and `INF(t, 3)` on the divergent ones; assert `len(_nf) <= 1000 and len(_h) <= 1000` and that `nf`/`hnf` of a fixed sample agree with a fresh un-cached recomputation (call `reset()` then recompute).
7. `test_stage416_classify_resets`: build terms ≤ 7 via `stage416_hc.init(7)`, call `classify` on a few; assert `len(H.L) == H.BASE[0]` afterwards (no scratch ids left) and `H.APPD == {}`.

**Success Criteria**: tests 6–7 pass; `python3 probes/stage413_inf.py 8 3 12` and `python3 probes/stage416_hc.py 8 2` print the same lines as before the change (capture before/after; diff empty).
**Status**: Not Started

## Task 3: migrate every probe that builds a pool

**Goal**: all 26 probes under `probes/` that call `Pool(` / `mp.Pool(` use `poolguard.Pool`.

Mechanical edits:
- `from multiprocessing import Pool` → `from poolguard import Pool` (16 scripts).
- Scripts using `import multiprocessing as mp` + `mp.Pool(X)`: add `from poolguard import Pool`, change `mp.Pool(` → `Pool(`, and drop the `mp` import if nothing else uses it. (`stage399_fate_spectrum.py`, `stage407_census.py`, `stage410_affine_loops.py`, `stage410_census3.py`, `stage410_fueled_passengers.py`).
- Existing `maxtasksperchild=` arguments stay as they are (they already recycle workers).
- `stage404_census.py` and `stage403_diagonal_slice.py` use `Pool(...) as P` on one line; keep the one-liner.

List of files: `grep -ln "Pool(" probes/*.py`.

**Success Criteria**: `python3 -m py_compile probes/*.py` clean; `grep -L "poolguard" $(grep -l "Pool(" probes/*.py)` lists only `poolguard.py` and `test_poolguard.py`; smoke runs `python3 probes/stage413_lazy.py 8 2` and `python3 probes/stage416_hc.py 8 2` match the pre-change output.
**Status**: Not Started
