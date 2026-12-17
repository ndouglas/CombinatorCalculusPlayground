"""Drop-in guarded multiprocessing.Pool: workers die with their parent and cannot outgrow a memory cap.

Why: killed parents left workers running for hours, and unbounded worker RSS exhausted the laptop.
rlimits are unusable on macOS here, so a watchdog thread in each worker polls RSS instead.
The cap is on GROWTH of RSS since the worker started (measured after the user initializer), not absolute RSS:
under fork, /proc counts pages shared copy-on-write with the parent, so a fresh worker already "has" the parent's RSS.
"""
import ctypes, ctypes.util, multiprocessing, multiprocessing.pool as _mp, os, signal, sys, threading, time

POLL = 0.5
_in_task = False   # worker-side: a guarded task is executing
_baseline = None  # worker-side: RSS after init; the cap applies to growth beyond this
_tripped = False   # worker-side: cap was hit; RSS never shrinks on macOS, so refuse all later tasks


class MemoryCapExceeded(MemoryError):
    pass


class _TaskInfo(ctypes.Structure):  # proc_taskinfo: first two fields matter, padded to the full size
    _fields_ = [("virtual", ctypes.c_uint64), ("resident", ctypes.c_uint64)] + [(f"p{i}", ctypes.c_uint64) for i in range(30)]


_libproc = None


def current_rss() -> int:
    """Current (not peak) resident set size of this process, in bytes."""
    global _libproc
    if sys.platform == "darwin":
        if _libproc is None:
            _libproc = ctypes.CDLL(ctypes.util.find_library("proc"))
        _libproc.proc_pidinfo.restype = ctypes.c_int
        ti = _TaskInfo()
        n = _libproc.proc_pidinfo(os.getpid(), 4, ctypes.c_uint64(0), ctypes.byref(ti), ctypes.sizeof(ti))  # 4 = PROC_PIDTASKINFO
        if n < 16:  # a silent 0 would mean the cap never trips
            raise RuntimeError(f"proc_pidinfo failed (returned {n})")
        return ti.resident
    with open("/proc/self/statm") as f:
        return int(f.read().split()[1]) * os.sysconf("SC_PAGE_SIZE")


def total_ram() -> int:
    return os.sysconf("SC_PHYS_PAGES") * os.sysconf("SC_PAGE_SIZE")


def _on_usr1(signum, frame):
    if not _in_task:
        return  # task already finished (race with the watchdog): raising here would corrupt the pool's queues; _tripped makes the next task refuse
    growth, cap = current_rss() - (_baseline or 0), _cap
    raise MemoryCapExceeded(f"worker {os.getpid()} rss grew {growth / 2**20:.0f} MB since start > cap {cap / 2**20:.0f} MB")


def _watchdog(parent_pid, cap):
    global _tripped
    _warned = False
    while True:
        time.sleep(POLL)
        if os.getppid() != parent_pid:
            print(f"poolguard: worker {os.getpid()} exiting, parent {parent_pid} is gone", file=sys.stderr, flush=True)
            os._exit(1)  # parent is gone, nobody is waiting for results
        if not _in_task or _tripped or _baseline is None:
            continue
        try:
            growth = current_rss() - _baseline
        except Exception as e:  # keep the orphan check alive even if the RSS reader breaks
            if not _warned:
                _warned = True
                print(f"poolguard: worker {os.getpid()} cannot read RSS, cap disabled: {e!r}", file=sys.stderr)
            continue
        if growth > cap:
            _tripped = True
            os.kill(os.getpid(), signal.SIGUSR1)  # raise inside the task (main thread) so the parent sees the error


_cap = 0


def _worker_init(parent_pid, cap, user_init, user_initargs):
    global _cap, _baseline
    _cap = cap
    signal.signal(signal.SIGTERM, signal.SIG_DFL)  # fork workers inherit the parent's handler; terminate() must kill them
    signal.signal(signal.SIGUSR1, _on_usr1)
    threading.Thread(target=_watchdog, args=(parent_pid, cap), daemon=True).start()
    if user_init is not None:
        user_init(*user_initargs)
    _baseline = current_rss()  # after the user initializer: its allocations are legitimate steady state


class _Guarded:
    """Picklable (module-level) wrapper telling the watchdog when a task runs."""

    def __init__(self, fn):
        self.fn = fn

    def __call__(self, *a, **k):
        global _in_task
        if _tripped:
            raise MemoryCapExceeded(f"worker {os.getpid()} already over its memory cap; refusing new tasks")
        _in_task = True
        try:
            return self.fn(*a, **k)
        finally:
            _in_task = False


def _term(signum, frame):
    # os.write, not print: the signal can land while the main thread is inside a sys.stderr write, and a buffered
    # write from the handler then raises "reentrant call", skipping the SystemExit that tears the pool down.
    os.write(2, f"poolguard: parent {os.getpid()} received SIGTERM, terminating the pool\n".encode())
    raise SystemExit(143)  # unwinds `with Pool(...)` so workers get terminated


class _GuardedPool(_mp.Pool):
    """Guarded Pool. mem_cap is bytes of RSS growth per worker since it started (default 0.6*RAM/processes).

    With Pool.map a cap trip surfaces only after all chunks finish (stdlib MapResult stores the first error and
    waits), so the failure is loud but late; imap_unordered surfaces it at the next result.
    """

    def __init__(self, processes=None, initializer=None, initargs=(), maxtasksperchild=50, *, mem_cap=None, **kw):
        self._state = _mp.CLOSE  # so Pool.__del__ stays quiet if we raise before the stdlib __init__ runs
        if (kw.get("context") or multiprocessing.get_context()).get_start_method() == "forkserver":
            raise ValueError("poolguard.Pool does not support the forkserver start method: workers would see the fork server as their parent and exit at once")
        current_rss()  # fail fast in the parent if the RSS reader is broken
        n = processes or os.cpu_count() or 1
        cap = mem_cap if mem_cap is not None else int(0.6 * total_ram() / n)
        if signal.getsignal(signal.SIGTERM) is signal.SIG_DFL:
            signal.signal(signal.SIGTERM, _term)
        super().__init__(processes, _worker_init, (os.getpid(), cap, initializer, initargs), maxtasksperchild, **kw)

    def map(self, func, *a, **k): return super().map(_Guarded(func), *a, **k)
    def imap(self, func, *a, **k): return super().imap(_Guarded(func), *a, **k)
    def imap_unordered(self, func, *a, **k): return super().imap_unordered(_Guarded(func), *a, **k)
    def starmap(self, func, *a, **k): return super().starmap(_Guarded(func), *a, **k)
    def map_async(self, func, *a, **k): return super().map_async(_Guarded(func), *a, **k)
    def starmap_async(self, func, *a, **k): return super().starmap_async(_Guarded(func), *a, **k)
    def apply_async(self, func, *a, **k): return super().apply_async(_Guarded(func), *a, **k)
    # apply() needs no override: the stdlib implements it via self.apply_async


Pool = _GuardedPool
