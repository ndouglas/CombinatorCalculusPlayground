"""Drop-in guarded multiprocessing.Pool: workers die with their parent and cannot outgrow a memory cap.

Why: killed parents left workers running for hours, and unbounded worker RSS exhausted the laptop.
rlimits are unusable on macOS here, so a watchdog thread in each worker polls RSS instead.
"""
import ctypes, ctypes.util, multiprocessing.pool as _mp, os, signal, sys, threading, time

POLL = 0.5
_in_task = False   # worker-side: a guarded task is executing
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
    rss, cap = current_rss(), _cap
    raise MemoryCapExceeded(f"worker {os.getpid()} rss {rss / 2**20:.0f} MB > cap {cap / 2**20:.0f} MB")


def _watchdog(parent_pid, cap):
    global _tripped
    while True:
        time.sleep(POLL)
        if os.getppid() != parent_pid:
            os._exit(1)  # parent is gone, nobody is waiting for results
        if _in_task and not _tripped and current_rss() > cap:
            _tripped = True
            os.kill(os.getpid(), signal.SIGUSR1)  # raise inside the task (main thread) so the parent sees the error


_cap = 0


def _worker_init(parent_pid, cap, user_init, user_initargs):
    global _cap
    _cap = cap
    signal.signal(signal.SIGTERM, signal.SIG_DFL)  # fork workers inherit the parent's handler; terminate() must kill them
    signal.signal(signal.SIGUSR1, _on_usr1)
    threading.Thread(target=_watchdog, args=(parent_pid, cap), daemon=True).start()
    if user_init is not None:
        user_init(*user_initargs)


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
    raise SystemExit(143)  # unwinds `with Pool(...)` so workers get terminated


class _GuardedPool(_mp.Pool):
    def __init__(self, processes=None, initializer=None, initargs=(), maxtasksperchild=50, *, mem_cap=None, **kw):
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
