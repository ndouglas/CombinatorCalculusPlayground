# Stage 416: verify coarse periodic flags with the LAZY INF comparison (first difference wins), in parallel.
# Candidate periods come from the coarse keys of the K-step stream (>= 3 periods); each candidate is then checked by
# lazy comparison of every pair (i, i+p), i >= s, with the given node budget. Survivors are printed.
import os, re, sys, time
from poolguard import Pool
import stage416_hc as H
N = int(sys.argv[1]); W = int(sys.argv[2]); KS = int(sys.argv[3]) if len(sys.argv) > 3 else 300
BUD = int(sys.argv[4]) if len(sys.argv) > 4 else 1000
RESUME = sys.argv[5] if len(sys.argv) > 5 else None  # this run's own earlier output: restore its last CKPT line
CKPT_EVERY = int(os.environ.get('STAGE416_CKPT_EVERY', '500'))  # terms between CKPT lines
STOP_AFTER = int(os.environ.get('STAGE416_STOP_AFTER', '0'))  # tests only: stop (with a CKPT) after this many terms
CKPT_RE = re.compile(r"^CKPT done=(\d+) tot=(\d+) lit=(\d+) flagged=(\d+) surv=(\d+) budget=(\d+) elapsed=(\d+)")
def last_checkpoint(path):
    """The counters of the last CKPT line of an earlier run's output (all zero when there is none)."""
    last = None
    for line in open(path):
        m = CKPT_RE.match(line)
        if m: last = tuple(int(g) for g in m.groups())
    return last or (0, 0, 0, 0, 0, 0, 0)
def init(n):
    for k in range(1, n + 1): H.terms(k)
    H.freeze()
def coarse_periods(keys):
    n = len(keys); out = []
    for p in range(1, n // 3 + 1):
        for s in range(0, n - 3 * p + 1):
            if all(keys[i] == keys[i + p] for i in range(s, n - p)):
                out.append((s, p)); break
    return out
def check(t):
    try: return check_(t)
    except H.BudgetExceeded as e: return (t, -1, [], [], [('BUDGET', str(e))])
def check_(t):
    H.reset()
    if H.nf(t) is not None or H.hnf(t) is not None: return None
    items = H.permanent_items(t, KS); n = len(items)
    keys = [H.INF(c, 3, 60) for c in items]
    cands = coarse_periods(keys)
    litpairs = [(i, j) for i in range(n) for j in range(i + 1, n) if items[i] == items[j]]
    if not cands: return (t, n, litpairs, [], [])
    surv = []; diffs = []
    for s, p in cands:
        ok = True
        for i in range(s, n - p):
            if items[i] == items[i + p]: continue
            r = H.lazy_compare(items[i], items[i + p], BUD)
            if r[0] != 'agree': ok = False; diffs.append((s, p, i, r[1])); break
        if ok: surv.append((s, p))
    return (t, n, litpairs, cands, surv)
if __name__ == '__main__':
    t0 = time.time()
    allt = [t for n in range(1, N + 1) for t in H.terms(n)]
    done, tot, lit, flagged, surv, budget, elapsed0 = last_checkpoint(RESUME) if RESUME else (0,) * 7
    if RESUME: print(f"RESUME from {done} of {len(allt)} terms ({RESUME})", flush=True)
    def ckpt():  # terms before index `done` are fully reported (imap keeps the enumeration order)
        print(f"CKPT done={done} tot={tot} lit={lit} flagged={flagged} surv={surv} budget={budget} "
              f"elapsed={elapsed0 + time.time() - t0:.0f}", flush=True)
    stopped = False
    with Pool(W, initializer=init, initargs=(N,)) as p:
        for r in p.imap(check, allt[done:], chunksize=5):
            done += 1
            if r is not None:
                t, n, litpairs, cands, sv = r
                tot += 1
                if litpairs: lit += 1
                if cands: flagged += 1
                if n < 0:
                    budget += 1; print(f"BUDGET {H.show(t)}: {sv[0][1]} — unverified", flush=True)
                elif sv:
                    surv += 1
                    print(f"SURVIVOR {H.show(t)}: {n} items, lazy-periodic {sv} (budget {BUD}); literal {litpairs[:6]}", flush=True)
            if done % CKPT_EVERY == 0 and done < len(allt): ckpt()
            if STOP_AFTER and done >= STOP_AFTER: ckpt(); stopped = True; break
        if stopped: p.terminate()
    if not stopped:
        print(f"<= {N}, K={KS}, budget {BUD}: no-hnf {tot}; literal repeats {lit}; coarse-periodic candidates {flagged}; "
              f"lazy-periodic survivors {surv}; over node budget (unverified) {budget} ({elapsed0 + time.time()-t0:.0f}s)", flush=True)
