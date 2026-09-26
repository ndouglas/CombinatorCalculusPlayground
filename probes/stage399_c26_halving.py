# Stage 399b (C26, the Conway route) Q1: EXACT /2, ITERATED, FOR FIXED n, WITH PRE-NESTED CORES.
# P/K layer of Stage 389: cell(a,r) = C (C a) r, P g = C S g, K = C (C S), pay(a) = C (C a) so that
# pushing pay(a) onto B lays the readable cell cell(a, B).
# front(N) = the front word whose read pass pushes exactly the word N (top first):
#   [P(pay a_m), K, ..., P(pay a_1), K]   (2m cells -> m cells: the halving law, used on purpose).
# Handoff core (census stage399_c26_core_search.py, smallest F1 core): H(h) = C (C C S) h,
#   H(h) N j J -> N h S j J   (N read in F1 onto the fresh back word h; S and j dead in front of J).
# The core of the word read in pass k+1 is the back word of pass k, so back words must themselves be
# cores: y_k = H(y_{k+2}) nested in advance down to an opaque END. The final word's only cell has the
# opaque instruction q: when it is read the head becomes q and the forced march stops.
# Check 1 (symbolic): the state at every pass boundary (head = the word being handed off).
# Check 2 (closed but END, q): full leftmost-outermost normalization -> normal form? junk dead?
import sys
sys.path.insert(0, 'probes')
from stage399_c26_lib import *

def H(h): return app(app('C', app(app('C', 'C'), 'S')), h)
def front(N):
    out = []
    for a in reversed(N): out += [P(pay(a)), K]
    return out

def machine(levels):
    # words[0] = the final 1-cell word [q]; words[i+1] = front(words[i]); read words[-1] first
    words = [['q']]
    for _ in range(levels): words.append(front(words[-1]))
    words = words[::-1]              # words[0] = first front word
    npass = len(words)               # pass k reads words[k-1]
    # cores: pass k reads onto y_k; word read in pass 1 has core x0 = H(y_2); y_k = H(y_{k+2})
    ys = {}
    def y(k):
        if k > npass + 1: return 'END'
        if k not in ys: ys[k] = H(y(k + 2))
        return ys[k]
    W1 = word(words[0], H(y(2)))
    return words, build(W1, [y(1), 'J'])

for levels in (1, 2, 3):
    words, t = machine(levels)
    print(f"=== levels={levels}: word lengths {[len(w) for w in words]} (cells), size {size(t)} leaves")
    # forced march, logging pass boundaries: the head is an application C (C a) r read in F1 and its
    # instruction list decodes to one of the planned words
    k = 0; steps = 0; seen = set()
    while True:
        u = head_step(t)
        if u is None: break
        t = u; steps += 1
        # detect: first arg is a whole planned word at the head position
        hh, aa = spine(t)
        if hh == 'C' and len(aa) >= 3:
            w = build(hh, aa[:2])
            ins, _ = decode(w, lambda s: s in ('END',) or not isinstance(s, tuple))
            names = [name(i) for i in ins]
            for i, pw in enumerate(words):
                if len(ins) >= len(pw) and ins[:len(pw)] == pw and (i, steps) not in seen and i not in [s[0] for s in seen]:
                    seen.add((i, steps))
                    print(f"  step {steps}: pass {i+1} begins, word of {len(pw)} cells at head, "
                          f"{len(aa)-2} spine args behind it")
    print(f"  forced march stops after {steps} head steps; head = {spine(t)[0]}, spine args {len(spine(t)[1])}")
    print("  final head state:", render(t)[:300] + ('...' if len(render(t)) > 300 else ''))
    h, args = spine(t)
    live = [i for i, a in enumerate(args) if lm(a) is not None]
    print(f"  junk check at the stop: spine args NOT normal: {live} of {len(args)}")
    for i in live[:3]:
        rr = normalize(args[i], fuel=20000)
        print(f"    arg {i}: {render(args[i])[:120]}")
        print(f"      normalizes: {rr[0]} in; nf contains the final instruction q: {has(rr[1],'q')}; nf = {render(rr[1])[:160]}")
    r = normalize(t, fuel=200000, maxsize=200000)
    print(f"  full normalization: {r[0]}, nf size {size(r[1])} leaves")
    h, args = spine(r[1])
    print(f"  nf head {h}, first args: {[render(a)[:60] for a in args[:4]]}")
