# Stage 453: the period rung — design (2026-12-06)

Source: `docs/rta97-r20-recon-2026-12-06.md` (R20). Autonomous goal stage (RTA #97); rulings are the controller's.

## Intent

Stage 452 showed DESC-GF decides engine-state pairs (Theorem S′, non-convertible) only by depth truncation,
whose K grows with the tooth (K ≈ b+5−p); 1,085 of 2,772 rows stayed undecided. R20 found (a) a kernel
finite-index bound: no single checked automaton separates an infinite pairwise non-convertible family; (b) a
tower-collapsing abstraction (heights of `(S S)^h x` mod m, truncation at a fixed small K) that separated
every residue-distinct pair on 24 y at constant K ∈ {4,5,6}. Stage 453 makes (b) a first-class, tested,
certificate-producing rung and measures it on the full engine set; it lands (a) in the build.

## Goals

1. **Lean: finite index.** `TreeAut.finite_index` (and helpers) in the build, axioms `[propext, Quot.sound]`
   only (R20's scratch uses `Classical` — remove it via explicit `Decidable`/`Bool` signatures), Audit pin.
2. **Period rung (Python).** `probes/stage453_period.py`: `TAbs(K, θ, m)` promoted from the R20 scratch;
   `period_separate(t, u, K, m, θ=1, caps)` (per-pair completion, GF origin naming h = 0, crossed with TAbs)
   returning a `stage447_sep.Cert` re-checked by `stage447_sep.check` before any `separated` verdict;
   `period_fast(t, u, …)` laddering `K ∈ {4,5,6}` × `m ∈ {2,3,4,5}` (cheapest first). Existing functions
   (`desc_gf_dovetail`, `desc_gf_fast_dovetail`, …) unchanged.
3. **Census (lefford).** Run `period_fast` on all 2,772 rows of `prototypes/stage452/engine_ext.txt`, caps
   sized for lefford (≥ 8 GB per worker where needed; ≤ 32 workers). Report: per row verdict/K/m/states;
   per y the minimal K; the residue law check (a row with `(j,b) ≡ (j',b') mod m` for every tried m must not
   be separated by that m — any violation is reported, not hidden); rows still undecided, listed.
   Compare with the Stage 452 census (rows newly decided, rows lost — expected none lost to soundness since
   every certificate is checked).
4. **Hard y.** y00, y14, y17 retried at K ≤ 6 (and K = 7, 8 if budget allows) with larger caps; if still
   capped, record cap reasons. No claim of obstruction without proof.
5. **Write-up.** notes §46, CONJECTURES (register R20-law as a conjecture only if the census supports it on
   all decided y, stating the measured scope), STATUS, LAB_NOTEBOOK, `probes/prototypes/stage453/README.md`.

## Non-goals

- No change to DESC-GF's definition or C36-GF's statement (period certificates are TreeAut certificates,
  not DESC-GF ones; they bear on C33/C33′).
- No symbolic (all-n) Lean proof of a period automaton (R20 §7.5 optional; out of scope).

## Constraints

- Every `separated` carries a certificate accepted by `stage447_sep.check` on the exact pair.
- Local: one heavy job, memguard; tests < 1.5 GB and < 60 s each. Lefford: `~/ccp/s453/`, py3.11,
  `poolguard.Pool` ≤ 32 workers, `setsid nohup sh run.sh`, kill by PID, nothing left running.
- Lean: axioms `[propext, Quot.sound]`, no sorry/native_decide/Classical, Audit pin.
- Commit explicit paths only; no `__pycache__`.

## Left to the builder

Cap values, worker layout, record format (JSONL, gzipped if large), exact ladder order within the stated set.
