# Stage 441: engine unfolding — the certificate checker over an extensible admissible valuation (design)

Status: implemented (Stage 441, branch `unfold-engines` on `main` 66103ff; Tasks 1–4 done; write-up notes §34; the
15 `y` kernel-checked as `yU00S`–`yU14S`, 38 kernel-checked `y` since Stage 437; census 12 at 100 % at the twin level,
certificate-only 99.43 %; route `closedE` runs once after both earlier passes, per the Task 2 ruling). Written by the controller under the Stage 433 autonomy
ruling and the user's standing instructions ("always merge when done"). Sources: the (D4) reconnaissance
(`docs/rta97-d4-recon-2026-12-04.md`) and the (E5) spike (`docs/rta97-e5-spike-2026-12-04.md`; scratch scripts
kept under `probes/prototypes/stage441/`). Every figure quoted here is Python-only and is re-measured by this stage.
Builds on the symbolic certificates (Stage 434, notes §27), the engine valuation and `engShift` (§29), the closed
W-base route (§32) and the template witnesses (§30–§33).

## Intent and the why

Theorem S″ reduces the non-recurrence of every 2-leaf-layer sawtooth to one hypothesis per `y`: `Layer2Slots`, i.e.
`¬ Joinable (W(0, y, Z)) (W(1, y, Z'))` for all engines `Z = saw2F j b y`, `Z' = saw2F j' b' y` with `b, b' ≥ 1`.
Stages 434–440 certify it `y` by `y` (33,086 of the 33,101 round-property `y` with ≤ 12 leaves, twin level) with
certificates that treat the engine atoms `Z`, `Z'` as **opaque** head-divergent atoms: the only facts the checker uses
about them are `NoHnf`, `KFree` and, through `engShift`, a shift distance. The (D4)/(E5) work measured what the
opaque treatment loses: comparing the *streams* that the two sides produce once the engine atoms are unfolded by
the round (`saw2F_round_any`: `Z ⟶h* Z₁ · l(Z₁, W(b₁, y, Z₁))` with a fresh engine `Z₁` of cycle index `b₁ ≥ 1`)
and the W-atoms by `saw2W_succ`/`saw2W_zero` separates **32,903 of the 33,101** `y` (99.40 %) at depth ≤ 4 with no
template witness at all, including **all 15 `y` that nothing else covers** (the five `q = 2` ones at depth 1, the
`q = 3` conversion class of ten at depth 3), and 100 % combined with the existing routes. An adversarial search over
95,000 joinable pairs found no wrong separation. The spike's recommended form is not a kernel computation of whole
type streams but a **certificate**: the separating path, checked by the existing certificate checker extended with
one rule, *engine unfolding*. That is this stage: a variant of `checkCert` whose valuation is not the fixed
two-engine `σc` but an **extensible admissible valuation** described by a table of atom kinds that grows as engines
and W-atoms unfold, sound for every admissible valuation at once.

## Goals

1. **Atom kinds and admissible valuations** (`Universality/Certificates.lean`, new section after `σc`):
   - `inductive AKind | eng | w (e : Nat) (pos : Bool)` — `eng`: an engine `saw2F j b y`, `b ≥ 1`; `w e pos`: a
     W-term `saw2W m y Z_e` over the engine atom `e`, with `m ≥ 1` when `pos = true` and `m ≥ 0` otherwise.
     `abbrev ATab := List AKind` (atom `n` has kind `tab[n]`).
   - `Adm (y) (tab : ATab) (σ : Nat → Term) : Prop := (∀ n, NoHnf (σ n) ∧ KFree (σ n)) ∧ ∀ n k, tab[n]? = some k →
     (k = .eng → ∃ j b, 1 ≤ b ∧ σ n = saw2F j b y) ∧ (∀ e pos, k = .w e pos → tab[e]? = some .eng ∧
     ∃ m, (pos = true → 1 ≤ m) ∧ σ n = saw2W m y (σ e))`.
   - The initial table of the W-base pair is `tab₀ := [.eng, .eng]` (`var 0 = Z`, `var 1 = Z'`); the closed pair
     `(wbaseLeft ysym, wbaseRight1 ysym)` mentions no other atom. (`σc`'s W-ladders are not used here: W-atoms arise
     only by unfolding.)
2. **The alternatives.** `wAltsE (ysym) (lsym) (tab) (v) : Option (Nat × List (List STerm) × ATab)`: for
   `tab[v] = .w e pos`, the alternatives under the engine atom `e` — the successor round `lsym` with `0 ↦ e`,
   `1 ↦ tab.length` (a fresh atom of kind `.w e false`, appended) and, when `pos = false`, the zero tower
   `[A₁, A₂]` (`saw2W_zero`, with `Z ↦ var e`); the returned table is the extended one (the fresh atom is appended
   even if only the zero alternative uses it not — simplest: always append). `engAlt (lsym) (tab) (e) :
   Option (List STerm × ATab)`: for `tab[e] = .eng`, the round `lsym` with `0 ↦ tab.length` (fresh `.eng`),
   `1 ↦ tab.length + 1` (fresh `.w (tab.length) true`), table extended by both.
3. **The checker** `checkCertE (D : List Nat) (q) (ysym) (lsym) : ATab → Nat → STerm → STerm → Cert → Bool`
   (fuel as `checkCert`), with the rules of `checkCert` re-read over the table: `arity`, `hnfVsDiv`, `hnfArg`,
   `peel`, `ehnfVsDiv`, `epeel` unchanged in logic; `engShift` requires both heads to be `.eng` atoms (then
   `not_joinable_engines` applies to any two engines); `unfoldL cs`/`unfoldR cs` use `wAltsE` (each alternative's
   certificate is checked under the extended table); **two new `Cert` constructors** `unfoldEL (c : Cert)` /
   `unfoldER (c : Cert)`: the head of that side is an `.eng` atom `e` applied to `as`; the side becomes
   `sapps (var e₁) (round ++ as)` with `(round, tab') = engAlt lsym tab e`, and `c` is checked under `tab'` with
   fuel − 1. The old `checkCert` maps the two new constructors to `false` (so the committed instance files are
   unaffected). Every atom of both sides stays `< tab.length` (invariant: fresh atoms are appended before use).
4. **Soundness.** `theorem checkCertE_sound (hR : Layer2Round y (lOf lsym) q) (ysym) (hy) (hy') (hlv : ∀ t ∈ lsym,
   t.maxVar ≤ 2) (D) (hD : ∀ d ∈ D, ShiftAt y d) : ∀ (N : Nat) (c : Cert), sizeOf c < N → ∀ tab σ fuel x x',
   Adm y tab σ → x.maxVar ≤ tab.length → x'.maxVar ≤ tab.length → checkCertE D q ysym lsym tab fuel x x' c = true →
   ¬ Joinable (subst σ x) (subst σ x')` by strong induction on the certificate size with `(tab, σ)` universally
   quantified inside (the induction hypothesis is applied at an extended table and an extended valuation):
   - `unfoldEL`: from `Adm` at `e`, `σ e = saw2F j b y`, `b ≥ 1`; `saw2F_round_any hR j b hb` gives `j₁ b₁`,
     `1 ≤ b₁` and the head steps to `apps (saw2F j₁ b₁ y) (l (saw2F j₁ b₁ y) (saw2W b₁ y (saw2F j₁ b₁ y)))`; set
     `σ' := σ` updated at `tab.length ↦ saw2F j₁ b₁ y` and `tab.length + 1 ↦ saw2W b₁ y (saw2F j₁ b₁ y)`;
     `Adm y tab' σ'` (the new kinds hold; old entries unchanged since indices `< tab.length`); the sides' values are
     unchanged under `σ'` (`maxVar ≤ tab.length`: a `subst` agreement lemma, as `subst_eq_of_agreeNB` in
     `TemplatesCtx.lean`); `subst σ' (sapps (var e₁) (round ++ as)) = apps (σ' e₁) (round.map (subst σ') ++ …)` and
     `round.map (subst σ') = l (σ' e₁) (σ' w₁)` because `lsym`'s atoms are `0, 1` only (`hlv`) and `lOf`; conclude by
     `Joinable.of_headSteps` and the IH at `(tab', σ')`.
   - `unfoldL`/`unfoldR`: as `cert_unfoldL_sound`, with the unfolding fact derived from `Adm` at the W-atom
     (`saw2W_zero` for `m = 0`; `saw2W_succ` for `m = m' + 1`, extending `σ` at the fresh atom by `saw2W m' …`) —
     every alternative is refuted, the actual `m` selects one.
   - `engShift`: `Adm` at both heads gives `saw2F j₀ b₀ y`, `saw2F j₁ b₁ y` with `b₀, b₁ ≥ 1`; `not_joinable_engines`.
   - the other rules: the existing lemmas, with `hσN`/`hσK` from `Adm`'s first conjunct.
   - `theorem Layer2Slots.ofCertE (hR) (ysym) (hy) (hy') (hlv) (c : Cert) (hc : checkCertE [] q ysym lsym [.eng, .eng]
     fuelE (wbaseLeft ysym) (wbaseRight1 ysym) c = true) : Layer2Slots y (lOf lsym) q` (and a `D` variant
     `ofCertED` with `hD`), constructing `σ` from `j b j' b'` (`0 ↦ saw2F j b y`, `1 ↦ saw2F j' b' y`, every other
     index ↦ `saw2F 0 1 y`, so `Adm` holds), then `wbaseLeft_subst`/`wbaseRight1_subst` and `saw2W_zero` as in
     `ofWCertClosed`. `fuelE` is a constant (ruled: 12; the twin measures the depth the 15 need and the plan adjusts
     it if more is needed — it is a checker argument, so instance files may pass their own).
   - No change to `checkCert`'s existing cases, `checkCert_sound*`, `Templates*.lean`; the committed instance files
     compile unchanged (the new constructors are additive).
5. **The twin** (`probes/stage441_unfold.py`, importing `stage437_templates`): `check_cert_e(D, q, ysym, lsym, tab,
   fuel, x, xp, cert)` aligned with `checkCertE` case by case (`w_alts_e`, `eng_alt`, fresh = `len(tab)`); the search
   `search_e` = Stage 437's `search` plus the engine-unfold moves on nodes whose head is an `.eng` atom (tried after
   the existing moves; both sides' unfolds; bounded by `fuel`); route `closedE` in `certify_templates`'s chain **once,
   after both passes of `certify_templates` have failed (fix round 2 of Task 2, so that no earlier certificate moves)** (`find_cert_e([], q, …, [eng, eng], FUEL_E, wbase_left, wbase_right1)`),
   `check_route` for `closedE`, `example_decls` rendering `Layer2Slots.ofCertE {n}R {n}sym (by decide) rfl (by
   decide) {n}cert (by decide)`; `lean_cert` renders `(.unfoldEL c)`/`(.unfoldER c)`. A census mode `census-e N`
   that runs the certificate routes **with `closedE` but without template witnesses** (the uniform-criterion
   coverage; expected ≈ 32,900 / 33,101) besides the ordinary `census` (expected 33,101 / 33,101).
6. **Measurement (twin only)** and instances: the 15 open `y` (`probes/stage441_list15.txt`, the non-ok rows of
   `probes/stage440_rerun183.jsonl`) → `probes/stage441_rerun15.jsonl` (expected 15 ok, all via `closedE`, certificate
   depths recorded); the 188 template-route residual of the (E5) census (the `y` typeSep could not separate) — are
   they certified by `closedE` + templates? (expected: they keep their template routes; `closedE` is not tried); the
   ordinary census (expected 33,101 / 33,101, 100 %) and `census-e` (expected ≈ 99.4 %). Kernel: `Universality/
   Sawtooth2Unfold.lean` with `yU00`–`yU14` (all 15; `checkCertE` is cheap: `sKind` on small terms — if a `y` exceeds
   60 s or the file 20 min / 6 GB, drop it with the figures recorded) plus a leaf mutant rejected and a positive
   control; Audit pins (`checkCertE_sound`, `Layer2Slots.ofCertE`, every `yUnnS`).
7. **Write-up:** notes §34 (the uniform criterion: what the certificate language now sees; the residual that only
   templates reach; the soundness design — the extensible valuation — and why the committed files are unaffected;
   the figures labelled twin-only vs kernel-checked; the 100 % census statement at the twin level and exactly what
   is kernel-checked; the queue: `Layer2Slots.of_conv` and a census by conversion class, `EWitness.pre`, 13 leaves on
   lefford, C30/C31 untouched), ledgers, the memory file.

## Non-goals / anti-goals

- No kernel computation of whole type streams (`typeOf`/`HasType`): the certificate form is sufficient and cheap.
- No change to `checkCert`'s semantics, `σc`, `wAlts`, the template modules, or the committed instance files.
- No `of_conv` lemma, no 13-leaf census, no `EWitness.pre` (queued).
- No figure presented as kernel-checked unless it is a `yU` theorem.

## Constraints

- Axioms `[propext, Quot.sound]` only; no `sorry`, `native_decide`, `Classical`; no induction on a tower parameter;
  instances by `decide`.
- Probes single-process, chunked (≤ 50 `y` per process, `timeout 600`), one heavy job at a time; the census is one
  process (Stage 440: 2,046 s, 478 MB); every new test file profiled alone (< 1.5 GB).
- Committed Stage 437–440 artefacts unchanged (the Lean instance files and every `stage43*`/`stage440*` data file).

## The mathematics as decided

`Layer2Slots.wbase` quantifies over the engines; the opaque treatment proves `¬ Joinable` from the atoms' `NoHnf`
and `KFree` alone, so it cannot see that `Z` and `Z'` *produce the same kind of stream* and that the two sides
differ in what that stream carries. Unfolding an engine by the round is sound for every admissible valuation
because `saw2F_round_any` holds for every `j` and every `b ≥ 1` and yields an engine of the same admissibility
(`b₁ ≥ 1`) together with a W-term of height `b₁ ≥ 1`; unfolding a W-term is `saw2W_zero` or `saw2W_succ` according
to its height, which the checker cannot know, so it refutes both alternatives (as `wAlts` already does); a certificate
checked under a table therefore refutes joinability under **every** valuation admissible for that table, and the
initial table `[.eng, .eng]` is exactly the quantifier of `wbase`. Fresh atoms are new indices: extending `σ` at
indices no side mentions changes no side's value, which is why the induction can pass from `(tab, σ)` to
`(tab', σ')`. No residue argument is involved: the Z-vs-Z' residue-0 pairs that blocked the search are refuted by
what their rounds contain.

## Expected gain (scratch, to be re-measured)

The 15 remaining `y` (→ 33,101 / 33,101 at the twin level); a certificate-only coverage of ≈ 99.40 % (the uniform
criterion, no template witnesses) — the number that says how much of the base case the certificate language proves
"for free"; kernel cost per `y` comparable to `checkCert`'s (seconds).

## What is left to the builder

The exact `Adm` formulation (a structure may be cleaner than the conjunction); whether `checkCertE` is a new
function or `checkCert` with a table parameter defaulting to the old behaviour (ruled: a new function, to leave
`checkCert` and its proofs untouched); the agreement lemma's statement; `fuelE`; the search's move ordering and
depth; the §34 prose.
