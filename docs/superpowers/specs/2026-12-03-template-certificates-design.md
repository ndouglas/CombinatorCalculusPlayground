# Stage 437: head-cycle template certificates — a generic, decidable `NoHnf` rule (design)

Status: implemented (`e88317c`..`8418649` plus the write-up and final-review-fix commits, branch `layer2-templates`;
notes §30). Measured by the Python twin only (re-checked by the twin, not by Lean): the 567 re-run under the Lean
rules gives 332 certified / 235 not (identical to the spike); `census 12`: 32,866 of 33,101 round-property `y` covered
(99.29 %), 235 uncovered, the five other classes unchanged. Kernel-checked by `decide`: exactly four `q = 2` instances,
`yT00S`–`yT03S` (`yT03S` carries the heaviest witness, `|Ts|` 4, `N` 46, `n₀` 105, as a spot-check); `decide`
feasibility for witnesses with `n₀` up to 247 or `N` up to 62 is untested. Stage (A2) of the next-stage queue (notes §27–§29). Written by the controller under the Stage 433
autonomy ruling and the user's standing instructions ("always merge when done"); branch `layer2-templates` on `main`
(f5c1c10). Builds on the symbolic certificates (Stage 434, notes §27), Theorem S″ (§28) and `ShiftAt` (§29). Sources:
the (A2) survey and the two feasibility spikes of 2026-12-03 (scratch `survey_report.md`, `tmpl_report.md`,
`tmpl2_report.md`; their numbers are quoted here as scratch and are re-measured by this stage's probe).

## Intent and the why

After Stage 436, 567 of the 33,101 round-property trailing arguments `y` (≤ 12 leaves) stay uncovered for a single
reason: the certificate search meets a *symbolically head-divergent subterm* — a closed `X` applied to the engine atom
(or a W-atom) whose head reduction never exposes the atom — and nothing in the checker can know it is head-divergent.
The survey showed these sub-engines are a zoo (2,011 subterms, 482 shape families once tower heights are abstracted, a
third never settling), so per-family theorems are not worth proving. The spike showed the uniform alternative works: a
**template certificate** — a finite set of symbolic *states* with shape variables and tower parameters — whose
closure under head reduction the checker verifies symbolically, with one `cases k` per tower at the head and no
induction. Automatically extracted from traces, such certificates were accepted for 1,353 of the 1,376 tower-regular
sub-engines, and plugging them into the search certified **332 of the 567 `y`** (the 12-leaf census would reach
32,866 of 33,101, 99.29 %), with small certificates (2–4 templates, step bound median 24; 20 random `y` re-checked
concretely with 0 failures). Soundness is one theorem via `NoHnf.of_headCycle` — the analogue, for head divergence, of
what Stage 434 did for slot mismatches, and the same mechanism `saw2F_noHnf` uses for every round-property `y` at once.

## Goals

1. **Template language** (`Universality/Templates.lean`). A template is an `STerm` core `S p₁ … pₘ` over two kinds of
   holes — *shape holes* (any term; the engine atoms count as shape holes) and *tower holes* — with a side table
   `tows : List (Nat × STerm × STerm)` (hole, layer `f`, base `b`). Instances are defined by **coherence**, not by an
   order on holes: `instances Ts := { apps (subst ρ core) as | ρ : Nat → Term coherent, as }` where `ρ` is coherent
   when for every tower entry `(h, f, b)` there is `κ ≥ 2` with `ρ h = (app (subst ρ f))^[κ] (subst ρ b)`. (A cyclic
   table simply has no coherent valuation; no acyclicity condition is needed, and a split's fresh hole — which the
   layers of other holes may then mention — is covered.) `KFree` is preserved by `subst_kfree`.
2. **Checker** `checkTemplates (Ts : List Template) (N : Nat) : Bool`. For each template a fuel-bounded work-list of
   symbolic states `(STerm, hole table, steps)`, starting from the template with every tower a fresh hole:
   - head `S` with ≥ 3 spine arguments → one `sHeadStep?`, `steps + 1`;
   - head a tower hole `h` (layer `f`, base `b`) → the one-layer split, no step: `κ = 2` → substitute `h := f (f b)`;
     `κ = κ' + 1` with `κ' ≥ 2` → substitute `h := f h'`, `h'` a fresh hole over the same `(f, b)`; the substitution is
     applied everywhere the hole occurs, including other holes' `f`/`b`;
   - head a shape hole, or `S` with < 3 arguments → reject;
   - after ≥ 1 step (also right after a split once ≥ 1 step was taken) match the state against every template; on
     success close the branch; fail after `N` steps on any branch or after 256 branches.
   **Matching** (prefix form): the spine `S s₁ … s_M` matches the core `S p₁ … pₘ` when `M ≥ m` and each `pᵢ` matches
   `sᵢ` (the extra `s_{m+1..M}` are the trailing `as`); `S` matches `S`; a shape hole binds at first occurrence and
   needs syntactic equality afterwards (holes compared by identity); `app` structurally; a tower `tow f b` matches by
   peeling `n ≥ 0` layers that each match `f` down to a rest `r`: either `r` is a source tower hole `h'` with the same
   `f` and `b` (parameter `κ h' + n`) or `n ≥ 2` and `r` matches `b` (constant `n`). The witness is a substitution of
   shape holes and tower parameters (offsets `κ h + n` or constants). **Every hole, tower holes included, is bound
   once per match**: a repeated occurrence of a tower hole must match the same source subterm (the same height
   expression); the spike's Python matcher did not enforce this for towers nested inside another tower's layer, which
   is unsound under these semantics — the Lean matcher is the authority, the Python twin copies it, and the gain is
   re-measured (it may drop).
3. **Soundness** `checkTemplates_sound : checkTemplates Ts N = true → ∀ t ∈ instances Ts, KFree t → NoHnf t`, by
   `NoHnf.of_headCycle` with `P := instances Ts` (every `P`-term takes ≥ 1 head step to a `P`-term). Lemmas:
   `sHeadStepsN_sound` (exists) for the step segments; `inst_split` (`cases κ`: the instance equals the `κ = 2`
   substitution or the `f h'` substitution with `κ' = κ − 1 ≥ 2`; `Function.iterate_succ'`); `subst_hole_comm`
   (substituting into the hole table commutes with `subst`, a variant of `subst_srename`); `match_sound` (structural
   induction on the template; the tower case by `iterate_add`); `HeadSteps.congApps` for the trailing `as`; the
   "≥ 1 step" bookkeeping. Fuel induction over the work-list.
4. **The new certificate kind and rules** (`Universality/Certificates.lean`):
   - `SKind` gains `| ediv (eng : STerm) (as : List STerm) (w : TemplateWitness)` where
     `TemplateWitness := (Ts : List Template) × (N : Nat) × (n₀ : Nat) × (i : Fin Ts.length) × (m : Nat)`: the term
     head-reduces in `n₀` symbolic steps to a spine `h a₁ … a_M` whose prefix `h a₁ … a_m` is an instance of `Tsᵢ`
     (checked by `sHeadStepsN` + match) and whose remaining `a_{m+1..M}` are the items `as`; `eKind (t : STerm)
     (w : TemplateWitness) : Option SKind` performs that check (returns `ediv eng as w` or `none`).
   - `Cert` gains `| ehnfVsDiv (w) | epeel (i : Nat) (c : Cert) (wl wr : Option TemplateWitness)`:
     `ehnfVsDiv`: one side `sKind … = some (.hnf …)` and the other `eKind … w = some (.ediv …)` → refuted (an hnf is
     never joinable with a `NoHnf` term; `not_joinable_of_noHnf_hnf`-style, existing);
     `epeel i c`: both sides divergent — each either `.div h as` (var-headed, as today) or `.ediv eng as w` (template-
     witnessed) — align the two item lists bottom-first (`aligned`, as the peel rule) and refute pair `i` by `c`
     (`joinable_apps_of_noHnf` with `NoHnf eng` from `checkTemplates_sound` + `NoHnf.of_headSteps_to`, and
     `NoHnf (σ h)` from the valuation hypothesis for var heads). The witnesses travel inside the certificate so the
     checker is self-contained (no global table); `checkCert` keeps its `D q` parameters and all existing rules.
   - `checkCert_sound_gen` gains the two cases; `checkCert_sound`/`_eng`/`_eng_gen` are unchanged in statement.
   - **The unfold rules' guard is relaxed:** today `checkCert` computes `sKind` of BOTH sides before any rule and
     fails when either is `none`; `unfoldL`/`unfoldR` need only the W-atom side's kind (the other side is handed to
     the sub-certificate unchanged), so the guard becomes per-rule. This accepts strictly more (existing certificates
     and all `(by decide)` instances unchanged) and is what the spike's search assumed when the other side is
     template-divergent.
   - NOT included: the spike's shortcuts for sub-engines that are literally `saw2F`/`sawA`/`sawR` shapes or a
     head-reduction that reaches an atom between 200 and 400 steps. (`saw2F_noHnf` needs `q ≥ 2`.) Every witness is
     a template certificate; the gain is re-measured under exactly the Lean rules.
5. **Probe `probes/stage437_templates.py`** (imports `stage434_certs`, `stage435_wbase`, `stage436_shiftat`): the
   template extractor (the survey's tower abstraction of a trace: shapes with towers `f^k b`, `k ≥ 2`, minimised to the
   templates the closure actually visits), the Python twin of `checkTemplates`, `eKind` and the two rules (COPIES of
   Stage 436's `check_cert`/`_search` extended, not edits), the y-level search (`certify3`: Stage 436's `certify2`
   routes, then the same search with template witnesses for divergent subterms; witness certificates minimised and
   re-checked by the twin before use), `census N` with the new class `ok:templates`, an emitter for
   `Universality/Sawtooth2Templates.lean` (a handful of `decide`-checked `y` instances — `decide` cost scales with
   `templates × N` per witness, median 48, per-`y` median 147; measure on the first instance, batch or raise
   `maxRecDepth` as Stage 434 did, never the bounds), and the concrete validation of the spike as a test on a small
   sample (random instances of a template reach a template within `N` steps; a real trace stays in the set). Tests:
   twin rejects altered templates (a wrong offset, a missing template, `N` too small, a wrong `n₀`/`m`), `closeD`-style
   invariants for the extractor's minimisation, the 40 census `y` unchanged, three named `templates`-route `y` pinned,
   `census 7` pinned; every new test file profiled with `/usr/bin/time -l` (peak < 1.5 GB; freeze/reset per item).
6. **Write-up** notes §30, CONJECTURES, STATUS, LAB_NOTEBOOK, Audit pins (`checkTemplates_sound`, the per-rule lemmas,
   `checkCert_sound` new statement, the example `y`), the census headline; what remains: the non-settling third (towers
   whose layers themselves grow — templates whose layers are template-parametric: the research frontier, "sawtooths of
   sawtooths"), the linked-height rejects (parameter constraints), C30/C31 in general.

## Non-goals / anti-goals

- Parameter constraints between towers; nested-parametric layers; per-family hand proofs; any claim beyond the census.
- Anti-goal: an induction on a tower parameter inside the checker or its soundness (only `cases`); a global witness
  table outside the certificate; a `NoHnf` witness that is not re-derived by `decide` in Lean.

## Constraints

As Stages 433–436: Lean `v4.28.0`, no Mathlib, axioms `[propext, Quot.sound]` (or `[propext]`), pins in
`Audit.lean`, `lake build` clean at every commit, pytest green, probes single-process with `freeze`/`reset` per item,
every new test file profiled (the Stage 434 test peaked at 6.9 GB before its fix); the 12-leaf census (~15 min with
the template search) runs once for the write-up, never in tests. Expected Lean size 700–900 lines (1.2–1.5× Stage
434's checker); the generated instance file must build in a few minutes.

## The mathematics as decided

### 1. `instances Ts` is a head-cycle invariant

`NoHnf.of_headCycle` (`Universality/HeadNorm.lean`) needs: `KFree t`, `P t`, and for every `P`-term a `HeadStep`
followed by `HeadSteps` to a `P`-term (read its exact statement). The checker's tree of splits yields that run for
each INSTANCE: the instance fixes every `κ`, so at each split exactly one branch applies (`inst_split`), and the
branch's steps form the run; the soundness proof is a fuel induction over the work-list that, for a given coherent
valuation, follows the applicable branch. The checker's accepted run for template `Tᵢ` is a tree: symbolic head steps
(`sHeadStep?`, sound under every valuation by `sHeadStepsN_sound`) interleaved with splits (`cases κ h`, sound by
`inst_split`: the two substitutions cover every `κ ≥ 2`), ending in matches (`match_sound`: the matched state's
instance is an instance of the matched template with the witness parameters). Every root-to-leaf branch has ≥ 1 step.
Hence every instance of `Tᵢ` (any `ρ`, any `κ ≥ 2`, any trailing `as`) head-reduces in ≥ 1 step to an instance of
some `Tⱼ` with the trailing `as` preserved (`HeadSteps.congApps`). That is the hypothesis of `of_headCycle`.

### 2. Why there is no induction on `κ`

Heights are existential in `P`. A tower is inspected only when it reaches head position, and then once: `κ = 2`
(concrete `f (f b)`) or `κ = κ' + 1` (`f h'` with `h'` ≥ 2). The reduct is matched against templates whose parameters
are instantiated by offsets `κ' + n` or constants — legitimate witnesses for the existential. The lower bound 2 is the
extractor's convention (heights 0 and 1 appear as concrete `b`, `f b`); the matcher accepts concrete chains of height
≥ 2 so both conventions agree.

### 3. The `ediv` rules are the old rules with a new `NoHnf` source

`epeel` is `peel` with `NoHnf` of the heads supplied by `checkTemplates_sound` (through `NoHnf.of_headSteps_to` for
the `n₀` entry steps) instead of the valuation hypothesis; `ehnfVsDiv` is `hnfVsDiv` likewise. Nothing else in the
checker changes; the valuation hypotheses of `checkCert_sound_gen` are unchanged, so Stage 435/436's constructors keep
their proofs.

## Expected gain (scratch, to be re-measured)

332 of the 567 uncovered `y` (q = 2: 290 of 458; q ≥ 3: 42 of 109); census 32,866 / 33,101 (99.29 %); 235 remain
(168 with q = 2, 67 with q ≥ 3). Per-`y` certificate size: 1–7 template witnesses (median 3), each 2–4 templates ×
`N` 8–62 (median 24), entry runs median 40 (max 247) steps.

## What is left to the builder

- The exact encoding of holes (one `STerm.var` index space with a kind table, or two index ranges), the work-list
  representation and the 256-branch cap's encoding, the names of the lemmas, and whether `Template`/`checkTemplates`
  live in their own file (preferred) or in `Certificates.lean`.
- The extractor's details (how traces are abstracted into templates; minimisation) — the probe's job, checked by the
  twin and by Lean's `decide` on the emitted instances.
- Whether to include the optional `engine` witness kind (Goal 4), decided by measurement.
