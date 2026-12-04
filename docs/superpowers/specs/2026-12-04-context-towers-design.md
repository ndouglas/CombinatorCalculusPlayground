# Stage 440: context towers — the template language with duplicating-context layers (design)

Status: implemented (Stage 440, branch `ctx-towers` on `main` 6a5205e; Tasks 1–4 done; write-up notes §33; fix wave: a
fourth kernel-checked `y`, `yX03S`, 23 kernel-checked `y` since Stage 437). Written by the controller under the Stage 433 autonomy
ruling and the user's standing instructions ("always merge when done"). Sources: the (A3) reconnaissance
(`docs/rta97-a3-recon-2026-12-03.md`, §2 and §5) and the (C3) spike (`docs/rta97-c3-spike-2026-12-04.md`; its
prototypes are kept verbatim under `probes/prototypes/stage440/`). Every figure quoted here is Python-only and is
re-measured by this stage. Builds on the template certificates of Stage 437 (`Universality/Templates.lean`, notes
§30) and their later uses (§31–§32).

## Intent and the why

After Stage 439, 183 round-property trailing arguments `y` (≤ 12 leaves) stay uncovered, all for one reason: a
divergent sub-engine whose trace is not *tower-regular* — the growing data is not a tower `f^k b` of a fixed layer
but a tower of a **duplicating context** `C`, in which the hole `□` occurs several times (as one shared DAG node;
tree size exponential, DAG size linear), e.g. `C[v] = (c₂ v)(c₁ (c₂ v))`. The (A3) reconnaissance showed that 718
of the 735 such sub-engines have a finite phase set under that abstraction but closed none, and proposed a heavy
language (parameter valuations, simultaneous splits, an order link between two heights). The (C3) spike found the
actual obstruction: the extractor chose *rotated* contexts (`C₅₃ = S∘D`, `C₅₂ = D∘S` for one composite `D`), which a
syntactic matcher cannot identify, so every instance re-entered a template after one step while the symbolic run
missed it. With a **rotation canonicalisation in the extractor** (`C^j[F[b']] = F[(G∘F)^j[b']]` when `C = F[G]`,
peeling one-layer linear prefixes), the *plain* language — Stage 437's towers with the layer `app f □` generalised to
a context `C` with any number of `□`, one independent height per hole, the same single-hole split — closes **690 of
the 735** sub-engines (D1 579 / 612, Ds 106 / 106, R1-late 5 / 7, open 0 / 10) and certifies **168 of the 183 `y`**
(twin + prototype; census would reach 33,086 / 33,101, 99.95 %). No parameter valuation, no simultaneous split, no
order link. Concrete validation: 0 failures over 690 sets; a strict matcher refusing any binding that contains `□`
still closes all 690.

So this stage puts that language into Lean: a parallel module `TemplatesCtx.lean` (so that the Stage 437–439
witnesses are not re-emitted), its soundness by the same `NoHnf.of_headCycle` argument, a witness kind that carries
either a plain or a context template set into the certificate rules, the Python twin (extractor with rotation,
aligned checker, witness pipeline), kernel-checked instances within a measured `decide` budget, and the census.

## Goals

1. **The language** (`CombinatorCalculusPlayground/Universality/TemplatesCtx.lean`, new; imports `Templates` for the
   shared pieces — `Nat.iterate`, `ssub`, `blook`, `sspine`, `sHeadStep?`, `NoHnf.of_headCycle` — and generalises the
   rest).
   - A reserved hole index `box : Nat` (the context hole `□`). Ruled: `box := 1000`. Well-formedness
     (`wfTemplateC`) requires: `S`-headed core; distinct table keys (each entry the first for its key); every
     variable index of the core, of every base and of every table key `< box`; `□` occurs in no base and not in the
     core; and (so that fresh indices stay below `box`) the fresh index is one above every index of the term and the table
     **other than `box`** (`freshIdxC`; the spec's first formula `max 1 (freshIdx t tab)` was wrong: the contexts
     contain `.var box`, so it always returned ≥ 1001 — ruled in Task 1), with the run refusing a split whose fresh
     index would reach `box` (a `decide`-able guard, which the soundness proof does use).
   - `structure TemplateC where core : STerm; tows : List (Nat × STerm × STerm)` — entries `(h, C, b)`: hole `h`,
     context `C` (may contain `.var box` any number of times), base `b`.
   - `def upd (ρ : Nat → Term) (i : Nat) (v : Term) : Nat → Term := fun j => if j = i then v else ρ j`;
     `def plugC (C u : STerm) : STerm := ssub box u C`.
   - `def CoherentC (T : TemplateC) (ρ : Nat → Term) : Prop := ∀ h C b, (h, C, b) ∈ T.tows → ∃ k, 2 ≤ k ∧
     ρ h = (fun u => subst (upd ρ box u) C)^[k] (subst ρ b)`; `IsInstanceC` as `IsInstance`.
   - The matcher `matchTC` (prefix form, all matches enumerated, every tower hole bound once), generalising `mT`/`mTow`:
     *peel a layer*: match `C` against the source `s` with `□` bound **fresh per layer** (every occurrence of `□` in
     `C` must match the same source subterm, which becomes the inner term for the next layer); *stop at a source
     tower hole* `(C', b')` of the source table when `C` matches `C'` with `□ ↦ □` and `b` matches `b'` (height
     `κ' + n`); or, for `n ≥ 2`, *stop at the base*. **No binding may contain `□`** (`bindTow`/shape binding refuse a
     source subterm in which `.var box` occurs; the `□ ↦ □` identification in the source-hole case is the only place
     `□` meets `□`). Repeated holes bind once (offset sharing, Stage 438), so a core may contain `plugC C (… (plugC C
     (.var t)))` literally.
   - The split (`runTC`), unchanged in shape: a tower hole `h` with entry `(C, b)` at the head is split once —
     `κ = 2`: `h := plugC C (plugC C b)`; `κ = κ' + 1`: `h := plugC C (.var h')` with `h'` fresh over `(C, b)` — the
     substitution applied everywhere (core and the other table entries). Match before the fuel test, as `runT`.
   - `checkTemplatesC (Ts : List TemplateC) (N : Nat) : Bool` with the same caps (255 splits, fuel `N + 257`), and
     `checkTemplatesC_sound : checkTemplatesC Ts N = true → T ∈ Ts → IsInstanceC T t → KFree t → NoHnf t` via
     `NoHnf.of_headCycle` with `P u :≡ ∃ T ∈ Ts, IsInstanceC T u`. Lemmas to generalise: `subst_plug`
     (`subst σ (plugC C u) = subst (upd σ box (subst σ u)) C`, unconditional), `inst_split` (the same `cases κ` with
     `Nat.iterate_succ'`), `m_sound`/`match_sound`/`BSound` (per-layer `□` binding: a match of `C` with a fresh `□`
     gives `s = subst (upd σ box inner) C`; congruence of iterates in the source-hole case; `□`-freedom of bindings),
     `runT_sound`, `IsInstance_of_run`. No induction on a tower parameter anywhere (`cases` only).
   - Sanity by `decide`: the Stage 437 countdown set translated by `toCtx (h, f, b) := (h, .app f (.var box), b)` is
     accepted at the same `N` and rejected at `N − 1`; one hand-made duplicating example (the builder finds the
     smallest closing set; the spike's #8 set is a candidate if small enough) accepted; its mutant (a dropped
     template) rejected.
2. **Witness kinds in the certificate language** (`Universality/Certificates.lean`):
   - `structure TemplateWitnessC` (as `TemplateWitness` over `List TemplateC`);
   - `inductive EWitness | plain (w : TemplateWitness) | ctx (w : TemplateWitnessC)` deriving `DecidableEq, Repr`,
     with `instance : Coe TemplateWitness EWitness := ⟨.plain⟩`;
   - `SKind.ediv (eng) (as) (w : EWitness)`; `eKind (t) (w : EWitness)` dispatching to the plain check (unchanged) or
     the context check (`matchTC`, `checkTemplatesC`, with the entry's `maxVar < box` guard); `Cert.ehnfVsDiv (w :
     EWitness)`, `Cert.epeel i c (wl wr : Option EWitness)`; `dSide` over `Option EWitness`.
   - `eKind_sound` by cases on the witness (the `ctx` case via `checkTemplatesC_sound`); `cert_ehnfVsDiv_sound`,
     `cert_epeel_sound`, `checkCert_sound` and their `_gen`/`_eng_gen` forms keep their statements.
   - **The committed instance files `Sawtooth2Templates.lean`, `Sawtooth2Shared.lean`, `Sawtooth2Closed.lean` compile
     unchanged except one ascription** through the coercion (`.ehnfVsDiv yT00w2`, `some yT00w1` elaborate with the
     expected type `EWitness`). The exception (Task 3, BLOCKED and ruled): `Sawtooth2Shared.lean`'s hand-written mutant
     `{ yS02w0 with N := 77 }` takes its type from the expected type `EWitness`, an inductive, so structure-update
     notation fails before any coercion is tried; it is ascribed `({ yS02w0 with N := 77 } : TemplateWitness)`. No
     witness, certificate or theorem statement changes, and the re-emit fallback was not used.
3. **The twin** (`probes/stage440_ctx.py`, importing `stage437_templates`):
   - `TemplateC` as `(core, tows)` with `tows[h] = (C, b)`, `BOX = 'x1000'` rendering to `.var 1000`;
   - `match_template_c`, `closure_c`, `check_templates_c` aligned step by step with `matchTC`/`runTC`
     (match before fuel; `κ = 2` branch first; `fresh = max(1, …)`; bindings refuse `□`);
   - the extractor: the D1 context chains of the trace window (the `Store`-based trace of Stage 437, the
     duplicating-context abstraction of `a3_dup`), per-skeleton height rows, offset classes (Stage 438), **rotation
     canonicalisation** (`c3_rot`), one hole per (class, C, b) with explicit offset layers (`c3_dtconv`), candidates
     accepted by `check_templates_c` at `TMPL_N`, `MAX_TEMPLATES` 120, `TEMPLATE_CAP` 20,000 tree nodes;
   - `witness_c(t)` → `{'kind': 'ctx', Ts, N, n0, i, m}` minimised (the Stage 438 `minimise` rule) and re-checked by
     `e_kind_c`; `raw_witness` falls back to `witness_c` **only when the plain extractor fails on a
     `not-tower-regular` side** (the Stage 437/438 witnesses of every other side are unchanged);
   - `e_kind` dispatches on `kind`; `check_cert`/`search` unchanged; renderers `lean_template_c`, `lean_witness`
     producing `EWitness` literals for new files (`(.plain ⟨…⟩)` / `(.ctx ⟨…⟩)`); `emit-examples` unchanged for old
     prefixes.
   - Tests (`probes/test_stage440_ctx.py`): the countdown set under `toCtx` checks at the same `N`; the spike's #8
     sub-engine (`S (S (S (S S) S)) (S (S (S (S S) S))) (S (S (S (S (S S) S))) (S (S (S (S S) S)) (S (S (S (S (S S) S))))))
     v0`) gets a context witness and the plain extractor does not; rotation on a hand-made rotated pair; the strict
     `□` rule; the twin's verdicts equal Lean's `decide` verdicts on the Task 1 sanity examples (accept and reject).
4. **Kernel budget and instances.** Before emitting any `y`, time `decide` on three standalone context witnesses
   (`example : checkTemplatesC Ts N = true := by decide`): the smallest, a median-sized one (≈ 35 templates, ≈ 9k
   tree nodes) and the largest that the twin produced for the 183. Ruled budget: a `y` is emitted only if each of its
   witnesses checks in ≤ 180 s and the instance file `Universality/Sawtooth2Ctx.lean` builds in ≤ 30 min; emit, in
   this order while the budget holds, y[13] (`q = 5`, the source of #8), the `y` with the smallest total witness size,
   one Ds-heavy `y`, and the largest feasible; at least two `y` must be kernel-checked, else the stage reports the
   measured `decide` times and the builder stops emission (the theory and the twin still ship). Pins in `Audit.lean`
   (Stage 440 block): `checkTemplatesC_sound`, `match_sound` (ctx), `inst_split` (ctx), `eKind_sound`,
   `cert_ehnfVsDiv_sound`, `cert_epeel_sound`, every `yXnnS`.
5. **Re-measurement (twin only)** and write-up: the 183 (`probes/stage440_list183.txt`, the `fail` rows of
   `probes/stage439_rerun224.jsonl`) re-run into `probes/stage440_rerun183.jsonl` (expected 168 ok: by leaves/q
   11/q2 17 of 19, 11/q3 3 of 3, 12/q2 112 of 115, 12/q3 33 of 43, 12/q4 2 of 2, 12/q5 1 of 1; 15 fail: 12 `big`,
   3 fuel (measured: 12 `big`, 2 `too-many`, 1 `not-closed`/timeout)); `census 12` (expected 33,086 / 33,101, 99.95 %, 15 uncovered); notes §33, `CONJECTURES.md`, `STATUS.md`,
   `LAB_NOTEBOOK.md`, the memory file; the labelling discipline (kernel-checked = the `yX` theorems only).

## Non-goals / anti-goals

- No parameter valuations, simultaneous splits or order links (refuted as unnecessary by the spike).
- No change to `Templates.lean`'s definitions or theorems (the new module imports it); no re-emission of the Stage
  437–439 instance files unless the coercion fallback is triggered.
- Not the 15 remaining `y` (tree-exponential skeletons and fuel (measured: 12 `big`, 2 `too-many`, 1 `not-closed`/timeout): a wall for
  tree-shaped `STerm`); noted as the frontier.
- No figure presented as kernel-checked unless it is a `yX` theorem of `Sawtooth2Ctx.lean`.

## Constraints

- Axioms `[propext, Quot.sound]` only; no `sorry`, `native_decide`, `Classical`; no induction on a tower parameter;
  instances by `decide`; `maxRecDepth` per file as needed.
- Probes single-process, chunked (≤ 50 `y` per process, `timeout 600`), one heavy job at a time, per-item `Store`s,
  head runs ≤ 3,000 steps, skip terms > 200,000 live nodes, rendering capped (the spike's uncapped print reached
  3.8 GB); every new test file profiled alone (< 1.5 GB).
- Committed Stage 437–439 artefacts unchanged (the Lean instance files — modulo the ruled fallback — and every
  `stage437_*`, `stage438_*`, `stage439_*` data file).

## The mathematics as decided

A context tower of height `k` over `(C, b)` under `ρ` is `(fun u => subst (upd ρ box u) C)^[k] (subst ρ b)`; with
`C = app f □` this is Stage 437's `(app (subst ρ f))^[k] (subst ρ b)`, so the old language embeds (`toCtx`). The
checker's symbolic split `h := plugC C (.var h')` is sound by `subst_plug`: under a coherent `ρ` with `ρ h` of height
`κ' + 1`, `subst ρ (plugC C (.var h'))` with `ρ h' := ` the height-`κ'` tower equals `ρ h` by `Nat.iterate_succ'`;
the `κ = 2` branch likewise. The matcher's per-layer `□` binding is sound because every occurrence of `□` in `C` is
replaced by the same inner term under `subst (upd ρ box inner) C`, so requiring the source subterms to coincide
syntactically is exactly the instance condition; forbidding `□` in any other binding keeps bindings in the term
language (a leaked `□` would denote "the next inner term", not a term). Everything else is Stage 437's proof with
`app f` replaced by the plug. Rotation is extractor-side only: `C^j[F[b']] = F[(G∘F)^j[b']]` is a syntactic identity
of instances, so the twin's rewritten templates are checked by the same Lean checker as any other.

## Expected gain (scratch, to be re-measured)

+168 `y` (twin), census 99.45 % → 99.95 %, 15 left; 690 / 735 sub-engines. Kernel feasibility unknown: witnesses have
median 35 templates / 8,839 tree nodes (p90 90 / 21,708; max 94 / 63,772), `N` median 2 (max 31); the largest
kernel-checked plain witness so far has 4 templates (`yT03`, `N` 46).

## What is left to the builder

The exact matcher recursion and its fuel; the lemma decomposition; whether `TemplatesCtx` re-proves or reuses
Stage 437's helper lemmas; the extractor's internal representation (the prototypes show one way); the sample sizes
of the tests; `maxRecDepth`; the §33 prose; the choice of the "Ds-heavy" `y`.
