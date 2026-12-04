# Stage 438: offset-shared tower holes — linked heights in the Stage 437 template language (design)

Status: implemented (`f2bc2c6`..`7d3f7cf` plus the write-up commit, branch `shared-towers` on `main` d0ef3c0;
notes §31). Kernel-checked by `decide`: exactly the 11 class-E `y`, `yS00S`–`yS10S` (`Sawtooth2Shared.lean`, none
dropped; heaviest witness `|Ts|` 3, `N` 78, `n₀` 79; the file builds in 17 s, 2.09 GB). Measured by the Python twin
only: the 26 rejects all close with a repeated hole (23 through `share`, 3 keep their `pos` witness); the 235 re-run
gives 11 certified / 224 fail (34 witness uses, `|Ts|` 2–3, `N` 8–78, `n₀` 0–90) — sharing certifies 7, the cap
raise (Task 1 ruling) the 4 `q = 4` `y`; `census 12`: 32,877 of 33,101 (99.32 %), 224 uncovered, the other classes
unchanged (1,214 s, 262 MB). Written by the controller under the Stage 433 autonomy
ruling and the user's standing instructions ("always merge when done"). Source: the (A3) reconnaissance of
2026-12-03 (committed verbatim as `docs/rta97-a3-recon-2026-12-03.md`; its figures are Python-only scratch and are
re-measured by this stage). Builds on the template certificates of Stage 437 (notes §30).

## Intent and the why

After Stage 437, 235 of the 33,101 round-property trailing arguments `y` (≤ 12 leaves) stay uncovered. The
reconnaissance sorted them by what blocks the certificate search:

| class | y | blocker |
|---|---|---|
| E: extraction fails on a tower-regular sub-engine | 11 | **linked tower heights** (this stage) |
| W + N: every side witnessed, search still fails | 23 | Z- vs Z′-headed engine pairs on the q = 2 direct route (shift theory; next-stage queue) |
| X + M: a non-regular sub-engine | 201 | duplicating context towers with an order constraint between two heights (research frontier; next-stage queue) |

Class E is cheap and certain. The Stage 437 extractor abstracts every tower occurrence `f^k b` into its own tower
hole with an independent height, and the closure check then fails: in these sub-engines the towers over the same
(layer, base) have heights `κ + c` for a *shared* `κ` and small constants `c` (every sub-engine shows at most two
such offset classes), and the independent-height template set is not closed. The Stage 437 language already
expresses the link: a repeated tower hole `t` must bind the same subterm everywhere (the strict matcher), and a tower of
height `κ + c` over `(f, b)` is the pattern `f^c t` with `(t, f, b) ∈ tows`. The reconnaissance built such templates for
all 26 linked-height rejects of the Stage 437 survey and the **unpatched** Stage 437 checker accepted them; plugged
into the search they certified all 11 class-E `y`. So this stage is an **extractor change in the Python twin with
no change to the Lean theory**, plus one bug fix the reconnaissance found in the twin's witness minimiser, and a
kernel check of the new witnesses (the largest has `N` 78, beyond the Stage 437 spot-check at 46).

## Goals

1. **Extractor mode `share`** in `probes/stage437_templates.py`, tried by `extract_templates` after the existing
   modes (`pos`, `d2`, `d3m5`, `m8`), so every term the old extractor handled gets the same template set as before
   (first accepted candidate wins; the share candidates come last). Over the `pos` parametrisation of
   `candidate_sets` (every `(f, b)` whose chain height varies across the window) and, as further candidates, over each
   of the `MODES` parametrisations in order: for each skeleton (`sk[n]`, the window pattern with heights forgotten)
   take `rows` = the distinct height tuples of its window states, then
   - a position whose height is constant over `rows` is concretised (its chain of that height), as `pos` does;
   - the varying positions are grouped into **offset classes** greedily in DFS order: position `i` joins the class of
     the first representative `r` with `h_i − h_r` constant over `rows`, else starts a class;
   - one tower hole per key `(class representative, layer pattern, base pattern)`; with `o_i = h_i − h_r` the offset
     of position `i` and `o_min` the least offset among the key's positions, the hole's height is `h_r + o_min` and
     position `i` is rendered as `f^(o_i − o_min) t` (explicit layers around the shared hole);
   - the layer and base patterns are resolved first (an inner tower is handled by the same rule; nested keys may
     mention outer holes, as in `name_towers`); hole names are fresh `t<n>` above the shape indices of the whole
     skeleton (variables inside tower layers and bases included); the candidate is a list of `(core, tows)`
     templates, one per distinct resolved pattern;
   - every hole has height ≥ 2 in every row: its height `h_r + o_min` (minimum over rows) is the least height of one
     of its positions, and every varying position is a tower occurrence of height ≥ 2 (`_to_pat_h` makes a tower only
     for chains with `k ≥ 2`). The prototype's `low-height` refusal is therefore unreachable; the code asserts it
     (fix wave).
   The candidate is accepted exactly as the others are: `check_templates(Ts, TMPL_N)`, `MAX_TEMPLATES`,
   `TEMPLATE_CAP`. **Ruling (Task 1):** `MAX_TEMPLATES` is raised from 80 to 120. The four `q = 4` class-E `y` (`i`
   20, 22, 86, 92) have windows of 84 distinct cores and were skipped by the cap before any closure check; with the
   cap at 120 the old modes close them. The cap is a twin-side search bound only (Lean's `checkTemplates` caps
   splits and branches, not `|Ts|`; witnesses are minimised to 2–3 templates before emission). Raising it is **not**
   monotone in general: an earlier mode with 81–120 templates may now be accepted first and, lacking an entry state,
   `raw_witness` returns None without falling back to a later mode. Measured: no loss at ≤ 12 leaves (the other
   census classes unchanged, totals exactly +11). The share mode itself is monotone: it runs only when every old
   mode fails.
2. **`minimise` fix.** `minimise` sets `N` to the largest step count at which any branch matched. When that match
   comes right after a split at step `N`, `checkTemplates`'s fuel test (`N ≤ n → none`, before the split) refuses it
   — Lean and twin alike — so the minimised witness is rejected. `minimise` returns instead the least `N' ≥` that
   step count for which the minimised set is closed (searched up to the input bound, which is known to close).
3. **Re-measurement (twin only).**
   - The 26 rejects (`probes/stage438_rejects.txt`, the survey's `D7` spikes 192–1016, format `tag<TAB>term`): every
     one gets a witness through `witness`, the witness is accepted by `e_kind`, uses a repeated tower hole somewhere,
     and passes `validate_concrete` with 0 failures.
   - The 235 (`probes/stage438_list235.txt`: the `status = fail` rows of `probes/stage437_rerun567.jsonl` in `i`
     order, in the Stage 437 list format): `rerun567` over this list into `probes/stage438_rerun235.jsonl`. Expected:
     11 certified (`i` 20, 22, 86, 92, 109, 203, 235, 237, 266, 267, 268) and 224 fail; the 332 of Stage 437 are not
     re-run: the share mode only adds witnesses (it runs only when every old mode fails; the search is an OR-search),
     and the cap raise, not monotone in general, loses none at ≤ 12 leaves (measured by `census 12`).
   - `census 12` → expected 32,877 of 33,101 (99.32 %), 224 uncovered, the five other classes unchanged.
4. **Kernel check.** `CombinatorCalculusPlayground/Universality/Sawtooth2Shared.lean`, emitted by
   `emit-examples PATH --prefix yS Y…` for the 11 class-E `y` in `i` order (`yS00`–`yS10`), every `Layer2Slots`
   theorem by `decide`, pinned in `Audit.lean` (`[propext, Quot.sound]`) in a Stage 438 block, imported from the root
   module. `set_option maxRecDepth` may be raised per file. Budget: the file builds in ≤ 20 minutes; if a `y` cannot be
   checked within that budget or the kernel rejects it for depth, the builder drops it, keeps `i` 86 (the heaviest
   witness, `N` 78) and the `q = 2` direct ones in any case, and records what was dropped and why.
5. **Write-up.** Notes §31 (mechanism, the three obstruction classes with the queue for ranks 2–3, the figures
   labelled Python-only versus kernel-checked), `CONJECTURES.md`, `STATUS.md`, `LAB_NOTEBOOK.md`, the memory file.

## Non-goals / anti-goals

- No change to `Templates.lean`, `Certificates.lean`, `Coherent`, the matcher or the split; no new rule.
- Not the duplicating-context towers (rank 3) nor shift theory for the q = 2 direct route (rank 2): queued.
- Not parameter sharing across different `(f, b)` (rank 4: 0 gain on the 235).
- No figure presented as kernel-checked unless it is one of the `ySxx` theorems.

## Constraints

- Axioms `[propext, Quot.sound]` only; no `sorry`, `native_decide`, `Classical`; `decide` only.
- Probes single-process; one `Store` per trace; chunked runs (≤ 50 `y` per process, `timeout 600`); every new test
  file profiled with `/usr/bin/time -l`, peak < 1.5 GB; one heavy Python job at a time (the machine swaps).
- Committed Stage 437 artefacts (`Sawtooth2Templates.lean`, `stage437_rerun567.jsonl`, `stage437_templates.out`) are
  left unchanged.

## The mathematics as decided

**Why no Lean change.** `Coherent T ρ` demands, for `(t, f, b) ∈ tows`, some `κ ≥ 2` with `ρ t = (app (subst ρ f))^[κ]
(subst ρ b)`. A core mentioning both `t` and `f^c t` has, under any coherent `ρ`, towers of heights `κ` and `κ + c`
over the same `(subst ρ f, subst ρ b)`: the link is a consequence of the single binding, not a new condition.
`match_sound` binds every hole once, so a match of such a core yields a coherent `ρ` with the link; `inst_split`
substitutes the head hole `t := f (f b)` or `t := f t′` in the whole template, so all linked occurrences move
together and every height `κ ≥ 2` is covered by the same `cases`. `checkTemplates_sound` is therefore the soundness
theorem of the new witnesses unchanged, and `eKind_sound` carries them into the certificates.

**The minimiser bug** is a twin defect only: Lean's `checkTemplates` is the arbiter in both `decide` and `eKind`, so a
witness with `N` one too small is rejected, never accepted.

## Expected gain (scratch, to be re-measured)

+11 `y` (the whole class E), census 99.29 % → 99.32 %; 29 new witnesses, `|Ts|` 2–3, `N` 8–78, `n₀` 0–90; kernel time
unknown above `N` 46.

## What is left to the builder

Names and placement of the share-mode helpers, the exact CLI spelling (`rerun567 START LIST OUT`, `emit-examples
--prefix`), the test sample size (the 26 rejects are mandatory; the 11 `y` may be sampled in the test and measured in
full by the re-run), `maxRecDepth` values, and the §31 prose.
