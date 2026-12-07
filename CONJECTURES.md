# Conjectures

Census-generated claims, each with a status drawn from the vocabulary
below. Slice 4 added **probed** and **weakened**: the original three
labels could not distinguish a conjecture nothing had ever tested from one
whose own targeted probe had come back against it, and C3 had been sitting
in the latter position while labelled like the former.

- **open** — stated; no targeted test has been run beyond the census
  observation that generated it.
- **probed** — a targeted test was run and came back CONSISTENT with the
  conjecture. Still logically open; the label records that it has survived
  something.
- **weakened** — a targeted test came back AGAINST the conjecture, or
  against the specific reading that motivated it, without refuting it.
  Still logically open; the label records that the evidence now leans the
  other way. A weakened conjecture should not be quoted as support for
  anything.
- **external** — settled in the literature, NOT machine-checked here. Added
  in Stage 6, when a literature check found that C1 had been externally
  known all along (see the C1 entry). This is the same epistemic level the
  file already uses for Cocke–Minsky, Waldmann and Church/Barendregt; it had
  simply never been available as a *conjecture* status, so an
  externally-settled claim could sit indefinitely labelled "open".
  Formalizing an **external** claim is transcription, not research, and the
  distinction should be visible before effort is spent.
- **proved** (link the theorem) — kernel-checked.
- **refuted** (link the counterexample) — kernel-checked.

Note on what these labels are NOT: none of **open**/**probed**/**weakened**
carries any proof content. Only **proved** and **refuted** do. The three
soft labels track the state of the *evidence*, so that later readers can
tell tested-and-survived from tested-and-dented from untested.

## Two things every entry must carry (added Stage 7)

Status answers "how well established is this?" It does not answer "should
anyone work on it?", and nine stages went into a conjecture where the answer
to the second question was no. Two further fields, each of which would have
caught that on its own:

- **Materiality** — does resolving this change a conclusion we care about?
  Borrowed from audit standards, which pair scope-honesty with a materiality
  test; this file had the first and not the second. **C1 is the worked
  example of failure**: fully resolved in either direction it says nothing
  whatever about universality, which is the program's actual question, so its
  materiality was LOW from Stage 0 and nobody asked.
- **Prior art** — has this been settled elsewhere? A one-line answer, or an
  explicit "not checked". **C1 is the worked example here too**: both halves
  were externally known and the check that found it took under an hour, in
  Stage 6. The register was applied to every fact the program LEANED on
  (Cocke–Minsky, Waldmann, Church, Barker) and to none of the facts it was
  trying to establish.

Rule going forward: no conjecture gets attacked before both fields are
filled. "Not checked" is an acceptable value; a blank is not.
Census methodology: leftmost-outermost reduction (`stepOnce`), which is the
normalizing strategy; "exhausted" verdicts are fuel-outs, NOT divergence proofs.
As of Stage 1, SK reduction is proven confluent (`confluence`,
`Confluence.lean`) with unique normal forms (`nf_unique`), and
`normalize` is certified on both ends (`normalize_sound`,
`normalize_normal`): when `normalize` reports a normal form, that term IS
the unique normal form of its input. (The classifier's LOOP — its
step-counting and cycle bookkeeping alike — remains unverified census
tooling built over the verified `stepOnce`.)
As of Stage 2, the S-fragment's conservation laws are machine-checked
(`SFragment.lean`): K-freeness is closed under reduction
(`KFree.of_step`), leaf count never decreases (`leafCount_le_of_steps` —
no erasure), and K-free normal forms are exactly the spine-≤2 shapes
(`SNF_iff`). Honest framing per the spec: these explain why naive
erasure-based encodings fail; they are NOT an impossibility argument —
the erasure-free λI-calculus is complete (Church 1941; Barendregt §9.5).
As of Stage 3, the universality definitions themselves are formal objects
(`Universality/Defs.lean`) over abstract rewriting systems (`RS.lean`),
with a machine-checked implication lattice (`Universality/Taxonomy.lean`)
and instances for SK, pure S, and the tag-system reference. See the
Definitions ledger below.
As of Stage 4, the taxonomy is calibrated in both directions —
negatively at the taxonomy level (`no_sim_SK_iota`), positively at the
classical level (`combinatory_completeness`, a theorem about TermV, not
routed through `Simulation`). The spec's calibration-sandwich criterion
(a) — the definitions certifying a known-universal system via an actual
`Simulation` inhabitant — remains open for Stage 5; the `Simulation`
class currently has no machine-checked nontrivial inhabitant. Concretely:
{S,K} combinatory completeness is machine-checked (`Bracket.lean`), and
the first-order reading of the one-combinator iota basis is
machine-checked NOT to host SK (`Universality/Calibration.lean`) — with
Barker's λ-level iota universality explicitly registered as external and
out of first-order scope. Simulations compose (`Simulation.comp`), so
universality transports along hosts (`UniversalReach.of_sim`).
As of Stage 5 Slice 1, Stage 2's monotonicity gets a second life: bounded
reachability between pure S-terms is a CERTIFIED per-instance decision
procedure (`reachable?`, `reachable?_correct`, `Reachability.lean`), the
convertibility question narrows to its true open core (non-normalizing
pairs, `Joinable`/`conv_iff_joinable`), and `Simulation` gets its first
nontrivial inhabitant (`pureS_in_SK`, `Universality/Calibration.lean`).
See the Stage 5, Slice 1 section below for the honest-scope register.
As of Stage 5 Slice 2, the program has its first resolved conjecture —
`no_pure_S_cycle` (`Isometric.lean`) proves C2 outright via a
head-weight measure (`tau`) — and the same acyclicity powers a
precisely-scoped, prize-adjacent refutation, `no_sim_SK_pureS`
(`Universality/Calibration.lean`): pure S cannot host SK under the
pinned `Simulation` class. See the Stage 5, Slice 2 section below for
the full mechanism and its scope.
As of Stage 5 Slice 3, a reconnaissance pass — by design, and stated
plainly here: it was built to produce maps, not resolutions, and no
conjecture status changes as a result of it — finds that the two C1
candidates are one leftmost-outermost step apart on a single trajectory,
records an honest negative on the census's own plateau-nesting reading of
C3 at n=7..9, registers C5 (conservation) and C6 (divergence density),
and consolidates both existing universality refutations behind one
axiom-free mechanism (`Simulation.refute_of_acyclic`). See the Stage 5,
Slice 3 section below.
As of Stage 5 Slice 4, an audit-and-widen slice, resolving nothing but
strengthening two things and repairing one. (1) Both universality
refutations were UNDER-claimed: the mechanism needs only injectivity and
path-preservation, never `bwd` and never step-count faithfulness, so it is
now stated for `PathEncoding` (`no_pathEncoding_SK_pureS`,
`no_pathEncoding_SK_iota`), with `Simulation.refute_of_acyclic` kept
unchanged as a corollary and the widening proved non-vacuous
(`pathEncoding_strictly_weaker`). The prize-adjacent claim sharpens to: if
S alone is universal, its encoding must be non-injective or must fail to
preserve reduction paths. (2) The C1 trajectory has a proved FROZEN HEAD —
`S A B` with `A` normal admits only steps inside `B`, so C1 relocates onto
a payload (`frozen_normalizes_iff`, `Invariants.lean`, axiom-free) that is
BIGGER than `c1`; structure gained, search space not. (3) C6 survived a
4× fuel test unchanged, and the ledger gained `probed`/`weakened` status
labels. C1, C3, C4, C5, C6 all remain open. See the Stage 5, Slice 4
section below.
As of Stage 5 Slice 5, **C1 is SPLIT and half of it is PROVED**. The
conjecture bundled two independent claims — existence (some pure-S term
diverges) and minimality (none with ≤ 6 leaves does) — and nine stages had
only ever attacked the bundle. Minimality is finite: 65 terms, each
normalizing in ≤ 4 steps. Its one obstacle was the `sTerms`-completeness
chain, blocked since Slice 1 and ranked FOURTH because nobody had noticed
what it gated. Bypassing the imperative enumerator's opacity — a
structurally-recursive `enum` with both directions proved (`enum_sound`,
`enum_complete`, `Census/Completeness.lean`) rather than another attempt to
make `sTermsTable` transparent — closes it: `no_small_divergence` proves
every K-free term with ≤ 6 leaves reaches a normal form, and
`seven_is_the_floor` gives the contrapositive. **C1(b): PROVED. C1(a):
still open.** This is the program's first proved POSITIVE result about pure
S; everything settled before it was negative or structural. C3, C4, C5, C6
unchanged. See the Stage 5, Slice 5 section below.

Runs behind this file (all `lake exe ccp <maxLeaves> <fuel>`, pure-S terms only,
no `K` leaves ever appear — `sTerms` enumerates over `Term.S` alone):

- `ccp 12 200` — full census, n = 1..12, fuel 200. (0.48s through n=8, ~10s
  through n=10, ~50s through n=11, completed n=12 in well under 10 minutes.)
- `ccp 9 1000` — fuel raised to 1000 at small n, to probe fuel-sensitivity of
  the exhausted-term growth rate. Ran 5 minutes, reached n=7 fully and stalled
  partway through n=8 (killed at the 5-minute mark, no full n=8/n=9 line).
- `ccp 10 1000` — attempted per the task brief; killed at the 10-minute mark
  with **zero** flushed output (stdout is fully block-buffered when redirected
  to a file, not a tty; the process never got far enough for even n=1's line
  to reach the file before it was killed). Reducing fuel to 200 (above) is
  what actually completed n=10 (and beyond). See LAB_NOTEBOOK.md for the
  runtime/tooling story.
- `ccp 10 800` (Slice 4) — fuel-sensitivity test for C6. Line-buffered via
  `stdbuf -oL` so the buffering trap above could not repeat; it did not.
  Reached n=1..8 in ~9 minutes and was abandoned mid-n=9: at fuel 800 the
  extremal trajectories hit ~2.3e9 (n=7) and ~2.7e9 (n=8) logical leaves,
  and `classify` computes `leafCount` on them. Replaced by a targeted
  `exhaustedCount` probe that skips `maxFinalLeaves` entirely and reached
  n=10 at both fuel values — see the C6 entry for the result and the
  reproduction snippet.

## C1: Smallest non-normalizing pure-S term — SPLIT into C1(a) and C1(b)
- Materiality: **LOW, and it always was.** Resolved either way, C1 says
  nothing about universality — the program's actual question. A
  non-normalizing state does feed `bareEncNorm_trivial`'s hypothesis, but that
  theorem is a negative control showing the UNPINNED definition measures
  nothing, so C1 supports a result about a definition the program discarded.
  This entry is the reason the materiality field exists.
- Prior art: **settled externally, both halves** (Wolfram; Wolfram Data
  Repository; Waldmann). Found in Stage 6, in under an hour, after nine
  stages. This entry is also the reason the prior-art field exists.

**Slice 5 restructuring.** As originally written, C1 bundled two logically
independent claims, and for nine stages every attempt went after the bundle:

- **C1(a) EXISTENCE** — some pure-S term has no normal form (concretely:
  `c1` diverges). Status: **PROVED** (Stage 43, `c1a`, pinned — this header
  was stale from Stage 43 to Stage 138; caught by the ledger audit).
- **C1(b) MINIMALITY** — no pure-S term with ≤ 6 leaves diverges, so 7 is
  the floor. Status: **PROVED** (`no_small_divergence`,
  `Census/Completeness.lean`).

Separating them was the whole trick. (b) is a FINITE claim — 65 terms
(1+1+2+5+14+42), each normalizing in at most 4 leftmost-outermost steps —
and its only obstacle was the `sTerms`-completeness chain that had been
sitting in the queue since Slice 1 at priority 4. Nobody had noticed that
chain gated half of the program's flagship conjecture, because the halves
were fused and the fused claim looked uniformly hard.

### C1(b): minimality — PROVED

`no_small_divergence` (`Census/Completeness.lean`): for every K-free `t`
with `leafCount t ≤ 6`, there is a `u` with `t ⟶* u` and `NormalForm u`.
Contrapositive `seven_is_the_floor`: a diverging pure-S term has at least 7
leaves. Axioms `[propext, Quot.sound]`, matching the tree's inherited pair;
no `native_decide`.

Mechanism, and how the old blocker was bypassed: rather than making
`sTermsTable`'s `Id.run do`/`Array`/range-loop definition transparent —
three prior attempts died there, and even `sTerms 1 = [S]` will not close
by plain `rfl` — a structurally-recursive enumerator `enum` was added
alongside it and BOTH directions proved about that (`enum_sound`,
`enum_complete`, `mem_enumAt_iff`). `enum` recurses on a depth budget,
which is what makes it structural where a two-sided size recursion is not.
The imperative `sTerms` is unchanged and still runs the census; the two are
tied by `#guard` (equal lengths and containment both ways for n ≤ 7), so
the verified enumerator is not a parallel universe. `enum_complete` then
places any small term in a finite list, a `decide`d `List.all` over sizes
0..6 discharges it, and Stage 1's `normalize_sound`/`normalize_normal`
certificates turn the `normalize` success into a genuine normal form.

This is the program's **first proved positive result about pure S**.
Everything settled before it was negative (two hosting refutations) or
structural (acyclicity, the consolidation, the frozen head).

**Stage 6 correction to the novelty claim.** The FACT is external too:
Wolfram's "at size 7 and above" states the threshold, which is exactly this
half of C1 (see C1(a) above for citations). So `no_small_divergence` is a
machine-checked proof of an externally-known fact — precisely the standing of
`combinatory_completeness` (classical) and, very likely, `no_pure_S_cycle`
(see C2). That is a legitimate contribution and it is what this project is
FOR (spec Goal 1 and Goal 4), but "first proved positive result" is a claim
about this tree's internal history, NOT a discovery claim, and the earlier
wording invited the stronger reading. Corrected here rather than deleted, so
the overreach stays visible.

WHAT IT IS NOT: not evidence that any pure-S term diverges. If pure S turns
out to be strongly normalizing, C1(b) stays true and C1(a) is simply false.
The two halves are independent in both directions.

### C1(a): existence — EXTERNAL (known in the literature); internal route now one gap

**Stage 32 status of the internal route.** C5 is proved (Stage 31), so the loop route no
longer waits on external work: `no_normalForm_of_infiniteRed` means an infinite reduction
sequence suffices. What remains is a reducibility invariant, and it is now down to one
arithmetic gap:

- `reducible_of_head_spine` — for K-free terms, **head spine ≥ 3 ⇒ reducible** (the only
  leaf is `S`, so the head of any chain is `S`). The reducibility criterion.
- `spineLength_S_red` — firing `S f g x` leaves head spine `spineLength f + 2`; with `k`
  trailing arguments, `spineLength f + 2 + k`. The preservation arithmetic.
- **Stage 33 correction — that gap was an artefact.** `reducible_of_head_spine` is
  *sufficient* for reducibility but not *necessary*: a term of head spine 2 such as
  `(S x)(g x)` can still reduce inside. So demanding head spine ≥ 3 as an **invariant**
  asks for strictly more than reducibility needs, and the `k = 0` case was a consequence of
  that over-strong demand rather than a real obstacle.
- **The replacement needs no invariant.** `no_normalForm_of_unbounded`
  (`Conservation.lean`): a K-free term whose reducts have **unbounded size** has no normal
  form. Via `leafCount_le_of_normalizes` — confluence sends every reduct to the normal form
  and monotonicity caps it. Contrapositive `bounded_of_normalizes`: a normalizing K-free
  term has a size bound on its *whole reduction graph*, so **any bound on the census's
  exploding sizes would have been a normalization proof**.
- **Why this target is better matched.** It needs only a family of reducts, one above each
  bound — no preserved predicate. It is what the census actually measured (`c1`: 120112
  leaves by step 200, 25740409924 by fuel 1000), so evidence and goal finally agree. And it
  is monotone in the evidence: every larger reduct found is progress, whereas invariant
  hunting produced nothing cumulative across Slices 3, 4 and 32.
- **What is still missing:** a proof of unboundedness, which needs a growth step — from any
  reduct, reach a strictly larger one. Open.
- Self-embedding remains witness-free, now including **the literature's own term**: the
  classic 14-leaf `S A A (S A A)` with `A = S S S` does not self-embed within 40 steps
  (sizes 14, 20, 26, 35, 44, 53, 65, …).

The external record follows.

**Stage 6 literature check — the finding that should have come first.** Both
halves of C1 were already settled externally, and this file had presented
them as open conjectures for nine stages. The check cost under an hour and
was never performed, despite this file maintaining a careful
external/internal register for every OTHER background fact it relies on
(Cocke–Minsky, Waldmann, Church/Barendregt, Barker).

What the literature says:

- Wolfram, *Combinators: A Centennial View* / the S Combinator Challenge
  materials: **"At size 7 and above there are S combinator expressions that
  do not terminate."**
- The Wolfram Data Repository resource *Non-Terminating Combinator
  Expressions* ships, as data, **"S combinator expressions of leaf counts 1
  through 10 that do not halt"**, with its worked example at leaf count 7.

So non-normalizing pure-S terms are known to exist, the threshold is known
to be 7 leaves, and the underlying decision technology is Waldmann's
(normalization of S-terms is decidable — RTA 1998 / *Information and
Computation* 159(1–2):2–21, 2000, already cited in this file's Background,
using rational/regular tree languages).

HONEST SCOPE OF THIS CHECK: the two Wolfram sources agree and are enough to
register the fact at **external** level — the same standing as every other
cited result here. What was NOT done: the explicit leaf-7 expressions were
not extracted from the dataset and compared term-by-term with `c1`/`c2`, so
"their non-halting terms are exactly ours" is UNVERIFIED. The agreement
established is on the threshold (7) and on existence, not on the identity of
the witnesses. Extracting the dataset would settle it and is cheap.

**What this changes.** C1(a) is transcription, not research. Formalizing it
means importing an argument that exists — most plausibly Waldmann's
procedure, or a direct non-termination witness — not discovering one. The
census independently rediscovered a known threshold, which is a genuine
(if modest) validation of the census tooling, and that is the honest way to
describe what Stage 0 achieved.

**What this does NOT change.** The Wolfram prize question is UNIVERSALITY,
not non-termination, and it remains open. Non-terminating S-terms existing
is background for the prize, not progress on it. Related external work to
register alongside `no_sim_SK_pureS`: F. Vatan, *On Universality of the S
Combinator* (arXiv:2210.12893, 2022), which argues K is not expressible in
terms of S alone — an informal-level cousin of this tree's precisely-scoped
`no_pathEncoding_SK_pureS`, not a substitute for it and not machine-checked
here.

Prior internal status, retained as the record of what the census could see
on its own: probed and CONSISTENT — fuel-insensitivity checked at a second fuel value
(800, Slice 4 — the n=7 exhausted count is still exactly 2), and the
trajectory's structure is now partly proved rather than observed (the
frozen head, below). Nothing has come back against it. It remains open:
every probe is still fuel-bounded, and no divergence proof exists.

Census (fuel N=200) finds all S-terms with ≤6 leaves normalize — now a
theorem, C1(b) above; at 7 leaves, 2 of 132 terms exhaust fuel. Candidates
(rendered, standard combinator notation, left-associative application):

```
S S S (S S) S S
S (S S) S S S S
```

Conjecture: `S S S (S S) S S` (equivalently, by the same evidence,
`S (S S) S S S S`) has no normal form under leftmost-outermost reduction —
i.e. `stepOnce` never reaches `none` from it.

Supporting (not proving) evidence: raising fuel from 200 to 1000 at n=7 does
not let either candidate normalize — instead the final term size at cutoff
explodes from 120112 leaves (fuel 200) to 25740409924 leaves (fuel 1000), a
~5-order-of-magnitude increase for a 5x fuel increase. That is consistent
with genuine unbounded/explosive growth along the trajectory, not with a
near-normal-form plateau that a little more fuel would resolve — but it
remains fuel-exhaustion, not a divergence proof.

**Slice 3 discovery:** the two candidates are not independent — `c2`
reduces to `c1` in exactly one leftmost-outermost step (`stepOnce c2 =
some c1`, kernel-checked `rfl`, `Reachability.lean`; hand-traced by
review). C1 effectively collapses to a single candidate: any future
divergence proof for one transfers immediately to the other, since their
trajectories coincide from that point on. This is a discovery about
adjacency, not about divergence — it does not by itself show a loop or
show non-termination; no divergence proof was attempted this slice —
deliberately; the loop route needs C5.

**Slice 4 discovery — the frozen head (PROVED, and it does not close
C1):** from step 8 onward every reduct of `c1` has the form `S A B` for one
FIXED 9-leaf normal form `A = S (S S) (S (S (S S) S) S)`
(`frozenArg`, `Invariants.lean`), and the shell is provably inert: a term
`S A B` with `A` normal admits ONLY steps inside `B` — neither head rule
can fire (spine length 2 < the 3 an S-redex needs, and the head is `S` not
`K`) and `S A` is itself stuck (`step_frozen`, `steps_frozen`). Hence
`frozen_normalizes_iff`: for normal `A`, `S A B` normalizes iff `B` does.
All of these are AXIOM-FREE and hold for every term under EVERY strategy,
not just leftmost-outermost.

What this buys and what it does not. C1 for `c1` is now exactly the
question "does this 15-leaf term normalize?" — the payload
`S (S (S S) S) S (S (S S) (S (S (S S) S) S))`. That is BIGGER than `c1`'s
7 leaves, so the relocation is a gain in structure, not a smaller search
space, and it is not progress toward a divergence proof by itself. What it
does give: the first proved (as opposed to observed) invariant of this
trajectory, and a general shell-stripping lemma for any future pure-S
divergence argument.

**Slice 4 negative — τ has nothing to act on here.** `isoRedexCount`
(size-preserving S-redexes, the exact fragment `tau` governs in
`Isometric.lean`) is 0 from step 6 onward on this trajectory. So the
machinery that RESOLVED C2 is inapplicable to C1 by measurement, not by
guesswork — a concrete answer to the obvious "why not just reuse τ?".

**Slice 4 negative — no recurrence at the frozen granularity.** Slice 3
hunted for `c1` itself recurring inside its own trajectory. That hunt
could not have succeeded once the head freezes: `c1` has spine length 5
and every reduct from step 8 on has spine length 2, so `c1` cannot appear
as a later reduct at all. Re-run at the right granularity — does any
frozen reduct recur as a subterm of a later one, from 20 starting points —
all 20 negative (`Invariants.lean`). The loop route still has no witness in
the explored prefix, now checked at a granularity where one could have
existed.

**Slice 3 strategy note:** neither candidate self-embeds (nor
cross-embeds, beyond the one-step relation just noted) within 120
leftmost-outermost steps (`isSubterm` guards, `Reachability.lean` —
fuel-bounded census data, three honest negatives). The loop route to C1(a)
therefore has no cheap witness in the explored prefix; the two live
routes are (a) a leftmost-outermost reduction invariant (a decidable
predicate preserved by `stepOnce`, implying reducibility — none known
yet; candidate features should be mined from trajectory data), and (b) a
loop witness deeper in the trajectory or under a different strategy,
combined with C5 (registered below) to upgrade a self-embedding into an
actual divergence proof.

## C2: No proper cycles in pure-S reduction — status: PROVED

**Resolved (Stage 5, Slice 2):** `no_pure_S_cycle` (`Isometric.lean`) —
for every K-free t there is no v with t ⟶ v and v ⟶* t. The theorem is
STRONGER than the census conjecture on both axes: any strategy (not just
leftmost-outermost) and any size (not just ≤ 12 leaves). Mechanism: any
cycle must preserve leaf count at every step (Stage 2 monotonicity
squeezed around the loop); a size-preserving K-free step is an S-redex
with atomic third argument; the head-weight measure τ (τ(app a b) =
2·τ(a) + τ(b)) strictly drops by 6 at every such redex
(`tau_lt_of_isometric_step`) and cannot return. Axioms: `#print axioms`
against the built tree — `tau_pos`, `KFree.leafCount_eq_one`,
`tau_lt_of_isometric_step`, `tau_lt_of_steps_size_eq`, and
`no_pure_S_cycle` all report `[propext, Quot.sound]` (the `Quot.sound` rides
core tactic machinery — `omega`/`simp` alone pull it in this toolchain — the
same inherited trail present since Stage 0's completeness lemmas; nothing
new to this slice). The τ
technique is standard term-rewriting technology (polynomial
interpretation); its application here may be folklore — the
machine-checked resolution is the contribution claimed.

**Stage 6 sharpening of that hedge, from the literature check:** it is not
merely "may be" folklore. Secondary sources on Waldmann's work state that he
studied CL(S) and showed **it admits no ground loops** — which is C2, or
close enough that C2 should be assumed external until someone reads the
paper and confirms the exact statement. Registered at **external** level
with that caveat: the primary source was not obtained (the Springer chapter
is paywalled and the redirect could not be followed), so the precise
relationship between `no_pure_S_cycle` and Waldmann's loop result is
UNCONFIRMED. What is unaffected: the τ proof here is axiom-light,
strategy-independent and size-independent, and it is machine-checked, which
is the contribution this project claims. What should change is the framing —
C2 was described as "the program's first RESOLVED conjecture", and resolved
is right while first-to-know is not.

The Slice 1
evaluator sweep and kernel instances (`onCycle?`, `ssss_not_on_cycle`,
`sssss_not_on_cycle`) remain in the tree as independent evidence paths
that now agree with the general theorem.

### History (pre-resolution census and Slice 1 text, superseded above)

The three paragraphs below are kept verbatim as the historical record of
how C2 stood before Stage 5 Slice 2; where they say "remains open" that
was accurate at the time of writing and is superseded by the PROVED
resolution above.

No S-term with ≤12 leaves revisits a previous term (leftmost-outermost,
fuel 200). Confirmed at every n = 1..12 (`No cycles found at any size (within
fuel).` printed by every run in this file's data). Conjecture: pure-S
leftmost-outermost trajectories never cycle. (NOTE: cycle-freedom under ALL
strategies is a stronger, separate claim; this census only ever runs
leftmost-outermost.)

**Proven constraint (Stage 2):** any K-free reduction cycle is
leaf-count-constant (`cycle_leafCount_eq`, `SFragment.lean`). Hence —
an immediate corollary on paper, not formalized — a cycle hunt may
restrict to size-preserving steps, i.e. S-redexes whose third argument
is a single leaf. C2 itself remains open.

**Stage 5 Slice 1 upgrade, with the epistemic level stated precisely:**
every pure-S term with ≤ 6 leaves is checked cycle-free at COMPILE TIME
via `onCycle?` and a `#guard` (`Reachability.lean`) — this is an
EVALUATOR-checked fact (Lean's untrusted `#guard` evaluator, per its own
doc comment), NOT a kernel proof. `onCycle?` itself is unverified census
tooling: its cycle-freedom reading additionally rides the proven-on-paper,
unformalized skip-larger-successors corollary of Stage 2 monotonicity
(noted at its definition in Reachability.lean). Separately, two CONCRETE instances (the
4-leaf term `S S S S` and the 5-leaf term `S S S S S`) are proven
cycle-free at the kernel level (two theorems in `Reachability.lean`,
`ssss_not_on_cycle` and `sssss_not_on_cycle`, each via `succs_complete`
pinning the sole successor, a `by rfl`-evaluated
`reachable? ... = some false`, and `reachable?_correct` lifting that to a
genuine `¬ ∃ v, (t ⟶ v) ∧ (v ⟶* t)` fact) — these ARE kernel-checked. The
general theorem form (`no_small_cycle : ∀ t, KFree t → leafCount t ≤ 5 →
¬ ∃ v, (t ⟶ v) ∧ (v ⟶* t)` — stated at ≤ 5 rather than the sweep's ≤ 6
because the theorem attempt deliberately targeted a smaller universe
first; the blocker below is size-independent) was attempted and
escape-hatched after 3 tries: it is blocked on an `sTerms`-completeness theorem (`∀ t, KFree t →
t ∈ sTerms (leafCount t)`) that does not yet exist, which is itself
blocked on `sTermsTable`'s imperative `Id.run do`/`Array`/range-loop
definition not being `rfl`/`decide`/`simp`-transparent at the needed
generality — confirmed concretely: even `sTerms 1 = [S]` does not close
by plain `rfl`. Fixing this chain would likely mean reimplementing
`sTermsTable` in a structurally-recursive style (with a proven-equal
imperative version kept for performance) or proving a general unfold
lemma for the `for`-loop first. Registered as a blocked chain, queued
alongside the reachability pigeonhole item (see the Stage 5, Slice 1
section) — not claimed as a theorem. C2 in full remains open.

## C3: Growth-pattern regularities observed — RETIRED (closed as artifact)

**Stage 6: closed, not carried.** C3 was never a conjecture about pure S —
its own title says "regularities *observed*", and both regularities are
properties of the fuel-200 census cutoff rather than of S-reduction. Both
halves were probed, both probes came back against them (details retained
below), and continuing to carry an entry in this state invites re-probing
something the evidence already leans against. Retired with the data kept as
the record.

Anything genuinely at stake here was absorbed elsewhere: the "explosive
growth" content lives in C1(a) and C6; the argmax structural question is
answered negatively at n=7..9 and would need the n≥10 argmaxes recomputed
(runtime-prohibitive) to say more; and the spine-length observation was
superseded outright by Slice 4's frozen head, which shows spine length is a
property of the STARTING term that does not survive its own trajectory.

Re-labelled WEAKENED in Slice 4 before retirement here. Neither half is
refuted — these are observations whose motivating reading lost support, not
false claims.

- **C3.1 (head shape) — weakened by sample collapse, twice over.** Slice 3
  showed the two n=7 "samples" are adjacent points on ONE trajectory
  (`stepOnce c2 = some c1`), making this a sample of one. Slice 4 adds a
  second dent: `spineLength 5` is a property of the STARTING term only and
  does not survive its own trajectory — spine length locks at 2 from step 8
  onward (`Invariants.lean`). Whatever "head applied to 5 arguments" is
  tracking, it is not a persistent feature of divergent behavior.
- **C3.2 (maxFinalLeaves plateau) — weakened** by Slice 3's plateau-nesting
  probe: every structural check at n=7..9 came back false and the deltas
  explode instead of staying near +1. See the probe write-up below.

Two observations from the fuel=200, n=1..12 run:

1. **Head shape of the smallest exhausted terms.** Both n=7 candidates are a
   head `S` applied to exactly 5 arguments (`spineLength` 5) — two more than
   the 3 arguments an `S`-redex needs to fire. (`S S S (S S) S S` = `S`
   applied to `S, S, (S S), S, S`; `S (S S) S S S S` = `S` applied to
   `(S S), S, S, S, S`.) Sample size is only 2 terms, so this is a weak
   signal, not yet checked against the fuller n=8 exhausted set (41 terms;
   this census run does not print more than the first exhausted size's
   candidates, capped at 10 — see `Main.lean`'s `censusLine`). (Slice 3
   later showed these two "samples" are adjacent points on ONE
   trajectory — `stepOnce c2 = some c1` — so this is effectively a
   sample of one.)

2. **`maxFinalLeaves` plateaus once n ≥ 10 (fuel fixed at 200).** The largest
   final size any fuel-exhausted trajectory reaches, per n:

   | n  | maxFinalLeaves | maxSteps |
   |----|----------------|----------|
   | 7  | 120112         | 15       |
   | 8  | 390363         | 15       |
   | 9  | 2849113        | 86       |
   | 10 | 88163896       | 109      |
   | 11 | 88163897       | 173      |
   | 12 | 88163898       | 174      |

   From n=10 to n=12 `maxFinalLeaves` increases by exactly 1 leaf per unit of
   n, while at fixed fuel it had grown by roughly 30x from n=9 to n=10.
   Conjecture (tentative, unexplained): once n is large enough, the
   trajectory that saturates 200 fuel steps is essentially the same
   explosive expansion regardless of which (n-leaf) starting term achieves
   it, with the extra starting leaves surviving un-reduced off to the side —
   this is an observation about the fuel=200 cutoff, not a claim about
   unbounded fuel behavior, and it is not yet explained by any proved lemma.

**Slice 3 probe (fuel-bounded census data, fuel 200, n = 7..9):** the
max-final-size terms at consecutive sizes are **NOT** structurally
nested — no nesting relation was observed. The three argmax terms
(each found by scanning `sTerms n` and keeping the term whose 200-step
`trace` ends at the largest `leafCount`) are:

```
n=7: S S S (S S) S S              (final leafCount 120112)
n=8: S S S (S (S S S)) S          (final leafCount 390363)
n=9: S (S S) S (S (S S S) S)      (final leafCount 2849113)
```

The n=7 argmax is exactly `c1` (`Reachability.lean`'s named C1 candidate,
confirmed by `==`, not just matching render strings) — the smallest
fuel-exhausted term is also the term whose trajectory grows biggest by
step 200, at this size. But that is where the relation stops: `isSubterm`
(from Task 1) finds the n=7 argmax is NOT a subterm of the n=8 argmax,
and the n=8 argmax is NOT a subterm of the n=9 argmax (both directions
checked; also checked and false: the n=7 argmax is not a subterm of the
n=9 argmax either, ruling out a relation that skips a step). Neither
`app argmax(n) S` nor `app S argmax(n)` (the two "rider" shapes) equals
argmax(n+1) at either transition. A broader sweep also came back empty:
neither C1 candidate (`c1` nor `c2`) occurs as a subterm anywhere inside
the n=8 or n=9 argmax terms. So **(a)** argmax(n+1) is structurally
unrelated to argmax(n) at n = 7..9 — no app-with-rider shape, no subterm
nesting in either direction, and no recurrence of the C1 candidates
themselves inside the later argmaxes.

**(b)** the final-leaf-count deltas between consecutive n are emphatically
NOT small/constant here: +270251 (n=7→8) and +2458750 (n=8→9) — roughly
3x and then 7x multiplicative jumps, the opposite of the n=10..12 "+1"
pattern. This means the "+1" plateau behavior documented above is NOT
yet present at n = 7..9: whatever mechanism makes the n≥10 argmaxes
converge onto (what looks like) a single shared extremal trajectory has
not kicked in by n=9 — each of n=7, 8, 9 still finds a genuinely
different, unrelated extremal term, with final size still exploding
between them. The n=10..12 plateau reading — "a single extremal
trajectory family with rider leaves" — is **not corroborated** by this
probe; if anything it is weak evidence that the plateau is a threshold
phenomenon starting somewhere between n=9 and n=10, not a pattern visible
across the whole n≥7 range. The n=10..12 argmax terms themselves were not
recomputed (runtime cost, per the brief) so the actual n=9→10 transition
(nested or not) remains unobserved — this probe only establishes that
n=7,8,9 do not already exhibit it.

Reproduce with (argmax scan, repeated for `sTerms 7/8/9`; `getLastD t`
used in place of `getLast!` since `Term` has no `Inhabited` instance):

```lean
#eval (sTerms 9).foldl (fun (best : Term × Nat) t =>
  let fl := leafCount ((trace 200 t).getLastD t)
  if fl > best.2 then (t, fl) else best) (Term.S, 0)
```

and the relation checks:

```lean
#eval m7 == c1                  -- true
#eval isSubterm m7 m8           -- false
#eval isSubterm m8 m9           -- false
#eval isSubterm m7 m9           -- false
#eval m8 == Term.app m7 S       -- false
#eval m8 == Term.app S m7       -- false
#eval m9 == Term.app m8 S       -- false
#eval m9 == Term.app S m8       -- false
#eval isSubterm c1 m8 -- false; #eval isSubterm c2 m8 -- false
#eval isSubterm c1 m9 -- false; #eval isSubterm c2 m9 -- false
```

(where `m7`, `m8`, `m9` are the three argmax terms rendered above, built
the same way `c1`/`c2` are — `Term.app` nestings matching the rendered
strings.)

## Definitions ledger (Stage 3)

Universality is relative to a reference system R and an observation mode
(Universality/Defs.lean). Designated reference: deletion-number-2 tag
systems (`RS.Tag`, arbitrary symbol alphabet) — m = 2 tag systems over
finite alphabets are universal by Cocke–Minsky 1964, an EXTERNAL fact
cited, not machine-checked. All three Universal* definitions
(`UniversalReach`/`UniversalNorm`/`UniversalConv`) quantify over the
pinned `Simulation` class — uniform encoder, decoder-inversion,
`fwd`/`bwd` (note: `fwd` was always MANY-step, `A.step a a' → B.Steps
(enc a) (enc a')`, so "step-faithful" was never quite the right word for
it; Slice 4 replaced that wording throughout) — never over bare encoding
functions. The
bare-function variant is machine-checked to be trivial
(`bareEncNorm_trivial`, Universality/Defs.lean): a classical oracle
encoder witnesses it for ANY source system (given the host has one
normalizing and one non-normalizing state), so an unpinned definition
measures nothing. Computability of encoders is NOT internally pinned (no
computability theory in a zero-dependency setting) — an explicit,
registered limitation.

Proven lattice edges (Universality/Taxonomy.lean): simulations preserve
convertibility unconditionally (`Simulation.conv_preserve`); they reflect
it when the host is Church–Rosser and image-closed
(`Simulation.conv_reflect`); they preserve normalization under
normal-form correspondence (`Simulation.normalizes_preserve`); one such
simulation into a Church–Rosser, image-closed host already witnesses
Conv-universality (`Simulation.toUniversalConv`). SK is Church–Rosser in
RS-language (`RS.SK_churchRosser`, riding Stage 1).

Status of `UniversalReach (RS.Tag T) — / UniversalNorm — / UniversalConv —`
for each host:

| Host        | Reach (Simulation)    | Norm                  | Conv |
|-------------|-----------------------|-----------------------|------|
| `RS.SK`     | open (Stage 4 target) | open                  | open |
| `RS.PureS`  | open (prize-adjacent) | open, expected FALSE¹ | open |

¹ With the definitions now pinned (`UniversalNorm` ranges over
`Simulation`, not bare functions), the external expectation is that this
cell is FALSE for any reference R with undecidable halting: Waldmann 2000
shows pure-S normalization is decidable, so a COMPUTABLE encoder making
normalization agree would make R's halting decidable — killing every
computable step-faithful encoding. Both ingredients stay external:
Waldmann's decidability result is not machine-checked here, and encoder
computability is not internally pinned (see above), so the cell is
registered open-expected-false, not refuted. The BARE-function variant of
this cell is not worth a register entry at all: `bareEncNorm_trivial`
(Universality/Defs.lean) proves it holds for ANY source once the host has
one normalizing and one non-normalizing state (for pure S the latter's
existence is exactly **C1(a)** — so the unpinned cell tracks C1(a), not
universality, which is precisely why it was replaced. Note this is the
existence half specifically; C1(b), now proved, is no help here — a
non-normalizing state is exactly what minimality does not supply).

No cell of this table is a theorem yet; the table is the register the
spec's Stage 3 success criterion requires ("proven or explicitly open").

Updated table (Stage 4):

| Host        | Reach (Simulation)                          | Norm                  | Conv |
|-------------|----------------------------------------------|-----------------------|------|
| `RS.SK`     | combinatory completeness proven at TermV level (`combinatory_completeness`, `Bracket.lean`); Tag→SK still open | open | open |
| `RS.Iota`   | open in general² | open | open |
| `RS.PureS`  | REFUTED vs SK (`pureS_not_universalReach_for_SK`)³; open vs Tag (prize-adjacent) | REFUTED vs SK (`pureS_not_universalNorm_for_SK`)³; open vs Tag, expected FALSE¹ | REFUTED vs SK (`pureS_not_universalConv_for_SK`)³; open vs Tag |

² Against reference SK, ALL THREE observation modes fall for first-order
iota: `no_sim_SK_iota` refutes `UniversalReach RS.SK RS.Iota`, and since
`UniversalNorm`/`UniversalConv` also quantify over `Simulation`, `¬
UniversalNorm RS.SK RS.Iota` and `¬ UniversalConv RS.SK RS.Iota` are
immediate corollaries (one line each from `no_sim_SK_iota` — stated
here, not added to the tree; the same growth argument would refute
Tag→Iota for any tag system with a genuine reduction cycle, not
formalized). Against the table's own reference, `RS.Tag`, none of the
three cells is refuted — the Iota row is open in general against `RS.Tag`.

³ Against reference SK, ALL THREE observation modes fall for pure S too,
by the mirror-image mechanism (acyclicity instead of strict growth —
see the Stage 5, Slice 2 section below): `no_sim_SK_pureS`
(`Universality/Calibration.lean`) refutes `UniversalReach RS.SK
RS.PureS`, with `pureS_not_universalNorm_for_SK` and
`pureS_not_universalConv_for_SK` as immediate named corollaries (all
three quantify over `Simulation`). SCOPE — **widened in Slice 4, see the
Slice 4 section**: the refutation does not actually need step-faithfulness
or `bwd`. What is ruled out is any INJECTIVE, PATH-PRESERVING encoding
(`no_pathEncoding_SK_pureS`), a strictly larger class than `Simulation`.
It still does NOT resolve the Wolfram prize question — an informal
universal encoding could be non-injective (merging states) or
non-path-preserving — but those are now the only two escape hatches left,
rather than the vaguer "non-step-faithful". Against the table's own
reference, `RS.Tag`, this cell remains open — the same acyclicity
mechanism would refute Tag→PureS for any tag system with a genuine
reduction cycle, not formalized here.

### Stage 4 calibration results

- **Positive:** {S,K} is combinatorially complete
  (`combinatory_completeness`, `Bracket.lean`): every single-variable term
  over {S,K,·} is realized by a closed combinator, via naive bracket
  abstraction (`bracket_beta`). This is the classic sense in which S and K
  suffice; the Tag→SK Reach cell below remains open (encoding a reference
  machine is Stage 5-adjacent work).
- **Negative (machine-checked):** `UniversalReach RS.SK RS.Iota` — Reach
  with SK as the REFERENCE (not the ledger's designated `RS.Tag`
  reference) — is **REFUTED** (`no_sim_SK_iota`,
  `Universality/Calibration.lean`): every
  first-order iota step strictly grows leaf count (`iota_step_lt`), SK has
  an explicit 5-step reduction cycle (Ω = (SII)(SII)), and no injective
  encoding survives both. IMPORTANT SCOPE: this refutes the FIRST-ORDER
  reading of ι (`RS.Iota` as defined). Barker's one-combinator
  universality is a λ-calculus (higher-order, erasing) result — external,
  NOT contradicted, and not capturable by a first-order applicative rule
  like `RS.Iota`'s (the RS framework itself could express λβ with
  binder/substitution machinery — that formalization simply isn't in
  scope here). The taxonomy just drew that boundary precisely.
- **Deviation register (spec-sanctioned):** (1) the spec's "universality
  of iota under the taxonomy" deliverable became the refutation above —
  the finding forced it; (2) the spec's "confirm formally that Waldmann's
  result kills only the normalization-based definition" takes the spec's
  own Risks-section downgrade: Waldmann 2000 remains cited-not-formalized
  (a formal kill needs a computability theory; zero-dep constraint).
  The λI ({S,B,C,I}) stretch goal was not attempted this stage.

## C4: No single-rule first-order combinator basis hosts SK — **PROVED**
**Status: PROVED at every arity.** Semantic core Stage 7
(`no_pathEncoding_SK_of_strict_measure`); syntactic class arity 1 Stage 14
(`no_pathEncoding_SK_mono1`); general arity Stage 15
(`no_pathEncoding_SK_poly`, `Universality/OneRule.lean`). C4 was the last
conjecture on this list that was both open and unambiguously ours.
- Materiality: **HIGH** — it is a claim about a CLASS of encodings and hosts,
  so it lives at the taxonomy level, which is where this program's
  comparative advantage is. Resolving it changes what the taxonomy can say
  about systems nobody has examined individually.
- Prior art: **none found.** The Stage 6 literature check turned up external
  answers for C1 and probably C2; it found nothing for C4. As of Stage 7 this
  is the one conjecture on the list that is both open and unambiguously ours.

**Stage 7 — the semantic core, PROVED.** C4 bundles a semantic claim with a
syntactic class, exactly as C1 bundled existence with minimality, and the
semantic claim is the whole mathematical content:

`no_pathEncoding_SK_of_strict_measure` (`Universality/Calibration.lean`) — no
host whose every step strictly increases some Nat-valued measure can
path-encode SK, with `no_sim_SK_of_strict_measure` as the `Simulation`-level
corollary. Engine: `RS.Acyclic.of_strict_measure` (`Taxonomy.lean`) plus SK's
Ω ↔ M cycle. This is STRONGER than C4 in the semantic direction — it holds
for any host with such a measure, one-combinator or not — and it confirms the
generalization was the right one, since `RS.Iota_acyclic` and Stage 4's
refutation are both recovered as one-line instances. Strict growth was never
a property of ι; it was a property of ι's measure.

**The syntactic residue, stated precisely so this is not read as resolved.**
C4 as WRITTEN quantifies over "one-combinator, single-rule, first-order
systems whose rule is strictly size-increasing on every instance." Nothing in
this tree formalizes that class: there is no datatype of rewrite-rule
schemas, no matching, no substitution for rule variables. Closing C4 as
written needs (i) that formalism and (ii) a proof that every system in the
class has a strictly growing leaf-count measure — at which point (ii) feeds
the theorem above and C4 falls out. So C4 is **reduced to a formalization
task with the mathematics already done**, which is a different and better
position than "open", but it is not proved.

Original conjecture text follows. `no_sim_SK_iota` refutes iota specifically,
via strict growth. Conjecture:
the argument generalizes — any ONE-combinator, single-rule, first-order
system whose rule is strictly size-increasing on every instance (each
rule variable occurs at least once in the reduct AND the reduct is
strictly larger even at the minimal instantiation — true of ι, whose
smallest redex goes 2 → 10 leaves; false of S, whose redex is
size-preserving when the third argument is a single leaf) cannot host SK
under `Simulation`. (Compare pure S — non-erasing but size-PRESERVING
steps exist at the minimal instantiation, so this class excludes S by
construction and the argument does NOT apply to it; C2's cycle question
needed the separate τ-measure route — resolved by `no_pure_S_cycle`
(Stage 5, Slice 2).)

(C5 was reserved and had not yet been registered — closed below, Stage 5
Slice 3, per the reviewer note on Task 2.)

## C5: Conservation for pure S (WN ⇒ SN) — **PROVED** (Stage 31)
`conservation` (`Conservation.lean`): a K-free term that reaches a normal form admits no
infinite reduction. **Not an import.** Proved from Stage 1 confluence, Stage 2
monotonicity, Stage 6 `enum_complete`, a constructive pigeonhole, and C2's
`no_pure_S_cycle`. Axioms `[propext, Quot.sound]`. See the Stage 31 section for why the
"external" label was wrong.

Historical status line follows.
- Materiality: **LOW as leverage, MEDIUM as a deliverable.** Its stated
  purpose was to upgrade a C1 loop witness into a divergence proof — and C1(a)
  is now external, so that purpose is gone. What remains is its value as a
  formalization under spec Goals 1 and 4, plus the unbounded-trajectory
  corollary.
- Prior art: **settled externally** — the λI conservation theorem, Church
  1941 / Barendregt §9.5, cited in this file since Stage 2. Re-labelled
  **external** in Stage 7 for consistency: it was always a known classical
  theorem, and calling it "open" conflated "we haven't done it" with "nobody
  has." Formalizing it is transcription.

In erasure-free calculi, weak normalization implies strong normalization
(the λI conservation theorem — Church 1941 territory; Barendregt §9.5 has
the modern treatment). Pure S is erasure-free (Stage 2), so conservation
SHOULD hold — but it is not formalized here, and nothing in this tree
depends on it yet. WHY IT MATTERS: it is the missing link of the loop
route to **C1(a)** — a self-embedding t →⁺ C[t] yields an infinite reduction;
conservation would upgrade that to "no normal form." Without it, a loop
proves only the existence of one infinite trajectory. Registered as a
future-slice target; classical proof routes exist (external), none
machine-checked here.

**Corollary registered alongside (statement ready, dependency noted):**
every infinite pure-S trajectory has unbounded size — bounded size plus
`no_pure_S_cycle` plus the finiteness of each size class would force a
revisit. Blocked on the same finiteness lemma as the pigeonhole queue
(`sTerms`-completeness chain); registered, not claimed.

## C6: Divergence density grows with size — status: RETIRED (Stage 138, out of scope)
- Materiality: **LOW.** A density asymptotic over small n bears on nothing
  else in this tree; no theorem depends on it and it does not touch
  universality. It is cheap and it is genuinely ours, and Stage 7's ranking
  deliberately does NOT promote it on those grounds — cheapness is precisely
  what made C1 attractive for nine stages.
- Prior art: **not checked** for the density asymptotic specifically. Adjacent
  work certainly exists (Wolfram's dataset covers leaf counts 1–10 and would
  give the same counts); whether the monotone-to-1 conjecture is settled is
  unknown. Checking is cheap and should precede any further work here.
- Retirement (Stage 138): declined by one hundred and twenty-four consecutive
  rankings, always on the materiality already recorded above. Nothing in the
  four goals consumes a density asymptotic, and the divergence content it
  gestured at is now covered by strictly stronger, materially-connected
  theorems (`c1a`; the `{S,C}` glider with certified determinism and
  normal-form-freeness). Retirement is a scope decision, not a resolution:
  the conjecture remains open mathematics, recorded here for whoever wants
  it, and reopening requires only a ranking that places it first.


**Slice 4 fuel-sensitivity test — the table is NOT an artifact of fuel
200.** This was the cheapest open item on the board and the most exposed:
every row was measured at a single fuel value, so the whole table could
have been reporting "how many terms need more than 200 steps" rather than
anything about divergence. Re-measured at fuel **800** (a 4× increase), the
exhausted counts are *identical*:

| n  | exhausted @ fuel 200 | exhausted @ fuel 800 |
|----|----------------------|----------------------|
| 7  | 2                    | 2                    |
| 8  | 41                   | 41                   |
| 9  | 276                  | 276                  |
| 10 | 1484                 | 1484                 |

Not one term of the 6,853 at n = 7..10 moved from "exhausted" to
"terminating" between fuel 200 and fuel 800. That is real support for the
conjecture: the fraction is measuring a stable property of the terms, and
the fuel-200 rows below can be read as divergence density rather than as a
cutoff artifact. It remains support, not proof — every one of these is
still a fuel-out, and fuel-insensitivity at 4× says nothing about
unbounded fuel. This test also independently REPRODUCED both counts the
table below had been citing from LAB_NOTEBOOK.md without recomputation
(276 at n=9, 1484 at n=10); the caveat attached to those two rows is
discharged.

Reproduce (cheaper than the full census — it skips the `leafCount` of the
final term, which is what makes `classify` expensive at high fuel):

```lean
def exhaustedCount (fuel n : Nat) : Nat :=
  (sTerms n).foldl
    (fun acc t => if (normalize fuel t).isNone then acc + 1 else acc) 0
#eval exhaustedCount 800 9    -- 276,  same as fuel 200
#eval exhaustedCount 800 10   -- 1484, same as fuel 200
```

RUNTIME NOTE, since it shaped what got measured: the full
`lake exe ccp 10 800` was started first and abandoned after ~9 minutes,
having completed only n=1..8 — at fuel 800 the extremal trajectories reach
logical sizes of ~2.3e9 leaves (n=7) and ~2.7e9 leaves (n=8), and
`classify` computes `leafCount` on those. Terms are shared DAGs in memory,
so they FIT; counting their leaves is what costs. Dropping `maxFinalLeaves`
from the measurement is what made n=9 reachable at all.

Fraction of pure-S terms at exactly n leaves that exhaust fuel 200
(leftmost-outermost; fuel-outs are NOT divergence proofs — this is a
density of *fuel-exhaustion*, a proxy observable). Exhausted counts for
n=7,8,11,12 and totals for n=7,8,9,10,11,12 are as already recorded in
this file / LAB_NOTEBOOK.md. The n=9 and n=10 exhausted counts were
originally pulled from LAB_NOTEBOOK.md's census-headline entry rather than
recomputed; **Slice 4's `exhaustedCount` probe recomputed both (276, 1484)
and they agree**, so that caveat no longer applies to those two rows. The
n=11 and n=12 rows remain as-recorded — 16,796 and 58,786 terms, still the
"runtime-prohibitive" case, and untested for fuel-sensitivity.
Per-n totals are the Catalan numbers (binary trees with n leaves = C_(n-1);
documented at `Census/Enumerate.lean`'s `sTermsTable` comment) and were
cross-checked cheaply via `#eval (sTerms n).length` (no fuel/reduction
involved, so this is not the disallowed recomputation):

| n  | exhausted / total | fraction |
|----|--------------------|----------|
| 7  | 2 / 132            | 1.5%     |
| 8  | 41 / 429           | 9.6%     |
| 9  | 276 / 1430         | 19.3%    |
| 10 | 1484 / 4862        | 30.5%    |
| 11 | 6842 / 16796       | 40.7%    |
| 12 | 29337 / 58786      | 49.9%    |

Conjecture: the fraction is monotone non-decreasing in n and → 1. All six
rows above are monotone increasing, consistent with the conjecture, but
six points is a short run — nowhere near n large enough to see whether
growth keeps accelerating, levels off short of 1, or enters some different
regime at larger n. (The C3 addendum used to be cited here as a reason to
expect a regime change at n≥10, on the strength of the `maxFinalLeaves`
plateau; C3.2 is now **weakened**, so that expectation has lost its
support and should not be leaned on either way.)

The fuel-sensitivity worry that stood over this table is now DISCHARGED
for n = 7..10 — see the fuel-800 comparison at the top of this entry.
What remains genuinely untested: n = 11, 12 at a second fuel value, and
any n beyond 12 at all.

Reproduce the total-count cross-check with:

```lean
#eval (sTerms 9).length   -- 1430
#eval (sTerms 10).length  -- 4862
```

(the n=11 and n=12 exhausted counts come from the `lake exe ccp 12 200` run
already on record — see the "Runs behind this file" note above and
LAB_NOTEBOOK.md's census-headline entry — not from a scratch re-run. The
n=7..10 counts were recomputed in Slice 4 at two fuel values.)

### Stage 5, Slice 1: bounded reachability

- **The north-star question moves.** The spec's Goal 3 — is reachability
  t ⟶* u between pure S-terms decidable? — is now answered per-instance
  by a CERTIFIED decision procedure (`reachable?`, `reachable?_correct`,
  `Reachability.lean`): monotonicity (Stage 2's `leafCount_le_of_steps`)
  confines every path inside the finite universe of terms with at most
  `leafCount u` leaves, so a saturated `boundedClosure` (built from `succs`/
  `succs_sound`/`succs_complete`, saturation witnessed by
  `mem_closureStep`/`boundedClosure_sound`/`boundedClosure_subset`/
  `boundedClosure_saturated`/`mem_of_saturated`) decides. Every `some`
  answer is a theorem-backed verdict (for K-free `t`); `none` is fuel
  exhaustion and verdicts nothing. HONEST SCOPE: the abstract `Decidable (t ⟶* u)`
  instance needs one more ingredient — a finite-pigeonhole argument that
  sufficient fuel always saturates — queued as the next slice, not
  claimed here. FOLKLORE CAVEAT: the paper-level observation
  (monotone size ⇒ bounded search) is two lines given Stage 2 and may
  well be known in the rewriting literature; the machine-checked
  procedure and certificates are the contribution claimed.
- **Convertibility narrows to its true open core** (`Joinable`,
  `conv_iff_joinable`, `joinable_normalizes`, `joinable_iff_nf_eq`):
  convertibility of normalizing pairs reduces to normal-form equality;
  a normalizing term is never convertible with a non-normalizing one
  (contrapositive of `joinable_normalizes`); the open frontier is
  exactly: convertibility of two NON-normalizing S-terms.
- **C2 upgraded at small sizes, epistemic level stated precisely:**
  cycle-freedom for all pure-S terms with ≤ 6 leaves is EVALUATOR-checked
  at compile time (`onCycle?` + `#guard`, `Reachability.lean` — Lean's
  untrusted evaluator, NOT a kernel proof), upgrading the census's
  fuel-bounded observation. `onCycle?` itself is unverified census tooling:
  its cycle-freedom reading additionally rides the proven-on-paper,
  unformalized skip-larger-successors corollary of Stage 2 monotonicity
  (noted at its definition in Reachability.lean). Separately, two concrete instances (`S S S S`,
  `S S S S S`) are additionally proven cycle-free at the KERNEL level
  (see the C2 entry above for the exact theorem chain). The general
  theorem form (`no_small_cycle`) is blocked on `sTerms`-completeness,
  itself blocked on `sTermsTable`'s `Id.run do`/`Array`/range-loop
  definition not being `rfl`/`decide`/`simp`-transparent — registered as
  a blocked chain, queued for the next slice alongside the reachability
  pigeonhole item. C2 in full remains open — superseded: C2 PROVED in
  Slice 2, see the C2 entry.
- **`Simulation` is nontrivially inhabited** (`pureS_in_SK`): the pure-S
  fragment embeds in SK by inclusion, with the decoder re-checking
  K-freeness (decidable by Stage 2), and a concrete `RS.PureS.step`
  witness (`S S S S → (S S)(S S)`) confirms the embedding carries real
  dynamics, not a vacuous inclusion. The calibration-sandwich criterion
  (a) at last has a machine-checked instance — modest, but real; a
  known-universal-system certification remains open (Tag→SK).

**Next-slice queue (both items registered here, not attempted this
slice):** (1) the finite-pigeonhole saturation-existence argument needed
to promote `reachable?` from a per-instance certified procedure to the
abstract `Decidable (t ⟶* u)` instance; (2) the `no_small_cycle` blocked
chain above (`sTerms`-completeness, itself blocked on `sTermsTable`
transparency) — a separate gap, but one that also blocks any future
theorem-level (as opposed to per-instance/evaluator-level) generalization
of C2 — NOTE (Slice 2): `no_pure_S_cycle` resolved C2's generalization
WITHOUT this chain; the chain remains queued only for the
pigeonhole/`Decidable` item.

### Stage 5, Slice 2: the isometric fragment

- **C2 is the program's first resolved conjecture** (see C2 above).
- **Prize-adjacent refutation, precisely scoped:** `no_sim_SK_pureS`
  (`Universality/Calibration.lean`) — under this taxonomy's pinned
  Simulation class, pure S cannot host SK: SK's explicit Ω ↔ M reduction
  cycle cannot be carried by an injective encoding into a system that
  `no_pure_S_cycle` proves cycle-free. All three observation modes fall
  together as named theorems (`pureS_not_universalReach_for_SK`,
  `pureS_not_universalNorm_for_SK`, `pureS_not_universalConv_for_SK`),
  since all three quantify over `Simulation`. SCOPE — read before
  quoting: this does NOT resolve the Wolfram prize question, whose
  informal universality admits broader encodings than step-faithful
  simulation. What is now machine-checked: **if S alone is universal,
  its encoding must do non-step-faithful work.** The taxonomy has
  located the prize question in the gap between the pinned class and
  the informal one — which is exactly the definitional territory the
  program was built to map. (SUPERSEDED IN SLICE 4, and in the
  strengthening direction: the refutation never needed step-faithfulness.
  The correct reading of the italicized sentence is now **if S alone is
  universal, its encoding must be non-injective or must fail to preserve
  reduction paths.** See the Slice 4 section.)
- **The refutation mechanism, unified:** iota fell to strict growth
  (Stage 4); pure S falls to acyclicity (this slice). Both are instances
  of one pattern — a system whose reduction order admits no return trips
  cannot host a cyclic source under injective path-preserving encoding
  (Slice 4 corrected "step-faithful" to "path-preserving" here — the
  weaker and accurate hypothesis).
  C4's strictly-size-increasing class is one cause of no-return; τ-style
  termination of the isometric fragment is another. (C4's statement is
  unchanged; this remark widens the observed pattern, not the
  conjecture.)

### Stage 5, Slice 3: the invariant observatory

Reconnaissance slice — by design it produced maps and one consolidation
theorem, and resolved nothing (as planned; no conjecture status changes
this slice except the additions below):
- **Self-embedding hunt on the C1 candidates:** no self-embedding or
  cross-embedding loop witness within 120 leftmost-outermost steps
  (`isSubterm` guards, `Reachability.lean`) — three honest negatives.
  The one positive result found instead was a discovery, not a loop: `c2`
  reduces to `c1` in exactly one leftmost-outermost step (`stepOnce c2 =
  some c1`, kernel-checked), collapsing the two candidates onto a single
  trajectory. See the C1 entry above for the strategy note this drives.
- **C3 plateau-nesting probe:** NOT corroborated at n=7..9 — all
  structural checks (subterm nesting in either direction, both
  skip-a-step and rider-append shapes, recurrence of `c1`/`c2` as
  subterms) came back false, and the final-leaf-count deltas explode
  (+270251, then +2458750) rather than staying small. The n=7 argmax IS
  `c1` exactly, but that coincidence does not propagate to n=8 or n=9.
  n=10..12 remains agnostic (argmaxes not recomputed, runtime cost). See
  the C3 entry above for the full data.
- C6 registered (divergence density, 1.5% at n=7 rising monotonically to
  49.9% at n=12, six points, fuel-bounded — see the C6 entry above).
- **Consolidation theorem:** `Simulation.refute_of_acyclic`
  (`Universality/Taxonomy.lean`) — an injective path-preserving encoding
  cannot carry a two-point cycle into an acyclic host (stated for
  `Simulation` in this slice; Slice 4 restated it at its true strength for
  `PathEncoding` and kept this name as a corollary). `RS.PureS_acyclic`
  and `RS.Iota_acyclic` (`Universality/Calibration.lean`) instantiate it;
  both existing refutations (`no_sim_SK_pureS`, `no_sim_SK_iota`) are
  recovered as one-line `example`s, originals unchanged. Axioms:
  `Simulation.refute_of_acyclic` is AXIOM-FREE (the generic mechanism
  depends on nothing beyond the `Simulation`/`RS.Acyclic` definitions);
  the two instances, `RS.PureS_acyclic` and `RS.Iota_acyclic`, each carry
  `[propext, Quot.sound]` (inherited from `no_pure_S_cycle`/`iota_step_lt`
  respectively, not new to this consolidation).
- C5 (conservation, WN ⇒ SN for pure S) and the unbounded-trajectory
  corollary registered with dependencies (see the C5 entry above) —
  neither is formalized; both are future-slice targets the loop route to
  C1 will need.

**Maps, not resolutions:** this slice's five probes/registrations
(embedding hunt, plateau-nesting probe, C6, the consolidation theorem,
C5-plus-corollary) were scoped from the start to produce reconnaissance
data and one structural theorem, not to close C1, C3, or C6 — and none
of them did. C1 and C3 remain open, C6 is open from first registration
(status labels as of Slice 3; Slice 4 re-labelled C1 and C6 **probed** and
C3 **weakened** — all still logically open, see the vocabulary at the top);
the one THEOREM this slice adds (`Simulation.refute_of_acyclic`) is a
consolidation of already-proved results, not a new resolution.

### Stage 5, Slice 4: widening, fuel-testing, ledger repair

Driven by an ideonomic review of the program's own method rather than by
new census data. The review's operative finding: **every conjecture that
became a theorem did so by escaping one of the census's definitional
properties** (C2 escaped leftmost-outermost AND bounded size; τ escaped
fuel-boundedness; `refute_of_acyclic` escaped per-system-ness), and
everything still open is still trapped inside at least one. This slice
negates three more of those properties and repairs the ledger's status
vocabulary.

- **The refutations were under-claimed; widened to `PathEncoding`.** An
  audit of `Simulation.refute_of_acyclic` found it consumes only two
  consequences of the five-field `Simulation`: injectivity of `enc` (via
  `dec_enc`) and path-preservation (via `fwd`, which was ALREADY many-step).
  It never touches `bwd`, and no step-count condition is involved anywhere
  in the proof. `PathEncoding` (`Universality/Defs.lean`) names that weaker
  hypothesis; `PathEncoding.refute_of_acyclic` carries the mechanism;
  `Simulation.refute_of_acyclic` survives unchanged in name and statement
  as a corollary via `Simulation.toPathEncoding`, so nothing downstream
  moved. The widened headline results are `no_pathEncoding_SK_pureS` and
  `no_pathEncoding_SK_iota`. **Revised prize-adjacent claim: if S alone is
  universal, its encoding must be non-injective or must fail to preserve
  reduction paths** — two named escape hatches in place of the vaguer
  "non-step-faithful work". The widening is proved non-vacuous rather than
  asserted: `pathEncoding_strictly_weaker` exhibits a `PathEncoding` (a
  two-point step-free system mapped onto SK's Ω/M cycle) whose encoder
  extends to no `Simulation`, since `bwd` would reflect a genuine host path
  back into a source that has none. `Simulation.toPathEncoding` is
  therefore not surjective. Axioms: mechanism and strictness witness are
  AXIOM-FREE; the two instances carry the inherited `[propext, Quot.sound]`.
- **The frozen head (C1, PROVED structure — C1 itself still open).** See the
  C1 entry for the full statement. Negating "leafCount is the only measure"
  (Term.lean's own words) and mining the trajectory under spine length,
  depth, redex count and isometric-redex count found one regularity strong
  enough to prove for all terms and all strategies: `S A B` with `A` normal
  admits only steps inside `B`, so `frozen_normalizes_iff` relocates C1
  exactly onto the payload. Six axiom-free theorems (`Invariants.lean`).
  Two useful negatives came with it: τ governs nothing on this trajectory
  (`isoRedexCount = 0` from step 6), which explains by measurement why the
  C2 machinery does not transfer; and no frozen reduct recurs as a subterm
  of a later one from any of 20 starting points, so the loop route still has
  no witness — now checked at a granularity where one could have existed
  (Slice 3's hunt for `c1`, spine 5, could not have found one after the head
  freezes to spine 2).
- **C6 fuel-tested, and it PASSED.** The density table was the cheapest open
  item on the board and the most exposed: measured at one fuel value only,
  it could have been reporting "needs more than 200 steps" rather than
  anything about divergence. At fuel 800 the exhausted counts for n = 7..10
  are identical to fuel 200 (2, 41, 276, 1484) — not one of 6,853 terms
  changed verdict under a 4× fuel increase. C6 moves to **probed**. Two
  side benefits: the n=9 and n=10 rows, previously cited from
  LAB_NOTEBOOK.md without recomputation, are now independently reproduced;
  and the cheap `exhaustedCount` probe (which skips `maxFinalLeaves`, the
  actual cost centre at high fuel) is recorded for reuse. n=11 and n=12
  remain untested for fuel-sensitivity.
- **The ledger gained a demotion state.** `open` / `probed` / `weakened`
  now separate untested from tested-and-survived from tested-and-dented
  (vocabulary at the top of this file). C3 was the motivating case: its own
  Slice 3 probe had come back against it while it stayed filed as plain
  "open", indistinguishable from C5 which has never been tested at all.
  Both halves of C3 are now **weakened**; C1 and C6 are **probed**.

**What did NOT happen** (status labels as of Slice 4; SUPERSEDED for C1 by
Slice 5, which split it and proved the minimality half — see below):
C1, C3, C4, C5 and C6 all remain open. No
conjecture was resolved this slice. The theorems added are a
strengthening of existing refutations (`PathEncoding`) and a structural
reduction of C1 (`frozen_normalizes_iff`) that makes the target term
BIGGER, not smaller — 15 leaves against `c1`'s 7. Registered plainly so
the slice is not read as progress toward a divergence proof.

### Stage 5, Slice 5: C1 split, minimality proved

The first slice since Slice 2 to resolve anything, and it did so by
restructuring a conjecture rather than by attacking it harder.

- **C1 split into existence and minimality.** See the C1 entry above. The
  bundled statement had made both halves look uniformly hard; separated,
  minimality is a finite claim over 65 terms and existence is the genuinely
  open one. This is pure bookkeeping and it is what made the rest visible.
- **The `sTerms`-completeness chain is closed** (`enum_sound`,
  `enum_complete`, `mem_enumAt_iff`, `Census/Completeness.lean`). Blocked
  since Slice 1, attempted and escape-hatched three times, and ranked
  FOURTH in the standing queue — a ranking that was itself an artifact of
  the unsplit C1, since the chain's description ("blocks `no_small_cycle`
  and the abstract `Decidable` instance") never mentioned that it also
  gated half of C1. Route: stop trying to make the imperative
  `sTermsTable` transparent and prove both directions about a
  structurally-recursive twin instead, with `#guard`s tying the two
  together so they cannot drift.
- **C1(b) PROVED** — `no_small_divergence` / `seven_is_the_floor`. The
  program's first proved POSITIVE result about pure S. Everything settled
  before it was negative (`no_sim_SK_iota`, `no_sim_SK_pureS`) or
  structural (`no_pure_S_cycle`, `refute_of_acyclic`, the frozen head).
- **Still open, and unaffected:** C1(a), C3, C4, C5, C6. Minimality gives
  no leverage on existence — if pure S turns out to be strongly
  normalizing, C1(b) remains true and C1(a) is simply false.
- **Choice-freeness maintained.** A first version of `enum_complete` leaked
  `Classical.choice`, which would have been the tree's first use of it. It
  came from `omega` discharging a non-arithmetic goal (an existential) out
  of contradictory hypotheses; replaced with an explicit witness. The whole
  chain now reports `[propext, Quot.sound]`, and
  `smallAllNormalize_true` reports `[propext]` alone.

**Method note, since the last two slices raised it.** Slices 3 and 4 both
resolved nothing while writing more prose than Lean; a timeline of the
program showed the prose/Lean ratio inverting at Slice 3 and the
invention/discovery mix drifting toward invention. This slice's resolution
came from neither more invention nor a new probe, but from noticing that an
existing conjecture was two conjectures. The re-ranking that followed
(`sTerms`-completeness from 4th to 1st, C5 demoted for having zero
information gain) is recorded in LAB_NOTEBOOK.md.

### Stage 6: the spec's goals, and a literature check that reframes C1

Prompted by re-reading the design spec, which showed that the C-conjecture
list is not the goal set. The spec's Goal 3 is the north star and had never
been ranked first; C1, which had absorbed most of Stage 5, is Stage 0 census
output.

- **Spec Goal 3 CLOSED — reachability between pure S-terms is decidable**
  (`stepsDecidable`, `steps_decidable_of_kFree`, `Decidability.lean`).
  Slice 1 had a certified per-instance procedure and one gap: nothing proved
  that enough fuel always saturates the closure. That gap needed exactly the
  finiteness of the bounded term universe, which Slice 5's `enum_complete`
  supplies. Pigeonhole with an explicit measure: `smallTerms bound` is the
  finite universe, `deficit` counts what is uncollected, `deficit_lt` shows a
  non-empty frontier strictly reduces it, `boundedClosure_isSome` concludes.
  All four of Slice 1's hand-tuned examples re-verdict at the PROVED fuel
  (`reachFuel`), so the bound is usable and not merely finite. Axioms
  `[propext, Quot.sound]`.
  HONEST FRAMING: on paper this is folklore-adjacent — "monotone size ⇒
  bounded search" is two lines given Stage 2 — and the rewriting literature
  may have it. The machine-checked version is the claim.
- **C1 reframed by literature check — both halves were EXTERNAL all along.**
  See the C1 entry. Non-terminating pure-S terms are known to exist and the
  7-leaf threshold is known (Wolfram; Wolfram Data Repository dataset for
  leaf counts 1–10; Waldmann's decidability result as the underlying
  technology). C1(a) is therefore transcription, not research. C1(b), proved
  in Slice 5, is a machine-checked proof of a known fact — a legitimate
  contribution under spec Goals 1 and 4, but not a discovery, and the
  "first proved positive result" wording has been corrected in place.
  C2 is very likely external too (secondary sources credit Waldmann with
  showing CL(S) admits no ground loops); registered with the caveat that the
  primary source was not obtained.
- **Spec Goal 2 criterion (a) — assessed, still open, blocker stated.** The
  criterion wants a `Simulation` inhabitant certifying a KNOWN-universal
  system, i.e. Tag → SK; `pureS_in_SK` does not discharge it because pure S
  is not known-universal. Deliberately NOT attempted this stage. What it
  needs: a concrete finite-alphabet tag system (the current `TagSystem.Sym`
  is an arbitrary `Type`, so it cannot be encoded as-is), Church-style list
  and symbol encodings, a fixpoint combinator, multi-variable bracket
  abstraction (`Bracket.lean` has the single-variable case only), and then
  `fwd` — all substantial but mechanical. The actual blocker is **`bwd`**:
  `RS.SK.Steps (enc w) (enc w') → RS.Tag.Steps w w'` is a full adequacy
  theorem, asserting no spurious SK path connects two encoded words. `bwd`
  was free for `pureS_in_SK` only because that encoder is inclusion. For a
  real encoding it is research-grade and is the hard part of the whole
  criterion. Recorded rather than half-built.
- **Negative control added to the taxonomy** (`universalReach_self`,
  `universalNorm_self`, `universalConv_self`, `Universality/Taxonomy.lean`):
  `Simulation.id` makes all three Universal* predicates trivially true on
  the diagonal, so a ledger cell carries information only when R ≠ B. Every
  row of the actual table has R = `RS.Tag` ≠ B, so nothing in it is
  affected — this exists so nobody discharges criterion (a) by exhibiting a
  diagonal instance, which would be the reflexive analogue of the
  oracle-encoder cheat `bareEncNorm_trivial` already rules out.
- **C3 RETIRED** as a census artifact — see the C3 entry.

**Standing status after Stage 6.** Proved here: C1(b), C2, Goal 3
decidability, both hosting refutations (at `PathEncoding` strength), the
frozen head, combinatory completeness, confluence, the Stage 2 conservation
laws. External and unformalized: C1(a), C5, and probably C2's priority.
Open and genuinely unsettled: C4, C6, spec Goal 2's criterion (a), and the
Wolfram prize question itself — which is about UNIVERSALITY and is untouched
by anything in the C1 literature.

### Stage 7: C4 reduced, and a plan corrected mid-execution

- **C4's semantic core PROVED, syntactic residue registered.** See the C4
  entry. `no_pathEncoding_SK_of_strict_measure` covers any host with a
  strictly step-increasing measure, and `RS.Iota_acyclic` plus Stage 4's
  refutation both fall out as one-line instances — strict growth was a
  property of ι's MEASURE, never of ι. C4 as written still needs a
  rule-schema formalism (variables, matching, substitution) that does not
  exist here, so it is reduced-to-a-formalization-task, not resolved.
- **The plan that produced this stage was wrong, and the correction is now a
  theorem.** The prompting analysis recommended restating spec Goal 2
  criterion (a) at `PathEncoding` strength to bypass the `bwd` blocker.
  Working it showed that inverts the correct move: negative claims strengthen
  as the encoding class GROWS (so refutations belong at `PathEncoding`, as
  Slice 4 established), while positive claims strengthen as it SHRINKS (so
  certifications belong at `Simulation`). Criterion (a) is a positive claim
  whose whole purpose is to show the DEMANDING definition is satisfiable.
  `UniversalReach.toPathEncoding` records the inclusion; with
  `pathEncoding_strictly_weaker` the levels provably differ, so the direction
  is substantive. **`bwd` is load-bearing and the Goal 2 blocker is
  principled, not incidental.** This supersedes the suggestion; recorded
  rather than quietly dropped.
- **Two ledger fields added — materiality and prior art** (documented after
  the status vocabulary). Status says how well established a claim is; it
  never said whether anyone should work on it, and that is the question nine
  stages got wrong. C1 is the worked failure of both fields: materiality LOW
  from Stage 0, prior art settled externally and discoverable in an hour.
  Every entry now carries both, "not checked" permitted, blank not.
- **C5 re-labelled external** for consistency with C1(a): the λI conservation
  theorem has been cited in this file since Stage 2, so calling it "open"
  conflated "we haven't done it" with "nobody has." Its stated purpose —
  upgrading a C1 loop witness — is also gone now that C1(a) is external.

**Where the program stands, by level rather than by conjecture.** The bottom
of the tree (facts about specific small S-terms: C1, C2, C6) is done or
external — it is the level enumeration reaches, hence the level where prior
art was always densest. The top (what faithful encoding MEANS: `Simulation`,
`PathEncoding`, the three observation modes, the refutation mechanism, the
negative controls) is where this tree's theorem mass actually sits and where
the literature check found nothing. C4 and spec Goal 2 criterion (a) are both
at the top, and they are the two live items that matter.

### Stage 8: the `bwd` blocker made standard

Work on spec Goal 2 criterion (a), attacking the blocker rather than starting
the encoding.

- **`bwd` is now derivable from a stuttering abstraction**
  (`RS.abstraction_tracks`, `RS.bwd_of_abstraction`,
  `Simulation.ofAbstraction`, `Universality/Defs.lean`; all AXIOM-FREE). Give
  an abstraction function on ALL host states such that every host step either
  stutters (abstraction unchanged) or advances it by exactly one source step,
  and `bwd` follows; the abstraction doubles as the decoder, so `dec_enc` goes
  with it and `fwd` is left as the only obligation.
  SCOPE: this does not make `bwd` easy, it makes it STANDARD — a per-machine
  mechanical check instead of an open-ended characterisation of every path
  between encoded states. Exercised on `pureS_in_SK`, rebuilt through the
  constructor; that instance is degenerate in a useful way (no step ever
  stutters, since every SK step out of a K-free term advances the source
  exactly one PureS step), so it checks the interface, not the hard case.
- **A structural fact about the tree, previously unregistered.** There is no
  bridge from `TermV` (Bracket.lean's terms-with-variables) to `Term`, and no
  transfer from `StepsV` to `Steps`. So `combinatory_completeness` — the
  program's Stage 4 "positive" calibration result — lives in a universe
  disconnected from the `RS`/`Term` layer where every NEGATIVE result lives.
  CONJECTURES.md already noted it is "a theorem about TermV, not routed
  through `Simulation`"; what was not noted is that the gap is structural, not
  stylistic. **The positive and negative sides of this program's calibration
  have never been in the same universe.** That is a second, independent reason
  criterion (a) is the item that matters: it is the only thing that would put
  a positive result in the same language as the refutations.
- **Criterion (a), decomposed.** Remaining work, in order, with difficulty
  named: (i) a closed-`TermV` → `Term` bridge with `StepsV` → `Steps`
  transfer — infrastructure, mechanical; (ii) multi-variable bracket
  abstraction by iterating `bracket` — mechanical, needs one iteration lemma;
  (iii) Church-style data: a codable finite alphabet, lists, booleans,
  conditionals — mechanical but bulky; (iv) a fixpoint combinator with its
  unfolding lemma — small, standard; (v) the tag step as a combinator (length
  test, head, drop m, append rule output) and `fwd` proving the driver takes
  `enc w` to `enc w'` — bulky, the largest single piece; (vi) the abstraction
  function and its stutter-or-advance proof — now mechanical thanks to this
  stage, but voluminous, and where the residual RISK sits: `abs` must be
  total on SK terms including garbage, and tracking must survive every
  intermediate state the driver passes through.

### Stage 9: the TermV/Term bridge — one language at last

Piece (i) of the criterion (a) decomposition, and the repair for Stage 8's
structural finding.

- **Bracket.lean imported nothing.** Not "was stylistically separate" —
  imported nothing at all, so `combinatory_completeness` had no connection to
  `Term`, `Step` or `RS`. The program's POSITIVE calibration result had never
  been stated about the same system as any of its NEGATIVE results.
- **The bridge** (`ofTerm`, `toTerm`, `toTerm_ofTerm`, `ofTerm_injective`,
  `closedV_ofTerm`, `step_toTerm`, `steps_toTerm`; Bracket.lean). Step
  transfer needs no closedness hypothesis — `StepV`'s rules are `Step`'s,
  `toTerm` is an application homomorphism, variables are inert on both sides —
  and both transfer lemmas are AXIOM-FREE.
- **`combinatory_completeness_RS`** (`Universality/Calibration.lean`, placed
  deliberately beside the refutations): an actual SK `Term` `F` with
  `RS.SK.Steps (app F u) …` for every `Term u`. That is literally the relation
  `no_sim_SK_pureS` and `no_sim_SK_iota` are stated about, so the calibration
  now reads as one sandwich in one language:
  - POSITIVE: `combinatory_completeness_RS`
  - NEGATIVE: `no_pathEncoding_SK_pureS`, `no_pathEncoding_SK_iota`,
    `no_pathEncoding_SK_of_strict_measure`
- **What this does NOT close.** The positive side is about SK realizing
  λ-style BODIES; criterion (a) wants SK hosting a known-universal MACHINE via
  a `Simulation`. Putting both sides in one language makes the gap legible; it
  does not close it. Stated in the file so the sandwich is not misread.
- **A claim deliberately weakened rather than an axiom paid.** The stronger
  faithfulness lemma `ClosedV v → ofTerm (toTerm v) = v` needs
  `(n == n) = true`, and every route to that in this toolchain pulls
  `Classical.choice` through the `BEq`/`LawfulBEq` instances — which would be
  this tree's first use of it. Four attempts failed. The lemma is decorative
  and the bridge only ever transfers FROM `Term`s, so the claim was reduced to
  `ofTerm_injective`. Recorded at the lemma and in the notebook; the whole
  bridge reports `[propext]` or less.

### Stage 10: piece (vi) prototyped — it fails, and the failure is useful

Stage 8 called the stutter-or-advance obligation "mechanical" and flagged
piece (vi) as the one that could fail IN KIND, to be prototyped before the
machine it tracks gets built. Done, and it failed.

- **Scoping correction to piece (ii).** It is not "one iteration lemma".
  Iterating `bracket` needs substitution to commute with bracketing, and that
  holds only UP TO REDUCTION: `subst x u (bracket y (var x))` is `K u` while
  `bracket y (subst x u (var x))` is `bracket y u` — reduction-equivalent, not
  equal. Since (ii) is investment (vi) could invalidate, (vi) was done first.
- **`naiveAbs_not_stuttering`** (`AdequacyProbe.lean`) — machine-checked: the
  obvious structural abstraction over a genuinely nondeterministic test
  machine does NOT satisfy `RS.bwd_of_abstraction`'s hypothesis. There is a
  step out of an abstracted state whose target abstracts to `none`.
- **Cause.** `S f g x → (f x)(g x)` duplicates `x`; the copies then reduce
  independently; an abstraction that reads a duplicated subterm syntactically
  must handle them drifting apart, and the drifted state space is
  combinatorial in the live redexes inside the duplicated part. So piece (vi)
  is not "check each rule" — the naive abstraction is simply wrong.
- **The design constraint this buys, which is the point of prototyping.**
  Either define the abstraction up to `Joinable` (correct, but drags SK
  confluence through every case), or — better — **constrain the encoding so
  duplication only ever hits NORMAL FORMS.** If `x` is normal when `S f g x`
  fires, the copies cannot drift and desynchronisation is impossible by
  construction. That is a restriction on how piece (v)'s tag-step driver must
  be written: every argument it duplicates must already be in normal form at
  the moment of duplication. Achievable — encoded words and symbols are data,
  and data can be kept normal — but it constrains the machine's construction
  and cannot be patched in afterwards. `sync_step` confirms the diagnosis: the
  same shape over a normal payload advances exactly as required.
- **Revised difficulty for criterion (a).** Stage 8 rated (vi) mechanical.
  It is mechanical only CONDITIONAL on the piece (v) design obeying the
  normal-forms-only discipline. That coupling between (v) and (vi) did not
  appear in Stage 8's decomposition and is the main thing this stage adds.

### Stage 11: Stage 10's constraint is satisfiable for code

Stage 10 ended with a design constraint (duplication must only hit normal
forms) and Stage 10's own methodological note said to trust risk flags over
difficulty ratings. The flag here: is that constraint satisfiable at all? If
not, pieces (ii)–(v) are wasted.

- **Half the answer is YES, and proved.** `normalForm_bracket` (Bracket.lean):
  every bracket-abstraction output is a normal form, because `bracket` only
  ever emits `K` applied to ONE argument and `S` applied to TWO, neither of
  which is a redex. Since all of this program's code comes from `bracket`, a
  machine's code is safe to duplicate — and the self-application inside any
  fixpoint combinator duplicates exactly that. **Stage 10's failure cannot
  touch code, only data.** Four reusable shape lemmas come with it
  (`normalForm_S`/`_K`, `normalForm_app_K`, `normalForm_app_S_one`/`_two`),
  which piece (v) will need regardless.
- **The diagnosis is now a theorem, not an observation.** `step_app_K_pair`
  (`AdequacyProbe.lean`): over a NORMAL payload the half-consumed shape has
  exactly ONE successor. Stage 10 checked this on a single instance; this is
  the general form, and it is the precise sense in which the constraint fixes
  the failure.
- **The other half is NOT settled, and this is the live risk.** A fixpoint's
  reduct `f (x x f)` hands the step function a PENDING RECURSIVE CALL, which
  is not normal. If the driver duplicates that argument, drift returns. Piece
  (v) therefore needs a strict discipline — force the recursive call before
  duplicating it. That is an obligation on how the driver is written, not a
  consequence of anything proved here, and it is now the sharpest known
  requirement on criterion (a)'s remaining work.

### Stage 12: piece (ii) — two-variable abstraction

- **The commutation lemma, and why one suffices.** Stage 10 found that
  iterating `bracket` needs substitution to commute with bracketing, which
  holds only UP TO REDUCTION. Two design choices reduce that to a single
  lemma: (1) n-variable abstraction is not needed, because a driver takes a
  fixpoint self-reference and a state and its data can be TUPLED, so two
  nested abstractions suffice — and two is exactly the case the lemma handles
  in one application; (2) the substituted argument is always encoded DATA
  (image of `ofTerm`), which removes the `var` case.
- **`bracket_subst_applied`** (Bracket.lean): substituting encoded data into
  `[y]t` and applying gives the same result as both substitutions directly.
  The two combinators are not equal; applied to any argument they reach the
  same term, and applied is the only way they are ever used.
- **`abs2` / `abs2_beta` / `normalForm_abs2`**: two-variable abstraction, its
  beta law, and the fact that its combinator is a normal form — hence safe to
  duplicate per Stage 11. All `[propext]`.
- **The Stage 9 leak paid a dividend.** Choosing `ofTerm p` over an abstract
  `ClosedV u` was motivated by Stage 9's `Classical.choice` trap, which lives
  exactly in deriving a contradiction from `ClosedV (var n)`. Avoiding that
  shape produced a cleaner lemma than the general one would have been.
- **Vestigial hypothesis flagged:** `combinatory_completeness_Term`'s
  single-variable condition is unused — the `Term`-level statement does not
  assert closedness, and `toTerm` erases variables regardless. Renamed `_h`
  rather than dropped, for parity with the `TermV` version where it IS needed.

**Criterion (a) status after Stage 12.** Pieces (i) and (ii) done; (vi)
prototyped with its design constraint known and half-discharged (code is
normal, `normalForm_bracket`); (iii)–(v) remain, under the
force-before-duplicate discipline. The residual risk is unchanged and specific:
a fixpoint's reduct hands the step function a pending recursive call, which is
not normal.

### Stage 13: the pending-call risk — Stage 10's preferred route is insufficient

Prototyping the residual risk Stage 11 left, before building pieces (iii)–(v)
on top of it. It broke, and it breaks Stage 10's preferred fix with it.

- **`naive_bracket_duplicates` / `naive_bracket_drifts`** (`AdequacyProbe.lean`,
  both axiom-free). `bracket` is the naive algorithm — no occurs-check — so
  `[x](a b) = S ([x]a) ([x]b)` distributes the argument to BOTH branches even
  when `x` occurs in one, and `S A B u → (A u)(B u)` duplicates `u` at every
  application node of the body. Demonstrated on a body that uses its variable
  **exactly once** and still duplicates; the doomed copy then drifts.
- **What this corrects.** Stage 10 preferred route (2) — constrain the encoding
  so duplication only hits normal forms — over route (1), an abstraction up to
  `Joinable`. Route (2) implicitly assumed duplication is under the driver
  author's control. It is not:
  - occurrence-counting does not help (single-occurrence bodies duplicate);
  - the duplicate is DOOMED (`(K S) u` discards `u`) but exists for at least one
    step, and a syntactic abstraction must still assign a source state to the
    drifted intermediate;
  - transient duplicates are not an artefact of the naive algorithm. In SK every
    `S`-redex duplicates its third argument, so moving a value past another
    costs a transient copy. An occurs-check-optimized abstraction reduces how
    MANY copies appear; it cannot reduce them to zero.
- **Revised difficulty for piece (vi), third revision.** Stage 8: mechanical.
  Stage 10: mechanical conditional on (v)'s design. Stage 13: **not mechanical.**
  The abstraction must be insensitive to doomed subterms — defined up to
  `Joinable` (using SK confluence, which this tree has) or reading only the live
  spine. Route (1) is back and probably unavoidable.
- **What survives unchanged.** Stage 11's `normalForm_bracket`: machine CODE is
  normal, so a fixpoint's self-application is safe. The problem is specifically
  the pending recursive call, which is data-shaped and not normal. Pieces (i)
  and (ii) are unaffected and still needed.

### Stage 14: C4's syntactic residue closed for arity 1

Switched off criterion (a) deliberately, on Stage 13's own evidence: the piece
(vi) estimate had been revised upward three times monotonically, which is
evidence it would move again, while C4's residue was assessed as bulk work with
no hidden research problem. Acted on that rather than walking down (a) one
revision at a time.

- **The class, formalized** (`Universality/OneRule.lean`): `Mono` (one
  combinator plus application), `Pat1` (reduct patterns with one rule variable),
  `Pat1.inst`, `countC`, `countVar`, `MonoStep`, `RS.Mono1`.
- **C4's condition becomes arithmetic.** C4 said "each rule variable occurs at
  least once in the reduct AND the reduct is strictly larger even at the minimal
  instantiation". That is now exactly `1 ≤ countVar rhs` and `2 ≤ countC rhs` —
  two decidable counts on the reduct pattern. The bridge is
  `Pat1.leafCount_inst`: instantiation is LINEAR in the argument's size.
- **`no_pathEncoding_SK_mono1`** (with `no_sim_SK_mono1` as corollary): no
  arity-1 one-combinator one-rule system passing that check can path-encode SK.
  `[propext, Quot.sound]`.
- **Why arity 1 is not an arbitrary cut.** It is exactly ι's arity, so this
  generalizes the instance C4 was abstracted FROM — from "ι specifically" to
  "every arity-1 one-rule system passing a decidable check". ι's rule is written
  as a `Pat1` with both clauses discharged by `decide` (`countVar = 1`,
  `countC = 9`).
  SCOPE, stated in the file: `RS.Mono1 iotaRhs` is ι's RULE SHAPE over the
  abstract carrier `Mono`, not the `RS.Iota` instance (carrier `IotaTerm`).
  Nothing re-derives `no_pathEncoding_SK_iota`; the example shows C4's condition
  is satisfiable by a rule the program already cares about.
- **What remains, precisely delimited.** General arity. The size formula
  generalizes to `countC R + Σ_{i<n} (countVar i R)·|σ i|` against a left-hand
  side of `1 + Σ_{i<n} |σ i|`, with the same condition shape and the same proof
  idea — but establishing it needs sums over `i < n` and their algebra
  (additivity over `app`, an indicator-sum lemma for the `var` case, a partition
  lemma to split the variable list at an application node). None exist in core
  4.28 in usable form, and this tree has no Mathlib. **So the obstacle is
  list-sum algebra, not anything about combinators** — bulk work, exactly as
  Stage 13 assessed.

### Stage 15: C4 closed at every arity

- **`no_pathEncoding_SK_poly`** (with `no_sim_SK_poly`): no one-combinator,
  single-rule, first-order system of ANY arity whose reduct uses every rule
  variable and contains at least two combinators can path-encode SK. This is C4
  as written. `[propext, Quot.sound]`.
- **C4's informal condition, fully arithmetized.** "Each rule variable occurs at
  least once in the reduct" is `∀ i < n, 1 ≤ countVar i rhs`; "strictly larger
  even at the minimal instantiation" is `2 ≤ countC rhs`. The bridge is
  `Pat.leafCount_inst`: `|inst σ p| = countC p + Σ_{i<n} (countVar i p)·|σ i|`.
- **Stage 14's obstacle was mis-framed, in two ways** (both recorded in the file
  rather than quietly fixed):
  - the "list-sum algebra" was an artefact of assuming the rule's arguments
    arrive as a LIST, which forces `getD` bookkeeping and a cons/append mismatch
    against range-based sums. Taking the assignment as a FUNCTION `Nat → Mono`
    with recursion on the arity removes lists entirely;
  - the "partition lemma to split the variable list across an application node"
    was never needed. It is only needed if one avoids the exact size formula;
    proving the formula makes the `app` case decompose by plain additivity.
  What was actually required: seven small facts about `Σ_{i<n}`.
- **Non-vacuity at general arity:** ι's rule as a `Pat`, plus a genuine arity-3
  example (`c x y z → x (y z) c c`) with all three hypotheses discharged.

**Standing status after Stage 15.** Proved here: C1(b), **C4 (in full)**, C2,
spec Goal 3 decidability, both hosting refutations at `PathEncoding` strength,
the frozen head, combinatory completeness (now in `RS` language), confluence,
the Stage 2 conservation laws. External and unformalized: C1(a), C5, probably
C2's priority. Open and genuinely unsettled: **C6** (ours, low materiality),
**spec Goal 2 criterion (a)** (blocked on the adequacy abstraction — see Stages
10–13), and the Wolfram prize question itself.

### Stage 16: criterion (a) resolved — as written it is unsatisfiable in scope

The ambiguity flagged in the fourth review is resolved, and the resolution is
sharper than the review's own framing. The review called it "letter vs spirit";
the spec's wording NAMES its targets, and one of them is refuted here.

**The spec, verbatim:** "a correct definition must (a) certify known-universal
systems **including one-combinator bases**, (b) not be auto-killed for S by
Waldmann's decidability alone, and (c) identify precisely which definitions
leave the prize question open."

- **The one-combinator clause is REFUTED in first-order scope.** That is
  `no_pathEncoding_SK_iota`, and generally C4 at every arity
  (`no_pathEncoding_SK_poly`). No first-order one-combinator basis meeting C4's
  growth condition can host SK. So criterion (a) **as written cannot be
  satisfied by this program**, and the reason was already in the spec's own
  Background: Barker's ι universality is a λ-level, erasing phenomenon, out of
  first-order scope. Stage 4 registered that as a spec deviation; what nobody
  had done is connect it to criterion (a)'s satisfiability. **This is a finding
  about the criterion, not a failure against it.**
- **The general clause is now DISCHARGED** — `universalReach_extend` /
  `tagInExtend` (`Universality/TagEmbed.lean`): a tag system is
  `Simulation`-simulated by a tag system over a larger alphabet, and m = 2 tag
  systems over finite alphabets are universal (Cocke–Minsky 1964 — EXTERNAL,
  cited). Two things this does that `pureS_in_SK` could not: the source is
  KNOWN-UNIVERSAL (pure S is not), and `bwd` is earned rather than free
  (`pureS_in_SK`'s encoder is an inclusion). It is also the first
  non-degenerate use of Stage 8's `Simulation.ofAbstraction`.
- **What remains open, stated without hedging:** that **SK** certifiably hosts a
  known-universal system — Tag → SK — is open and research-blocked on the
  adequacy abstraction (Stages 10–13). That is the interesting instance and
  nothing here touches it.
- **Criterion (b)** was discharged in Stage 3 (the definitions are pinned over
  `Simulation`, and `bareEncNorm_trivial` shows why the unpinned variant
  measures nothing). **Criterion (c)** — identify precisely which definitions
  leave the prize question open — is discharged by the definitions ledger plus
  Stage 4's `PathEncoding` scoping: the prize question survives exactly in the
  gap between injective path-preserving encodings and the informal notion.

**Restated criterion (a′), the satisfiable form, for the record:** *the
definitions must certify at least one known-universal system via an actual
`Simulation` inhabitant.* Under (a′), criterion (a) is **DISCHARGED**. Under the
spec's literal (a), it is unsatisfiable in first-order scope for the reason
above. Both statements are recorded so neither can be quoted alone.

### The Mathlib decision, made once and recorded (Stage 16)

The spec lists zero-dependency as a non-goal with an explicit escape hatch, and
the hatch has never been considered. The tax is now countable: four
`Classical.choice` traps (all originating in core's `BEq`/`LawfulBEq` instance
layer, not in the proofs), two Mathlib tactics hand-replaced (`by_contra`,
`interval_cases`), one direction of `eraseDups` membership, two list-filter
length lemmas, and a seven-lemma `sumTo` battery standing in for
`Finset`/`BigOperators`.

**Decision: keep zero dependencies.** Nothing currently open is blocked on
Mathlib — the remaining items are Tag → SK adequacy (a research problem, not a
library problem), transcription work, and C6. The tax has been paid and the
resulting lemmas are in the tree. Revisit only if a future target is blocked
specifically by absent library algebra. Recorded here so that "we never decided"
stops being the state.

### Stage 17: the relaxation ladder opened — rung one, {S,I}

The fifth review asked a cardinality question — how many things are left? — and
the answer was "one research problem, no portfolio". The substitution test on
that ("what would the swarm form be?") turned up a workstream sitting in the
spec's own Stage 5, one paragraph below the north star, unmentioned in sixteen
stages and five reviews:

> "Bracketing program (the relaxation ladder): classify universality of bases
> between {S} and {S,K} — e.g., {S,I}, {S,B}, {S,C} — each rung a publishable
> partial result that narrows where universality is lost."

- **Rung one is `{S,I}`, and it is where the program's only negative mechanism
  dies.** `omegaSI_cycle` (`Universality/Ladder.lean`, axiom-free): `(S I I)(S I I)`
  cycles in three steps. Hence `SI_not_acyclic`, and — stronger —
  `SI_no_strict_measure` / `SI_no_decreasing_measure`: NO monotone measure exists
  in either direction. Not "none found": none exists.
- **The boundary is sharp, and that is the rung's content.** Pure S is acyclic
  (`no_pure_S_cycle`, C2, via τ, all terms and all strategies). Adding `I` —
  which erases nothing and duplicates nothing — destroys it. So:
  - **erasure-freeness is not what keeps pure S acyclic.** `{S,I}` is erasure-free
    too. Whatever τ measures is specific to S-only reduction, not a consequence
    of non-erasure. This corrects a natural reading of the Stage 2 conservation
    laws that the ledger has never explicitly ruled out.
  - **the acyclicity boundary is exactly rung one.** The program's whole negative
    apparatus — `no_pathEncoding_SK_pureS`, `no_pathEncoding_SK_iota`, C4 at every
    arity — covers `{S}`, ι, and every one-combinator one-rule system, and reaches
    no further. Higher rungs need positive constructions or new mechanisms.
- **Rungs two and three scoped, not attempted.** `{S,B}` and `{S,C}` each pair a
  strictly leaf-count-DECREASING rule (−1) with S's rule (+|x|−1 ≥ 0), so
  `leafCount` is non-monotone in both directions and a combined τ-style measure
  would be needed — the shape of work that took a full slice for C2. One concrete
  data point recorded: the obvious Ω attempt for `{S,B}` **terminates**
  (`S B B (SBB)` reduces to a normal form, since `B` with fewer than three
  arguments is stuck), which is weak evidence `{S,B}` may be acyclic and therefore
  refutable by the *existing* mechanism — the opposite verdict from rung one, and
  the reason rung two is the next thing worth doing.

### Stage 18: the ladder is a hierarchy, and it answers acyclicity not universality

Two corrections to Stage 17, both from the sixth review, and the second matters
more than the first.

- **The rungs are not independent.** `not_acyclic_of_pathEncoding`
  (`Universality/Taxonomy.lean`, AXIOM-FREE) is the contrapositive of
  `PathEncoding.refute_of_acyclic` and is five lines: cycles propagate along path
  encodings, so a cyclic basis makes every system it path-encodes into cyclic
  too. **Rung one is an upward-closed family, not a point** — any basis with a
  definable `I` inherits its cycle and is beyond the acyclicity mechanism.
  Concrete witness: `siInSK` sends the primitive `I` to `S K K`, and
  `SK_not_acyclic_via_rung1` re-derives SK's non-acyclicity from rung one, by a
  route independent of the Ω ↔ M cycle in `Calibration.lean`. Two independent
  routes to the same fact, which is a check on the generic theorem as much as a
  result.
- **HONESTY CORRECTION — the ladder answers ACYCLICITY, not universality.** The
  spec says "classify universality of bases between {S} and {S,K}." What this
  program can answer per rung is acyclicity, which only bounds *refutability*:
  an acyclic basis is refutable as an SK-host by the existing mechanism, a cyclic
  one is not touchable by it. **Rung one does NOT say `{S,I}` is or is not
  universal.** It says the refutation tool cannot reach it. Stage 17's write-up
  did not state this and rung one reads like a universality result without it —
  the same misreading the `Tag → Tag` result in Stage 16 was explicitly scoped
  against, recurring one stage later in a different place. STATUS.md now names
  the ladder an *acyclicity ladder* and states the gap to the spec's wording.
- **The rung procedure is written down** (STATUS.md), with the ordering rationale:
  step 3 (hunt a cycle) must precede step 4 (hunt a combined measure), because a
  cycle makes step 4 provably futile. Rung one got that order right by luck.
  Rung 2's step-4 tool is now named concretely: a **lexicographic** measure, since
  step 1 shows no single component is monotone on `{S,B}` or `{S,C}`.

### Stage 19: rung two censused — {S,B} looks like pure S

Step 3 of the rung procedure, done properly. Stage 17 had one hand-traced Ω
attempt; the procedure calls that weak evidence, so this runs Stage 0's census
methodology on rung two. Tooling (`sbStepOnce`, `sbTerms`, `sbOnCycle`,
`Universality/Ladder.lean`) is UNVERIFIED census tooling and labelled as such.

- **Up to 6 leaves (3238 terms):** every term normalizes within fuel 100, no
  cycles.
- **At 7 leaves:** of 16896 terms, exactly **6 exhaust fuel 200 — and still 6 at
  fuel 1000**, so not a cutoff artifact. None is on a detectable cycle within 400
  steps. All six grow explosively (final sizes 20698–132443 leaves).
- **So `{S,B}` looks structurally like PURE S:** plausibly acyclic *and* plausibly
  non-normalizing — the C1 + C2 combination. **Correction to Stage 17:** it read
  the terminating Ω attempt as "evidence toward acyclic, hence refutable". The
  first half survives; the second was too quick, since acyclicity does not require
  termination and pure S is the proof of that. Direction unchanged, basis now
  16896 terms rather than one trace.
- **Cross-validation, free.** Pure-S terms ARE {S,B}-terms, so the rung-2 census
  CONTAINS the rung-0 census. Two of the six exhausted terms are exactly C1's
  candidates, and `S S S (S S) S S` reproduces the **120112**-leaf figure recorded
  for `c1` — computed by an independently written reducer. A check on both
  censuses. The other four contain a `B` and are new to this rung.
- **Why the Ω pattern fails here, and what a cycle would need.** `B` takes THREE
  arguments and self-application supplies too few: `S B B x → (B x)(B x)` leaves
  `B` applied to one argument on each side, and the whole to two — still short.
  Rung one worked because `I` takes ONE. **Neither erasure nor duplication is the
  discriminator; arity is.** That refines Stage 17's finding, which had ruled out
  erasure-freeness without saying what replaced it.
- **Step 4's target, sharpened:** not a termination measure but a τ-style
  ACYCLICITY measure, lexicographic (neither `leafCount` nor B-count is monotone
  alone — `B_red` removes a `B` while `S_red` duplicates its third argument). A
  C2-sized slice, not attempted.

### Stage 20: rung two step 4 — both obvious routes closed

Stage 19 specified step 4's target as "a τ-style acyclicity measure,
lexicographic". Working the arithmetic showed that specification is wrong, and the
correction is a theorem rather than a note.

- **How C2 actually worked, restated because it is the thing that fails to port.**
  C2 did not exhibit a decreasing measure — pure S is not terminating. It ran a
  SQUEEZE: (a) `leafCount` is monotone on pure S, so a cycle must be
  leafCount-CONSTANT; (b) size-preserving K-free steps are exactly S-redexes with
  atomic third argument; (c) τ strictly drops on those. **Step (a) is
  load-bearing** — with no monotone quantity there is no squeeze, and (b) has
  nothing to characterise.
- **`no_monotone_counting_measure`** (`Universality/Ladder.lean`): for any weights
  `a, b` with `0 < a ∨ 0 < b`, the quantity `a·#S + b·#B` **both rises and falls**
  along `{S,B}` reduction. So no counting measure is monotone in either direction,
  and Stage 19's "lexicographic" is ruled out by the same fact — a lexicographic
  order needs its first component monotone, and none is. Supporting: `SBStep` as a
  relation, `countS`/`countB` with `count_add`, four rule-level arithmetic lemmas,
  and four witness terms (one per direction of each count).
- **The other route is closed independently.** A globally decreasing Nat-measure
  would force termination, and the Stage 19 census found 7-leaf terms that do not
  normalize at fuel 1000.
- **So rung two is open, with the remaining possibilities named:** a non-counting
  STRUCTURAL measure (τ was positional, not a count — `τ(app a b) = 2τ(a) + τ(b)`
  weights by position); an interpretation argument; or the census is simply wrong
  about there being no cycle. **That last deserves real weight** — the hunt reached
  7 leaves and 400 steps, which is small, and rung one's cycle lives at 6 leaves.
  Recorded as open, not as nearly-done.
- **Runtime datapoint:** extending the hunt to 8 leaves (109824 terms) was
  abandoned after 10 minutes. The bottleneck is `sbOnCycle`'s seen-list, which is
  quadratic per term; a faster detector would be needed to go further.

### Stage 21: a faster detector, and validating it invalidated the hunt's scope

- **The detector.** `floydFind` (`Universality/Ladder.lean`) — Floyd
  tortoise-and-hare with a size cap, O(1) memory, generic over the term type since
  `sbStepOnce` is a function and the trajectory is a functional graph. Stage 20's
  quadratic `sbOnCycle` was abandoned at n=8 after ten minutes; this reaches
  **n=8 in 6 seconds (109824 terms) and n=9 in 38 seconds (732160 terms)**, with
  0 cycles found and 259 / 4496 no-verdict at size cap 1000, fuel 300.
- **The validation, which is the actual result.** An untested cycle detector
  reporting "no cycles found" is worthless, so the true-positive path was checked
  against a cycle known to exist: rung one's `omegaSI_cycle`, kernel-proved. **The
  detector did not find it** — and that is not a bug. The proved cycle closes with
  `appR (I_red)`, an INNER redex; leftmost-outermost fires the head S-redex instead
  and never returns. Both facts are build-enforced: the LO trajectory from `omegaSI`
  has sizes 6,8,7,10,9,8,12,11,10,9,14,… and never revisits it in 60 steps.
- **Correction to Stages 19–20.** Every cycle-hunt figure in this module is
  **leftmost-outermost only**, and Stages 19–20 read the `{S,B}` data as stronger
  evidence for acyclicity than it is. It rules out LO cycles and says nothing about
  the reduction relation. Rung one is now the concrete witness for why that gap
  matters.
- **The uncomfortable part.** Stage 0's census carried exactly this caveat for pure
  S — *"cycle-freedom under ALL strategies is a stronger, separate claim; this
  census only ever runs leftmost-outermost"* — and it is still in the C2 entry
  above. I rebuilt Stage 0's methodology on a new rung and reproduced its caveat
  without noticing. What Stage 21 adds is that the caveat now has a witness rather
  than being theoretical. Pure S itself is unaffected: C2 proved acyclicity by a
  measure, not by the census.

### Stage 22: rung two re-hunted, strategy-independently

Stage 21 showed a leftmost-outermost hunt is blind to exactly the phenomenon rung
one exhibits, so more LO data was the wrong thing to want. Acyclicity is a property
of the **relation**, so the search has to range over all one-step successors — the
shape `Reachability.lean` already uses for pure S.

- **The tooling** (`siSuccs`, `sbSuccs`, `closureG`, `onCycleAny`,
  `Universality/Ladder.lean`; unverified census tooling, as `onCycle?` is).
  `some true` = a return path was found. `some false` = the closure SATURATED, so no
  cycle through `t` stays within the size cap. `none` = fuel out, no verdict.
- **Validated before use**, which is the lesson Stage 21 taught at some cost:
  `onCycleAny … omegaSI = some true` — it finds the kernel-proved cycle that the
  leftmost-outermost detector provably misses. Plus two true negatives so it is not
  crying wolf.
- **Rung two's evidence, upgraded.** Guarded: every `{S,B}`-term up to **7 leaves**
  gets a verdict and none is on a cycle within a 30-leaf cap, **under any
  strategy**. Measured: n=8 at cap 30 (109824 terms, 0 cycles, all verdicted, ~15 s);
  n=7 at cap 60 and cap 120 (identical verdicts). So the result is **cap-insensitive
  across a 4× range** and nothing ran out of fuel at any size up to 8.
- **Honest scope, a real limit.** `some false` means no cycle whose terms *all* stay
  within the cap. A cycle that swells past the cap and returns is not excluded — and
  since `{S,B}`'s `leafCount` is non-monotone in both directions
  (`no_monotone_counting_measure`), such a cycle is not obviously impossible. The cap
  matters here in a way it would not for pure S, where monotonicity confines every
  path. This is the first place in the program where the *absence* of a monotone
  quantity degrades the census as well as the proof.

### Stage 23: τ on {S,B} — the τ-light fragment is acyclic

Stage 22 left one hole: a cycle swelling past the census size cap. It is not
closable by brute force — the closure at cap 200 on the explosive 7-leaf terms did
not finish in ten minutes — so it had to be attacked analytically. Stage 20 had
already named the tool: τ is not a *count*, it weights by **position**
(`τ(app a b) = 2τ(a) + τ(b)`), so Stage 20's no-counting-measure theorem does not
apply to it.

- **`tauSB_S_red`**: on an S-reduction τ moves by exactly `2τ(x) − 8` — down when the
  duplicated argument is light, up when heavy. The same shape as pure S, where C2
  used the `τ(x) = 1` case to get its drop of 6.
- **`tauSB_B_red`**: on a B-reduction τ **strictly decreases**, always, by
  `2τ(x) + 8 ≥ 10`. `B` duplicates nothing, so nothing compensates.
- **`sbLight_acyclic`**: the τ-light fragment (B-reductions plus S-reductions with
  `τ(x) ≤ 3`) is **ACYCLIC**. This is the direct analogue of C2's isometric fragment
  for pure S — isolate the steps a measure controls, and no cycle can live inside
  them.
- **`sbCycle_needs_heavy_S`**: therefore any `{S,B}` cycle must fire an S-reduction
  duplicating a τ-**heavy** argument (`τ(x) ≥ 4`). Rung two remains open, but the
  target is a single named condition rather than an unbounded search. The boundary
  sits at small terms: `S S` has τ = 3 (light), `S (S S)` has τ = 5 (heavy).
- Also added **`RS.Acyclic.of_decreasing_measure`** (Taxonomy) — the dual of
  `of_strict_measure`, which covers growing hosts while terminating-style fragments
  need the other direction. Stage 17 had an ad-hoc copy inside
  `SI_no_decreasing_measure`.

### Stage 24: rung three {S,C} — τ separates what leafCount cannot

- **The τ family, recorded as arithmetic.** With `τ_k(app a b) = k·τ_k(a) + τ_k(b)`
  the S-reduction delta is `k(τ_k(x) − k²)`, so the τ-light fragment **grows with
  k**: `S (S S)` is τ₂-heavy (5 ≥ 4) but τ₃-light (7 < 9). The general-`k` lemmas
  need `ring`, which this zero-dependency tree does not have, so the family is not
  formalised; the k = 2 instance is `tauSB` (Stage 23).
- **The stage's finding.** `C x y z → x z y` has the *same* `leafCount` delta as
  `B x y z → x (y z)` — both remove exactly one leaf — so **no counting measure can
  separate rungs two and three.** τ separates them sharply:
  - `tauSB_B_red`: delta `−(2τ(x) + 8)`, always negative;
  - `tauSC_C_red`: delta `τ(z) − τ(y) − 8`, which **can be positive**, because
    permuting moves a heavy argument into a lighter position.
  Witnessed by two C-reductions with identical `leafCount` deltas (−1) and opposite
  τ deltas (29→35 and 43→21).
- **Consequences.** `SCLightStep` needs **two** clauses where rung two needed one, so
  `scLight_acyclic` is a weaker foothold than `sbLight_acyclic`; rung three is
  correspondingly further from a full acyclicity proof. `scSuccs` plus Stage 22's
  generic `onCycleAny` transferred for free: no cycle through any `{S,C}`-term of ≤ 6
  leaves within a 30-leaf cap, under any strategy, every term verdicted.
- **Rung three is open like rung two, but for a structurally different reason** — and
  that difference is invisible to every measure this program used before Stage 23.

### Stage 25: the literature does not apply, and the threshold bootstraps

The seventh review ranked "read the tree-automata papers" first, on the grounds that
Stage 6 had registered them and never used them. Read properly, **neither applies** —
and establishing that is the stage's most useful outcome.

- **Endrullis & Zantema, *Proving non-termination by finite automata* (RTA 2015).**
  General term rewriting, so it *does* cover `{S,B}` and `{S,C}`. Method: find a
  non-empty **regular** language of terms closed under rewriting containing no normal
  forms; certificate is a tree automaton; automated by SAT. Succeeds on "the S-rule
  from combinatory logic".
- **arXiv:2406.14305, *Disproving Termination of Non-Erasing Sole Combinatory
  Calculus with Tree Automata* (2024).** Applies **exclusively to sole
  (single-combinator) systems** — it cannot handle `{S,B}` or any multi-combinator
  basis. Settled 8 previously-open combinators (P, P₃, D₁, D₂, Φ, Φ₂, S₁, S₂); S, B,
  C, I are not among them, and S's non-termination is noted as already known.
- **Why neither helps: they prove NON-TERMINATION, and the open rung questions are
  about ACYCLICITY.** Those are different properties, and this program contains the
  proof that they differ — pure S is acyclic (C2) *and* non-terminating (external,
  Stage 6). Non-termination is about infinite paths; acyclicity is about *returning*
  ones. The automata certificate (a closed language with no normal forms) does not
  dualize to a no-return statement; ranking/measure arguments are the right tool for
  that, which is what the program has been using.
- What they *would* buy, registered as available: an automata certificate would
  upgrade Stage 19's census evidence that `{S,B}` is non-terminating into a theorem.
  Not the property needed, and it requires a SAT solver, which the Stage 16
  zero-dependency decision rules out for now.
- **The bootstrap** (`leafCount_S_red_heavy` and friends): chaining τ against
  `leafCount` raises Stage 23's threshold from τ(x) ≥ 4 to an *average* of τ ≥ 14 over
  a cycle's heavy S-reductions. Per-step facts proved; the summation is recorded as
  arithmetic. **And the limit is recorded too:** iterating gives `T' = 5·f(T) − 1` with
  `f` logarithmic (max τ on n leaves is `2ⁿ − 1`), so the iteration fixes around
  τ ≥ 24 and stops. τ grows exponentially in size while the constraint grows linearly.
- **No I-like combinator in `{S,B}`** up to 7 leaves, against four structurally
  distinct probes. That closes the transport route into rung two — the emptiest
  informative cell of the evidence chart — and is consistent with `{S,B}` being
  acyclic.

### Stage 26: the S-only fragment of {S,B} is acyclic

The ranked task was formalising Stage 25's τ ≥ 14 summation. Doing the arithmetic first
showed that is per-class path accounting — one accumulator per step kind — for a
*tightening* of a bound whose argument family Stage 25 already proved caps near τ ≈ 24.
Redirected to a new structural fact, per the standing lesson about doing the cheap
arithmetic before committing.

- **The observation:** the S-only fragment of `{S,B}` is pure S over a two-symbol
  alphabet, so **C2's squeeze transplants verbatim** — `leafCount` is monotone there
  (no B-reduction to shrink it), a cycle forces it constant, constancy forces every
  duplicated argument atomic, and τ drops by 6 on those.
- **`sbSOnly_acyclic`** (`Universality/Ladder.lean`), via `sbSStep_squeeze` and
  `sbSSteps_squeeze`. The per-step lemma states both halves — leafCount never shrinks,
  and when it is unchanged τ strictly drops — in **one** conjunction, because the path
  induction has to recover the strict τ drop from the first step once leafCount is
  pinned.
- **`sbCycle_needs_B`**: therefore **any `{S,B}` cycle must contain a B-reduction.**
- **The three constraints on rung two now compose**, and they were obtained
  independently: a cycle needs a B-reduction (Stage 26), needs a τ-heavy S-reduction
  (Stage 23), and needs at least two of the former per one of the latter (Stage 25).
  That is a joint necessary condition, not three restatements.

### Stage 27: rung three's S-only fragment, and an honest negative on pruning

- **`scSOnly_acyclic` / `scCycle_needs_C`.** `C x y z → x z y` has `leafCount` delta −1
  exactly like `B`, so C is `{S,C}`'s only shrinking rule and its S-only fragment again
  has monotone `leafCount`. Stage 26's argument transplants verbatim, giving rung three
  a **second** constraint: any `{S,C}` cycle must contain a C-reduction.
- **Duplication flagged rather than hidden.** The two S-only fragments are the same
  system — pure S over a two-symbol alphabet — so Stage 27 is a near-copy of Stage 26.
  Abstracting it would need a term type parameterised by its atom set plus transport
  lemmas: more work than the copy, and indirection for two instances. The judgment is
  recorded in the file so a reader knows it was a choice.
- **Rung two's constraints composed.** From `sbCycle_needs_B` a cycle has ≥ 1
  B-reduction, and Stage 20's `#B` arithmetic equates that count with the sum over
  S-reductions of `#B(third argument)`. So some S-reduction must duplicate an argument
  **containing a `B`**; with the τ-heavy condition and `leafCount_ge_three_of_heavy`:
  **a `{S,B}` cycle requires an S-reduction whose third argument has ≥ 3 leaves, and
  some S-reduction whose third argument contains a `B`.** Syntactic and checkable,
  unlike a τ threshold.
- **And it does NOT prune a seed search — measured, not assumed.** Filtering `{S,B}`
  seeds to those containing a `B` with ≥ 5 leaves leaves 434/448 at n=5 and
  109395/109824 at n=8 (99.6%). The condition constrains the **steps** a cycle must
  contain, not the **seeds** a search starts from. It could guide pruning *during*
  closure exploration — a different algorithm from `onCycleAny` — but it buys nothing
  for the hunt as written. Recorded so the condition is not credited with a speedup it
  does not provide.

### Stage 28: the composed condition, proved

- **Pruning-during-exploration is unavailable, checked before building.** Sound pruning
  needs a *localizable* certificate that the seed is unreachable from a given state.
  Every constraint rung two has is a **global sum** over a cycle, and global sums do not
  localize into per-state tests. So the one remaining use Stage 27 credited the composed
  condition with does not exist either.
- **But the condition itself is now a theorem.** Stage 27 stated it as arithmetic
  depending on an unformalised summation. Contrapositively it admits Stage 26's pattern:
  if no S-reduction duplicates a `B`, then `#B` never rises and strictly falls on every
  B-reduction, so a cycle can contain no B-reduction — and what remains is the S-only
  fragment, already acyclic.
- **`sbNoBDup_acyclic`** (`Universality/Ladder.lean`), via a **three-level squeeze**:
  `#B` never rises; when it holds still, `leafCount` never falls; when that holds still
  too, τ strictly drops. The three levels must travel in a single invariant because each
  one pins the next — the same lesson as Stage 26, one level deeper.
- **`sbCycle_needs_B_duplication`**: any `{S,B}` cycle contains an S-reduction whose
  duplicated argument contains a `B`. **The unformalised summation is no longer needed —
  the squeeze replaces the accounting entirely.**
- The fragment is strictly larger than the S-only one (it contains every B-reduction), so
  `sbNoBDup_acyclic` **subsumes** `sbSOnly_acyclic`, and Stage 26's result is now a
  corollary rather than an independent fact.

### Stage 29: the Tag → SK blocker, restated as a structural obstruction

The joinability-insensitive abstraction lifter had been the standing proposal for spec
Goal 2's blocker since Stage 10, carried in the ranking as "route 1". Checked before
building, and it yields one construction and one obstruction.

- **The generalisation, which any future attempt needs** (`Universality/Defs.lean`, all
  AXIOM-FREE): `RS.Joinable`; `RS.abstraction_tracks_rel` and
  `RS.bwd_of_abstraction_rel` — adequacy with the abstraction as a **relation** rather
  than a function; and `RS.bwd_of_abstraction_rel_generalises`, showing Stage 8's
  function version is the special case `absR b a := (abs b = some a)`. Relaxing to a
  relation is precisely what a joinability-style abstraction requires, since "decodes to"
  becomes semantic rather than computed. **The price is a new hypothesis: the relation
  must be functional on `enc`'s image.**
- **The obstruction sits exactly at that price.**
  `RS.joinable_abs_not_functional`: `Joinable · (enc ·)` relates an encoded state to
  *every* source state it came from, so it is never functional on the image once the
  source has a single nontrivial step. The proposal *does* fix drift — drifted copies
  remain joinable in a confluent host — but by being far too coarse: everything on a
  machine's trajectory is joinable with everything else, so joinability cannot tell
  machine states apart at all.
- **The resulting picture, which is the stage's content.** The two candidate routes to
  `bwd` fail for **opposite** reasons:
  - the **syntactic** abstraction is too **fine** — duplicated copies drift and it loses
    track (Stages 10, 13);
  - the **joinability** abstraction is too **coarse** — it collapses the trajectory.

  A workable abstraction must sit strictly between, and neither obvious construction
  does. Criterion (a) is therefore a **structural obstruction**, not unbuilt work — a
  more honest and more useful description than ten stages of "research-blocked".

### Stage 30: the nested squeeze, abstracted; rung three at parity

- **The abstraction, and the threshold I had set wrong.** Stage 27 said the duplication
  threshold was "a fourth rung". The right threshold was a fourth **instance** — SB
  S-only (26), SC S-only (27), SB no-B-dup (28), SC no-C-dup (30). Two rungs, four
  instances. `RS.Acyclic.of_three_level` (`Universality/Taxonomy.lean`) now carries the
  pattern once: three measures where each level pins the next — `m1` never rises; when it
  holds still `m2` never falls; when that holds still too `m3` strictly drops. A
  two-level squeeze is the case `m1 := fun _ => 0`.
- **What was actually duplicated** was the path lemma and the final contradiction — never
  the interesting part. All three existing instances refactored onto the generic lemma;
  each is now a one-liner given its per-step lemma. **This is the pattern behind C2's
  original argument too**, so the ladder's fragments and the program's first resolved
  conjecture are now visibly the same move.
- **Rung three reaches parity with rung two.** `scNoCDup_acyclic` and
  `scCycle_needs_C_duplication`: any `{S,C}` cycle contains an S-reduction whose
  duplicated argument contains a `C`. `#C` behaves exactly as `#B` — falls by 1 on a
  C-reduction, rises by `#C(x)` on an S-reduction — because C permutes without
  duplicating. And as at rung two the no-C-dup fragment strictly contains the S-only one,
  so it subsumes `scSOnly_acyclic`.
- Both rungs now have the same three constraints, and both have their S-only result
  subsumed by their no-X-duplication result.

### Stage 31: C5 proved — the "external" label was wrong

C5 had been labelled **external** since Stage 5 Slice 3, on the reasoning that it is the
λI conservation theorem (Church 1941; Barendregt §9.5) and that formalizing it means
importing classical λI machinery. Stage 30 ranked it as *transcription* on that basis.
Checking before building showed the label was wrong: **for pure S this tree can prove it
directly**, and the argument is five lines of English.

- **The proof** (`conservation`, `Conservation.lean`). Suppose `t` reaches a normal form
  `n` and also admits an infinite reduction. Then: **confluence** (Stage 1) makes every
  `tᵢ` reach `n`, since `n` is normal; **monotonicity** (Stage 2) bounds
  `leafCount tᵢ ≤ leafCount n`; **`enum_complete`** (Stage 6) puts every `tᵢ` in one
  *finite* list; **pigeonhole** forces `tᵢ = tⱼ` for some `i < j`; and
  **`no_pure_S_cycle`** (C2) forbids that. Every ingredient was already here — only the
  pigeonhole was missing.
- **`no_normalForm_of_infiniteRed`**: the contrapositive. **Exhibiting an infinite
  reduction sequence is now sufficient to prove non-normalization for pure S**, with no
  external dependency. That is exactly what C1(a)'s loop route was waiting on, and it is
  no longer waiting.
- **Fifth `Classical.choice` near-miss, same trap as Stage 9.** The natural proof uses
  `List.erase`, and *both* `List.length_erase_of_mem` and `List.mem_erase_of_ne` report
  `Classical.choice` — synthesising `LawfulBEq` from `DecidableEq` goes through it.
  Found by bisection, then rebuilt on `List.filter` with `decide`, which avoids `BEq`
  entirely, plus one length lemma of our own (`length_filter_lt`). The pigeonhole is also
  stated **negatively** (`not_injective_into_list`) so no classical step is needed to
  produce an existential.
- **What this changes about the ledger's discipline.** The `external` status was added in
  Stage 6 precisely to stop untested claims sitting as "open". It worked — but C5 shows
  the label can be wrong in the *other* direction: a claim marked external because a
  famous theorem covers it, when a cheaper route existed inside the development. **An
  `external` label should record where the claim is known, not close the question of
  whether this tree can prove it.**

### Stage 33: C1(a)'s target replaced — the size criterion

- **Stage 32's gap was an artefact of an over-strong demand.** `reducible_of_head_spine` is
  sufficient but not necessary for reducibility (head spine 2 can still reduce inside), so
  requiring it as a preserved invariant asked for more than the problem needs.
- **`no_normalForm_of_unbounded`**: a K-free term with reducts of unbounded size has no
  normal form. Proof: `leafCount_le_of_normalizes` — confluence sends every reduct to the
  normal form, monotonicity caps its size — so unbounded reducts contradict normalization.
- **`bounded_of_normalizes`**: the contrapositive. A normalizing K-free term has a size
  bound on its entire reduction graph. This changes how the census reads: the exploding
  sizes are not merely suggestive, because **any bound on them would have been a
  normalization proof**.
- **The target is now better matched to the evidence** in three ways: no preserved
  predicate is needed; it is the quantity the census measured; and progress toward it is
  cumulative, unlike three slices of invariant hunting.
- Remaining: a growth step. Open.

### Stage 34: growth is necessary — and a classical result declined

- **`normalizes_of_no_growth`** (`Conservation.lean`): a K-free term whose reducts never
  grow must normalize. Strong induction on τ — each step on a size plateau strictly drops τ
  (`tau_lt_of_isometric_step`), and a Nat cannot drop forever. **So growth is necessary for
  non-termination in pure S.** The recursion is on `stepOnce`, not a classical case split
  over `NormalForm`, which is what keeps it constructive: `stepOnce` is computable and
  certified on both ends, so "normal or reducible" is *decided* rather than assumed.
- **Together with Stage 33** this is most of the equivalence between *"no normal form"* and
  *"unbounded reducts"* — the two currencies the census and the conjecture were using.
- **A classical result built, measured, and declined.** The remaining direction (no normal
  form ⇒ unbounded) is three short proofs away, but going from a **negative** hypothesis to
  a **positive** conclusion needs `¬∀ → ∃`, which is not constructive. Written the obvious
  way, all three reported `Classical.choice` — the sixth occurrence in this tree and **the
  first that was intrinsic rather than an instance-layer accident**. Removed rather than
  shipped: the tree has advertised no `Classical.choice` since Stage 0, the equivalence is a
  nice-to-have, and the direction that is a *tool* was already choice-free.
- **The constructive route is recorded rather than left as a gap.** Replace the negative
  hypothesis with "every reduct is reducible"; build the trajectory from `stepOnce`
  (computable, hence choice-free); prove `leafCount (f k) = leafCount t → tau (f k) + k ≤
  tau t` by induction on `k`; instantiate at `k = tau t + 1`, where the bound is
  contradictory. The refuted proposition is **decidable**, so monotonicity upgrades it to
  strict growth with no classical step. The equivalence is constructively true; this
  development just does not yet contain it.

### Stage 35: the equivalence, constructively — and Stage 34's obstruction was avoidable

- **`no_normalForm_iff_unbounded`** (`Conservation.lean`, `[propext, Quot.sound]`): for a
  K-free term, **having no normal form is the same thing as having reducts of unbounded
  size.** This settles the framing question Stages 32–34 circled — the census measured
  sizes, the conjecture asked about normalization, and for pure S they are one question.
- **Stage 34 called the negative-to-positive step intrinsic. It was not.** Stage 34's
  `by_cases` was on `∃ u, t ⟶* u ∧ leafCount t < leafCount u` — a statement about *all*
  reducts, genuinely undecidable. But `∃ v, u ⟶ v` for a **fixed** `u` is decided by
  `stepOnce`. Routing through "every reduct is reducible"
  (`all_reducible_of_no_normalForm`, which cases on the computable `stepOnce` rather than on
  the proposition) needs no classical step anywhere.
- **The machinery**: `iter` (the trajectory as a total function, stalling at a normal form),
  `iter_reduct`, `iter_step`, then `tau_budget` — if the trajectory has not grown by step
  `k`, τ has paid `k` units, since every plateau step drops τ. The growth step is then found
  at index `tau t + 1`, where the budget is exhausted, and iterating gives unboundedness.
- **The lesson, narrow and reusable:** *"this needs `¬∀ → ∃`"* depends on **which** `∀`. A
  quantifier over a fixed term's successors is decidable; one over all reducts is not.
  Stage 34's removal was right to preserve the tree's choice-freeness and wrong about the
  obstruction.

### Stage 36: the reformulations of C1(a) are all the same problem

- **`c1a_formulations`** (`Conservation.lean`, constructive): four statements proved
  equivalent —
  1. `t` has no normal form (the conjecture as stated);
  2. every reduct of `t` is reducible (Stage 35's "better target");
  3. there is a reducibility invariant with an explicit successor function (the route hunted
     in Slices 3, 4 and Stage 32);
  4. `t`'s reducts have unbounded size (Stage 33's criterion).
- **What that says about the last four stages.** Stages 32, 33 and 35 each replaced C1(a)'s
  statement with a provably equivalent one, and each time I read the replacement as progress.
  It was not. `(2) → (3)` is the sharpest illustration: `fun u => t ⟶* u` is *itself* an
  invariant whenever every reduct is reducible, so the invariant route and the positive route
  were never different problems.
- **Consequently the cycle cannot repeat.** Any further reformulation along these lines is a
  restatement. **Closing C1(a) requires a new fact about pure-S reduction** — something that
  produces, for one concrete term, an infinite reduction, an unbounded family of reducts, or a
  preserved reducibility predicate. The tree now supplies every *bridge* between those and
  none of the *sources*.
- **What the program has contributed to C1(a)**, recorded so the above is not mistaken for the
  whole story: C1(b) proved (nothing below 7 leaves diverges); C5 proved (an infinite
  reduction suffices); the frozen head proved (`c1`'s trajectory is `S A B` with `A` a fixed
  normal form, reducing the question to the payload); this equivalence, so the target is
  unambiguous; and three honest negatives — no self-embedding for `c1` within 120 steps, none
  for the literature's 14-leaf term within 40, and no I-like combinator in `{S,B}`.

### Stage 37: construct-don't-search, attempted

Stage 36 named the one route with genuinely new content: build a self-embedding `t ⟶⁺ C[t]`
by design. Such a `t` gives an infinite reduction directly (`C[t] ⟶⁺ C[C[t]]` by congruence)
and hence, via C5, no normal form — proving C1(a). Note **C2 forces `C` to be non-trivial**,
since `t ⟶⁺ t` is a cycle and pure S has none, so the target is *strict* self-embedding.

Attempting it meant first searching the design space systematically — which Slices 3 and 4
never did, having checked `c1` and `c2` only. **Result: nothing.**

```
leftmost-outermost, 60 steps, cap 3000,  every pure-S term up to 8 leaves:  0
leftmost-outermost, 200 steps, cap 20000, every term up to 8 leaves:        0
ALL STRATEGIES (bounded closure, cap 40, fuel 200), every term up to 6:     0
```

- **The all-strategies row is the one that counts.** Stage 21 showed a leftmost-outermost hunt
  provably misses cycles that exist in the relation — rung one's `omegaSI` is the witness — so
  an LO-only negative would have been weak evidence. The closure search is
  strategy-independent.
- Shipped as `selfEmbeds` with build-enforced guards at an affordable size; deeper runs
  recorded. Slice 3's 120-step result on `c1`/`c2` extended to 200 steps under a size cap.
- **What changes:** the route is no longer *unexplored* but *searched and empty where
  searchable* — a materially stronger negative than the ledger held.
- **What is not settled:** whether self-embedding is **impossible** in pure S. No obstruction
  is proved and none is apparent; C2 rules out only the trivial context. Proving impossibility
  would close the loop route for good; a witness at larger size would prove C1(a). The search
  cannot decide between them.

### Stage 38: the one-step obstruction, proved

Stage 37 ranked "prove self-embedding impossible in pure S" first and recorded that **no
obstruction was proved and none was apparent.** One is apparent after all — at depth one.

```
Step.not_sub_self : (t ⟶ u) → ¬ Subterm t u
```

Every SK term, no size bound. This is a different KIND of statement from Stage 37's search:
not "no witness below 8 leaves" but "no witness, ever, at depth one".

- **It has to be structural.** A measure falling on every pure-S step would prove strong
  normalization and hence *refute* C1(a). So no measure can close this.
- **What works:** the reduct of a redex never contains that redex. `S f g x ⟶ f x (g x)`,
  whose subterms are exactly `f x`, `g x`, the reduct, and the subterms of `f`, `g`, `x`. The
  last group is too small to hold the redex. Each of the first three forces an equation no
  term satisfies — `x = g x`, or `f = S f g` — since a term is never a proper subterm of
  itself. Congruence lifts it to a redex anywhere, and **transitivity of the subterm relation**
  is what makes the lifting work: if `app f u` sits inside `f'`, so does `f`, which is the
  induction hypothesis.

Also proved:

| | |
|---|---|
| `selfEmbed_leafCount_lt` | any self-embedding must **strictly grow** — equal leaf counts force equality, hence a cycle, which C2 forbids. The kernel form of Stage 37's prose claim that `C` cannot be trivial. |
| `selfEmbed_needs_two_steps` | the first step cannot be the whole path. |
| `isSubterm_iff_Subterm` | the Bool census predicate agrees with the kernel relation, so Stage 37's guards and Slice 3's are about `Subterm`, not about a search routine. |

**What does not lift, and exactly why.** The natural argument inducts on path length: given a
shortest self-embedding `t ⟶⁺ w` with last step `v ⟶ w`, split `t`'s occurrence in `w` by its
position relative to the redex. Off the redex, `t ⊴ v`, so `t ⟶⁺ v` is a shorter
self-embedding and minimality closes it. The residual cases are where the occurrence meets the
redex `S f g x`, and there `t` is one of: **a term containing the reduct `f x (g x)`**, **`f x`**,
or **`g x`**. None is contradictory on its face — size does not kill them (a self-embedding is
*allowed* to grow, which is what `selfEmbed_leafCount_lt` says) and neither does acyclicity
(these `t` need not recur). So the depth-one proof is a genuine base case with no inductive step.

Standing: the loop route now carries two proved constraints — **≥ 2 steps** and **strict
growth** — where Stage 37 left it carrying only search evidence.

### Stage 39: the trichotomy proved, and two of three shapes measured empty

Stage 38 left the three residual shapes as prose. They are theorems now.

| | |
|---|---|
| `Step.subterm_split` | **the positional trichotomy.** A step fires ONE root redex `r ⟶ r'` sitting inside `v`, so every subterm of `w` either already occurred in `v`, or contains `r'`, or is contained in `r'` — the three positions available relative to a single rewritten site. |
| `selfEmbed_residual_shapes` | the trichotomy applied. In a shortest self-embedding, the last step's redex is some `S f g x` inside `v` and `t` is one of exactly three shapes: **(A)** contains the reduct `f x (g x)`, **(B)** `t = f x`, **(C)** `t = g x`. |

Supporting: `RootRedex` (`Step` minus congruence — what a step's *witness* is), `KFree.of_subterm`,
`subterm_S_reduct_cases`, the three arg-subterm lemmas. All **axiom-free**, not even `propext`.

**Then measured — and Stage 38's ranking is inverted.** Stage 38 ranked shapes B and C first,
calling them "the constrained ones". They are constrained past the point of usefulness:

```
shapes B and C:  0 hits at every size up to 8 leaves
shape A:         1 at six leaves, 4 at seven, 19 at eight
```

B and C are empty *without* the `t ⋬ v` side condition, so the emptiness is theirs and not the
filter's. Proving them impossible would narrow the residue from three shapes to one and **would
not touch the obstruction** — shape A is where the difficulty lives, and it grows with size.

*The right question to measure.* The full residual **configuration** cannot occur: it is a case
analysis *of* the self-embedding hypothesis, so an instance would **be** a self-embedding and
Stage 37 found none. What is measurable is whether each shape's own structural demand is
satisfiable among a term's reducts — and the three shapes answer that differently.

**Loop route, honest standing:**

- depth one — **closed**, every SK term (`Step.not_sub_self`)
- any depth — reduced to **one shape** by the trichotomy: a self-embedding's last step must put
  `t` strictly *above* the reduct it fires; the other two shapes empty by measurement
- that one shape — **open**, inhabited, growing with term size

### Stage 40: shape A closed — the loop route now rests on the shape measured empty

Stage 39 ranked shape A first and recorded no argument. There is one, and it comes from noticing
what the trichotomy **threw away**.

`Step.subterm_split` records that a subterm of `w` above the redex "contains the reduct". That is
weaker than the truth. If `t` sits at a position above the redex, then the subterm of `v` at that
**same position** — call it `u` — satisfies `u ⟶ t`, by firing the very same redex. So shape A
does not say `t` contains something. It says:

> `t` is a one-step reduct of a subterm of `v`.

And that is fatal. `u ⊴ v` together with `u ⟶ t ⟶⁺ v` makes `u` a self-embedding term in its own
right, **one step earlier** than `t`. Walking backwards cannot go on forever: a pure-S step never
adds leaves, and a leaf-preserving step strictly lowers τ (`tau_lt_of_isometric_step` — the engine
of C2), so each backward step drops a rank built from the finite universe `smallTerms`.

| | |
|---|---|
| `Step.subterm_split'` | the strengthened trichotomy — "above the redex" recorded as *one-step reduct of a subterm* |
| `nuBelow`, `nuBelow_lt_of_step` | the rank, and the fact that stepping *backwards* lowers it |
| `selfEmbed_imp_halfShape` | **if any pure-S term self-embeds, some pure-S term has `HalfShape`** |
| `no_selfEmbed_of_no_halfShape` | contrapositive — the form the loop route now takes |
| `halfShape_target_ne` | the reduction is not vacuous: the redex outweighs both halves of its reduct, so `HalfShape` cannot be met by standing still |

`HalfShape` is **exactly** what Stage 39's census probe measured, and measured empty for every
pure-S term up to eight leaves. So the shape that was inhabited and growing is now impossible, and
the single remaining route is the one with no known instance at any size searched.

**C1(a), loop route:**

- depth one — closed, every SK term
- shape A (above the redex) — **closed**, every pure-S term, no size bound
- shapes B/C (`HalfShape`) — open, **no instance up to 8 leaves**

*Seventh Classical.choice encounter*, two new variants, both from `omega`: case-splitting a
**disjunctive hypothesis** costs the axiom, and so does a **disjunctive goal with a conjunction
nested inside it**. Both fixed by splitting by hand and supplying witnesses as terms.

### Stage 41: the ceiling raised, and two of three backward cases pinned

**A correction first.** Stage 39's guards read stronger than they were. `closureStep` keeps only
reducts with `leafCount ≤ bound`, so a size-capped closure **saturates having silently dropped
everything larger**. "No `HalfShape` witness in the closure at cap 24" means "none among reducts
reachable *through* terms of at most 24 leaves" — not "none at all". A witness needs `1 + |g|` more
leaves than `t` has, so a low ceiling is exactly where one would hide.

Raising the ceiling does not produce one:

```
strategy-independent, cap 40, every pure-S term up to 8 leaves:   0
strategy-independent, cap 60, every pure-S term up to 7 leaves:   0
leftmost-outermost, cap 4000, 300 steps, up to 8 leaves:          0
```

The LO trajectories really do run away — the largest reduct visited carries **3994 leaves** — so
they cover a size range the closure search cannot, along one strategy instead of all.

**Toward a proof.** Backward induction along the path is the right frame: every trichotomy case
steps back exactly one reduction, the path is finite, and at its start the requirement must be a
subterm of `t`, which size forbids (`S f g x` outweighs `t = f x` by `1 + |g|`). So it needs an
invariant surviving every case, and `|requirement| > |t|` survives **three of four** sub-cases:

| sub-case | status |
|---|---|
| inherited | invariant unchanged |
| one half of a bigger redex | `app3_S_reduct_half_grows` — requirement grows by ≥ 2, and `app3_S_reduct_half_forces` pins the bigger redex: third argument is `x` itself, `(S f) g` is one of the first two |
| produced by a **root** redex | `app3_S_as_root_reduct` — redex forced to `S (S f) b g` with `x = b g`, so the third argument strictly **shrinks** and the size is exactly `|t| + 2` |
| produced by a step **inside** it | **OPEN.** `u = p x` with `p ⟶⁺ (S f) g`, or `u = ((S f) g) q` with `q ⟶⁺ x`. The invariant can fail here: pure-S reduction grows, so `p` may be far lighter than `(S f) g`, and nothing yet stops `|u|` dropping to `|t|` or below. |

That last sub-case is the whole remaining gap. It is smaller than "prove `HalfShape` uninhabited"
was — it asks only whether a term at or below `t`'s size can reduce, at its own root, into
`S f g x`'s left spine. **Three controlled cases are not most of a proof**: the uncontrolled one is
where reduction's growth lives, which is where every hard case in this development has lived.

### Stage 42: pure-S growth accounted exactly; the gap is one size condition

Working Stage 41's arithmetic out properly made both halves of it sharper — and one was needlessly
specific.

| | |
|---|---|
| `reduct_half_lt` | a reduct half is **always** lighter than its redex, whatever its own shape. `app3_S_reduct_half_grows` was a special case of two lines of arithmetic; that branch of the backward induction needs nothing about S-shapes. |
| `step_growth_eq` | **a pure-S step grows a term by exactly `leafCount c - 1`**, where `c` is the third argument of the S-redex that fired, and `c` occurs in the source. The quantitative form of Stage 2's monotonicity: not "size does not fall" but "size rises by the weight of what got duplicated, less one". |
| `backward_invariant_or_big_duplication` | one step back, the requirement still outweighs `t` and stays **linked** to what it replaces — unless it was produced by a step duplicating an argument of at least `\|s\| + 1 - \|t\|` leaves. |

So Stage 41's "fourth sub-case" is not a case of a case analysis. It is a **size condition on a
single subterm**.

**The linkage clause is the content, and I nearly shipped without it.** Unlinked, the first disjunct
is almost vacuous: every reduct of `t` already outweighs `t`, so `s' = v'` satisfies it at every
point of the path but the start. Tracking the requirement is what makes this an induction step —
at the path's start it must be a subterm of `t`, and no subterm of `t` outweighs `t`.

**A second route, now enabled.** `selfEmbed_imp_halfShape` is strengthened to bound its witness by
the size of the term that self-embedded. The bound comes free — every source the descent produces is
a one-step predecessor, and pure-S steps never shrink — and it makes an **induction on term size**
available: chasing the requirement's *shape* rather than its size yields, at the path's start, a
self-embedding of a term strictly smaller than `t`. Two of that route's three start-cases work out;
the third (the requirement hiding inside `x`) does not yet.

### Stage 43: the literature hour — and C1(a) PROVED

The hour that STATUS.md said was owed since Stage 7 finally happened, and it paid in both
directions.

**The bad direction.** Endrullis & Zantema, *Non-termination using Regular Languages* (IWT 2014),
Example 2: *"For the S-rule it is known that there are no reductions `t →* C[t]` for ground terms
`t`, see [15]"* — [15] = Waldmann, *The Combinator S*, Inf. Comput. 159 (2000). **Stages 37–42
were re-deriving Waldmann's ground-loop theorem**, and reached one size condition short of it.
What survives: `Subterm`, `Step.subterm_split'`, `step_growth_eq`, `selfEmbed_imp_halfShape` —
reusable machinery. And one live pointer: the same Example 2 notes the **open-term** version,
`t →* C[tσ]`, is **open**. Everything in this development is ground.

**The good direction — C1(a) is now a theorem.** The same paper hands over the technique.

*Method (their Theorem 4).* A system is non-terminating **iff** there is a non-empty **recurrence
set**: every member has a redex, and every member steps to a member. No infinite object required —
the *set* is the certificate, and for the S-rule it can be taken **regular**.

Their automaton (Example 7) is nondeterministic with five states. Determinizing by hand gives six
reachable state sets (`Dst`). That trade — one extra state — removes all the infrastructure:

| | |
|---|---|
| `dstep_rule` | the quasi-model condition for the S-rule — the whole mathematical content, 216 cases by `decide` |
| `st_le_of_step` | closure under rewriting (their Thm 17). No `KFree` hypothesis needed: a `K` forces `bot`, and `bot` is below everything |
| `has_redex_of_s34` | every accepted term has a redex. They use a product-automaton inclusion; here the transition table gives it directly — the accepting state forces left spine ≥ 3, and a K-free term with spine ≥ 3 cannot be normal |
| `infiniteRed_of_s34` | iterate the certified evaluator; closure means it never runs out |
| **`c1a`** | **C1(a).** C5 supplies the last step — for pure S, "admits an infinite reduction" ⟹ "has no normal form" is *not* automatic; it **is** conservation |

**Witness:** `S S S (S S S) (S S S (S S S))` — twelve leaves, K-free.

Cross-checked against the census evaluator (a separate mechanism): leaf count climbs monotonically
**12 → 776** over 40 steps and never normalises. Guarded, not remarked.

**Not tight, and recorded as such.** C1(b) proves the true divergence floor is **seven** leaves,
and the automaton rejects both seven-leaf candidates — so `c1` and `c2` remain individually open.
Twelve is this certificate's floor, five above the real one.

**The ledger is now:** C1(a) proved, C1(b) proved, C2 proved, C3 retired, C4 proved, C5 proved,
C6 open and low-materiality. No entry is `external` any more.

### Stage 44: the finite-state route to rung acyclicity — measured, then ruled out

Stage 43 ranked rungs 2/3 first and named the missing tool: after counts (killed by
`no_monotone_counting_measure`) and positional measures (τ, which rises on S with heavy arguments),
the third category was to be **finite-state invariants** — what settled C1(a). I searched before
building.

**The search** (scratch tooling). Exhaustive over every automaton invariant with ≤ 3 states:
`φ(leaf)` per combinator, `φ(app a b) = f(φ a, φ b)`, `f` **monotone** in each argument,
`φ(reduct) ≤ φ(redex)` for all reachable argument states. Searching linear orders is free — an
invariant non-increasing in a partial order is non-increasing in every linear extension.

```
{S,B} 3 states: 608 monotone non-increasing, 154 with a strictly dropping step
{S,C} 3 states: 499                          121
```

The first run omitted monotonicity and reported hundreds that were not invariants at all — without
it the rule inequality does not survive being placed in a context.

They exist, and they are **not** all facts the tree already has. I guessed they would factor
through "is B-free" and "spine capped at two"; only **58 of 154** do.

**And it does not matter, because the ceiling is now a theorem.**

| | |
|---|---|
| `RS.no_decreasing_measure_of_infinite` | a strictly-decreasing measure proves **termination**, so no system with an infinite reduction has one — and C1(a) supplies that for anything containing `S` |
| `RS.no_return_of_strict_drop` | what a non-increasing measure *does* buy: nothing climbs back, so its strict steps cannot lie on a cycle |
| `RS.const_on_cycle` | equivalently: constant on cycles |
| `RS.PureS_hasInfinite` | C1(a) transported to the K-free subtype the ladder's refutations quantify over |
| `no_decreasing_measure_pureS` | hence **C2's three-level squeeze was forced, not chosen** |

A bounded invariant **partitions** the cycle space; it cannot **empty** it. Finite-state invariants
can therefore add constraints of the same kind as `sbCycle_needs_heavy_S` indefinitely and never
close a rung. Acyclicity must come from the unbounded well-founded level — and both candidates
there are shut.

**The ranking error.** I treated "tree automata" as one tool; the literature has two, doing
opposite jobs. Endrullis–Zantema certify **non-**termination, where a bounded certificate is fine
because one is *exhibiting* an infinite path rather than ruling one out — which is why Stage 43
transferred so cleanly. The termination direction (Geser–Hofbauer–Waldmann–Zantema 2007;
match-bounds) draws well-foundedness from a **height annotation** bounded over the reachable set:
a different mechanism, and a much larger build. Rungs 2/3 need the second, and it is not a
corollary of the first.

### Stage 45: the adequacy blocker has a mechanism (Goal 2)

Goal 2's remaining gap is a `Simulation` from a known-universal machine into SK, and its hard
obligation is `bwd`. Stage 13 left it with two routes dead and a third named but untried:

| route | status |
|---|---|
| abstraction up to `Joinable` | too **coarse** — `RS.joinable_abs_not_functional` |
| constrain the encoding so duplication only hits normal forms | refuted by Stage 13: transient duplicates are unavoidable in SK, and occurrence-counting does not help |
| *"read only the live spine, ignore subterms destined for a K-discard"* | **untried** |

The third has a small mechanism. A doomed subterm is doomed because some `K` will discard it — so
**contract the K-redexes first and read the result.** A doomed copy `(K a) u` collapses to `a` no
matter what `u` drifted into, so drift becomes **invisible** rather than prevented or tolerated.
`leafCount` is enough fuel, since each K-contraction discards both the `K` and an argument.

```
naiveAbs desync' = none      -- Stage 10's failure: drift lost the count
absK     desync' = some 0    -- restored
absK (Itower n)  = some n    -- still inverts the encoder, which is habs
stutter-or-advance: 0 failures over EVERY SK term up to 7 leaves (20386 terms, K included)
non-vacuous:       absK is defined on 813 of the 16896 seven-leaf terms
```

The test enumerates **all** SK terms rather than the reachable ones, because
`RS.bwd_of_abstraction` quantifies `hstep` over every pair of host terms.

`kStepOnce`/`kNorm`/`absK` ship as **unverified census tooling** and say so. Three attempts at
certifying soundness and the `leafCount` bound ran into the overlapping-pattern equation lemmas and
were abandoned per the three-attempt rule. Guards verified to bite by negative control.

**Not settled, and both are real.** *The general proof:* a K-step leaves the K-normal form alone
(modulo confluence of K-reduction, unproved here), but an S-step creates and destroys K-redexes, so
`absK` tracking one is exactly what needs an argument — agreement over 20386 terms is evidence, not
a theorem. *The source system:* the countdown is a genuine multi-step machine but is not universal,
so piece (v), the tag-step driver, is still unwritten. What changed is that its hardest obligation
now has a mechanism instead of two dead ends.

### Stage 46: confluence of K-reduction, and unique K-normal forms

Stage 45's mechanism reads a host term only after its doomed subterms are discarded, which makes
*"the K-normal form of `t`"* load-bearing — and the abstraction is well defined only if that phrase
denotes. This is the lemma Stage 45's ranking named.

Architecture mirrors `Confluence.lean` restricted to the K rule, because that file already
establishes the pattern in this development: `KStep`/`KSteps`, parallel `KPar` in between, complete
development `kdev`, Takahashi's triangle, then diamond → strip → confluence. The K-only version is
**strictly simpler** — no `S_red` case anywhere, and `kdev` has one redex arm instead of two.

| | |
|---|---|
| `KStep` / `KSteps` | the K rule and congruence, S-redexes deliberately excluded — contracting one is what *advances* an encoded machine |
| `KStep.toStep` | everything here sits inside the ambient SK system |
| `KPar`, `kdev`, `KPar.triangle` | Takahashi |
| `kconfluence` | **K-reduction is confluent** |
| `knf_unique` | **"the" K-normal form is well defined** |
| `IsKNF`, `IsKNF.unique` | the relational form, which is what `RS.bwd_of_abstraction_rel` needs |
| `IsKNF.of_kstep` | **a K-step does not move the K-normal form** |

That last one is exactly the **K-step case** of Stage 45's stutter-or-advance obligation, and it
needs no case analysis on the encoding: a host step that merely discards a doomed subterm leaves the
abstraction alone. Half the crux, certified.

Anchored against vacuity: `S` and `I` are K-normal — the second matters, since an S-redex being
K-normal is what keeps the machine's own steps out of the abstraction's reach — and `K S S` has
K-normal form `S`.

Deliberately **not** claimed: nothing here concerns the fuel-based `kNorm` in `AdequacyProbe.lean`,
which remains unverified census tooling. These are results about the *relation*.

Axioms: `[propext]` or none.

### Stage 47: adequacy reduced to one case, and the cheap route to it refuted

Assembling Stages 45/46 for the probe's own test machine. The abstraction is relational — `b` stands
for countdown state `n` when `b`'s **K-normal form** is `Itower n`.

**Discharged:**

| | |
|---|---|
| `Step.kOrS` | every SK step is a K-step or an S-step — the split is a theorem, not an assumption |
| `kNormalForm_Itower` | `habs`: the encoding is K-normal, so the abstraction reads it unchanged. Rests on `kNormalForm_I` — if the abstraction could K-reduce an `I` layer it would **advance the machine while claiming to observe it** |
| `Itower_injective` | via `leafCount (Itower n) = 3n + 1` |
| `absKNF_enc` / `absKNF_functional` | `habs` and `hfun`. `hfun` is the obligation that killed the joinability abstraction; reading the K-normal form passes it |
| `itower_fwd` | `fwd`: one countdown step is two host steps |

So of `bwd_of_abstraction_rel`'s three obligations, two are done and `hstep` splits by `Step.kOrS`:

- **K-step: done** via `IsKNF.of_kstep`, with nothing encoding-specific in it. The case Stage 45's
  mechanism existed for — now a theorem rather than 20386 measurements.
- **S-step: open**, and it is the half genuinely about the machine.

**The cheap route to it is refuted.** The tempting one-layer statement

```
SStep b b' → SStep (kdev b) (kdev b') ∨ kdev b = kdev b'
```

is **false** — `naive_kdev_commutation_fails`, on `S K S S`. When the fired redex is `S K g x` its
reduct `(K x)(g x)` is *itself* a K-redex, so `kdev` fires that too and lands further along than one
S-step from `kdev b` can reach. The true shape is a **commutation square** — S-step *then*
K-reduction — which is worth knowing before the next attempt spends a stage on the equation.

Two narrowings recorded but **not** proved: `Itower n`'s only redexes are its `I` layers' S-redexes,
so the square's right side is constrained; and an S-step in a doomed subterm cannot move the
K-normal form at all, while K-reduction never duplicates, so a live S-redex has exactly one
downstream image.

### Stage 48: adequacy CLEARED — a `Simulation` of a multi-step machine inside SK

The blocker Stage 8 flagged as *the piece that could fail in kind rather than in volume* is closed.

| | |
|---|---|
| `sk_local_square` | an S-step and a K-step out of the same term close up |
| `sk_square` | ...lifted to whole K-reductions |
| `itower_sStep` | an S-step out of the encoding advances it by **exactly one** |
| `naiveAbs_Itower` | `dec_enc` |
| `countdown_hstep` | **`hstep`, complete**, by `Step.kOrS` |
| **`countdownInSK`** | **`Simulation RS.Countdown RS.SK`** |

Both weakenings in the square turned out to be **forced**, and by different cases: *zero* S-steps on
the K-side when the S-redex sits in the argument a `K` discards, and *two* K-steps on the S-side when
the S-step duplicated a K-redex. Stage 47 was right that the equation is unavailable; the square
replaced it.

The S-step case closes because an S-step out of `Itower n` is completely determined — its only
redexes are the `I` layers, and firing one leaves `(K u)(K u)`, which K-collapses to `u`. So the
square's S-side output is `Itower n` itself (stutter) or one layer further along (advance).

**The full arc:** Stage 10 found the failure (duplicated arguments drift). Stage 13 refuted the first
two fixes — *constrain the encoding* is impossible, since transient duplicates are unavoidable in SK,
and *abstract up to joinability* is too coarse (`joinable_abs_not_functional`). Stage 45 found the
third: read the **K-normal form**, so drift is *invisible* rather than prevented or tolerated. Stage
46 made that denote. Stages 47–48 proved it.

`sk_local_square` and `sk_square` need **no axioms at all**.

**The limit, stated plainly.** The countdown is **not** universal, so this discharges the *mechanism*
criterion (a) was blocked on — not criterion (a). A tag-step driver, spec piece (v), is still
unwritten. What changed is that its hardest obligation is now a solved problem with a worked example
rather than a research risk.

### Stage 49: what the K-normal-form abstraction actually demands — a correction to Stage 48

Stage 48's ranking said piece (v) could follow the countdown's pattern *"provided the driver keeps its
data K-normal"*. That is too optimistic, and the tree already contained the theorem that says so.

`knf_abstraction_forces_encodings` — `RS.abstraction_tracks_rel` forces the abstraction to be defined
at **every reachable host term**, not just at encodings. So if the K-normal-form abstraction
discharges `hstep`, then every term reachable from an encoded state K-normalises to an encoding, of a
source state reachable from the original. **The constraint is on intermediates, not on data.**
(Axiom-free.)

Verified on the countdown, and the measurement shows how strong the property is:

```
183 terms reachable from Itower 3
every one K-normalises to an encoding
and to nothing but the four states reachable from 3 — leaf counts 10, 7, 4, 1 = 3n+1
```

The whole reachable set collapses onto the encodings.

**Why this changes the remaining work.** The countdown's driver does its entire step in **one** S-step
followed by K-reduction, which is exactly why every intermediate K-normalises to the after-state. A
tag-step driver must inspect a symbol and dispatch, and each of those S-steps produces an intermediate
that must *also* K-normalise to an encoding — before-state for the early ones, after-state for the
later ones, **flipping exactly once**. Not obviously satisfiable; not obviously unsatisfiable either,
since combinator programming can hide work inside K-discards. What is clear is that it is the thing to
**prototype** before writing a driver — the lesson Stage 8 learned about piece (vi), arriving one piece
later.

**Two honest consequences:**

- *"Adequacy has a template"* is right about the machinery and wrong if read as *"the rest is
  construction"*. The template comes with a side condition the countdown satisfies for a reason the
  countdown alone explains.
- A driver could use a **different** abstraction. `RS.bwd_of_abstraction_rel` takes any relation, so
  this says what the K-normal-form one costs — not that it is the only option.

### Stage 50: prototyping the intermediate condition — dispatch passes, recursion does not

Stage 49 said to prototype the K-normal-form abstraction's demand before writing a driver. The
diagnostic is a **ratio**: along one source step's trajectory the abstraction tolerates at most **two**
distinct K-normal forms — before-state and after-state — so a construct producing more than that per
step cannot be tracked.

```
dispatch, true branch    K (S S) (K K)      reachable   2    K-normal forms   1
dispatch, false branch   S K (S S) (K K)    reachable   3    K-normal forms   2
countdown                Itower 3           reachable 183    K-normal forms   4
self-application         omegaSK            reachable 107    K-normal forms  17
```

**Dispatch passes, and exactly.** `S K a b` shows precisely two K-normal forms — itself and the
selected branch — because selecting is one S-step whose reduct is a K-redex, so it commits immediately
and the doomed branch vanishes with it. That is the flip-once behaviour the abstraction wants, arising
natively from the idiom. Dispatch was the part I expected to fight; it comes for free.

**Self-application does not.** `omegaSK`'s reachable set is *smaller* than the countdown's and its
K-normal forms are four times as many, sprawling into nested `S K K (…)` shapes instead of collapsing.

So the blocker for piece (v) is **recursion, not dispatch** — corroborating with numbers what Stages 11
and 13 flagged in prose about the pending recursive call.

**Honest limit.** `omegaSK` is not a driver and has no source machine, so seventeen K-normal forms is
not a refutation: a real driver's seventeen could all be encodings of reachable source states, since
the abstraction may stutter across many host terms. What the ratio shows is a **trend** in the wrong
direction — the countdown's set collapses as the closure grows, `omegaSK`'s does not.

Two routes for piece (v), and this stage says which is which:

- keep this abstraction and find a recursion scheme that **commits each unfolding through a K-discard**
  — a real design constraint, not obviously achievable;
- or use a different abstraction. `RS.bwd_of_abstraction_rel` takes an arbitrary relation, so the
  countdown's choice is not binding.

### Stage 51: committing steps cannot compute; and a conflation corrected

Stage 50 ranked *"find a recursion scheme that commits each unfolding through a K-discard"* first. That
phrasing is **impossible**, and the reason is two lines of injectivity.

| | |
|---|---|
| `committing_S_red_iff` | an S-step's reduct is a K-redex **only** when the first argument is literally `K` |
| `committing_S_red_projects` | and then `S K g x` reduces to `x`, discarding `g` — and the duplicate the S-step made sits *inside* that discarded argument, so it does no work either |

So committing steps cannot compute, and no driver can be built from them alone. What survives is the
weaker demand: **non-committing** S-steps whose intermediates K-normalise to encodings by some other
route.

**A conflation corrected.** Stage 50 treated "recursion" and "non-termination" as the same thing and
tested `omegaSK`. They are not — **the countdown terminates.** Its 183 reachable terms come from the many
orders its `I` layers may fire in, not from unbounded computation. What a driver needs is
**self-reproduction** — the driver reappearing alongside advanced data — with each segment finite.

And collapse is not rare: self-applications `A A` with `|A| ≤ 5` yielded four that collapse, the best at
**47 reachable / 3 K-normal forms** — and it terminates in four steps. Collapse coexists with bounded
work.

**Why the searches could not settle it** — worth more than the searches. Both failures were about
**controls**:

- the all-terms sweep is affordable to six leaves; its positive control `Itower 3` has **ten**. So "no
  collapsing term up to six leaves" says nothing — and collapsing terms do turn up at ten. Caught by
  running the control at the search's own setting before believing the zero.
- the self-reproduction sweep used `onCycle?`, which is leftmost-outermost — and **Stage 21 proved an LO
  hunt is blind to cycles that exist in the relation**. `onCycle? omegaSK 40` returns `false` even though
  `omega_to_M`/`M_to_omega` are theorems putting it on a cycle. The probe was blind to its own control,
  and the smallest cycle is fourteen leaves, beyond exhaustive reach anyway.

The transferable lesson is Stage 41's, which I failed to apply: **when a probe has a parameter, the
finding is about the parameter — and a probe with a known blind spot must be run against a control that
exercises it.** I used a detector this tree had already proved unreliable for exactly this purpose. Both
facts are now guards.

### Stage 52: the diagnostic needs a source machine — correcting Stage 50

Stage 50 concluded *"dispatch passes, recursion does not"* from K-normal-form counts. **Half of that was
an unfounded inference**, and trying to construct Stage 51's self-reproducing prototype is what exposed it.

The diagnostic says: along one **source** step the abstraction tolerates at most two K-normal forms.
Applying it requires knowing how many source steps a host trajectory covers — and `omegaSK` **encodes
nothing**, so its seventeen K-normal forms cannot be compared to anything. Seventeen is fine for a machine
with seventeen reachable states.

- Stage 50's **dispatch** verdict stands: `S K a b` selects between two branches, the source is a two-state
  selection, and two K-normal forms is exactly right.
- Stage 50's **recursion** verdict does not follow from its measurement.

What the numbers do show is a difference in *kind* — suggestive, not decisive, and now guarded:

```
countdown   K-normal form leaf counts shrink monotonically:  10, 7, 4, 1
omegaSK     they oscillate and revisit:  14, 20, 17, 17, 26, 23, 23, 20, 20, 32, …
```

The first is the signature of a source that only moves forward; the second would force a source cycle.
Neither refutes anything, because neither term encodes anything.

**The methodological finding, which is the real output.** *"Prototype the obligation before building the
artifact"* has been the winning habit for six stages. This is the first time it does not apply, and the
precondition is now explicit: **the diagnostic must be interpretable without the artifact.** Here it is
not — "how many K-normal forms is too many" is a question about the source machine. Route one can only be
tested by building a driver, which is the work the prototype was meant to de-risk.

So the pivot is **route two**, which Stage 49 flagged and nothing since has touched:
`RS.bwd_of_abstraction_rel` takes an **arbitrary** relation, and the trajectory relation — *"`b` lies on
the host segment for source state `w`"* — can be designed and checked without first building the driver.

### Stage 53: route two — the trajectory relation survives `hfun`

Stage 52 pivoted here because route two can be designed and checked *before* any driver exists. It can, and
the two obligations that matter are now proved for the countdown.

`OnSegment enc b w` — *`b` is reachable from `enc w`, and not yet from the encoding of any successor of
`w`.*

| | |
|---|---|
| `onSegment_enc` | **`habs`** |
| `onSegment_functional` | **`hfun`** — the obligation that killed joinability |
| `itower_steps_le` | reachability between encodings recovers the source order, via the Stage 48 `Simulation`'s own `bwd` |

`hfun` is the one that mattered: it killed joinability (`RS.joinable_abs_not_functional`) and it is what any
coarse relation must survive. The trajectory relation survives, and the **"not yet past `w`"** clause is
precisely what makes it — bare reachability supplies `a ≤ a'`, the clause supplies `a' ≤ a`. Plain
reachability in *either* direction fails immediately, since the countdown's encodings are linearly ordered
by reachability.

**`hstep` remains**, and unwinding it gives a condition of a completely different character from route one's:

> no single host step may reach past **two** source states — i.e. consecutive encodings are at least two
> host steps apart.

For the countdown that is exactly true (`Itower (n+1)` reaches `Itower n` in two steps), and for a driver it
is a **design property one can arrange and check**, not a structural coincidence to hope for.

**Why this is the promising route.** The trajectory relation says nothing about the *shape* of intermediates,
only about reachability. So Stage 49's constraint — every intermediate must K-normalise to an encoding —
**does not apply to it at all.** That constraint is what made route one look hard and left Stages 50–52
unable to test it.

**The cost**, stated so it is not discovered later: the relation quantifies over reachability, so it is not a
computation. Fine for `bwd`, which takes an arbitrary relation — but a `Simulation` also needs a decoder
**function**, and the trajectory relation supplies none. The countdown got its decoder from `naiveAbs`
independently; a driver must do the same. **Decode syntactically, track relationally** — two obligations, and
route two discharges only the second.

### Stage 54: adequacy may advance by a path — the restriction that broke route two

Measured `hstep` for the trajectory relation **before** attempting the proof.

```
single-step advance:   36 failures out of the 183 terms reachable from Itower 3
path advance:           0
```

Stable at closure bounds 26, 30 and 36 with identical saturated closures — so the 36 is real, not a bound
artefact.

**The diagnosis is one example**, kept as a guard so the next attempt does not rediscover it.
`skipWitness = K (Itower 1) (K (Itower 2))` sits on segment 3 and is *itself a K-redex* whose contraction is
`Itower 1`. One host step, two source states — **segment 2 skipped.** Nothing to do with the spacing
condition hypothesised in Stage 53: the cause is that a K-step can **discard a pending computation and
arrive early.**

So the trajectory relation was never the problem — `bwd_of_abstraction_rel`'s single-step restriction was.
The tracking proof never needed it (it composes paths either way), so `trans` instead of `tail` removes it:

| | |
|---|---|
| `RS.abstraction_tracks_path` | tracking with multi-step advance |
| `RS.bwd_of_abstraction_path` | adequacy from a relation that may advance by a path |
| `RS.bwd_of_abstraction_path_generalises` | the single-step form is the special case |

All three **axiom-free**.

**Note the symmetry.** The K rule's erasure is what makes the K-normal-form abstraction well behaved —
drift inside discarded arguments becomes invisible — and it is the *very same* erasure that makes the
trajectory relation skip states. One mechanism, helping one abstraction and hurting the other.

Route two's obligation is now stated in the form the generalised interface asks for
(`OnSegmentHStepPath`), measured clean over one machine at one size, and unproved.

### Stage 55: route two reduces to one fact — strong normalisation of the encoding

Attempting `OnSegmentHStepPath` turned out not to need a case analysis on the step at all.

| | |
|---|---|
| `countdown_steps_of_le` | `m ≤ w` gives a source path |
| `onSegmentHStepPath_of_least` | given a **least** segment index, `hstep` is four lines |

The stutter case is *subsumed* rather than handled: if the least index happens to be `w`, the "advance" is
the empty path. The proof also never uses the **"not yet past `w`"** clause of its hypothesis — only the
reachability half — which says that clause earns its keep in `hfun` and nowhere else.

**What `hleast` needs.** Extracting a least element of `{m | Itower m ⟶* b}` needs that predicate to be
**decidable**. The set is non-empty (it contains `w`) and bounded, so decidability is the only missing
ingredient — and this development refuses `Classical.choice`.

Reachability from `Itower m` is decidable if its reachable set is finite, which follows from strong
normalisation (finitely branching + terminating ⟹ finite reachable set). So route two reduces to:

> **`Itower m` is strongly normalising.**

And that is not available here. C5 (`conservation`) gives WN ⇒ SN — but only for **K-free** terms, and
`Itower` is built from `I = S K K`. With `K` in play the implication is false in general: `K S omegaSK` has
a normal form *and* an infinite reduction. **So the one theorem in this tree that would supply SN is blocked
from reaching the countdown's own encoding** — by exactly the erasure Stage 54 showed cuts both ways.

That is a sharper statement of where piece (v) stands than "route two looks promising": it is reduced to a
single standard fact about one family of terms.

### Stage 56: the reachable set of `Itower m` has bounded size — `3·2^m − 2`, tight

Stage 55 reduced route two to strong normalisation of the encoding and found C5 blocked from supplying it
(C5 needs K-freeness; `Itower` is built from `I = S K K`). **Finite size is weaker, enough, and provable
directly.**

Measured first: the largest reduct of `Itower m` has **1, 4, 10, 22** leaves for m = 0…3 — which is
`3·2^m − 2`. The proved bound is exactly that, and the `half` case attains it.

| | |
|---|---|
| `Tower` | states of an m-layer tower: intact, half-consumed, collapsed. **The two copies of a half-consumed layer may drift independently** — the Stage 10 phenomenon, finally given a type, and what makes the family closed under reduction |
| `tower_Itower` | the encoding is one |
| `Tower.of_step` / `of_steps` | closed under reduction. An intact layer's only step is its own root redex, because `I` is a full-SK normal form |
| `Tower.leafCount_bound` | `leafCount t + 2 ≤ 3 · 2^m` |
| `itower_reduct_bound` | hence every reduct of the encoding is small |

No measure works for all of SK — `S` duplicates, so growth is unbounded — so the proof needs the reachable
set *characterised*, and three layer states suffice.

**What it gives.** The reachable set is finite: it sits inside the SK terms of at most `3·2^m − 2` leaves.
That is Stage 55's missing ingredient, obtained *without* strong normalisation.

**What it does not.** Turning "finite reachable set" into "decidable reachability" needs a **certified finite
universe of bounded-size SK terms** — and this tree's universe, `smallTerms`, is built from `enumAt`, which
enumerates **K-free** terms only. Goal 3's decidability machinery is K-free by construction, for the good
reason that it was built for pure S.

The chain now reads:

> route two's `hstep` ⟸ `hleast` ⟸ decidable reachability from `Itower m` ⟸ **a K-inclusive bounded
> enumeration** + the size bound above.

The last item is the only gap, it is **infrastructure rather than research**, and `skTerms`
(`AdequacyProbe.lean`) is already the uncertified version of exactly it.

### Stage 57: a certified finite universe of SK terms

Stage 56 left route two's chain needing exactly this. The reachable set of the countdown's encoding is known
finite (`itower_reduct_bound`, `3·2^m − 2`), but *finite* only becomes *decidable* against a certified
enumeration of the bounded universe — and this tree's universe, `smallTerms`, is K-free because `enumAt` is.

| | |
|---|---|
| `skEnum` / `skEnumAt` | SK terms with exactly `n` leaves, budget-indexed for structural recursion |
| `skEnum_sound` | nothing spurious |
| `skEnum_complete` | every SK term appears at its own leaf count — **no `KFree` hypothesis**, the whole difference from `enum_complete` |
| `mem_skEnumAt_iff` | the characterisation |
| `skSmallTerms`, `mem_skSmallTerms`, `skSmallTerms_sound` | the finite universe up to a size bound |

This is `Completeness.lean`'s enumerator with **one line changed** — the leaf case lists `K` as well as `S` —
and the K-freeness clause dropped from soundness. Everything else is the same argument, which is the point:
**the restriction was never structural, only inherited from what the census needed.** Goal 3's decidability
layer can now be widened past pure S whenever something wants it.

Counts guarded: `Catalan(n−1) · 2^n` = 2, 4, 16, 80, 448, 2688. And the reason the file exists is guarded
too — `I = S K K` has three leaves, sits in `skEnumAt 3`, and does **not** sit in `enumAt 3`.

### Stage 58: route two's chain closes — a second, independent adequacy proof

Stage 56 bounded the region, Stage 57 certified the universe, and the saturation argument shed its
K-freeness. That was everything `hleast` waited on.

| | |
|---|---|
| `skDeficit`, `skBoundedClosure_isSome` | `Decidability.lean`'s saturation argument with the `KFree` hypotheses **gone** — they existed only to place a frontier element in `smallTerms`, and `mem_skSmallTerms` wants a size bound and nothing else |
| `mem_of_saturated_region` | here the `KFree` hypothesis **was** load-bearing (it bounds an *intermediate* by leaf-count monotonicity, and with `K` present leaf count rises and falls). Replaced by what is actually needed: a bound on the whole **region**, which travels along the path because a reduct of a reduct is a reduct |
| `reachableWithin_correct` | **bounded-region reachability is decidable for full SK** |
| `exists_least` | least witness for a decidable predicate on `Nat`, by hand — `Nat.find` is Mathlib's, not core's |
| `hleast_itower` | the step that needed `Classical.choice` in Stage 55, now constructive |
| **`onSegmentHStepPath_countdown`** | **route two's `hstep`, proved** |
| **`countdownInSK'`** | a second `Simulation`, sharing nothing with Stage 48's but the encoding |

**Two abstractions, two independent proofs of the same `bwd`.** Stage 48 went through K-normal forms and a
commutation square; this goes through trajectory segments and a path-advancing interface.

Goal 3's decidability layer was pure-S-only in **five** places: `enumAt`, `smallTerms`, `deficit`,
`boundedClosure_isSome`, `mem_of_saturated`. Four of the five restrictions were **inherited rather than
structural** and are now lifted; the fifth was real, and got replaced by the right hypothesis.

Decidability of bounded-region SK reachability is not in tension with anything: SK reachability is
undecidable precisely because the region cannot be bounded in advance.

### Stage 59: a `TagSystem` hosted in SK, end to end

Before building a driver for a universal tag system, run the pipeline on the simplest genuine one and find
out whether the plumbing composes.

**The choice of system is the trick.** Deletion number `m = 1`, one symbol, rule appending nothing: words are
determined by their length, and the system halts exactly when empty. That **is** `RS.Countdown`, with
`List.length` as the isomorphism.

| | |
|---|---|
| `unaryTag` | the `TagSystem` |
| `unaryTagInCountdown` | the isomorphism, as a `Simulation` |
| `unaryTagInSK` | composed with Stage 48's `countdownInSK` |
| `unaryTagInSK'` | and with Stage 58's `countdownInSK'`, so the tag system inherits **both** independent adequacy proofs — composition does not care which `bwd` it is handed |
| `universalReach_unaryTag_SK` | |

**Settled:** the pipeline composes. `Simulation.comp` was written in Stage 8 and never used on anything but
toys; it now carries a `TagSystem` into SK through two layers with **no new SK-side work at all**.

**Not settled, and it is the whole of criterion (a):** `unaryTag` is **not universal**. Deletion number one
with an empty rule cannot compute — it is a countdown wearing a tag system's clothes, which is exactly why
the composition was free. A universal tag system (Cocke–Minsky: `m = 2` over a finite alphabet) needs the
driver to **inspect** a symbol and **append** its rule, and neither happens here.

What it does buy: the shape is fixed. Encode the word, simulate one deletion per source step, reuse the
countdown's adequacy template — the driver's extra work being symbol dispatch (Stage 50 measured this
compatible with the K-normal-form abstraction) and the rule append (untested).

### Stage 60: the rule append is not a component — it is a constant

Stage 59 ranked *"test the rule append"* first, calling it the last unmeasured piece of a driver. **The
measurement says it is not a piece at all.**

Encode a word as its **right fold**: `[x₁…xₙ]` is `λc.λn. c x₁ (c x₂ (… (c xₙ n)))`. Then appending at the
*end* is substituting for `n`, which is a fixed wrapper:

```
APPEND = λL.λy.λc.λn. L c (c y n)
```

No recursion, no traversal, no dependence on the list. Deletion at the *front* is equally cheap for a fold —
which is why this encoding suits tag systems: they consume at one end and produce at the other.

Compiled by the tree's own bracket abstraction and guarded: `APPEND` is **414 leaves** from the naive
algorithm (no occurs check; an optimised abstraction would be far smaller) and **the same 414 whatever it is
applied to**. Appending agrees with direct encoding on four checks, using **two different observers** `(c, n)`
so the agreement is not by collapse — `(K, S)` keeps only the head, `(I, K)` keeps the structure. Guards
verified to bite by negative control, since the build finished in 1.3 s and that felt too fast.

**What this does to the remaining work.** Stage 59's premise was wrong in the useful direction. With a fold
encoding, *both* halves of a tag step are fixed combinators, so a driver needs **no recursion for its list
operations at all**.

What it still needs recursion for is **self-reproduction**: `enc w` must reduce to `enc w'`, the encoding
contains the driver, so the driver must rebuild itself. That is self-application — exactly what Stages 50–52
isolated and could not settle without building the thing.

Piece (v) now has **one** unresolved ingredient rather than three:

| ingredient | status |
|---|---|
| symbol dispatch | measured compatible (Stage 50) |
| rule append | **constant** (here) |
| self-reproduction | **open** |

### Stage 61: self-reproduction, without a fixpoint combinator

Stage 60 left exactly one ingredient of piece (v) open. I had been assuming it meant a fixpoint combinator and
the sprawl Stage 50 measured. **It does not.**

```
W = λx.λd. x x (F d)        and then        W W d  ⟶*  W W (F d)
```

for an **arbitrary** step function `F`. The data advances, the driver reappears, and nothing recurses — the
self-application is a single `S`-redex, not an unfolding.

| | |
|---|---|
| `selfRepW` / `selfRep` | bracket-abstracted **by hand**: `λd. x x (F d)` is `S (K (x x)) F`, and abstracting `x` gives `S (S (K S) (S (K K) (S I I))) (K F)` |
| `selfRepW_unfold` | the self-application exposes `S (K (W W)) F` |
| **`selfRep_advances`** | **`W W d ⟶* W W (F d)`** |

Both theorems need **no axioms at all** — explicit reduction chains, nothing but congruence and the two rules.

**Size: `15 + |F|` leaves**, so the wrapper costs fifteen leaves regardless of what it drives. Contrast the
**414** leaves naive bracket abstraction produced for `APPEND` in Stage 60: doing this one by hand was worth
it, and the hand version is also what made the proof a short explicit chain rather than a normalisation.

**Piece (v)'s three ingredients are now all settled:**

| ingredient | |
|---|---|
| symbol dispatch | measured compatible (Stage 50) |
| rule append | a constant (Stage 60) |
| **self-reproduction** | **proved here**, and cheaper than expected |

Stage 50's measurement of `omegaSK` is not contradicted: `omegaSK` is self-application *without* a step
function, so it has nothing to advance and no reason for its K-normal forms to collapse. A driver's
self-application carries `F`, and `F` is where the encoding's discipline lives.

What remains is assembling the step function itself — head extraction, dispatch, append, and the `m = 2`
double deletion — from parts that are individually understood.

### Stage 62: the occurs check, added when it finally paid

Assembling the tag step needs `head`, `tail`, `cons`, `nil` and pairs on fold-encoded words. All are fixed
combinators — the traversal in `tail` is performed **by the data's own fold**, not by driver recursion.

Compiled with the tree's naive `bracket` they are **unusable**: `TAIL` came out at **14,100 leaves** and
`normalize` **aborted** on it (SIGABRT, not a timeout). That is the concrete cost of a decision
`Bracket.lean` documents honestly — *"no occurs-check optimization… for calibration the proofs win (YAGNI)."*
Right for calibration, fatal for a driver.

| | |
|---|---|
| `TermV.subst_of_not_occurs` | `subst` is the identity when the variable is absent |
| `TermV.bracketOpt` | bracket abstraction **with** the occurs check |
| `TermV.bracketOpt_beta` | same beta property as `bracket`; the extra branch needs the lemma above |
| `NILf CONSf HEADf PAIRf FSTf SNDf TAILf` | the toolkit, recompiled |

```
CONS      414 →  66
TAILSTEP 4593 → 139
TAIL    14100 → 192      a 73× reduction
```

The difference between a term the evaluator aborts on and one it handles in a third of a second. The
optimisation is negligible on toys (15 vs 9 leaves for a three-abstraction constant function) and decisive on
real code, because it **compounds with nesting**.

Verified, not merely measured: `head [S,K] = S`, and `tail [S,K]` agrees with `[K]` under **two different
observers**, so the agreement is not by collapse.

**Where the driver stands.** Every component now exists and runs — `head`/`tail` here, `APPEND` (Stage 60),
dispatch free (Stage 50), self-reproduction (Stage 61). What remains is writing the `m = 2` step function as
one term and proving `fwd`: assembly rather than design, and a long proof, because `fwd` must be a reduction
chain over a term in the hundreds of leaves.

### Stage 63: the m = 2 tag step function, assembled and validated

A genuine **two-symbol, deletion-number-two** tag system: `a ↦ [b]`, `b ↦ [a,b]`. Every piece is
constant-size, including the rule append — concatenating two folds is `λL M c n. L c (M c n)`, cheaper than
Stage 60's single-element append and it handles rules of any length.

| | |
|---|---|
| `symA` / `symB` | symbols as booleans, so dispatch is application (Stage 50) |
| `CONCATf` | 68 leaves |
| `RULEf` | 218 leaves, the two-way dispatch |
| **`STEPf`** | **696 leaves** — `λL. CONCAT (TAIL (TAIL L)) (RULE (HEAD L))` |
| `tagFwd_of_step` | **`fwd` follows from step-correctness alone**, since the driver half is already proved for any `F` by `selfRep_advances` |

Validated on four steps of the system, each under **two observers** so agreement cannot be by collapse, plus
a negative control that must and does fail.

**A correction to Stage 62's outlook.** I said proving `fwd` would be *"a reduction chain over a term in the
hundreds of leaves"* and called it a proof-engineering problem. Assembling the thing shows a better route
that was available all along.

`tagFwd_of_step` reduces `fwd` to `STEPf (mkWord w) ⟶* mkWord w'`, and that does **not** need chasing the
compiled 696-leaf term. `TermV.bracketOpt_beta` says an abstraction applied to an argument reduces to the
substituted body, so the compiled pieces can be reasoned about at the **lambda level** and composed:

```
HEADf   (mkWord (x :: xs))       ⟶*  x
TAILf   (mkWord (x :: xs))       ⟶*  mkWord xs
CONCATf (mkWord u) (mkWord v)    ⟶*  mkWord (u ++ v)
        plus the two-case dispatch
```

Each is an induction over a list, not a walk through a large term. The remaining work is four compositional
lemmas and their assembly — real work, but ordinary.

### Stage 64: the four lemmas, step-correctness, and `fwd` — and one of the four was false

**`fwd` for a genuine two-symbol, m = 2 tag system is PROVED** (`tagAB_fwd`, `tagAB_fwd_SK`): for every
step `w → w'` of the system `a ↦ [b]`, `b ↦ [a,b]`, the encoded word actually reduces —
`selfRep STEPc (encWord w) ⟶* selfRep STEPc (encWord w')`, genuine SK reduction, axiom footprint
`[propext, Quot.sound]`. This is the forward half of piece (v), end to end, on a machine that is not a
countdown in disguise.

| | |
|---|---|
| `bracketOpt_subst_ofTerm` | substituting closed data under an optimised abstraction commutes **as an equality** — the naive algorithm's version (Stage 12) held only up to reduction |
| `bracketOpt_beta*_Term` | the β-ladder to arity 4: compiled combinators reasoned about at the lambda level |
| `HEADf_mkWord` | `head (mkWord (x::xs)) ⟶* x` — **no induction at all**: one β and a `K`-firing |
| `TAILf_mkWord` | one list induction (`mkWord_tailPair`: the fold computes `⟨word, tail⟩` cons-built) |
| `CATf_mkWord` | one list induction (`mkWord_fold_cons`) — on the **corrected** concatenation |
| `RULEf_encSym` | dispatch: two firings per symbol |
| **`STEPc_mkWord`** | **step-correctness, literally**: `STEPc (encWord (s::y::rest)) ⟶* encWord (rest ++ ruleAB s)` |
| **`tagAB_fwd`** | their composition with Stage 61's driver |

**The finding: Stage 63's concat lemma was FALSE as stated.** `CONCATf (mkWord u) (mkWord v)` can never
reduce to `mkWord (u ++ v)`. The left side β-reduces to a compiled abstraction whose top spine is `S`
applied to TWO arguments — and no reduction ever fires a top-level redex there again, while a nonempty
`mkWord` has `S` applied to FOUR at its spine. The two are observationally equal, which is exactly what
Stage 63's two-observer guards certified; but SK has no extensionality, and `fwd` needs REACHABILITY. The
fix is the classic cons-directed concatenation `CAT = λL M. L CONS M` (82 leaves — 14 more than `CONCATf`,
the price of carrying `CONSf` as a constant), under which every intermediate stays cons-built. `STEPc`
(710 leaves) is `STEPf` with that one substitution.

The validated-but-wrong combinator is the instructive part: the two-observer discipline, adopted in Stage 50
precisely to avoid vacuous agreement, certifies observational equality — and observational equality is not
the property `fwd` consumes. Validation can only vouch for the equivalence it tests.

New anchors are literal-normal-form guards — `nf (STEPc (encWord w)) = nf (encWord w')` — stronger than
two-observer agreement, available now because the output is reachable rather than merely equal-under-tests.

**What remains for `Simulation (RS.Tag tagAB) RS.SK`:** `dec`/`dec_enc` (mechanical) and `bwd` — adequacy,
the demanding half, as it was for the countdown (Stages 45–48, 49–58). One structural difference to face:
`enc`'s image contains the driver, which duplicates ITSELF at every step, so Stage 11's `normalForm_bracket`
(machine code is safe to duplicate) becomes load-bearing rather than reassuring.

### Stage 65: the decoder, a `PathEncoding` — and `bwd` is FALSE for this encoding

Proceeding to `dec` and `bwd`. The decoder is done, and checking `bwd` produced the stage's real
output: three refutation theorems, one fatal and two that survive any fix to it.

| | |
|---|---|
| `decTag` / `decTag_encTag` | the decoder, syntactic, with `dec_enc` proved — `[propext]` only |
| `encTag_injective` | injectivity, free from `dec_enc` |
| **`tagABPathEncoding`** | **the m = 2 tag system PATH-ENCODES into SK** — the class every refutation is stated over, now inhabited by a genuine inspect-dispatch-append machine |
| **`tagAB_bwd_false`** | **`bwd` is false outright for `encTag`** — not hard: false |
| `onSegment_habs_fails_of_selfLoop` | route two's hidden acyclicity assumption, exposed (axiom-free, any source, any encoder) |
| `tagDriver_knf_hstep_fails` | route one's `hstep`, refuted at the driver's very first host step |
| `isKRedex` / `hasKRedex` / `kNormalForm_of_no_kredex` | K-normality DECIDED — every K-normality obligation on machine code is now `by decide` |

**The central finding.** A tag step is PARTIAL — it requires `m ≤ |w|` — but `STEPc` is TOTAL. On the
stuck word `[b]` (a tag normal form): `tail (tail [b]) = []`, `head [b] = b`, append `[a,b]` — so the
host walks `encTag [b] ⟶* encTag [a,b]` where the source has no step at all (`STEPc_stuck`,
`encTag_outruns`). `bwd` is therefore false, and since the adequacy machinery PROVES `bwd` from its
hypotheses, no abstraction whatsoever can be instantiated for this encoding. The driver must change:
dispatch on "has at least two symbols" (a constant-size fold observer, same idiom as `HEADf`) and
return stuck words unchanged, so they SELF-LOOP in the host. That is a Stage 66 design item.

Stage 63's validation could not have caught this: every test word was long enough to step. Second
stage in a row where the gap between "validated" and "true" was found only by attempting the proof —
Stage 64's version was "a test only vouches for the equivalence it tests"; this stage's is "a test
only vouches for the inputs it exercises."

**The two templates, refuted for reasons that survive the guard fix.** Route two (trajectory
relation): `OnSegment`'s "not yet past `w`" clause is an assumption about the SOURCE — no state may
recur on its own trajectory — and `tagAB` has a fixed point, `[b,a,b] ↦ [b,a,b]` (`tagAB_selfLoop`).
`habs` fails for every encoder before any host behaviour is consulted. The countdown never noticed
the assumption because it only ever counts down. Route one (K-normal form): the first host step out
of ANY encoded state fires the driver's self-application, and its K-normal form `(X W) STEPc d` is a
mid-step term, provably not an encoding (head `≠` driver, one `decide`). Stage 49 predicted route
one's constraint; this is its concrete bite, and it applies to any `selfRep`-driven encoding.

**What remains, correctly targeted now.** Stage 66: the guarded driver, re-proving `fwd` (the four
Stage 64 lemmas are reusable) plus "stuck words self-loop". After that, `bwd` needs a THIRD
abstraction — mid-step-aware and loop-tolerant — and the genuine obstacle is characterising the
driver's reachable set, the analogue of Stage 56's `Tower` for a 1450-leaf machine. Attempting that
on the unguarded driver would have been effort spent proving the unprovable, which is what makes the
refutation-first order this stage followed the right one.

### Stage 66: the guarded driver — the step function learns that tag steps are partial

The repair Stage 65 called for, built and proved in one sitting because every ingredient already
existed. The guard is the same constant-size fold-observer idiom as the rest of the toolkit:
`NONNIL = λL. L (λx a. T) F` reads emptiness off the fold (12 leaves), `HASTWO = NONNIL ∘ TAIL`
shifts it by one (211), and `STEPg = λL. HASTWO L (STEPc L) L` dispatches (936, vs `STEPc`'s 710 —
226 leaves is what respecting partiality costs).

| | |
|---|---|
| `NONNILf_nil` / `NONNILf_cons` | the observer's verdicts — one β each, NO induction |
| `HASTWOf_nil` / `HASTWOf_one` / `HASTWOf_long` | the guard's three verdicts, riding `TAILf_mkWord` |
| **`STEPg_mkWord`** | step-correctness where a tag step exists — guard passes, `STEPc_mkWord` finishes |
| **`STEPg_stuck`** | **stuck words are FIXED, literally**: `F = S K` exposes a `K` that discards the doomed `STEPc L` branch UNREDUCED |
| `tagABg_fwd` / `tagABg_fwd_SK` | `fwd`, re-proved — the Stage 64 lemmas carried over untouched |
| `encTagG_stuck_returns` | Stage 65's falsifier repaired: the stuck-word trajectory returns to its own encoding |
| `decTagG_encTagG` / **`tagABgPathEncoding`** | decoder and `PathEncoding`, retargeted at the guarded driver |

New permanent regression guards include exactly the input class Stage 63's suite missed: a stuck word
normalises to ITSELF, and provably NOT to what the unguarded driver produced.

**What the guard does and does not buy.** `bwd` is now OPEN rather than false — the one known
falsifier is repaired, and the dispatch shape means the driver shell never adopts the doomed branch as
data: on stuck words the `K` discards it whole. NOT bought: a smaller reachable set. The host remains
free to reduce INSIDE the doomed `STEPc L` argument before the dispatch discards it, so the reachable
set still contains the unguarded computation's states — as subterms of doomed positions. The future
abstraction must be blind to them (which is exactly what both Stage 65 refutations, still standing,
already demanded: mid-step-aware, loop-tolerant, doomed-blind). The remaining distance to
`Simulation (RS.Tag tagAB) RS.SK` is unchanged in kind: characterise the guarded driver's reachable
set — Stage 56's `Tower`, for a machine three orders larger.

### Stage 67: the rigidity audit — shipped code is not normal, and its drift is one species

The ranking said to start the reachable-set characterisation with `HEADf`. The audit of that plan's
central prerequisite — code is rigid when duplicated — came first, and it FAILS: Stage 11's
`normalForm_bracket` covered the naive algorithm on pure bodies, and the real toolkit is `bracketOpt`
over bodies embedding APPLIED constants, which ship as K-protected chunks with their redexes live.

| | |
|---|---|
| `*_normal` (11 theorems) | every pure-body compilation IS normal: `NILf CONSf HEADf PAIRf FSTf SNDf TAILSTEPf CATf constTf NONNILf selfRepX` — one line each via `stepOnce_none_normal` |
| `*_not_normal` (6) | everything embedding an applied constant is NOT: `TAILf RULEf HASTWOf STEPc STEPg`, and `selfRepW STEPg` — **the term the driver duplicates every cycle** |
| build-enforced counts | live redex positions compose additively: 1 (TAILf) + 3 (RULEf) → 5 (STEPc) → 6 (STEPg); drift distance 168 LO-steps for STEPg; words carry one live redex PER CONS CELL and quiesce to compact code-forms (2-symbol word: 72 steps, 63 leaves) |

**The accounting is the finding.** Of `STEPg`'s six live positions: three are the rule outputs — but
those are WORDS, and words are non-normal BY DESIGN (`mkWord` is a chain of `CONSf`-applications;
that is what made Stage 64's literal reachability work), so their drift is word drift, owed anyway
for every word in flight. The other three are copies of ONE internal constant, `TAILf`'s accumulator
`PAIRf NILf NILf` — not data, and fixable: ship the compiled pair `λs. s [] []` instead (normal,
β-identical). After that one rebuild, **code drift and data drift collapse into one species**, and
the reachable-set characterisation owes exactly one drift family: the reducts of `mkWord w`.

**The census ceiling, recorded plainly.** `boundedClosure` on bare `TAILf` — one live chunk — did not
saturate in twenty-five minutes where the countdown's entire reachable set (183 states) saturates
inside a `#guard`. Enumerative invariants at this scale are not merely unwritable; they are not even
measurable. The drift families must be parameterized (Tower's `half` constructor generalised), which
the per-combinator plan already intended — and the useful number is not the state count but the
species count, which is one.

### Stage 68: the accumulator rebuild — every live position in the shipped driver is a word

Stage 67's fix, built and proved. `TAILZn = λs. s [] []` compiled directly (15 leaves, NORMAL) replaces
the applied pair `PAIRf NILf NILf` (37 leaves, live redex), and the stack rebuilds on it: `TAILn`
(170), `HASTWOn` (189), `STEPcn`, `STEPgn` (870 — smaller than `STEPg`'s 936; rigidity turned out to
be a discount, not a cost).

| | |
|---|---|
| `TAILZn_normal` / `TAILn_normal` / `HASTWOn_normal` | the rebuilt tail chain is NORMAL — Stage 67's three accumulator copies are gone |
| build-enforced | `STEPcn`, `STEPgn`, `selfRepW STEPgn` each carry exactly **3** live positions — the rule-output words, nothing else |
| `mkWord_tailPairN` | the tail fold's invariant, EXISTENTIAL: the fold reaches something that *projects* like `⟨word, tail⟩` |
| **`TAILn_mkWord`** | `tail` uniformly over ALL words — the nil case stops being special, because `TAILZn` projects like `⟨[],[]⟩` by β |
| `STEPgn_mkWord` / `STEPgn_stuck` | step-correctness and stuck-fixity, re-proved on the clean stack |
| `tagABn_fwd` / `decTagN_encTagN` / **`tagABnPathEncoding`** | the driver, final form — the encoding all `bwd` work targets from here |

The existential restatement of the fold invariant is the small methodological catch of the stage: the
old invariant demanded the accumulator literally BE a `PAIRf`-application, which is why replacing the
accumulator looked like it would ripple. Stated as "reaches something that projects correctly", the
base case is two β-lemmas and the ripple vanishes — and `TAILn_mkWord` comes out UNIFORM over all
words, subsuming what used to be two lemmas.

**Where `bwd` stands**: `enc`/`dec`/`dec_enc`/`fwd` proved, stuck words idle, code drift = word drift,
one species. The remaining obligation is the word-drift family (reducts of `mkWord w`, parameterized
over independent copy drift), the machine phases composed over it, and the third abstraction.

### Stage 69: the word-drift family, characterised by behaviour — no enumeration

The ranking asked for an inductive drift family over the reducts of `mkWord w`. Attempting the single
cell showed even it is an interleaved two-layer distribution machine, and Stage 67 had already shown
such state spaces are beyond measuring. Stage 68's lesson — behaviour, not shape — applied one level
up DISSOLVES the enumeration:

| | |
|---|---|
| `wordCode x M` | the code-form of a cons cell, `λc n. c x (M c n)` compiled; `wordCode_explicit` writes it out |
| `wordNF w` | **the canonical normal form of a word** — code-forms all the way down; `wordNF_normal` |
| `mkWord_to_wordNF` | every word reaches its canonical form (partial-application β + `steps_toTerm_subst`, the new generic congruence-under-substitution lemma) |
| **`mkWord_drift_complete`** | **THE DRIFT-COMPLETION THEOREM**: every reduct of a word, however far its copies have drifted, still reduces to `wordNF w` — confluence supplies the join, normality of `wordNF` pins it |
| `mkWord_drift_functional` | drift cannot conflate words: common reducts force equal canonical forms |
| `encWord_drift_complete` | the instantiation on encoded tag words |

The family "reducts of `mkWord w`" is exactly the terms between `mkWord w` and `wordNF w`, and the
second endpoint is canonical BECAUSE it is normal. Membership is closed under reduction by
construction, and never needs to be described — only completed. Sizes: `wordNF` of a 2-symbol word is
63 leaves, matching what the evaluator computes (`nfW` anchors).

**The fifth `Classical.choice` leak**, caught by the per-stage audit like the first four:
`wordCode_explicit`'s original `simp` closed the goal and dragged choice in through the `BEq` layer —
Stage 9's exact trap, eleven weeks later. Fix: supply the decidable literals by hand (`rfl` and
`decide` facts) and let `simp only` do assembly; the audit lands on `[propext]` for the lemma and
`[propext, Quot.sound]` for the chain.

**What is still owed for `bwd`**: (i) injectivity of `wordNF` on encoded words — syntactic, next;
(ii) the same completion treatment for the machine's PHASES, where the checkpoints (`encTagN w`) are
NOT normal, so the completion argument needs the driver's structure rather than bare `nf_unique`.
That asymmetry — words have normal canonical forms, machine states never do — is the precise shape of
the remaining problem.

### Stage 70: drift pins the word — the identity layer is complete

The small stage the ranking promised. Injectivity of the canonical form, then the corollary chain
down to the tag alphabet:

| | |
|---|---|
| `wordNF_injective` | equal canonical forms are equal words — injection chains through the fixed skeleton, `[propext]` only |
| **`mkWord_drift_pins`** | two words whose arbitrarily-drifted copies share a reduct are THE SAME word — `hfun` at the data level, with no shape analysis anywhere |
| `encSym_injective` / `map_encSym_injective` | the alphabet does not collide |
| **`encWord_drift_pins`** | an encoded tag word in flight — duplicated, drifted, reduced on any schedule — determines its source word uniquely |

**The phase layer, scoped while the identity layer is fresh.** The word layer's recipe was canonical
form + confluence + injectivity. The phase layer has canonical checkpoints (the encodings) and
injectivity (`encTagN_injective`) but NOT normality — `encTagN w` always carries its driver redex —
so join points cannot be pinned by `nf_unique`, and completion can only be FORWARD. The candidate
statement, recorded for the next attempt:

    every reduct of `encTagN w` reaches `encTagN w'` for some `w'` with `Tag.Steps w w'`

— forward drift-completion through the driver's phases, with `encWord_drift_pins` handling the data
slots. That single statement, once proved, IS `bwd`'s tracking argument; proving it is the remaining
research content.

### Stage 71: the fold restores literalness — forward completion for the driver's data slot

The ranked segment ("driver applied to a drifted word") looked FALSE on first analysis: word drift is
irreversible, so a drifted state can seemingly never reach a literal encoding. The analysis was wrong
for a structural reason now on record: **the machine never passes the word-term through — it folds
it.** Drift lives in cell machinery; application consumes machinery; symbols and code are normal; so
every fold REBUILDS its output as literal cons-cells. Drift is erased at each fold and does not
compound across cycles.

The recipe: complete the drifted input to `wordNF` (Stage 69), then prove the machine suite on
CANONICAL input — outputs come out literally `mkWord`-shaped:

| | |
|---|---|
| `wordCode_beta` | the canonical form COMPUTES: `wordCode x M c n ⟶* c x (M c n)` |
| `HEADf_wordNF` / `wordNF_tailPair` / `TAILn_wordNF` / `wordNF_fold_cons` / `CATf_wordNF` | the Stage 64 suite replayed on `wordNF`-input — literal `mkWord` outputs, the same inductions |
| `STEPcn_wordNF` / `STEPgn_wordNF` / `STEPgn_wordNF_stuck` | the step function on canonical input: literal encoded output; stuck canonical words are fixed |
| **`STEPgn_drift`** | drift-input step-correctness: ANY reduct of `encWord w` in the data slot still computes the tag step, literally |
| **`encTagN_drift_fwd`** | **the one-segment forward-completion theorem** — every "driver + drifted word" state reaches the LITERAL `encTagN w'`; Stage 70's candidate statement, proved for this phase family |

Axioms `[propext, Quot.sound]`, zero warnings, and the anchors show the evaluator agrees.

**What remains of `bwd`**: the segment INTERIOR — reducts where the DRIVER has partially unfolded
(mid-`selfRep`, mid-dispatch, mid-fold) rather than only the data having drifted. The endpoints
re-anchor themselves (this stage); the interior is the remaining case analysis.

### Stage 72: what completion cannot see — a correction, and the interior's true shape

**The correction, before anything else.** Stage 70 called forward drift-completion "bwd's tracking
argument" and Stage 71 repeated the frame. It is WRONG: completion sees where states FLOW, and `bwd`
is a statement about the ORDER in which encodings can be VISITED. Full forward completion is
consistent with a foreign encoding sitting inside the cone as a confluent tributary that rejoins the
trajectory downstream — completion would never notice it. The countdown's two adequacy proofs both
knew this implicitly: stutter-or-advance and least-segment-index are per-step and order-aware;
neither is an endpoint completion. The remaining target is therefore the `hstep` of a genuine
segment relation, with Stage 71's completion lemmas as ingredients rather than as the argument.

| | |
|---|---|
| `interior_joins_trajectory` | the cone lemma: every interior state joins with EVERY future encoding — confluence ∘ `fwd`, one line; the honest generic content of completion |
| `selfRep_layer_shed` | the shell's self-similarity, tamed: a pre-unfolded driver layer, applied, advances the data by exactly one step-function application — `S (K X) F d ⟶* X (F d)`, generic in the continuation, AXIOM-FREE |
| `decWord_wordCode` | recognizability: the decoder is blind to canonical-form cells, so interior states and literal encodings cannot be confused |

**The design, recorded.** The candidate segment relation, loop-tolerant per Stage 65:

    absR t u := (encTagN u ⟶* t) ∧ ∀ v, Tag.step u v → (encTagN v ⟶* t) → Tag.Steps v u

`habs` immediate; `hfun` and `hstep` reduce to encoding-to-encoding reachability facts — which is
where the order lives, and which need the interior factorization: shell contexts (drift-free, finite
family — the code is normal) over data holes (completed by Stages 69/71), with hand-off to the data
layer exactly where holes are consumed in function position. The shell's nesting corresponds to
multi-step source advances, which `RS.bwd_of_abstraction_path` already permits — that interface,
built in Stage 54 for the countdown's K-discards, turns out to be shaped for this driver too.

Stage 65's question was asked again, as it now must be: is `bwd` false once more? No falsifier
found — literal `mkWord` output arises only from the fold rebuild, the rebuild produces only
`tail² ++ rule` words, and doomed branches are discarded whole. The question stays open until
`hstep` closes it.

### Stage 73: the cheap test, and two more mechanisms off the table

The ranked test — `habs`/`hfun` for the segment relation before its engine — FAILED the relation as
a first proof, and caught another Stage 72 error ("habs immediate": it is not). The obligations ARE
encoding-order facts, formally (`segRel_habs_iff`): the relation holds honestly only at stuck words
(clause vacuous) and the fixed point (return by `refl`); everywhere else it presupposes the order
under proof. The countdown's trajectory relation had this same shape and survived by leaning on the
FIRST proof's completed `bwd` — segment relations are inherently SECOND proofs.

And the second finding closes the landscape: **the driver's reachable region is unbounded**
(`driver_region_unbounded`). The shell pre-unfolds future cycles to any depth — `selfRep_nests`,
AXIOM-FREE: `selfRep F ⟶* shellNest F k` with `leafCount` growing linearly in `k` — so no size bound
covers `Reach(encTagN w)` and `stepsDecidableWithin`, the engine of the countdown's second adequacy
proof, provably cannot apply. The self-reproduction that makes the machine run is exactly what makes
its region unbounded.

| | |
|---|---|
| `SegRel` / `segRel_enc_stuck` / `segRel_enc_fixedPoint` | the candidate relation and its two honest `habs` instances |
| **`segRel_habs_iff`** | everything else IS the order — nothing cheaper hides in the relation |
| `shellNest` / **`selfRep_nests`** | the driver runs arbitrarily far ahead of its data (axiom-free) |
| **`driver_region_unbounded`** | no bound covers the reachable set — bounded-region decidability refuted |

**Four mechanisms, four machine-checked refutations**: KNF `hstep` (65), `OnSegment` `habs` (65),
segment-relation bootstrapping (73), bounded regions (73). One route remains, forced rather than
preferred: a per-step tracking abstraction over the interior factorization — shell contexts as an
INDUCTIVE family (the unbounded nesting rules out enumeration) over data holes (Stages 69–71). The
factorization is the theorem `bwd` has been waiting for since Stage 65, and every alternative now
ends in a refutation with a name.

### Stage 74: the shell invariant — the interior factorization exists

The theorem four stages of refutations forced, built in one sitting: `DriverShell.lean` defines a
12-kind, 24-constructor inductive family `Sh F D DA k t` describing every term reachable from
`app (selfRep F) d` — the driver applied to data — as SHELL MACHINERY over abstract data holes, and
proves it CLOSED UNDER REDUCTION (`Sh.closed`), generic in the step function `F`.

| | |
|---|---|
| kinds | `wcopy iw kf ks kk zw yw xw eng kfd ydat drv` — one per machinery stage of the engine `W W` |
| `Sh.closed` | one host step never leaves the family, kind by kind — a single induction, every impossible root discharged by index unification |
| `Sh.start` | the driver's start state is in the family (AXIOM-FREE) |
| **`driver_interior_invariant`** | **every reduct of `encTagN w` factors as shell machinery over data holes** — instantiated with `D := reducts of encWord w`, `DA := True` (the data layer stays abstract, as ranked) |

Design facts found by tracing and now encoded: finished `I`-towers reassemble into NESTED engines
(Stage 73's unbounded pre-unfolding — one constructor, `eng_pair`, not infinitely many); a half-built
layer `S y f` can consume data EARLY, so the premature-application states (`ydat`) are real and the
family is false without them; the mid-flight data discard (`ydat`'s `K`-fire) is where a duplicated
data copy dies.

Why this was writable when Stage 67 said such families were not: five stages of preparation deleted
the drift species before enumeration began. Normal code (Stage 68) removed every code-drift kind;
the word layer (Stages 69–71) let data hide behind two Step-closed predicates; layer-shedding
(Stage 72) predicted the premature states. Twelve kinds against Tower's four — a factor of six, not
the two orders of magnitude the raw machine suggested.

**What remains**: instantiate `D`/`DA` with the actual data layer (the word and step-function
expressions of Stages 69–71, as a family), then read the tracking abstraction off the factored
shape — the shed-layer count is the source-steps-ahead, the data slot decodes the word — then
`hstep`. The order argument finally has a floor to stand on: the shell alone can never produce a
literal encoding, because encodings live in the data slots.

### Stage 75: the data layer instantiated — and `bwd` falls. THE SIMULATION EXISTS.

**`tagABInSK : Simulation (RS.Tag tagAB) RS.SK`** — a genuine two-symbol, deletion-number-two tag
system, inspect-dispatch-append, guarded on its halting condition, certifiably hosted inside SK in
the demanding encoding class: encoder, decoder, `fwd`, and `bwd`, all machine-checked, axioms
`[propext, Quot.sound]`, no `sorry`, no `Classical.choice`. The open item standing since Stage 8 —
"is there a `Simulation (RS.Tag T) RS.SK`?" — is CLOSED, ten stages after Stage 65 proved the first
attempt's `bwd` false.

The stage's discovery: the data layer's right instantiation is SEMANTIC, and once chosen, `bwd` is
an inversion rather than a tracking argument.

| | |
|---|---|
| `DataW w t` | the semantic data layer: `t` denotes a source-reachable word — `∃ u, Tag.Steps w u ∧ t ⟶* wordNF u` |
| `DataW_step` | Step-closed FOR FREE: confluence joins, normality of `wordNF` pins — no shape analysis |
| `STEPgn_wordNF_all` / `DataW_app` | the hand-off discharged: applying any step-function reduct to a data term yields a data term denoting the NEXT word — Stage 71's suite behind one confluence square |
| `Sh.kfd_data` | machinery-wrapped slots denote too, by induction over the `kfd` fragment |
| **`driver_interior_invariant_data`** | the interior invariant with NOTHING abstract: every reduct of `encTagN w` is shell machinery whose every data slot denotes a source-reachable word |
| `DataW_pins` | a denoting slot that IS a literal encoded word pins its source word — `nf_unique` + `wordNF_injective` |
| **`tagABn_bwd`** | **`bwd`**: the endpoint's data slot is `encWord w'`, the invariant says it denotes, denotation pins |
| **`tagABInSK`** / `universalReach_tagAB_SK` | the `Simulation`, and the taxonomy's certificate |

**Where the order was hiding.** Stage 72 established that completion cannot see order and predicted
a per-step tracking relation with stutter-or-advance bookkeeping. That prediction was WRONG in an
instructive direction: the order was never in the steps — it was in the SLOTS. The shell invariant
separates machinery from data; the semantic layer makes every slot carry its source-reachability
witness; and a literal endpoint forces its slot's witness to be its own word. No segment relation,
no `hstep`, no stutter-or-advance — the four refuted mechanisms were all attempts to recover from
host steps what the factorization carries in its holes.

**Honest scope, as always**: `tagAB` is a genuine m = 2 tag system and m = 2 tag systems are the
Cocke–Minsky universal CLASS, but this particular two-symbol instance is not itself proven
universal — that claim was never made and is not made now. What is discharged is spec piece (v) in
full: a real tag-step driver, hosted by a real `Simulation`. Scaling the alphabet is construction,
not mechanism.

### Stage 76: the N-ary abstraction, a pre-existing leak, and the audit made build-enforced

Toward the any-alphabet tag theorem, whose only alphabet-dependent piece is dispatch. The β-ladder
stopped at arity 4; now it is list-indexed and total:

| | |
|---|---|
| `appArgs` / `absArgs` / `substArgs` | application to, abstraction over, substitution of an argument LIST |
| **`absArgs_beta`** | β at every arity in one theorem — `bracketOpt_beta2/3/4_Term` retired as special cases |
| `selArgs` / **`selArgs_correct`** | the selectors `λx₁…xₖ. xᵢ` and their β, stated pre/post-style with no index arithmetic |
| `bracketOpt_not_occurs` / `absArgs_var_ge` | closed forms: a selector is `K`-wraps around an `S (K K)`-chain |
| **`selArgs_normal`** | selectors are NORMAL, generically in `k` and `i` — safe to ship as symbols for any alphabet size |

**The sixth `Classical.choice` leak — and this one was PRE-EXISTING.** The new `occurs_bracketOpt`
imitated `occurs_bracket`'s `grind`, the per-stage audit fired on the imitation, and the trail led
back: `occurs_bracket` had been leaking since it was written, with `bracket_closed` and the Goal 1
headline **`combinatory_completeness`** downstream. The global "no `Classical.choice`" claim was
false for an unknown span — the per-stage audit never re-checks old theorems. Both lemmas are now
explicit (`beqSelf` supplies `(n == n) = true` by a provably clean route), the headline is back to
`[propext, Quot.sound]`, and:

**`Audit.lean` makes the claim BUILD-ENFORCED**: every headline theorem's exact axiom footprint is
pinned with `#guard_msgs in #print axioms`, so any future leak — in new code or old — fails the
build. Twelve theorems pinned, `confluence` and `nf_unique` at `[propext]` alone.

### Stage 77: the any-alphabet dispatch

The dispatcher `λs. s out₀ … out_{n-1}`, compiled generically in the output table, with its β and
its correctness — and the pre/post idiom from Stage 76 made the headline theorem ONE LINE:

| | |
|---|---|
| `appArgsV` / `toTerm_appArgsV` / `subst_appArgsV` / `map_subst_toTerm` | the three little list lemmas β needs |
| `dispatchT` / `dispatchT_beta` | the compiled dispatcher and its β |
| **`dispatchT_correct`** | the dispatcher applied to the selector at position `p` returns the output at position `p` — `dispatchT_beta` ∘ `selArgs_correct`, no index arithmetic anywhere |
| `selArgs_succ_lt` / `selArgs_top_S` | the closed-form dichotomy: below the top index a layer is a `K`-wrap; the top selector is `S`-headed |
| **`selArgs_injective`** | distinct symbols stay distinct — what the decoder and canonical-form pinning consume at the tag layer |

With Stage 76's `selArgs_normal`, the symbol layer for ANY alphabet is complete: selectors are
normal (safe to ship and duplicate), injective (decodable), and dispatchable (one β away from their
rule outputs). What remains for the any-alphabet `Simulation` is assembly: the general step function
over `Fin n`, its `wordNF`-suite, and the Stage 74–75 machinery re-instantiated — which is generic
in everything but the dispatch this stage just supplied.

### Stage 78: the general tag machine — any m = 2 system, given a dispatch

**`tagTInSK : Simulation (RS.Tag T) RS.SK`** for ANY tag system `T` with deletion number 2, given a
symbol encoding and dispatcher satisfying a four-hypothesis interface:

    hNorm : symbols normal      hInj  : symbols injective
    hRULE : dispatch correct    hdecS : symbols decodable

The whole Stages 63–75 pipeline, re-built once, parametrically (`TagGeneral.lean`): step function
over the abstract dispatch, canonical-input suite, drift versions, driver, decoder, semantic data
layer, shell-invariant instantiation, `bwd`, and the assembled `Simulation` plus
`universalReach_tagT`. Two structural notes:

- `fwd` routes through drift-completion (Stage 71), so the literal-input step suite never needed
  restating — the general file is SHORTER per theorem than the two-symbol original;
- the two-symbol `tagAB` is re-derived as an instance in one `example`, every hypothesis discharged
  by a lemma that already existed — the calibration that the interface is the right one.

**Every concrete known-universal 2-tag system is now an instance away.** What remains is the
`Fin n` discharge of the interface via Stage 76–77's selectors (`selArgs_normal` ✓,
`selArgs_injective` ✓, `dispatchT_correct` ✓ — plus the rule-table bookkeeping), and then citing any
universal table from the literature is construction, not mechanism.

### Stage 79: the `Fin n` discharge — every finite-alphabet 2-tag system, hosted

**`finTagInSK (n) (rule) : Simulation (RS.Tag ⟨Fin n, 2, rule⟩) RS.SK`** — every deletion-number-2
tag system over a finite alphabet is certifiably hosted inside SK, with `universalReach_finTag` the
taxonomy certificate. Each concrete known-universal 2-tag system from the literature is now an
instance of a machine-checked theorem; citing one is bibliography, not mathematics.

| | |
|---|---|
| `finEncS` / `finEncS_normal` / `finEncS_injective` | symbols as selectors, table-ordered — Stage 76–77's lemmas discharge normality and injectivity |
| `kDepth` / `kDepth_selArgs` / `finDecS` | the decoder COUNTS `K`-WRAPS: a selector's wrap-depth is its symbol index, and off-image garbage is harmless because `dec_enc` is the whole spec |
| `table_decomp` / `finRULE` | the take/drop bookkeeping, done once: any table position splits into pre/post of the right lengths, and `dispatchT_correct` does the rest |

**The SEVENTH `Classical.choice` leak — caught by the build-enforced audit, one stage after the
audit was built.** And it came through a NEW door: `omega` closing a NON-ARITHMETIC goal (the
existential, from contradictory hypotheses) routes through `Classical.choice` — six leaks came via
`BEq`/`simp`, this one via `omega`'s exfalso path. Fix: `absurd hs (Nat.not_lt_zero s)`. The audit
file paid for itself before its first birthday.

### Stage 80: the ranked route, typechecked at last

"Rungs 2/3 via match-bounds" sat in the ranking for THIRTY-FIVE STAGES and was never typechecked.
Match-bounds are TERMINATION certificates; termination implies acyclicity; but the full rung systems
have divergent terms — C1(a)'s witness is K-free, embeds B-freely (resp. C-freely), and diverges in
`{S,B}` and `{S,C}` exactly as it does in pure S. Machine-checked:

| | |
|---|---|
| `RS.SB` / `RS.SC` | the FULL rung systems as rewriting systems — the fragments each had one; the wholes, oddly, did not |
| `sbOfTerm` / `scOfTerm` | pure S embedded with an injective junk-map (`K ↦ B`/`K ↦ C`, never exercised on K-free terms) |
| `sbOfTerm_step` / `_step_back` / `sb_steps_back` | a full bisimulation on the K-free image — the backward path lemma is AXIOM-FREE |
| **`SB_not_normalizing`** / **`SC_not_normalizing`** | both rungs' full systems are not even weakly normalizing |

**So acyclicity-via-termination is CLOSED for both rungs**: no termination proof — by match-bounds,
by any measure, by any method — exists to imply it. The route as recorded was not hard; it was
type-incorrect, and the error survived thirty-five rankings because it was never written as a claim
(Stage 61's lesson, at the level of the ranking itself). The corrected open problem, impossibility
half machine-checked: certify LOOP-FREENESS of a non-terminating system — a relative/transformed
match-bound whose termination is EQUIVALENT to cycle-absence (the transformation is the research
content), or the unbounded well-founded measure Stage 44 named. The ledger's necessary conditions
(a cycle needs a B-duplicating S-step on a τ-heavy, ≥3-leaf argument) are inputs any such
certificate may consume.

### Stage 81: cycle localization — a minimal cycle passes through a ROOT redex

The design probe's survivor, and a necessary condition of a NEW SPECIES: every prior rung constraint
came from measures; this one comes from projection. A cycle whose steps all happen inside arguments
projects to a strictly smaller cycle on one argument, so a minimal cycle must fire a redex at the
root — and therefore, to prove the rungs acyclic, it SUFFICES to rule out cycles through root
redexes.

| | |
|---|---|
| `SBRootStep` / `SCRootStep` | root reduction, no congruence |
| `sbStep_cases` | every step is a root step or a one-sided projection |
| `sb_path_facts` / `sb_plus_facts` | the path dichotomy: contains a root step, or projects into the two sides with one projection nonempty |
| **`sb_cycle_needs_root`** / **`sc_cycle_needs_root`** | any cycle yields a cycle through a root redex — strong induction on size |
| **`sb_acyclic_of_no_root_cycle`** / **`sc_...`** | **the reduction**: `{S,B}` (resp. `{S,C}`) is acyclic iff no term of shape `S f g x` / `B x y z` / `C x y z` reduces back to itself |

The rungs' open problem shrinks to a shape question: can `(f x)(g x)` rebuild `S f g x`? Can
`x (y z)` rebuild `B x y z`? The ledger's measure-based conditions now apply AT the root redex —
the root S-step's duplicated argument must contain a `B` and be τ-heavy — so the two condition
families finally compose at a single, maximally constrained site.

### Stage 82: what a root cycle's return path must do

Stage 81's dichotomy, applied to the root cycles it isolated. Each root cycle's return path either
carries a root step OF ITS OWN, or projects into the redex's two sides — and the projections are
exotic:

| | |
|---|---|
| **`sb_root_S_return`** | a root S-cycle's return: another root step, or `f x ⟶* S f g` AND `g x ⟶* x` |
| **`sb_root_B_return`** | a root B-cycle's return: another root step, or `x ⟶* B x y` AND `y z ⟶* z` |
| `sc_root_S_return` / `sc_root_C_return` | rung three at parity — the C-case projects to `x z ⟶* C x y` and `y ⟶* z`, its degenerate branch dying on `x = C x` |

The degenerate branches all die on size; the projections name two phenomena:

- **COLLAPSE TO ARGUMENT** (`u v ⟶* v`) — in BOTH rules' branches. The rung systems are non-erasing
  except for the fired combinator leaf itself, so a collapse must destroy all of `u` one
  combinator-fire at a time while rebuilding `v` exactly. Ruling it out is the new named sub-target,
  and it is a plausible theorem.
- **SELF-EMBEDDING UNDER APPLICATION** (`f x ⟶* S f g`, `x ⟶* B x y`) — the open-term cousin of
  Stages 39–42's ground self-embedding machinery.

If collapse falls, every root cycle's return path must contain an inner root step, and whether THAT
regress terminates becomes the whole of the rungs — a single well-shaped question where thirty
stages ago there was fog.

### Stage 83: RUNG 2 IS CLOSED — {S,B} is acyclic, and cannot host SK

The no-collapse probe found something stronger than no-collapse: **the right-spine depth
`ρ(app a b) = ρ(b) + 1` never decreases along any `{S,B}` step** — both rules bury the last argument
one application deeper right — **and strictly increases at every root step**. Composed with Stage
81's localization (every cycle yields a cycle through a root step): contradiction in two lines.

| | |
|---|---|
| `rightDepth` / `sbStep_rightDepth_le` | ρ is weakly monotone along ALL steps — an induction of four two-line cases |
| `sbRoot_rightDepth_lt` | root steps strictly raise it |
| **`SB_acyclic`** | **RUNG 2: `{S,B}` is acyclic** — subsuming `sbLight_acyclic`, `sbSOnly_acyclic`, `sbNoBDup_acyclic`, and every census bound at once |
| **`no_pathEncoding_SK_SB`** | **the rung's purpose: `{S,B}` cannot host SK** — the ladder's one refutation mechanism, now applicable |
| `sb_no_collapse` | the question that started the stage, now a corollary |

**Why every measure hunt since Stage 20 missed it**: ρ is not a counting measure — the ledger's
impossibility results (`no_monotone_counting_measure`) do not cover positional measures — and bare ρ
proves NOTHING without strictness on some step of every cycle, which only Stage 81's localization
supplies. The proof needed both halves, and the halves were built twenty months of stages apart in
the wrong order to notice. Six stages of fragment results (τ-machinery, three-level squeezes,
census hunts to eight leaves) are all subsumed by a measure a first-year student could check.

**Why rung 3 does not fall the same way**, exactly as the ledger's "structurally UNLIKE" predicted:
`C x y z → x z y` moves `z` OFF the right spine (Δρ = ρ(y) − ρ(z), either sign). Inherited free:
any `{S,C}` cycle must contain a right-spine C-reduction whose `y` is right-shallower than its `z`.

### Stage 84: rung 3 through the ρ-lens — the tame fragment is acyclic

Rung 3 does not fall to Stage 83's argument — `C` moves `z` off the right spine, and the paper hunt
confirmed the breakage is thorough: sums, maxima, and exponential weightings of right-depths each
fail on one rule or the other. The ledger's "structurally unlike" verdict from Stage 27 holds from
every direction tried. What survives:

| | |
|---|---|
| `SCTameStep` / `RS.SCTame` | the strictly-tame fragment: `C` fires only when it strictly DEEPENS the right spine (`ρ(z) < ρ(y)`) — a LOCAL condition, which is what lets localization survive projection (whole-term-Δρ fragments do not localize) |
| `scTameStep_rightDepth_le` / `scTameRoot_rightDepth_lt` | in the fragment, ρ is weakly monotone and BOTH root rules are strict |
| **`scTame_acyclic`** | the fragment is acyclic — Stage 83's two-piece argument, verbatim |
| **`scCycle_needs_flat_C`** | **any `{S,C}` cycle must fire a FLATTENING `C`** (`ρ(y) ≤ ρ(z)`) — rung three's fourth necessary condition, and its first positional one |

Rung 3's cycle conditions now read: a C-reduction; an S-reduction duplicating a `C`-containing
argument; a two-clause τ-heavy condition; and a flattening `C`. The τ-family and the ρ-family
measure DIFFERENT things (exponential subtree weight vs right-spine position), so the next hunt is
for their joint behavior — what does a flattening `C` do to τ, and can the two families be braided
into a lexicographic argument where each covers the other's blind steps?

### Stage 85: the braid fails, and what lies under both measures

The ranked τ×ρ braid does not exist, and the obstruction is now WITNESSED rather than suspected:
the flat C-steps every cycle must contain (`scCycle_needs_flat_C`) are τ-unconstrained — the
ledger's own `scHeavy` is flat AND τ-raising, build-enforced — and S-fires, the τ-family's bad
steps, always RAISE ρ. Each family's blind spot is invisible to the other; no lexicographic
composite of the two closes rung 3.

| | |
|---|---|
| `scSpine` / `rightDepthC_eq_spine_length` | the right-spine sequence; ρ is its length, τ weights its elements |
| **`scSpine_S_root`** | S refines the spine head into two elements and PRESERVES the tail — `rfl` |
| **`scSpine_C_root`** | C REPLACES the entire spine tail: `σ(z)` out, `σ(y)` in — `rfl` |
| guards | the independence witnesses, build-enforced |

The failure exposes the structure beneath both measures: rung 3's dynamics is a WORD REWRITING
SYSTEM over term-valued letters — the spine sequence — where S is tail-preserving and C is
tail-replacing. Any closing argument must handle the tail replacement, which no positional measure
(Stage 84's sweep) and no τ-composite (this stage) can. The spine calculus is the recorded route,
and it is genuine research: rung 3 remains open, now with five necessary conditions and two
machine-checked impossibility sweeps around it.

### Stage 86: the program review — the settled state, re-accounted

A documentation stage, ranked first because STATUS's header was forty stages stale and every goal
had moved. The refreshed accounting:

- **Scale**: 32 modules, ~700 theorems, ~377 build-enforced `#guard`s plus 16 pinned axiom
  footprints, ~14,100 lines — roughly double the last accounting, all of it from the
  tag-Simulation arc (59–79) and the ladder arc (80–85).
- **Goal 1** (foundations): DONE, unchanged.
- **Goal 2** (the taxonomy): now marked **DONE** — the open item closed at Stage 75 (`tagABInSK`),
  generalised at 78–79 (`tagTInSK`, `finTagInSK`): every finite-alphabet 2-tag system is
  certifiably hosted inside SK. The calibration is complete in both directions.
- **Goal 3** (pure-S reachability): CLOSED, unchanged.
- **Goal 4** (the methodology deliverable): richer by seven `Classical.choice` leaks with seven
  distinct mechanisms, the build-enforced audit, and the estimate-vs-structure catalogue.
- **The ladder**: rung 0 acyclic, rung 1 cyclic, **rung 2 CLOSED (acyclic, not an SK host)**,
  rung 3 open with five necessary conditions, two impossibility sweeps, and a recorded route.

What remains live in the original spec: rung 3 (genuine open research, honestly parked with its
route recorded) and C6 (declined seventy-three times on materiality). The program's headline
sentence is unchanged and now rests on a fully calibrated instrument: **if S alone is universal,
its encoding must be non-injective or must fail to preserve reduction paths.**

### Stage 87: the frozen left — the spine calculus's first theorem

The spine calculus opened with an invariant both measure families overlooked, because it is not a
measure: every `{S,C}` step RESULT is an application, and both root rules produce an APP-HEADED
LEFT component — S yields `(f x)(g x)`, C yields `(x z) y`. This is `{S,C}`-specific structure:
`{S,B}`'s `B x y z ⟶ x (y z)` can expose a leaf left, so the invariant marks a real dividing line
between the two rungs rather than a generic fact about applicative rewriting. Once the left is an
application it stays one (`appL` steps land on apps; `appR` steps don't touch it), so any path
containing a root step can never end at a term of shape `ℓ x` with `ℓ` a leaf. The path dichotomy
then leaves only the rootless spine branch, which forces `x = ℓ x₁` with `x₁ ⟶* ℓ x₁` — a strict
descent in `leafCount`. Hence, unconditionally:

| | |
|---|---|
| `scStep_result_isApp` | every step lands on an application — axiom-free |
| `sc_steps_to_leaf` | leaves are unreachable: a path ending at a non-application is empty — axiom-free |
| `scRootStep_left_app` | both root rules make the left component an application — axiom-free |
| `scStep_leftApp` / `scSteps_leftApp` | app-headedness of the left is invariant ever after — axiom-free |
| **`sc_no_leaf_self_embed`** | **no `{S,C}` term reduces to itself under a leaf: `¬(x ⟶* ℓ x)`** — `[propext, Quot.sound]`, pinned in Audit.lean |

This is exactly the target shape the second-level root-cycle analysis produces: a root-C cycle's
return path forces self-embeddings `x = C x₁`-style where a leaf sits over the recurring term, and
those are now closed off wholesale. The theorem is not itself a cycle condition — it kills a
FAMILY of return paths rather than constraining every cycle — which is why it is filed as the
spine calculus's first result rather than a sixth necessary condition. The next connection to make:
drive the root-cycle case analysis (`sc_cycle_needs_root`) one level deeper and count how many of
its branches terminate in a leaf-self-embedding.

### Stage 88: the second fire — rung 3's sixth necessary condition

The frozen-left theorem was cashed in one stage after it was proved. Stage 82's dichotomies left
each root cycle two escapes: the return path carries a root step of its own, or it projects into
the redex's two sides — and the LEFT projection is a self-embedding, `f x ⟶* (S f) g` for the
S-rule and `x z ⟶* (C x) y` for the C-rule, both instances of one shape: `f x ⟶* (ℓ f) g` with
`ℓ` a leaf. Running the path dichotomy on that path closes it: the trivial branch dies on size
(`f = ℓ f` inflates leaf count), and the projection branch is literally `f ⟶* ℓ f` — the frozen
left. So the self-embedding needs a root step of its own, and lifting through left congruence:

| | |
|---|---|
| `sc_left_self_embed_needs_root` | `f x ⟶* (ℓ f) g` carries a root sandwich — generic in the leaf `ℓ`, covering both rules at once |
| `sc_root_S_return2` / `sc_root_C_return2` | the second-level dichotomies: a root step in the return path, or one inside its left projection |
| `scSteps_appL` | left congruence lifted to paths — axiom-free |
| **`scRootCycle_second_redex`** | **every root cycle's return path reaches a second root redex — at the root, or immediately left of it** |
| **`scCycle_second_redex`** | composed with localization: every `{S,C}` cycle produces a root cycle whose return reaches a second root fire — `[propext, Quot.sound]`, pinned |

This is the sixth necessary condition, and the first positional one in TREE terms (Stage 84's
flat-C was positional in redex-argument terms): a cycle's activity cannot avoid the top-left
spine. The Stage 82 comment asked whether the root-step regress terminates, calling it "the whole
of the rungs" — the regress is now one level deep and machine-checked. What the second level did
NOT close: the surviving branches still carry the exotic reductions — `g x ⟶* x` (collapse to
argument, S-side) and `y ⟶* z` (C-side) — and the second root redex reached is not itself known
to cycle, so the regress does not yet iterate. Collapse-to-argument remains the named sub-target:
killing it would force every root cycle's return to carry a WHOLE-TERM root step, and the shape
lens (ask what is forced, not what is counted) has not yet been pointed at it.

### Stage 89: collapse cannot be rootless

Stage 82 named collapse-to-argument (`u v ⟶* v`) the load-bearing escape, and predicted it was "a
plausible theorem" to kill outright. The shape lens got two pieces of it — not the whole kill, but
enough to change the regress picture. First bite: every step SOURCE is an application, so leaves
are normal, so a leaf-headed term `ℓ v` is LEFT-RIGID — everything it reaches has shape `ℓ w` with
`v ⟶* w` — and leaf-headed collapse dies unconditionally by size descent through the rigidity.
Second bite: the path dichotomy on an arbitrary collapse has its trivial branch dead on size and
its projection branch forcing `v = F' X'` with `v ⟶* X'` — the *same collapse shape one level down
`v`'s right spine* — so the descent bottoms out only in the root branch:

| | |
|---|---|
| `scStep_source_isApp` / `scRootStep_source` | leaves are normal; root sources are app-app-headed — axiom-free |
| `scSteps_from_leafLeft` | left-leaf rigidity: from `ℓ v`, only the right side can ever move — axiom-free |
| **`sc_no_leaf_collapse`** | **leaf-headed collapse is dead: `ℓ v` never reduces to `v`** — pinned |
| `SCRightNested` | the right-nesting subterm relation |
| **`sc_collapse_needs_root`** | **every collapse fires a root redex, launched from a right-nested subterm of the collapsing term** — pinned |
| `sc_root_S_return3` | plugged into Stage 88: a root S-cycle either returns through a whole-term root step, or BOTH its projections carry root fires |

The regress picture after three stages of the shape lens: a root S-cycle's return path carries a
root fire at the top, or root fires in *both* projections; a root C-cycle's return carries one at
the top, or one in its left projection plus the unconstrained datum `y ⟶* z`. Root activity is
inescapable and increasingly localized — what is still missing is a *descent*: none of the fires
reached is yet known to cycle, so the regress does not iterate. The next lever is already visible
in this stage's own lemmas: root sources are app-app-headed while leaf-headed terms are left-rigid,
so when a redex's head argument is a leaf (`f` in `S f g x`, `x` in `C x y z`), the left projection
can never reach a root redex at all — Stage 88's second-level sandwich becomes absurd, and the
projection escape closes entirely for leaf-headed-argument root cycles.

### Stage 90: the leaf-argument kill — cycle anatomy

Stages 88 and 89 had already proved the two halves of a contradiction without composing them: root
sources are app-app-headed (`scRootStep_source`), and leaf-headed terms are left-rigid
(`scSteps_from_leafLeft`). Together: **a leaf-headed term can never reach a root redex**
(`sc_leafLeft_no_root_reach`, axiom-free). Stage 88's second-level sandwich lives inside the left
projections `f x ⟶* (S f) g` and `x z ⟶* (C x) y`, whose sources are leaf-headed exactly when the
fired redex's HEAD ARGUMENT is a leaf — so for those root cycles the projection escape is absurd,
and the return must carry a whole-term root step. Folding in Stage 89's collapse fire gives each
rule its sharpest cycle statement yet:

| | |
|---|---|
| `sc_leaf_or_app` / `sc_leafLeft_no_root_reach` | the dichotomy and the composition — axiom-free |
| `sc_root_S_return_leaf` / `sc_root_C_return_leaf` | leaf-headed-argument root cycles must return through a whole-term root step |
| **`sc_root_S_anatomy`** | **a root S-cycle returns through a whole-term root step, or `f` is an application AND both projections carry root fires** — pinned |
| **`sc_root_C_anatomy`** | **a root C-cycle returns through a whole-term root step, or `x` is an application, the left projection fires, and `y ⟶* z`** — pinned |

The anatomies are the current frontier statement of rung 3: any `{S,C}` cycle localizes to a root
cycle (Stage 81), and that root cycle's return path either fires a whole-term root redex — in
which case the cycle passes through ANOTHER root redex, since `b ⟶* t → u ⟶* a` closes a cycle
through `a` — or the redex's head argument is an application and the projections carry root fires
on strictly smaller terms. The first branch is a rotation, not a descent; the second branch
descends but lands on fires not yet known to cycle. Making the rotation formal (every root cycle
yields a root cycle at each of its return's root fires) is cheap and would close the branch tree
into a genuine dichotomy: rotate at the same size, or descend into projections.

### Stage 91: rotate or descend — one invariant for the frontier

Stage 90's per-rule anatomies close into a single dichotomy on root cycles. The rotation half is
three combinators of glue once stated: a whole-term root fire on the return path has `b ⟶* t` and
`u ⟶* a` around it, and root steps are steps, so `b ⟶* t → u ⟶* a` closes a root cycle THROUGH
the return's fire — on the same cycle, at the same size. The descent half turned out to be uniform
across the two rules, which the per-rule anatomies had obscured: for both `S f g x` and `C x y z`,
the left projection runs from `app h r` — the HEAD argument applied to the LAST argument — to the
fired term's left component. One statement, no case split in the conclusion:

| | |
|---|---|
| `scRootStep_step` / `scRootCycle_of_return_fire` | root steps are steps; the rotation — axiom-free |
| **`scRootCycle_rotate_or_descend`** | a root cycle contains another root cycle on itself, or its head argument is an application and `app head last` fires a root redex on a strictly smaller term |
| **`scCycle_rotate_or_descend`** | composed with localization: every `{S,C}` cycle carries a root cycle that rotates or descends — pinned |

Why this is the right frontier statement: rotation is movement among the finitely many root fires
ON a single cycle; descent leaves the cycle for a strictly smaller term, but lands on a fire not
known to cycle. Neither branch self-destructs, so rung 3 stays open — but the invariant now has
the shape of a well-foundedness argument missing exactly one ingredient: a reason rotation cannot
be taken forever. On a FINITE cycle it cannot (finitely many fires), but `RS.Steps` is Prop-level
and carries no length, so "finitely many rotations" is not yet a theorem. Length-indexed paths —
`StepsN n`, minimal-length cycles, rotation preserving total length while shifting basepoint —
are the missing infrastructure, and the first genuinely new machinery the spine-calculus thread
has needed since it opened.

### Stage 92: the scaffold — lengths, rotation conservation, and the descent engine

Stage 91 ended on a sentence that could not be formalized: "on a finite cycle, rotation can only
visit finitely many fires." `Steps` is Prop-level and lengthless — the program's rewriting
infrastructure, sufficient for eleven acyclicity results, simply cannot say "finitely many" about
a path. This stage builds the missing layer, generically in RS.lean:

| | |
|---|---|
| `RS.StepsN` | length-indexed paths; `toSteps`/`toStepsN` equivalence, `trans` (adds lengths), `rotate` (basepoint shift preserves length) — all axiom-free |
| **`RS.no_cycle_of_descent`** | **the descent engine: if every nonempty cycle yields a strictly shorter one, there are no nonempty cycles** — bounded strong induction, no minimum chosen, hence no choice axiom and no decidability demand |
| `RS.acyclic_of_cycle_descent` | the bridge: strictly-shortening cycle surgery proves `Acyclic` outright — pinned |
| `sc_cycle_stepsN` | every `{S,C}` cycle yields a length-indexed nonempty cycle |
| **`scRootCycle_rotate_same_length`** | **rotation preserves length**: `t → u ⟶ᵏ a → b ⟶ˡ t` and its rotation at the return's fire are both cycles of total length `k + l + 2` — pinned |

The design point worth recording: the engine never *finds* a minimal cycle. Extracting a minimum
from "some cycle exists" needs either decidability (unavailable — the carrier is infinite) or
choice (banned). Bounded induction sidesteps both: descend from any given cycle's own length, and
the hypothesis does the rest. The rung-3 reading: rotate-or-descend now has its measure. Rotation
provably spends no length, so it cannot escape a length-descent argument — if the DESCEND branch
(or any future surgery on the rotate branch) can be shown to strictly shorten some cycle, rung 3
closes through `acyclic_of_cycle_descent`. What descent currently lacks is a cycle at the smaller
size: the projection fires are on smaller terms but not known to recur. The gap between "fires"
and "cycles" is now the whole of rung 3.

### Stage 93: minimal cycles are root cycles — localization spends no length

The scaffold's first purchase. Stage 81's localization finds a root cycle inside any cycle but
forgets how long the found cycle is; against the descent engine, that discards the asset the
engine spends. Redoing the dichotomy and the localization in `StepsN` form recovers it, and the
accounting is exact: the root sandwich accounts for every step (`k₁ + 1 + k₂ = n`) and the
projection branch's component lengths SUM to the whole (`nf + nx = n`), so localization can only
shed length, never add it — and on a minimal cycle it can shed none:

| | |
|---|---|
| `scStep_irrefl` / `sc_no_one_cycle` / **`sc_cycle_length_ge_two`** | no step is a self-loop (the root cases die on occurs-check); minimal cycle length ≥ 2 — pinned |
| `RS.stepsN_zero_eq` / `RS.stepsN_one_step` | index-literal inversions, generic |
| `sc_stepsN_facts` | the path dichotomy with lengths |
| `sc_cycle_needs_root_length` | a cycle of length `n` yields a root cycle of total length ≤ `n` |
| **`sc_minimal_cycle_is_root`** | **on a minimal-length cycle the inequality is equality: some root cycle has EXACTLY the minimal length** — pinned |

The strategic consequence: any future descent argument may assume its minimal cycle fires at the
root, with the rotate-or-descend dichotomy and both anatomies available at full strength on a
cycle that cannot shrink. Every tool of Stages 81–92 now composes on a single object — the minimal
root cycle — and the rung closes if that object can be shown to yield any strictly shorter cycle.

The audit also caught the EIGHTH `Classical.choice` leak, and it is the seventh's mechanism
recurring: `omega` aimed at a non-arithmetic goal (an existential in a contradictory branch)
routes through choice. The lesson sharpens from "give omega arithmetic goals only" to a pattern:
contradictory-hypothesis branches INVITE the leak, because the goal there is whatever the theorem
concludes, and omega will happily close it. `subst` + `absurd` + a targeted `Nat` lemma is the
clean form.

### Stage 94: no two-cycles — the first kill

Stage 93's exact-length localization makes short cycles concrete enough to attack directly: a
2-cycle yields a root cycle of length ≤ 2, which is a root fire followed by AT MOST ONE step
straight back. The zero-step return dies on `scStep_irrefl`; the one-step return is the theorem
**a root fire is never undone in one step** (`sc_no_root_two_cycle`), by exhausting what that one
step can be against the fired shape. Eleven branches: nine die on absorption (a term equalling
itself under an application — the recurring size kill, now named `sc_ne_absorb_left/right`), one
on bookkeeping, and the single live-looking branch — an `appL` return over a root C-fire, which
forces `y = z` and the step `x z ⟶ (C x) z` — dies because its own projection demands the step
`x ⟶ C x`, forbidden by the frozen left. Stage 87's theorem, proved for the multi-step relation,
earns its keep at length one.

| | |
|---|---|
| `scRootStep_inv` | root steps as equations — axiom-free, and the method note below |
| `sc_ne_absorb_left` / `sc_ne_absorb_right` | absorption is impossible: `s ≠ s r`, `s ≠ r s` |
| **`sc_no_root_two_cycle`** | **a root fire is never undone in one step** — pinned |
| `sc_no_two_cycle` | no `{S,C}` cycle has length 2 |
| **`sc_cycle_length_ge_three`** | **minimal cycle length ≥ 3** — pinned |

Method note, earned across three build failures avoided: every hypothesis was converted to an
equation BEFORE analysis (`scRootStep_inv`, `scStep_cases`) rather than case-split in place. Cases
on a hypothesis whose indices are concrete terms risks dependent-elimination failures; equations
never do, and the whole proof is injections, two named absorption lemmas, and one frozen-left
call. The numeric ladder (no 1-cycles, no 2-cycles) is not the road to the rung — each length
costs multiplicatively more — but the 2-cycle proof surfaced the reusable pattern: the return's
FIRST step is already heavily constrained by the fired shape. The general form of that constraint
is the next thing worth stating.

### Stage 95: budgets — and collapse costs two

The general form of Stage 94's observation, plus an unconditional fact found on the way. **No
single step collapses `u v` to `v`** (`sc_no_step_collapse`): the root cases die on absorption
(the fired result contains `v` twice, or once plus a leaf), the `appL` case on absorption, and the
`appR` case demands the same collapse one size smaller — size induction closes it. With the
zero-step case dead on absorption too: **collapse costs at least two steps**
(`sc_collapse_length_ge_two`, pinned). Stage 82 called collapse "exotic"; it now has a price tag.

The return dichotomies then go length-indexed (`sc_root_S_return_length` pinned,
`sc_root_C_return_length`): the root sandwich accounts for every step (`k₁ + 1 + k₂ = n`), the
projection splits the budget (`kL + kR = n`), and the shapes force side conditions — both left
self-embeddings are nonempty (`kL ≥ 1`, absorption), and the S-side's right projection IS a
collapse, so `kR ≥ 2`. The C-side's right projection (`y ⟶* z`) may be free: the S/C asymmetry
that Stage 89 refused to force away persists at the budget level, and it now has consequences:

- `sc_root_S_projection_length`: an S-rooted root cycle with a rootless return has return length
  ≥ 3, cycle length ≥ 4. Combined with `sc_cycle_length_ge_three`: a 3-cycle, if one exists, is
  either S-rooted with TWO root fires among its three steps, or C-rooted.
- Any k-cycle question on the S side is now arithmetic over branch budgets. The C side, where the
  right projection is free, is where short cycles must live — the next case analysis knows its
  address.

### Stage 96: RUNG 3 IS CYCLIC — the three-cycle that was hiding in the last branch

The 3-cycle question did not get a kill; it got a WITNESS. Stage 95's budgets had cornered any
S-rooted 3-cycle into carrying two root fires among its three steps (`k₁ + 1 + k₂ = 2`), and
working that branch through the injections — fire one S, fire two C, an `appL` C-fire closing —
leaves a single consistent assignment. It is inhabited. With `h = C S C`:

    S (C h) C h  ⟶S  C h h (C h)  ⟶C  h (C h) h  ⟶C·appL  S (C h) C h

Nine leaves, verified computationally before formalizing, then proved by three constructor
applications — the whole cycle is AXIOM-FREE (`SC_cycle`, `SC_not_acyclic`, pinned).

| | |
|---|---|
| `scCycH` / `scCycA` / `scCycB` / `scCycC` | the witness: `h = C S C` and the three cycle terms |
| **`SC_cycle`** | **`StepsN 3 scCycA scCycA` — {S,C} has a reduction cycle** — axiom-free, pinned |
| **`SC_not_acyclic`** | **rung 3 closes: CYCLIC** — axiom-free, pinned |
| **`sc_minimal_cycle_length`** | **the minimal cycle length is EXACTLY 3** — Stages 93–94's kills were complete — pinned |

What this settles, and how it reads back through the arc:

- **The ladder is finished.** Rung 0 acyclic, rung 1 cyclic, rung 2 acyclic, rung 3 CYCLIC — the
  two two-combinator bases `{S,B}` and `{S,C}` split in opposite directions, exactly the
  "structurally unlike" the ledger called at Stage 27. `PathEncoding.refute_of_acyclic` can never
  apply to `{S,C}`: the acyclicity route to refuting SK-hosting there is permanently closed.
- **The impossibility hunt was a search procedure.** Every failed measure, every fragment
  acyclicity, every necessary condition narrowed where a cycle could live; Stage 95's budget said
  "an S-rooted 3-cycle must look like THIS," and the only shape satisfying the constraints is the
  cycle. The frozen left, the anatomies, the budgets — none of them was wasted; they were the
  successive refinements of the witness's address. The 6-leaf census missed it by three leaves.
- **Every necessary condition is validated against the witness**: both C-fires are flat (guarded
  in-file), the cycle passes through root redexes, carries a second fire, and its S-rooted return
  holds exactly two fires. Six conditions, all consistent — the theory was correct; only its
  conjectured conclusion (acyclicity) was wrong.
- **What survives as open**: whether `{S,C}` HOSTS SK is untouched — the refutation mechanism is
  gone, but no Simulation of SK into `{S,C}` exists either. Like rung 1, cyclicity makes `{S,C}` a
  candidate host rather than a refuted one.

### Stage 97: the program review — the settled state after the ladder closed

A documentation stage, triggered by the rule Stage 86 set: the review is rankable and lands
whenever a goal-level result does. Stage 96 was one. The refreshed accounting:

- **Scale**: 32 modules, ~770 theorems, ~412 build-enforced `#guard`s plus 35 pinned axiom
  footprints, ~15,200 lines — the growth since Stage 86 is the shape-lens arc (87–96), eleven
  stages from "no term reduces to itself under a leaf" to the rung-3 cycle.
- **Goals 1–3**: unchanged (DONE / DONE / CLOSED).
- **Goal 4** (methodology): richer by an eighth `Classical.choice` leak (mechanism seven
  recurring — contradictory-hypothesis branches invite `omega` onto non-arithmetic goals), the
  equations-before-analysis discipline for indexed case blasts, and the review's new procedural
  entry: **step 4′ of the rung procedure** — when the impossibility machinery stalls with one
  surviving branch under exact accounting, instantiate the branch; unification either kills it or
  builds the witness. Rung 3 fell to step 4′.
- **The ladder**: COMPLETE. Rung 0 acyclic, rung 1 cyclic, rung 2 acyclic (not an SK host),
  rung 3 CYCLIC (acyclicity-refutation permanently inapplicable). The two two-combinator bases
  split in opposite directions. Six necessary conditions on `{S,C}` cycles survive as the
  sharpest description of its cycle space, verified against the witness.
- **STATUS header, ladder table, rung-3 bullet, and rung procedure** all rewritten to the settled
  state; the census caveat now carries its sharpest example (missed the 9-leaf cycle by three).

What remains live in the original spec: C6 (declined eighty-four times), and the questions the
ladder's completion OPENS rather than closes — `{S,C}` and `{S,I}` as candidate SK hosts, where
the refutation mechanism cannot reach and no Simulation exists either. The headline sentence is
unchanged and now rests on a finished instrument: **if S alone is universal, its encoding must be
non-injective or must fail to preserve reduction paths.**

### Stage 98: no I-like combinator — the census bound becomes a theorem, without a search

The ranked probe was "bounded search for `t` with `t x ⟶* x`"; the shape lens answered before any
search started. Both `{S,B}` and `{S,C}` rules drop exactly their own fired combinator leaf and
never PROJECT an argument — so every step result is an application (Stage 87's
`scStep_result_isApp`, now mirrored as `sbStep_result_isApp`). An I-like combinator must in
particular satisfy `t S ⟶* S`: the path cannot be empty (`t S = S` is absorption) and cannot be
nonempty (it would end at a leaf, and leaves are unreachable — `sc_steps_to_leaf` /
`sb_steps_to_leaf`). Dead, at every size:

| | |
|---|---|
| `sbStep_result_isApp` / `sb_steps_to_leaf` | the `{S,B}` mirrors of Stage 87's lemmas — axiom-free |
| `sc_no_I_on_S` / `sb_no_I_on_S` | even the single instance `t S ⟶* S` fails |
| **`sc_no_I_like`** / **`sb_no_I_like`** | **no I-like combinator at any size** — both pinned |

Two readings. Methodological: `{S,B}`'s "no I-like up to 7 leaves" was a Stage-era census result;
the unconditional theorem was always one composition away from "every step result is an app," and
nobody asked until the transport question came up — bounded evidence has a way of looking like
the best available long after it stops being so. Structural: the contrast with `{S,K}` and
`{S,I}` is exactly PROJECTION — `K x y ⟶ x` and `I x ⟶ x` can return a bare argument, which is
how those bases host leaves-from-apps and why the ladder's cyclic-by-inheritance argument worked
there. `{S,B}` and `{S,C}` are projection-free, so the define-I transport is closed
unconditionally for both, and any SK-hosting certificate for them must survive without it: SK's
erasing steps must land on encoded terms (applications), which the leaf argument does not forbid.
The hosting question stays open in both directions, now with one fewer route on each side.

### Stage 99: the second three-cycle — uniqueness refuted, classification conjectured

The ranked question — is Stage 96's witness THE minimal cycle? — has answer no. The full paper
classification runs both budget branches of both root shapes through the injections (~40 leaf
cases). The consecutive-fires branch (two root fires then a step) survives only as the h-cycle,
exactly as Stage 96 found. But the C-rooted projection branch with `y = z` and a two-step left
path has its own surviving assignment: `x = w w`, `y = z = w`, `w = S (C C)`:

    C (w w) w w  ⟶C  (w w w) w  ⟶S·appL  (C C w (w w)) w  ⟶C·appL  C (w w) w w

Thirteen leaves, disjoint from the h-cycle (leaf counts 13/12/14 vs 9/11/10), and C-rooted with
ONE root fire — the budgets' other consistent answer, inhabited too. Both cycles axiom-free.

| | |
|---|---|
| `scWCycW/A/B/B2` + steps | the witness, by constructor — axiom-free |
| **`SC_second_cycle`** | **a second 3-cycle** — axiom-free, pinned |
| **`sc_min_cycle_not_unique`** | **minimal-cycle uniqueness REFUTED** — axiom-free, pinned |
| `scRightNested_size/trans/inv` | the right-nesting toolkit |
| **`sc_no_step_right_embed`** | **no single step right-embeds its source** — the case tree's recurring kill, packaged; subsumes single-step frozen-left and every wrap kill — pinned |

**CONJECTURE (3-cycle classification).** Every root 3-cycle of `{S,C}` is a rotation of the
h-cycle or the w-cycle — equivalently, `(a, b)` with `SCRootStep a b ∧ StepsN 2 b a` forces
`(a, b) ∈ {(scCycA, scCycB), (scCycB, scCycC′), (scWCycA, scWCycB)}`-shaped instances. Status:
the case tree is fully worked on paper (this stage); every branch dies on absorption, collapse,
right-embedding, or app-vs-leaf EXCEPT the two inhabited ones. Formalizing is a Stage-94-style
equations-first blast at roughly 4× scale — mechanical, bounded, and now specified. Materiality:
it would be the program's first complete classification of a cycle space; the two witnesses
already suffice for every downstream claim made so far.

A pattern note: this is the third consecutive stage where precise formulation dissolved or
inverted the ranked question (96: kill became witness; 98: search became one-liner; 99:
uniqueness became a second witness plus a two-point classification). Exact accounting keeps
outperforming intuition about which side of a question is true.

### Stage 100: the hosting question, scoped — and rung 3 embeds in the top

The ranked deliverable was the obstruction analysis for SK ≤ `{S,C}`, and it comes with a formal
core: the DIRECTION ASYMMETRY is now a theorem. `{S,C} ≤ SK` in the weak certificate class
(`scInSK : PathEncoding RS.SC RS.SK`, pinned): `C` is implemented by the Stage 76 bracket toolkit
(`cImpl x y z ⟶* x z y` is one application of `bracketOpt_beta3_Term`), and injectivity reuses
`siInSK`'s technique with a one-level cascade — `cImpl`'s right component is `K`-headed
(`cImpl_shape`, by `rfl`), no image is `K` or `K`-headed, done. Every rung of the ladder now
path-encodes into SK: the taxonomy's upward closure is complete.

The obstruction analysis for the hard direction, recorded honestly — every candidate fails:

1. **Acyclicity refutation**: inapplicable. Stage 96 made `{S,C}` cyclic, which is exactly the
   necessary condition `not_acyclic_of_pathEncoding` imposes on a host of cyclic SK. The one
   refutation mechanism the program owns cannot touch the question.
2. **Leaf reachability**: SK reaches leaves (`K K y ⟶ K`), `{S,C}` cannot — but path encodings
   land leaves on app-shaped images, so the mismatch does not transport.
3. **Conservation**: `{S,C}` is non-erasing (morally WN ⇒ SN), SK is not (`K x Ω`) — but
   normality does not pull back along `path`, so the mismatch does not transport either.
4. **Cycle-space cardinality**: killed formally this stage — cycles pump through congruence
   (`sc_cycle_pump`, axiom-free): `app scCycA u` cycles for EVERY `u`, so both systems have
   infinitely many cycle terms and no counting refutation exists.
5. **Cycle lengths**: source cycles stretch freely along host paths; `{S,C}`'s missing 2-cycles
   force nothing.

Conclusion: SK ≤ `{S,C}` is open with NO applicable tool in either direction. A refutation needs
a genuinely new transportable invariant — something preserved by injective step-to-path maps that
SK has and `{S,C}` lacks; nothing in the program's inventory qualifies. A certificate needs K's
erasure encoded inside app-shaped `{S,C}` terms, where the tag pipeline's Simulation machinery is
the template but the non-erasing host must simulate erasure by parking garbage — the exact
inverse of the problem `bwd` solved for the tag driver (there the host computed too much; here it
cannot forget at all). That inversion is the sharpest statement of why the question is hard.

### Stage 101: the classification — the conjecture discharged at scale

Stage 99's conjecture is now a theorem, and it is the program's first complete classification of
a cycle space: **every root 3-cycle of `{S,C}` is exactly the h-cycle at basepoint A, the h-cycle
at basepoint B, or the w-cycle** (`sc_root_three_cycle_classified`, pinned), and composed with
localization, **every 3-cycle passes through a known cycle** (`sc_three_cycles_are_known`,
pinned). The proof is the Stage-94 method at ~45 leaf branches: an S-rooted return cannot project
(the budget 1 + 2 exceeds 2), so it carries consecutive fires, and only S-then-C survives — into
the h-cycle at basepoint A; a C-rooted return's sandwich survives only as step-then-fire into
basepoint B, and its projection survives only as the w-cycle, found through either placement of
its double fire.

What made ~45 branches tractable, recorded as method: (1) EQUATIONS FIRST — every hypothesis
injected to atoms before any analysis; (2) LINEAR ARITHMETIC AS THE UNIVERSAL KILL — each
injected equation becomes a linear fact over leaf counts via a defeq-ascribed `congrArg`, and
`absurd _ (by omega)` combines them, so dead branches need no rewrite-direction judgment at all;
(3) the three step-shaped kills (`sc_no_step_collapse`, `sc_no_step_right_embed`,
`scStep_result_isApp`) for what counting cannot see. The three live branches pin every variable
by unification and close by `rfl` — the same collapse-to-one-assignment that FOUND both cycles.

The audit caught the NINTH `Classical.choice` leak, and it is a new variant of the omega door:
`omega` proving a CONJUNCTION-INSIDE-DISJUNCTION goal (`k₁ = 0 ∧ k₂ = 1 ∨ k₁ = 1 ∧ k₂ = 0`)
routes through choice, while plain disjunctions of equalities are clean — verified by a minimal
experiment before fixing. The budget-splitting idiom the length arc introduced at Stage 93 is
exactly where such goals arise, so the clean form (plain-disjunction omega, per-branch arithmetic
`have`s) is now the recorded idiom.

### Stage 102: garbage parking — the design analysis, and the shredder

The design probe for hosting SK inside `{S,C}`, worked to the point where every piece is either a
theorem, a named open question, or a stated tension. The problem: `enc (K x y) ⟶* enc x` for
EVERY `y`, with `enc` injective — unboundedly many distinct host terms converging on one, in a
host where every step preserves all material except its own fired combinator leaf.

**The enabling fact, now a theorem** (`sc_unbounded_convergence`, axiom-free, pinned): unbounded
convergence EXISTS in `{S,C}`. A left-nested C-tower is a chain of C-redexes, each fire consuming
exactly one leaf, and every tower collapses to the fixed residue `C C C` (`cTower_shreds`). So
the naive impossibility argument — "a non-erasing host cannot lose arbitrary material" — is
false: it can, one leaf per step, provided the material is TOWER-SHAPED. Any refutation of
SK ≤ `{S,C}` must find a subtler invariant than erasure-counting.

**The design tensions, stated honestly:**

1. **Good garbage is bad data.** Towers self-shred — they are volatile, decaying toward `C C C`
   under any strategy that reaches them. That makes them ideal garbage (drop the `y`-material as
   towers and let reduction consume it) and useless storage (a tower-coded datum can lose its
   value to a stray `appL`). Stable data needs normal forms — partial applications, the tag
   pipeline's `mkWord` discipline — and those are precisely the shapes that CANNOT be consumed.
   A hosting construction must convert stable code into volatile garbage at exactly the K-fire,
   and nowhere else.
2. **The no-I weakness bites the interpreter route.** Stage 98 proved `{S,C}` defines no I-like
   combinator even on single leaves; the same head-variable poverty makes it UNCLEAR whether
   `λs. s a` (application-to-a-fixed-argument, the heart of fold-style data) is definable at all.
   The tag pipeline's entire data discipline (fold-coded words, selector dispatch) presumes
   pairing; `{S,C}`'s definable-operations fragment may be too weak for it. NAMED OPEN QUESTION:
   is pairing (`pair a b s ⟶* s a b` for some closed `pair`) definable in `{S,C}`? A negative
   would kill the interpreter route outright and be the sharpest λI-fragment separation the
   program has; a positive unlocks the tag-pipeline template.
3. **Convergence is necessary, not sufficient.** The shredder converges tower families; K-erasure
   needs convergence of `enc (K x y)` over ALL `y` — the encoding must ROUTE arbitrary
   `y`-structure into tower shape before shredding. That routing is itself a computation the host
   must perform without erasure, on data it cannot pair-project. This circularity — you need the
   machine to build the garbage the machine needs to discard — is the precise residue of the
   hosting problem, sharper than Stage 100's "the host cannot forget."

Standing: SK ≤ `{S,C}` remains open in both directions, now with the failure modes of both naive
routes (impossibility-by-erasure, construction-by-interpreter) mapped. The pairing question is
the next decidable-feeling probe.

### Stage 103: the pairing probe — rotation yes, selection no

Stage 102's named question, answered in three parts. The probe needed a new carrier — `SCV`,
`{S,C}` terms over opaque variables, because closed terms are not inert enough to state
"definable on arbitrary arguments" — and the shape lens then did what it has done all arc:

- **Selection is impossible** (`scv_no_single_selector`, axiom-free, pinned): no machine `T`, at
  ANY size, reduces `T a s` to `s a`. Every fire result carries two spine arguments, so `s a` is
  never the result of a step; congruence would need a step landing on a bare variable; the path
  must be empty, and it is not. Three lemmas, no induction on the machine.
- **Rotation is definable** (`scRot_beta`, axiom-free, pinned): `C C u v w ⟶* v w u`. So pairing
  exists UP TO CYCLIC ROTATION of the argument order — a consumer arriving in the MIDDLE slot is
  applied to both fields.
- **Arrival-order pairing is open**: no machine `P` with `P a b s ⟶* s a b` up to 9 machine
  leaves (census). The paper genealogy forces the last two fires (`C s b a`, reached via
  `C C b s a` or `C (C s) a b`) but the ancestor tree branches beyond; CONJECTURED impossible.

The design consequence for hosting: `{S,C}` data protocols cannot use SK-style selectors, but
rotation-convention protocols — where the handler is passed in a fixed middle position — survive
the impossibility. The interpreter route is neither dead nor open as previously stated: it is
CONSTRAINED to rotation discipline, a design regime with no precedent in the tag pipeline. The
sharpest formal separation so far between `{S,C}` and every basis the program has hosted
machines in: SK and {S,K}-fragments select; `{S,C}` only rotates.

### Stage 104: branching without selectors — the design skeleton stands

The rotation-discipline design's crux was branching: a selector-free calculus cannot erase the
untaken arm, and every data protocol needs a two-way choice. Solved, by HEAD PROMOTION under a
uniform protocol (`tag β₁ β₂ x`, both tags consuming exactly three arguments):

| | |
|---|---|
| `scTagA := C` | dispatches FIRST arm: `a β₁ β₂ x ⟶ β₁ x β₂` — one C-fire |
| `scTagB := C C` | dispatches SECOND arm: `b β₁ β₂ x ⟶* β₂ x β₁` — Stage 103's rotator re-read |
| `scTag_normal` | both tags NORMAL — inert as stored data; distinguishable |

The chosen arm becomes the head, receives the continuation `x`, and receives the UNTAKEN arm as
an ordinary argument — parked, not erased. All axiom-free, dispatches pinned.

**The design skeleton for a `{S,C}` data layer, as it now stands:**

1. **Symbols**: the two-cell tag alphabet above; n-symbol alphabets via longer C-powers (each
   C-power dispatches with a distinct promotion pattern — unverified beyond n = 2).
2. **Branching**: this stage — uniform, inert, head-promoting, garbage-parking.
3. **Words**: chained cells where each cell's tag dispatches the driver's per-symbol arms and the
   continuation carries the rest of the word — the mkWord discipline with the handler in the
   protocol's third slot instead of SK's selector position. UNVERIFIED: the chaining plumbing.
4. **Driver recursion**: self-application via S-duplication (the cycle witnesses prove the
   pattern lives); fixpoint-free selfRep needs re-derivation without K. UNVERIFIED.
5. **The garbage-slot invariant**: each simulated step parks exactly one untaken arm — a FIXED
   closed term per branch — so `enc` can carry one designated slot whose contents must reduce
   back to a constant after each step. The finitely many obligations `Jᵢ⟨G₀⟩ ⟶* G₀` are concrete
   reduction checks once the arms are fixed. UNVERIFIED, and the likeliest failure point: the
   parked arm must land in a position where those reductions can actually fire.

Standing: no piece of the skeleton is known impossible; three pieces are proved (symbols,
branching, shredding); two are engineering with named obligations. This is the first time the
hosting question has had a constructive attack with no identified obstruction — the honest odds
moved. The next stage of this thread is the word-chaining plumbing, which will either produce
`{S,C}`-encoded two-symbol words with a working traversal step, or name the obstruction.

### Stage 105: the word layer — mkWord survives translation to rotation-land

Word chaining, closed — and the failure of the obvious route is as informative as the success of
the real one. The obvious protocol (cell = gadget applied to tag and rest, arms supplied at
interrogation) requires the 4-ary permuter `M t r x y ⟶* t x y r`; the census found no such
machine up to 9 leaves, matching the pairing pattern: `{S,C}` resists gadgets that hold a stored
argument BEHIND later arrivals under a fixed head. The working protocol dissolves the gadget:
store `rest` inside the tag application, and let the tags' own fire patterns do the chaining:

| | |
|---|---|
| `scCellA_step` | `(C rest) β₁ β₂ ⟶ rest β₂ β₁` — recurse into the word, arms SWAPPED |
| `scCellB_step` | `(C C rest) β₁ β₂ ⟶* β₁ β₂ rest` — dispatch the first arm |
| `scWord` | σ₁ := b-cell, σ₂ := a-cell over b-cell, over an end-marker parameter |
| **`scWord_step_false` / `scWord_step_true`** | **the traversal theorems: per-symbol arm dispatch under one calling convention** — the arm heads, receives the parked other arm, then the remaining word |
| `scWord_normal` | words over a normal end marker are NORMAL — stable data |

All axiom-free, all pinned. The design content: swap PARITY is the selection mechanism — a-cells
rotate which arm is "first," b-cells fire whichever arm currently is — so a two-symbol alphabet
encodes as `b` and `ab`, and every symbol block ends in a dispatch that lands on the right arm.
This is the tag pipeline's `mkWord`/`STEPc` discipline reborn without selectors.

The hosting skeleton stands at FOUR of five pieces proved: symbols (104), branching (104),
shredding (102), words (105). The remaining piece is the driver: (a) the arms must re-invoke the
traversal on `rest` — recursion, without K-based `selfRep`; S-duplication is the mechanism and
the cycle witnesses prove the pattern lives, but a driver that duplicates ITSELF into the arm
position is unbuilt; (b) the garbage-slot obligations — each dispatch parks one arm, a fixed
closed term, and the machine must reduce it back to a constant slot. Both are engineering with
named shapes; neither has an identified obstruction.

### Stage 106: the re-launcher and the recycling arm — one gap from a driver

The driver probe, and the arc's compounding continues: two compositions closed most of the
remaining distance, and the second dissolved a problem the Stage 104 design had budgeted for.

| | |
|---|---|
| `scRelaunch β₁ β₂ := C (C C β₂) β₁` | applied to `rest`: three C-fires walk it into head position with both arms — `scRelaunch_beta : ⋯ r ⟶* r β₁ β₂`. Normal, storable |
| `scArm P := C (C C P)` | an arm that IS a partial re-launcher: the dispatch hands it exactly its missing slots — `scArm_step : scArm P o r ⟶* r o P` |
| **`scTraversal_step_false/true`** | **the composed full traversal step**: interrogate a word whose acting arm is a recycling arm, and the rest of the word is directly re-interrogated, arms rotated, payload installed — both symbols, one calling convention — pinned |
| `scArm_normal` | arms are storable data |

The design surprise: THE PARKED ARM IS NOT GARBAGE. Stage 104 budgeted a garbage-slot invariant
for the untaken arm — the likeliest failure point, per that ledger entry. The recycling arm
eliminates it: the dispatch's "parked" argument is exactly the re-launcher's first missing slot,
so the untaken arm becomes the next step's FIRST arm. Nothing is discarded, nothing accumulates:
the arm pair evolves as `(β₁, β₂) → (β₂, P)` where `P` is the acting arm's payload. All
axiom-free.

The single remaining obligation, sharply: PAYLOAD REGENERATION. Each traversal step installs the
acting arm's payload as the next second arm and consumes it — so a depth-`n` payload chain
supports `n` steps, and unbounded traversal needs payloads that rebuild themselves. The mechanism
must be S-duplication (`S f g x` copies `x`), and the shape is a pack `q` that, fired as some
S-redex's third argument, lands one copy as the running machinery and one as the future payload.
The no-I constraint rules out the naive quine assembly (`g q ⟶* q` needs identity), so the pack's
protocol must absorb the extra applications the calculus forces — an arity-design problem, not an
identified obstruction. If it closes, `{S,C}` hosts unbounded two-symbol word traversal, and the
hosting question's constructive half comes within reach of a genuine tag-step simulation.

### Stage 107: the driver closes — `{S,C}` hosts its first machine

Payload regeneration, discharged by a five-leaf term. The reframe that cracked it: the acting arm
need not copy ITSELF — it can copy the PARKED arm, and the queue then sustains itself with all
arms equal. The search found the machine at size five, and it is a term the program already knew:

| | |
|---|---|
| `scDup := S (C C) (C C)` | `= w (C C)` where `w = S (C C)` is the second 3-cycle's seed — the cycle engine, repurposed as the duplicator |
| `scDup_step` | `scDup o r ⟶* r o o`: the S-fire lands the parked arm in BOTH slots of a fresh re-launcher; the next C-fire assembles it exactly |
| `scRun_step` / **`scRun`** | with both arms `scDup`, the arm pair regenerates every step — **the machine walks ANY two-symbol word to its end marker** — pinned |
| `scWordS_inj` / **`tailInSC`** | **`PathEncoding RS.TailB RS.SC` — the first positive hosting certificate for rung 3** — pinned |

Every theorem in the Stage 102–107 stack is AXIOM-FREE: shredder, dispatch, words, re-launcher,
recycling arm, duplicator, traversal, and the PathEncoding itself — pure constructions.

What this settles and what it does not. Settled: `{S,C}` hosts a machine with unboundedly many
states and arbitrarily long runs — the taxonomy's rung-3 row gains its first POSITIVE entry, and
the "can a non-erasing, selector-free, I-free calculus run anything?" question is answered yes,
constructively. Not settled: the tail machine is trivial (deterministic, terminating, no
branching consequence), and the equal-arms trick that closed regeneration also ERASES the
per-symbol distinction at the arm level — both arms do the same thing, so the traversal reads the
word's structure but does not yet ACT on it differentially. A tag simulation needs arms that
differ (append different productions) while still regenerating — the queue must preserve TWO
distinct arm identities under duplication of only the parked one. That refinement — or its
impossibility — is the next question, and it is the precise residue of SK ≤ `{S,C}`.

The seed observation deserves its own line: the w-cycle (Stage 99) and the duplicator differ by
one application. Cycles and computation in `{S,C}` run on the same engine — self-application of
`S (C C)` — which is the concrete form of the intuition, standing since the ladder opened, that
cyclicity and hosting power travel together.

### Stage 108: differentiation moves into the word

The differentiated-queue probe, resolved by relocation. Negative results first, both worth their
census lines: the CATALYST route — an arm `X` with `X o r ⟶* r o X`, which is exactly
leaf-balanced for any parked arm and would preserve both identities by pure swapping — has no
witness up to 9 machine leaves; and every arm-level scheme built from the two proved primitives
(parked-copying, payload-burning) provably homogenizes the arm pair in a few steps. Arm-level
differentiation is a quine problem, and `{S,C}` keeps refusing quines.

The resolution costs nothing: per-symbol differences belong at ENCODING TIME, in the cells. And
the gadget already existed — `scRelaunch`, in its THIRD reading (Stage 103: rotator; Stage 106:
recycling arm; now): a production-carrying cell.

| | |
|---|---|
| `scPCell p rest := scRelaunch p rest` | a cell holding its symbol's production and the rest of the word |
| `scPCell_step` | `scPCell p rest ⋅ D ⟶* D p rest` — one-slot interrogation delivers both |
| **`scPCell_step_acc`** | the same fires under an accumulator: **the three-argument driver protocol `D p rest acc`** — production, remaining word, write-slot — from pure cell machinery, with the accumulator riding the passenger position — pinned |
| `scPCell_normal` | cells are storable data |

All axiom-free. The tag-machine architecture this fixes: words are chains of production cells;
interrogation is single-slot (`W D`); the accumulator (the produced future word) rides the
protocol's third position; and the driver's per-symbol work is UNIFORM — read `p`, cons it to
`acc`, re-interrogate `rest`. The two remaining obligations, both driver-internal: (a) runtime
CONS of a production onto the accumulator (assembly-with-passenger, where the passenger position
is again available to absorb); (b) driver regeneration — and the scDup transposition applies:
the driver duplicates an ARRIVING spare carried in the accumulator pair, never itself. Neither
has an identified obstruction; both are the same genre as the five compositions that closed
Stages 104–107.

### Stage 109: runtime cons — the accumulator is writable

The driver's first obligation, closed. The bare-assembly problem (every fire result glues a
passenger) had made runtime data construction look blocked since Stage 102; the resolution is a
four-fire chain where each passenger lands exactly where the next fire needs it:

| | |
|---|---|
| `scConsA := C (C C) C` | the cons engine |
| `scCons q := C scConsA q` | the gadget for payload `q` — storable (`scCons_normal`) |
| **`scCons_beta`** | **`scCons q ⋅ acc ⟶* (C q) acc` — bare, four C-fires, zero residue** — pinned |
| `scQCell_step` | the produced cell's interrogation: `(C q acc) ⋅ D ⟶ (q D) acc` |
| `scNormal_C1`/`C2` | reusable normality helpers |

The fire-by-fire anatomy, because it is the arc's thesis in miniature: fire one nests `acc` under
the engine with `q` riding as passenger; fires two and three thread the engine's own two `C`s
into head and trailing position; fire four assembles the cell with `q` as the final
passenger-turned-payload. Four passengers, four jobs, nothing wasted — the same
waste-is-input principle that produced the recycling arm and the accumulator slot.

Design consequences: the accumulator built by front-consing is itself a consumable word — its
cells `(C q) acc` have a one-fire interrogation — stored in REVERSED order, which is the
two-stack queue representation: when the front word exhausts, a reversal pass (another traversal,
same machinery) turns the accumulator into the next front. The remaining obligation for a
one-tag-step theorem is driver REGENERATION only: the orchestration (route `p` to a cons, route
`rest` to a re-interrogation) plus the scDup transposition (the driver duplicates a spare
arriving in the accumulator pair, never itself). The hosting thread's obligations have gone from
five (Stage 104) to one.

### Stage 110: the mid-spine insertion obstruction

The driver-assembly probe found the wall instead of the gadget — and mapping a wall precisely is
the arc's second-best outcome. The pile protocol crystallized first, and it is a genuine
simplification: state = `word ⋅ A ⋅ A ⋅ W₁ ⋯ Wₖ ⋅ acc`, with each step's production-wrapper
piling just behind the arms, and the queue ORDER works out — the pile accumulates LIFO and the
flip-phase fold is LIFO, and LIFO ∘ LIFO = FIFO. Everything about the tag driver then reduces to
ONE gadget: a cell delivering `[β₁, β₂, rest, W]`, i.e. its stored wrapper landing BEHIND the
later-arriving runtime arguments. That gadget is census-dead:

- fused 4-slot cell: none to 9 leaves (general search), none to 12 (C-only);
- the alternate order `[β₁, β₂, W, rest]`: none to 11;
- the 3-argument arm `A o W r ⟶* r o o W`: none to 8.

And the architectural alternatives each hit a named wall: applying wrappers to the accumulator
needs ELEMENT-CREATION (fire results make prefixes, not elements — only passengers are intact
elements, and passengers must pre-exist); onion encodings need OUTWARD GROWTH (a subterm cannot
wrap its own context); garnished arms DUPLICATE the garnish. The pattern behind all of it:
**every proved gadget edits the spine only at its front, and the passenger mechanism steps
material backward by exactly one fire-relative position** — so machine-literals stored early
cannot land arbitrarily deep behind runtime arguments that arrive later.

**CONJECTURE (mid-spine insertion).** No `{S,C}` cell machine can deliver `[β₁, β₂, rest, W]`
from a two-argument interrogation — more generally, spine positions strictly between the active
prefix and the riding tail are unreachable for stored literals. STAKES: if TRUE, the pile
protocol dies, and with it (given the other walls) plausibly every queue-growing architecture —
`{S,C}` hosting would cap near tail-machine strength, making "K is for unbounded queues" the
sharpest separation of the program and a major negative half of SK ≤ `{S,C}`. If FALSE, the
witnessing gadget (12–20 leaves, beyond blind search — hand composition required) completes the
tag driver outright. Either resolution is a headline.

Proved this stage (`scRun_tail`, `scWrap_beta`, axiom-free): the pile state SHAPE is viable —
tails ride the whole traversal untouched — and the one-fire acc-wrapper exists. The machinery is
staged on both sides of the wall; only the wall is undecided.

### Stage 111: the two regimes — the searches were sound for the model, unsound for the question

The insertion-invariant attempt produced the right analysis and the wrong-way-around conclusion,
in the best possible order: the analysis first. The member dynamics of an interrogation are
exactly three facts: fires edit the machine-headed prefix; a fire's passenger steps backward past
its `z` (the ONLY reordering primitive); and — the anchor, now formalized — when an atom reaches
the head, THE SPINE FREEZES (`scv_varHead2_step`, axiom-free, pinned): no root fire applies to a
variable-headed term, so its member sequence is permanent and only component-internal reduction
continues. Together with atoms-never-nest, this PROVES the searched statement in the model the
searches used: with `rest` and `W` opaque, nothing is ever behind the last atom until the final
fire, whose single passenger is the only literal that can land there. Stage 110's triple negative
is structural — the opaque bound is a fact, not a search horizon.

But the model was wrong for the question. The REAL `rest` is the next cell and the REAL `W` is a
wrapper — both C-HEADED COMPOUNDS. A compound in head position does not freeze; it fires. The
whole freeze-driven bound evaporates for structured components, and with it the impossibility
reading of Stage 110: a real cell may use its stored components' own firing structure as
machinery — the cell and its contents can CONSPIRE. Mid-spine insertion splits:

- **Opaque insertion: CLOSED, negative, explained** — at most one opaque literal behind the last
  atom, the final passenger.
- **Structured insertion: REOPENED** — the target `[β₁, β₂, rest, W]` with `rest`, `W` compound
  is not covered by any search run so far (they modeled both as atoms), and the weave the member
  dynamics permit (literals hiding inside compounds, unpacking at head position after riding
  backward) is exactly what the opaque model forbids.

The corrected frontier for SK ≤ `{S,C}`'s constructive half: hand-construct the structured cell —
the search space is wrong-shaped for brute force, but the member-dynamics calculus developed
here is the right tool for composition — or show the structured regime inherits the opaque
bound. The stakes are unchanged (a working cell completes the tag driver; a bound caps hosting),
but the odds moved toward construction: the freeze was the only obstruction mechanism found, and
real cells are exempt from it.

### Stage 112: the one-tag-step — the wall had a door, and the door was trivial

The structured cell, hand-built in one sitting with Stage 111's member calculus — and it is
SEVEN LEAVES plus contents, two fires, simpler than anything the searches were looking for:

| | |
|---|---|
| `scTCell W rest := C (C rest scDup) W` | the production cell — normal over normal contents |
| **`scTCell_step`** | **`scTCell W rest ⋅ A₁ ⋅ A₂ ⟶(2) rest ⋅ A₁ ⋅ scDup ⋅ W ⋅ A₂`** — pinned |
| `scDup_normal` / `scTCell_normal` | storability |
| **`scTWord_step`** | **THE ONE-TAG-STEP**: with `scDup` arms, interrogation READS the head cell, APPENDS its wrapper to the pile, ADVANCES with the arm pair regenerated — pinned |

All axiom-free. The trick is exactly what the opaque model forbids and the real system provides:
THE ARMS ARE CONSTANTS. The cell does not route the arriving arms around anything — it stores a
fresh literal `scDup` and hands the next cell `(arriving-arm, fresh-arm)`, dropping its wrapper
and the spare arriving arm into the pile. Nothing crosses, nothing freezes; the pile pattern per
step is `[W, scDup]` — fixed, so `enc` remains a function of the source state.

The three-stage arc in one line: Stage 110 proved the searches could not find the gadget;
Stage 111 proved WHY (the opaque bound is real) and that the reason does not apply to real
cells; Stage 112 built the gadget in the real regime. The mid-spine insertion question is now
fully resolved: impossible for opaque literals, two fires for structured cells.

What remains for a full tag Simulation into `{S,C}`: the FOLD phase — when the front word
exhausts, the end marker must consume the pile `[W₁, scDup, W₂, scDup, …]` and produce the next
front word. The pile is a known alternating pattern, the wrappers are one-fire appliers, and the
end marker is an encoding-time machine: this is a traversal design of the same kind as
everything since Stage 105, with named gadgets for every piece. After that: the tag Simulation
assembles, and the question "does `{S,C}` host genuine tag systems?" — the constructive half of
SK ≤ `{S,C}` — is within reach of ordinary stage work.

### Stage 113: multi-wrapper cells, and the fold's wall named

Two deliverables: the easy extension, and the honest scoping of what is not easy.

The extension (`scTCell2`, `scTCell2_step`, axiom-free, pinned): multi-symbol productions are
LAYERING — each extra C-layer in a traversal cell drops one more wrapper into the pile, one fire
per layer, arms sustained throughout. `scTCell2` covers two-symbol productions (the largest tagAB
needs); the pattern iterates to any arity. Group-internal pile order is an encoding-time choice.

The scoping, with two new structural facts:

1. **The spine's last member is permanent.** Fires insert `spine(x), z, y` strictly before the
   trailing tail; nothing, ever, lands behind the final member. Consequence: the pile is LIFO by
   necessity — and by the Stage 110 design, LIFO fold of LIFO pile gives FIFO, so the order is
   right. (This also retroactively sharpens111's member calculus: three moves, one terminator,
   one permanence.)
2. **The fold's wall**: the fold must maintain the accumulated next-front-word across steps, and
   the accumulator must be a protected ELEMENT (safe from prefix fires) — but every assembly
   gadget produces live PREFIXES: `scCons q acc` yields `(C q) acc` as a prefix which, the moment
   the fold's trailing material arrives behind it, is a C-redex again and fires wrongly. Element
   status comes only from passenger-hood, and passengers must pre-exist — the same
   element-creation circle as Stage 108, now precisely located at the fold.

Candidate route, recorded: make the cascade harmless instead of preventing it — production
payloads valued in TAGS (`C`, `C C`), so the "wrong" continued fires stay machine-headed and can
be choreographed as part of the fold protocol itself (the cascade becomes the fold). This is a
genuine design problem of the Stage 104–112 genre, not one-sitting assembly; it goes to the
ranking as its own thread. The hosting construction stands at: run phase DONE (one-tag-step, any
production arity), fold phase SCOPED with named wall and candidate route.

### Stage 114: the program review — the hosting thread, accounted

A documentation stage, overdue by its own rule (five goal-level results since Stage 97, the
review deferred four times for hot construction work — the deferrals were correct individually
and wrong cumulatively; the rule now reads "review within three stages of a goal-level result").
The refreshed accounting:

- **Scale**: 32 modules, ~843 theorems, ~439 build-enforced `#guard`s plus 62 pinned axiom
  footprints, ~17,100 lines. Growth since Stage 97 is the classification (99–101) and the
  hosting thread (98–113). RungTermination.lean is now ~3,700 lines and holds three distinct
  research arcs; splitting it is deferred until the fold thread settles (moving stable theorems
  mid-thread invites churn).
- **STATUS restructured**: the rung-3 ladder row had accreted to six kilobytes of hosting
  material; it is slimmed to the cyclicity verdict plus classification, and THE HOSTING THREAD
  is now its own section — a capability table (twelve rows, every entry axiom-free), the
  model-bound-edge-construct method note, the member calculus (three moves, one terminator, one
  permanence), and the fold's named wall.
- **The axiom-free observation, made explicit**: the entire hosting stack — every gadget,
  every step theorem, and the PathEncoding `tailInSC` itself — depends on NO axioms at all.
  The cycle-space theorems needed `[propext, Quot.sound]` (they argue by contradiction over
  Prop); the hosting theorems are constructions, and constructions are proofs Lean checks by
  computation. The program's positive results are literally programs.
- **Goals**: 1–3 unchanged (DONE/DONE/CLOSED). Goal 4's leak catalogue stands at nine across
  ten doors; no new leaks since Stage 101 — fourteen consecutive clean stages, the longest run,
  attributable to the construction-heavy diet (constructions cannot leak).
- **The ladder's afterlife**: closed at Stage 96, the ladder now reads as the SETUP for the
  hosting thread — the cycle witnesses supplied the seeds (`scDup` is the w-cycle's engine),
  the shape lemmas closed the case analyses, and the impossibility machinery became the search
  and construction toolkit. The spec's "each rung a publishable partial result" undersold it:
  the rungs composed.

What remains live: the fold thread (the last engineering before a tag `Simulation` into
`{S,C}`), the arrival-order pairing conjecture, C6 (declined 101 times), and the headline
sentence — unchanged, resting on a larger instrument: **if S alone is universal, its encoding
must be non-injective or must fail to preserve reduction paths.**

### Stage 115: one-way data flow — the fold's true shape, and a correction

The fold-cascade sitting returned structure instead of a gadget, and the structure is decisive.

**The correction first, because the program's ledger exists for exactly this.** Stage 111's
prose invariant — "atoms never nest into compound elements" — is FALSE as stated: an S-fire with
an atom in g-position creates the member `(g x)`, a compound with the atom at its head. The hole
is witnessed in-file (a two-line constructor application). The searches were sound (they explored
those fires); only the prose over-claimed. The refined invariant: atoms occur bare in argument
position OR at member heads. Re-derivation of the downstream results: head-position atoms freeze
the spine on flattening (`scv_varHead2_step`, machine-checked, untouched), and the
one-literal-behind bound survives — the only new escape shape is `[β₁, u, β₂, W]` freezes with
`u ≠ β₂` (constructing `app β₁ β₂` would need an atom-duplicating S-fire, forbidden), which does
not reach the 4-member target. Both Stage 111 conclusions stand; the invariant that proved them
needed a third clause.

**The deepening: elements are genetically closed.** Every argument-position subterm of every
reduct descends from an argument-position subterm of the initial term. The mechanism is visible
in the fire shape itself: `[C, x, y, z | T] → spine(x) ++ [z, y] ++ T` — element contents
FLATTEN onto the spine (elements → spine), and nothing ever assembles spine material back into
an element (the assembled `(x z)` pairings are function-position prefixes, permanently). Data
flows one way. CONSEQUENCE: the fold cannot build a nested next word from pile members — not
"we lack the gadget" but "the direction of data flow forbids it." The nested-word architecture
(Stages 105–113's front word) is a GENERATION-ONE structure: it exists because `enc` built it at
encoding time, and nothing at runtime can ever rebuild its like.

**The surviving architecture: boustrophedon.** The pile itself must BE the next word, consumed
from its front — which reads generation n+1 in reverse of its production order. Alternating-
direction reading is forced. The open question this reduces hosting to: are
ALTERNATING-DIRECTION TAG SYSTEMS (read left-to-right, then right-to-left, flipping per
generation) universal? They are two-stack-flavored (the machinery IS a stack plus a read
direction), which smells universal, and the simulation overhead is a per-generation phase bit —
encodable in the cells. This is now a QUESTION ABOUT TAG SYSTEMS, not about `{S,C}`: the host
machinery for boustrophedon consumption exists (flat cells, Stage 112's constants trick). If
boustrophedon tag is universal, `{S,C}` hosting of a universal machine is within the toolkit;
if it degenerates, the one-way flow theorem becomes the negative half of SK ≤ `{S,C}`.

### Stage 116: the stack, not the shuttle — and decidability as the frontier

The boustrophedon probe falsified its own premise in the first hour, which is the probe working
as intended. Tracing the actual induced dynamics of the flat machine: a consumed cell pushes its
production wrappers at the spine front, and the NEXT consumption is also at the front — push and
pop interleave, so there are no generations to alternate. The machine is a STACK: pop `σ`, push
`reverse(P(σ))` — monogenic PREFIX REWRITING over a finite wrapper alphabet. Generational
separation (true boustrophedon) would need a barrier the pile cannot have: pushes land at the
fire-front, the fire-front is the only access point, and the last member is permanent. Stage
115's "surviving route" was mis-shaped within a day of being named — the census-caveat culture
(bounded, modeled, and now MIS-INDUCED) earns its fourth qualifier.

The reframe this forces is bigger than the correction. A stack process with finite alphabet and
finite control is pushdown-flavored, and pushdown reachability is decidable — so the honest
question is no longer "which tag variant can `{S,C}` host?" but **"is `{S,C}`-reachability
decidable?"** The formal core shipped today (Defs.lean, axiom-free, `steps_iff` pinned):

| | |
|---|---|
| `Simulation.steps_iff` | reachability between encoded states is EQUIVALENT to source reachability — `fwd_steps` one way, `bwd` the other; the five-field certificate finally uses `bwd` for something structural |
| `Simulation.transferDecidable` | a decision procedure for the host's reachability decides the source's |

Consequence: a `Simulation` of SK into ANY reachability-decidable host would decide
SK-reachability (undecidable — external, cited not checked, as the repository has always scoped
such facts). So `{S,C}`-DECIDABILITY, if provable, closes the negative half of SK ≤ `{S,C}` at
the Simulation class — the certificate class the program's positive results live in. The
evidence toward decidability: the one-way-flow law (elements never reassemble), the
member-calculus's three moves, the pushdown shape of every interrogation architecture found.
The evidence against: S-duplication clones compound members wholesale, and cloning is not a
pushdown move — the honest frame for `{S,C}`-reduction is the process-rewrite-systems hierarchy
(between pushdown and Petri-flavored classes), where decidability boundaries are delicate and
the question is genuine research. Either answer is a program headline: decidable ⇒ SK has no
Simulation into `{S,C}` and "K buys undecidability"; undecidable ⇒ the proof itself will exhibit
the computational power the hosting thread was hunting.

### Stage 117: exact conservation — the fragment square closes

The decidability probe's first slice, and the cleanest fragment theorem of the program: **every
C-fire loses exactly one leaf** — its own fired `C`, nothing else — so the C-fragment obeys
exact conservation, and everything follows by arithmetic:

| | |
|---|---|
| `SCStepC` / `RS.SCC` | the C-fragment: `{S,C}` without S-fires; includes into the full system |
| **`scStepsC_conservation`** | **a fragment path of length `n` loses exactly `n` leaves** — pinned |
| `scStepsC_length_lt` | the fragment terminates: paths shorter than the starting leaf count |
| **`SCC_acyclic`** | **the fragment is acyclic: every full-system cycle fires an S** — pinned |
| `scStep_leafCount_dichotomy` | every step loses exactly one leaf or is non-decreasing; the non-decreasing steps are exactly the S-fires |

This closes the FRAGMENT SQUARE: the S-only fragment was acyclic (cycles need C — Stage 27-era),
and now the C-only fragment is acyclic (cycles need S). Neither combinator alone loops; the
loop, like everything else unbounded in `{S,C}`, is a JOINT effect — S supplies material
(duplication), C supplies arrangement (permutation), and the witness cycles spend them in exact
balance (the h-cycle: one S-fire's +2 against two C-fires' −2).

The location statement for the decidability question: C-fragment reachable sets are finite
(strictly decreasing leaf count, finite branching), so fragment reachability is decidable in
principle — the enumerator is Stage 49–58-genre engineering, unbuilt. Everything beyond finite —
cycles, unbounded traversal, the hosting machinery — lives in S-duplication. Full-`{S,C}`
decidability is therefore exactly the question of ACCOUNTING S-FIRES: whether the material
S-fires inject is structured enough (the member calculus says duplicated material enters as
intact elements with genetically-closed contents) that reachability stays decidable, or whether
duplication-of-compounds crosses into undecidable process-rewriting territory. That question is
now stated with all its supporting laws machine-checked; it is the program's live frontier, and
both answers remain headlines.

### Stage 118: the two-sided speed limit

The S-accounting probe, honestly narrowed and exactly quantified. Narrowed: the member-sequence
abstraction (finite alphabet + copy) collapses — S-fires build new members from old, so the
alphabet compounds into full terms; and non-erasing TRSs are Turing-complete in general, so
non-erasure alone decides nothing. What `{S,C}`'s specific rules give, exactly:

| | |
|---|---|
| **`scSteps_shrink_le`** | **the shrink limit: a length-`n` path loses at most `n` leaves** — no step loses more than its own fired `C` — pinned |
| `scStep_growth` | no step more than doubles the leaf count |
| **`scSteps_growth_le`** | **a length-`n` path grows by at most `2ⁿ`** — pinned |

With Stage 117's conservation, every `{S,C}` path is now metered on both sides. The shrink limit
is the anti-erasure law quantified, and it is the sharpest single contrast with SK the program
owns: K erases mountains in one step; `{S,C}` pays retail, one leaf per step, always. Whatever
undecidability `{S,C}` might have cannot come from hiding computation in erased intermediates —
any large intermediate must be paid down visibly, step by step, in the path length.

The decidability landscape after three probe stages: the C-fragment is finite-reachable
(conservation); the full system is two-sided-metered (this stage); the named missing
infrastructure is SC-CONFLUENCE (the SK proof is the template — parallel reduction, orthogonal
rules) and the BOUNDED-INTERMEDIATE question (does `t ⟶* u` ever require intermediates
essentially larger than `t` and `u`? — the metering makes largeness expensive but not
impossible). Confluence plus a bounded-intermediate theorem would yield a decision procedure;
a counterexample to bounded intermediates would be the first sign of real computational depth.

### Stage 119: Church–Rosser for `{S,C}`

The SK proof, transported arm for arm (Takahashi: parallel reduction → complete development →
triangle → diamond → strip). `SC_confluence` and `sc_nf_unique` land at `[propext]`, exactly
SK's footprint. The structural difference the transport exposed: both `{S,C}` rules are 3-ary
and non-erasing, so the C-development keeps all three pieces developing where K discarded one,
the two-argument head shapes are plain, and the triangle's app-case has two SYMMETRIC redex
sub-cases instead of SK's asymmetric pair — the proof is more uniform than its template. Also
banked: `scSteps_appR` and `scSteps_congApp`, the missing congruences. For the decidability
program: normal forms are now unique, so bounded search is meaningful, and any standardization
or normalization argument has its prerequisite.

### Stage 120: the normal forms of `{S,C}`

`SCNF_iff` (pinned): a `{S,C}` term is normal exactly when every spine carries at most two
arguments — the rung-3 analogue of `SNF_iff`, proved by the standard two-direction argument
(shape blocks every fire; steplessness forces the shape, with the three-argument case exhibiting
its own redex). With `sc_nf_unique`, "the" normal form is a well-defined, recognizable object.
Retroactive dividend: every hosting gadget — tags, cells, arms, words — is spine-width-≤-2 by
construction, which is WHY the storability lemmas kept being easy.

### Stage 121: bounded reachability is decidable

The SK bounded-region template (Stages 49–58), transported: `scSucc` (the verified one-step
successor function, sound and complete against `SCStep`), `RS.stepsN_last` (the generic
last-step peel, completing the StepsN inversion kit), and `scReachFrom_iff` (pinned) — the
n-step closure computes exactly the ≤-n cone, making bounded reachability `Decidable`. The
decidability program now has all its tools staged: conservation and speed limits (117–118),
confluence and unique normal forms (119), the normal-form shape (120), and the decision
procedure for any bounded region (121). Everything reduces to ONE question: are intermediates
on a `t ⟶* u` path boundable in `t` and `u`? A bound plus the shrink limit bounds path length,
and `scReachWithin` decides reachability outright; a counterexample family is the first genuine
computational-depth witness. This is the cleanest the frontier has ever been stated.

### Stage 122: S-count conservation, and the pairing deadlock

Formal: `scStepC_countS` (C-fires preserve the S-count exactly — they kill only their own `C`)
and `scStepsC_invariant` (the C-fragment's two-component law: S-count constant, leaf count −1
per step). Paper, upgrading Stage 103's conjecture to a proof-sketch at theorem confidence: the
ARRIVAL-ORDER PAIRING DEADLOCK. Relative member order changes only by backward crossings
(the member calculus's one reorder move); a crossing of `Y` behind `s` has configuration
`[C, machine, Y, s]` — positions one through three fully occupied by the leaf `C`, a var-free
machine member (vars in argument position are bare; var-headed members freeze wrong on
unpacking), and `Y` itself — so the OTHER variable must already sit behind `s`. Neither
variable's crossing can be first: `s` never reaches the head, and `P a b s ⟶* s a b` has no
witness at any machine size. The census bound (Stage 103, ≤ 9 leaves) is thereby explained
structurally, like every census bound this program has eventually caught up with. Formalizing
the deadlock = formalizing member positions; named as the thread's next formalization target.

### Stage 123: the member-position calculus, machine-checked

`SCMembers.lean`: every term is its spine head applied to its member list (`SCV.recon`), and —
the load-bearing theorem — `scvStep_members` (`[propext]`, pinned): every step is an S-fire on
the first three members, a C-fire on the first three members, or one member stepping in place.
Nothing else can happen. The prose theory that carried fifteen stages is now infrastructure; the
crossing lemma, the bare-vars invariant, and the pairing deadlock are formalization targets
sitting one theorem deep on this one. First-try green, whole module — the sign of a theory whose
statements were forced by use before they were written down.

### Stage 124: variable counts are monotone

The pruning law every search has used since Stage 103, machine-checked: `scvStep_countVar` (the
exact per-step law: preserved, or an S-fire adds its third argument's count),
`scvSteps_countVar_mono` (pinned), and the squeeze (endpoint-equal counts force per-step
preservation — the crossing lemma's hypothesis, derived not assumed). The stage also caught its
own gap pre-prose: the S-fire CAN move a last-position variable by duplicating it, so the
crossing configuration is forced only on count-preserving paths — the corrected lemma order is
counts first, crossing second.

### Stage 125: the crossing configuration, formalized

The deadlock's engine is a theorem: `scv_cross_last` (pinned) — on a count-preserving step with
count one, moving any member behind a last-position variable forces the source into exactly
three members with head `C`, and the result's head is the old first member's head. Nine branches
through the member-action characterization; the S-fire-duplicates-the-variable branch dies on
direct counting, every second-occurrence branch on `two_vars_dead` (the count bridge), the
internal branches on vars-don't-step and results-are-apps. The supporting kit (`appList` laws,
count-sum algebra, the bridge) is the member calculus's standard library. Remaining for the full
pairing impossibility: the path-level induction iterating this lemma to the `s`-headed target —
prose at Stage 122 confidence, now with its hard step machine-checked.

### Stage 126: the last-variable invariant

The deadlock's path glue is a theorem: `scv_lastVar_step` (pinned) — on a count-preserving step
with count one, a last-position variable either stays last or the source was the three-member
C-fire configuration — and `scv_lastVar_steps` (pinned), its lift along `RS.SCV.Steps`: the
variable rides the tail until the one configuration that can consume it, returned with its full
sandwich (the path to the configuration, the step out of it, the path onward) for the
continuation analysis. The step lemma is `scv_cross_last`'s sibling with the branch polarity
inverted — the nonempty-tail branches are now the good cases, and only the S-fire-duplicates
count kill carries over. The path lift threads `scvSteps_countVar_squeeze` at every step. What
remains for the pairing impossibility: the continuation analysis — the consumed variable's
successor is headed by the old first member, and the other two count-one variables have no legal
home in a three-member C-spine.

### Stage 127: the funnel

The deadlock's skeleton is assembled: `scv_pair_funnel` (pinned) — every pairing path
`P a b s ⟶* s a b` (machine `P` free of the three variables) threads the needle: it reaches the
var-2 crossing configuration `C x y s`, fires it to `(x s) y`, continues to the CANONICAL
PREDECESSOR `C s b a`, and fires that into the target. The configuration arrives counted out:
`x` is machine-headed (`scv_varHead_frozen`, pinned `[propext]` — a variable at the spine head
stays there forever, so a var-headed `x` could never reach the C-headed predecessor), neither
`x` nor `y` contains `s`, and the two payload variables are split one-each across `x` and `y`.
The predecessor is unique (`scv_pair_pred`, pinned): S-fires and member-internal steps would
place an application among the target's all-variable members, so the only step into `s a b` is
the root C-fire from `C s b a`. What remains for `scv_no_pair`: the continuation analysis — the
segment `(x s) y ⟶* C s b a` must move BOTH payload variables behind `s` while `s` itself
returns to third-from-last position, and the positional invariant (bare vars, head exception)
says the member traffic cannot do it. That is Stage 128's brick.

### Stage 128: the dead ends

The closure's supporting kit: `SCV.Stuck` (a variable heads the term or heads a compound
member) with STUCKNESS IS FOREVER (`scv_stuck_step`/`scv_stuck_steps`, pinned `[propext]`) — a
committed member never fires internally, never sheds arguments, and every root fire promotes,
carries, appends to, or steps it in place. Since `C s b a` has head `C` and three bare-variable
members, nothing stuck and nothing var-headed ever reaches it (`scv_stuck_no_pairPre`,
`scv_varHead_no_pairPre`). Plus the exact root-S-fire count law with arbitrary tail
(`scv_sfire_count`) — the duplication kill. The consequence (Stage 129's floor): on a
count-preserving pairing path, every term is frozen, stuck, or has ALL THREE variables riding
as bare top-level members — and the first two never reach the predecessor. Verified
computationally before formalization: 191,115 reachable states, all machines to 7 leaves, zero
violations of the trichotomy, and the ordering invariant (a, b ahead of s) held on every live
state.

### Stage 129: ARRIVAL-ORDER PAIRING IS IMPOSSIBLE IN `{S,C}` — the deadlock, closed

`scv_no_pair` (pinned): no machine `P`, however large, reduces `P a b s ⟶* s a b` on opaque
arguments. Conjectured at Stage 103 from a census bound (≤ 9 leaves); now a theorem at every
size. The proof is ONE INVARIANT: `Ahead` — both payload variables sit ahead of `s` in the
member list. It is inductive on count-preserving steps up to commitments (`scv_ahead_step`):
the only fire that could break it is a root C-fire with `s` third, but `Ahead` puts both
payloads in the two slots ahead, so one occupies first position and is PROMOTED — stuck
forever (Stage 128), never reaching the target's unique predecessor `C s b a` (Stage 127).
S-fires cannot move `s` (first promotes, second nests, third duplicates — `scv_sfire_count`);
member-internal steps leave the split intact (variables do not step). At `P a b s` the
invariant holds; at `C s b a` both payloads sit BEHIND `s`; every pairing path ends through
`C s b a`. Contradiction. Notably: the count-1 hypotheses proved unnecessary — count
PRESERVATION alone kills duplication, and var-injectivity kills the two-payloads-one-slot
configurations. Stage 122's circular-crossing argument ("each crossing demands the other
first") is subsumed: the formal invariant needed no circularity analysis at all, because the
crossing configuration self-destructs by promotion. The assembly built first-try green.

### Stage 130: program review (the Stage 114 rule, triggered by Stage 129)

Numbers: 36 modules, ~916 theorems, 371 `#guard`s + 83 pinned footprints, ~19,100 lines, zero
warnings, axiom budget `[propext, Quot.sound]` or less throughout, hosting stack still
axiom-free. The autonomous run (119–129) held the conventions: every stage a feat+docs commit
pair, every headline pinned, two self-corrections caught in-run (SCNF_iff pin, scvStep_members
pin), verify-before-formalize used twice (191k-state trichotomy check; the census refresh).
Goals 1–2 remain DONE; Goal 3 (pure-S decidability) remains closed positive; the `{S,C}`
decidability frontier — bounded intermediates — is the standing open question inherited by the
next arc. Thread re-ranking coming out of the review: (1) the IMPOSSIBILITY FAMILY — the
`Ahead`/`Stuck` machinery is order-agnostic between payloads and should retire the other
arrival orders and arity variants in one consolidation stage, completing the interrogation
wall as a theorem cluster; (2) bounded intermediates; (3) the fold/Simulation architecture
question stays parked (genetic closure); C6 stays declined. Meta-observation for Goal 4: five
eleven-branch case analyses now ride one characterization theorem (`scvStep_members`), each
landing in ≤ 2 build iterations — the calculus's proofs have become PLUMBING, which is the
strongest evidence the abstraction is right.

### Stage 131: the impossibility family — the wall's exact edge

The interrogation wall is now a CLUSTER with a witnessed boundary. Impossible (pinned): both
s-headed arrival orders — `scv_no_pair` (`s a b`, Stage 129) and `scv_no_pair_swapped`
(`s b a`) — via the generic predecessor lemma `scv_sel_pred` (the only step into `s x y` on
variable arguments is the root C-fire from `C s y x`, ANY indices; subsumes Stage 127's
concrete version). Possible (pinned, AXIOM-FREE, a two-constructor term): payload-headed
rearrangement — `scv_swap_reachable`: the machine `C C` reduces `C C a b s` to `(b s) a` in
two fires. So `{S,C}` machines can reorder and apply opaque arguments freely — as long as a
PAYLOAD ends up at the head. The wall is exactly about `s` reaching the head: what a selector
needs and what `{S,C}` cannot do. The census explanation is complete: Stage 103's bounded
searches failed at every size for a structural reason now stated as three theorems, one of
them positive.

### Stage 132: the mountain — bounded intermediates has a floor

The `{S,C}` decidability frontier is now stated precisely and has its first hard datum.
`RS.StepsLe` (generic): paths whose every term stays within a size bound, with the kit
(`head_le`, `toSteps`, `weaken`, first-step inversion) and `RS.Steps.exists_le` (pinned,
`[propext]`): every path is bounded by SOMETHING — the frontier question is exactly whether
that something is a function of the endpoint sizes. The datum, machine-checked: THE MINIMAL
MOUNTAIN. `S (C S) S (S S) ⟶* S (S (S S)) (S S)`, six leaves each (`scMt_steps`, axiom-free),
yet the source's only step climbs to seven (`scMt_forced`, via the verified successor) — so
`sc_no_max_bound` (pinned): the identity bound fails, every path exceeds both endpoints.
Behind it, the probe (minimax-bottleneck Dijkstra, all starts to 8 leaves): forced excess 1 at
six leaves, 3 at seven, 23 at eight — a 31-leaf pass is REQUIRED to reach some targets as
small as three leaves. Any frontier bound `f` needs `f(8,8) ≥ 31`; the blow-up-then-collapse
is the phenomenon, and its growth rate is the question — if `f` exists and is computable,
reachability is decidable (`scReachWithin` + the speed limits); if mountains grow beyond every
computable bound, `{S,C}` reachability is undecidable and the Simulation-class negative half
closes at rung 3.

### Stage 133: the pigeonhole and the capped engine

Toward the frontier backbone (`computable bound ⟹ decidability`): `List.nodup_length_le`
(constructive pigeonhole, pinned) and `scReachCapped` (the capped reachability engine —
duplicate-free saturation of `scSucc` under a leaf-count cap) with SOUNDNESS and COMPLETENESS
(`scReachCapped_sound`, `scReachCapped_complete_start`, pinned): the engine's cone is exactly
the capped-reachable set, fuel-indexed. TENTH `Classical.choice` leak, a first of its kind:
core's `List.erase` lemmas (`length_erase_of_mem`, `mem_erase_of_ne`) carry choice — every
prior leak was tactic-generated; this one ships with the library. Hand-rolled `listRemove`
with its two lemmas keeps the budget. Deep probe data (behind the stage's ranking): the 8-leaf
champion's bottleneck-optimal crossing is 71 steps with a 31-leaf peak and multiple re-ascents
— the profile of a computation, not a detour. Remaining for the backbone: term enumeration by
leaf count, saturation via the pigeonhole, and the assembly `sc_decidable_of_bound`.

### Stage 134: the backbone — a computable bound implies decidability

`sc_decidable_of_bound` (pinned): for ANY function `f` of the endpoint leaf counts that bounds
witnessing paths' intermediates (`RS.StepsLe`), `{S,C}` reachability is decidable — by
enumeration of the capped universe (`scEnum`/`scEnumLe`, Census-style budget recursion,
completeness proved), pigeonhole saturation of the capped engine (a stable round exists within
fuel `|scEnumLe c|`, constructively — no choice, no minimum extracted), and list membership.
Unconditionally: CAPPED reachability is decidable (`scStepsLe_decidable`, pinned). The Goal-3
frontier at rung 3 is now a single sharp alternative: either some computable `f` bounds the
mountains (then reachability is decidable and the negative Simulation half closes), or the
mountains outgrow every computable bound (then `{S,C}` reachability is undecidable — and the
hosting thread's machinery is the natural instrument for proving it). Stage 132's data pins
the floor: `f(6,6) ≥ 7`, `f(8,8) ≥ 31`.

### Stage 135: the glider — deterministic unbounded growth at eight leaves

`sc_glider` (pinned): `S (S S S) S (C (S S))` reaches terms of EVERY size. The engine is the
three-fire self-similar loop `scCore_pump` (axiom-free): with `p = S (C (S S))`, the core
`p p p` fires S-C-S back into `S p (p p p)` — itself, one wrapper deeper; sizes run `12 + 5k`.
NON-CYCLIC DIVERGENCE: all previously known `{S,C}` divergence was cyclic (h-/w-cycles, size
constant); the glider grows forever and never returns. Probe findings: the forced-march depth
(unique successor at every step) explodes with size — 0, 1, 2, 4, 12, 60+ at sizes 3–8 — and
the glider's march was traced 1500 steps without a single branch: `{S,C}` at eight leaves runs
deterministic, non-terminating, linearly-growing computation. Frontier consequences: reachable
sets of small terms are INFINITE (the capped engine is a necessity, not an optimization), and
the glider is the simplest specimen of the phenomenon the mountains, the speed limits, and the
hosting gadgets all orbit — sustained work between small endpoints.

### Stage 136: glider determinism — no normal form

The trace is a theorem: the glider's trajectory is EXACTLY five shapes (`GliderTraj` — the
seed, one intermediate, and the three phases under any number of wrappers), each with a
singleton successor list, parametrically in the wrapper count (`scSucc_wrap`: wrappers are
inert; `scSucc_wrapN`: singletons survive wrapping; the phase transitions are `rfl`). Hence
`scGlider_deterministic` (pinned) and `scGlider_no_normal_form` (pinned) — the first
machine-checked normal-form-free term in `{S,C}`. Cycles never certify normal-form-freeness
(a cyclic term may normalize down another path); determinism leaves no side exit. `{S,C}` at
eight leaves: deterministic, non-terminating, linearly growing, and now fully certified.

### Stage 137: fixpoint detection — unreachability by computation

`scReachCapped_detect`/`scReachCapped_excludes` (pinned): one stable saturation round — a
DECIDABLE check — certifies the capped engine's cone complete, so non-membership excludes
every capped path. `scMt_no_capped_path` re-certifies the minimal mountain purely by `decide`.
Machine-checked mountains are now one `decide` away wherever the capped space is
kernel-tractable. The control probe (with its instructive incident: the first version reported
TWO normal forms from one start — impossible under the proven `SC_confluence`, which exposed
the probe's bug before any conclusion shipped) confirms, exhaustively and with unique-NF
sanity asserted: 164 FUELED MOUNTAINS at machine size ≤ 6 over `C C`-towers — the star
`S (C (S C S)) S` takes fuel-`k` inputs of size `10 + 2k` through reachable peaks `34 + 28k`
and strongly normalizes to 5–7 leaves. Bounded, modeled caveats: peaks are BFS-maxima (not
yet minimax), fuel ≤ 4, one unit shape. The control question (make the pump HALT) has a
computational answer — fueled machines exist in abundance; what remains is whether fuel can be
made to encode arbitrary computation.

### Stage 138: the ledger audit

Registry swept against the run. Corrections: C1(a)'s registry header still said "probed
(open)" — it was PROVED at Stage 43 (`c1a`, pinned); stale for ninety-five stages because
stage entries are append-only and nobody re-read the header. C6 RETIRED after 124 consecutive
declines (scope decision, not resolution; rationale in its section). The registry now reads:
C1(a) proved, C1(b) proved, C2 proved, C3 retired (artifact), C4 proved, C5 proved, C6 retired
(scope). Named open questions swept: the pairing question (Stage 102) is ANSWERED — impossible
for both s-headed orders (Stages 129/131), possible payload-headed; the `{S,C}` decidability
frontier stands as the program's one open question with goal-level weight, now equipped with
its backbone (`sc_decidable_of_bound`), floor (mountains), and instruments (capped engine,
fixpoint certificates); the fold/control question stands as the identified missing piece on
both the hosting and undecidability sides, with fueled machines (Stage 137) as its newest
evidence. Rule added: REGISTRY HEADERS ARE PART OF EVERY REVIEW — a review that only reads
STATUS.md can miss a stale conjecture header, as this one did for ninety-five stages.

### Stage 139: the frontier, well-posed — decidable ⟺ bounded

`sc_decidable_iff_bound` (pinned): `{S,C}` reachability is decidable IF AND ONLY IF some
computable function of the endpoint sizes bounds the intermediates of witnessing paths. The
forward direction is Stage 134's backbone; the converse (`sc_bound_of_decidable`, pinned)
assembles a bounding function from any decision procedure — decide each same-size pair over
the verified enumerator, then search upward for an admitting cap (terminating by `exists_le`;
the searcher is a hand-rolled choice-free find, since core has no `Nat.find` — `Acc.rec`
eliminates into data without choice, and proof irrelevance makes the assembled cap independent
of the reachability proof). The program's one open goal-level question is now one equivalence.
Everything known presses on it from both sides: mountains force the bound above `max` and
probe-floor `f(8,8) ≥ 31`; the glider shows infinite reachable sets; the fueled machines show
controlled work; the hosting stack is raw material for a reduction. Either resolution closes
rung 3.

### Stage 140: the forced-march toolkit — the tall mountain

Mountains no longer need state-space saturation. A forced (unique-successor) prefix is shared
by EVERY path, so `scForced_mountain` (pinned) certifies unreachability-under-cap from a chain
check — and the chain itself is COMPUTED (`scForcedMarch`, provably forced generically by
`scForcedMarch_forced`: iterate the verified successor, no per-instance literals). Dually
`scChained_steps` (pinned) turns any computed reduction into a `Steps` theorem, cost linear in
the path. Instantiated: THE TALL MOUNTAIN — `S S C (S (C S S)) C` (8 leaves) marches forced
for 49 steps to a 44-leaf peak, then branches to a 32-leaf target seven checked steps later
(`scMt2_steps`, `scMt2_no_capped_path`, pinned). FLOOR THEOREMS (`sc_bound_floor_6`,
`sc_bound_floor_44`, pinned): every valid bounding function for the frontier equivalence obeys
`f(6,6) ≥ 7` and `f(8,32) ≥ 44` — the first pinned quantitative constraints on the
equivalence's `f`, and a template: any forced-prefix specimen the probes find is now one
`decide` from joining the floor.

### Stage 141: the march hierarchy — the glider never stalls

`scGlider_march_unbounded` (pinned, `[propext]`): the computed forced chain from the glider
seed has every length — the trajectory's singleton successors mean `scForcedMarch` never hits
a branch. The forced-march "busy beaver" at eight leaves is infinite, measured by Stage 140's
own instrument. NEGATIVE, recorded per caveat culture: one-parameter families around the
tall-mountain seed all break forcing (fuel towers in any argument slot collapse the forced
prefix to 0–7 steps; trailing `C`s ride the same march with constant excess) — unbounded-
excess mountain families remain UNFOUND, so the frontier floor stays pointwise
(`f(6,6) ≥ 7`, `f(8,32) ≥ 44`). The exhaustive n=9 minimax census continues in the
background; its harvest joins the floor when it lands.

### Stage 142: the generic engine — the equivalence at every rung

`RS.SuccKit.decidable_iff_bound` (pinned): for ANY rewriting system equipped with a size, a
verified successor function, and a complete bounded enumeration, reachability is decidable iff
a computable function of endpoint sizes bounds witnessing intermediates. The Stage 133/134/139
chain, made generic the moment its second consumer appeared (the no-premature-abstraction rule
held for nine stages and then paid out in one): SK has both ingredients already
(`succs`, `skSmallTerms`), so `sk_decidable_iff_bound` (pinned) states the RUNG-0 equivalence —
and since SK reachability is (externally) undecidable, SK has no computable intermediate
bound. The rung-0/rung-3 contrast is now exact: the SAME well-posed question, instruments
identical, expected answers opposite — which is the sharpest form of the program's thesis that
`{S,C}` sits at the boundary. Census harvest (n=9, exhaustive, 13,721 forced-prefix
mountains): the STEEP MOUNTAIN — nine leaves, thirteen forced steps to a 25-leaf peak, ten-leaf
target — certified as `sc_bound_floor_25` (pinned). The floor now reads `f(6,6) ≥ 7`,
`f(8,32) ≥ 44`, `f(9,10) ≥ 25`, and the n=9 data shows 200-step still-forced marches at eight
leaves beyond the glider — forced computation is generic at this scale, not exceptional.

### Stage 143: the ladder-wide equivalence

Rungs 1 and 2 equipped (`siKit`, `sbKit`: verified successors and budget enumerators, mirrored
from the `{S,C}` originals in one sitting), so the decidable⟺bounded equivalence holds AT
EVERY RUNG: `sk_decidable_iff_bound`, `si_decidable_iff_bound`, `sb_decidable_iff_bound`,
`sc_decidable_iff_bound` (all pinned). One well-posed question, four calibrated instances:
rung 0 externally undecidable (hence unboundable), rungs 1–3 open, rung 3 carrying the pinned
floors. The relaxation ladder — built to compare ACYCLICITY across rungs — now also compares
the reachability frontier across rungs with a single generic instrument. Lean note for the
catalogue: two-discriminant matches with MIXED-DEPTH patterns lose pattern variables in
compilation (`Unknown identifier` at the arm body); `split at` on the unfolded definition is
the robust alternative.

### Stage 144: cell synthesis — the fold's production step is one fire

The fold problem re-opened with fresh eyes and split in half. POSITIVE (pinned, axiom-free):
`sc_cell_synth`/`scv_cell_synth` — a traversal cell is all constant except its wrapper, so ONE
S-fire mints `scTCell w rest` from the constant prefab `scCellPrefab rest` for any arriving
`w`, even a variable the machine has never inspected; a continuation receives its own copy of
the wrapper, and the fire goes through under trailing material. Stage 112 built cells at
encoding time; the machine now builds them mid-run. Census agreement: synthesis machines exist
at six leaves (the probe's hit IS the formalized fire). NEGATIVE (bounded): with an OPAQUE
accumulator — the cycle-2 requirement, nesting a runtime-arrived `acc` under fresh C-wrappers —
no machine to nine leaves completes the build. The fold's difficulty is now LOCATED, not
diffuse: (a) runtime-accumulator nesting (needs the acc routed to an S-fire's third position
with the right prefab second — orchestration, count-legal since ground terms may duplicate),
and (b) driver self-regeneration across cycles (the QUINE PROBLEM: scDup solves it for
C-interrogation; the fold driver needs the S-analogue — plausible via duplication providing
the two copies that rebuild `S q q` by two nests, unproven). Modeling lesson re-learned
mid-stage, Stage 111's exactly: the first probe modeled the accumulator as opaque and missed
the six-leaf synthesizers; the honest interface (constant end marker) found them immediately.

### Stage 145: the mid-insertion obstruction — the fold's remaining half, named

The runtime-accumulator nest (cycle 2 of the fold: build `C (C acc MID) W` with `acc` a
previously synthesized cell) is CENSUS-DEAD across designed orchestrations: 8,200 start
states (heads × up to three prefabs from a nine-gadget pool × four trailing configurations,
depth 14, size slack 20) reach the target ZERO times — while the FIRST nest `(C acc)` forms
in one fire from the same envelope. The block is structural and now has a name: THE
MID-INSERTION OBSTRUCTION. After `(C acc)` forms, the second nest needs a FUNCTIONAL constant
(`scDup` or equivalent, to serve as the cell's arm-regenerator) at the fire's third position —
i.e., inserted BETWEEN `(C acc)` and the wrapper `W` — and the member calculus's complete
insertion inventory cannot put it there: prefab material spills at the FRONT (positions 1..k),
S-fire `(g x)` products land immediately behind their own bare `x` and nest simultaneously,
C-fires only swap 2↔3 or rebuild the spine head, and nothing ever enters mid-list otherwise.
CONJECTURE (new, C7): no `{S,C}` orchestration synthesizes a nested two-generation cell — the
fold's chain architecture ends at generation one, for every driver. Routes left open and
recorded: junk-tolerant cell redesign (shown non-uniform at one junk item per generation —
positional junk accumulates), and spine-level building (C-fires DO nest at the spine head;
whether the word can live as the spine rather than as a member is undesigned either way).
Escape hatch honestly noted: the pool/depth/interface envelope is finite, and Stage 144's own
lesson is that interface choices hide six-leaf answers.

### Stage 146: the queue cell — C7 REFUTED

C7 lived one day. The mid-insertion obstruction is real as a statement about MOVES — nothing
inserts mid-list — but the CONCLUSION (no two-generation cell) confused the map with the
territory: it assumed cells must have `scTCell`'s child order. The QUEUE CELL
`scQCell acc W = C (C scDup acc) W` puts every node's children in stream order with constants
only at heads, making all three runtime nests legal x-position S-fires (`sc_qcell_synth₁–₃`,
one fire each, axiom-free) — and seven fires (`scQCell_fire`, axiom-free, pinned) deliver the
one-tag-step protocol IDENTICALLY: rest promoted with two fresh arms, wrapper dropped behind
with a spare. `scQWord`/`scQWord_step`: the whole word layer, runtime-buildable. C7's census
missed it because the probe's target pattern hardcoded the old child order — the run's third
and sharpest probe-modeling lesson: a negative search certifies only its own pattern. The fold
ledger now: production ✓, accumulation ✓, protocol ✓; the full tag `Simulation` into `{S,C}`
— and with it the undecidability route for rung-3 reachability — hangs on ONE remaining
design problem: DRIVER SELF-REGENERATION (the quine). If the quine exists, `{S,C}` hosts full
tag systems and rung-3 reachability is undecidable, closing the frontier equivalence's other
side. C7 is retired-refuted; the quine is registered as C8.

### Stage 147: the arm-junk barrier — generation two, mapped and blocked

Two searches, one instructive failure. The first found 1,212 "generation-2" states — all
SPURIOUS: the target pattern (a promoted queue cell containing the wrapper) matches the
STARTING configuration, because generation 1's word is itself a queue cell; a reachability
target that the origin satisfies certifies nothing. The corrected search — from the genuine
post-traversal state `E scDup scDup W scDup`, wrapper harvested to the pile — is a ZERO across
2,286 designed end-markers (≤ 3 prefabs from a ten-gadget pool, depth 18). The block has a
shape: THE ARM-JUNK BARRIER. After traversal, the two spent interrogation arms sit between the
end-marker and the harvested wrapper; the synthesis fire needs its prefab at position two with
the wrapper at three; leaf-C drains bring the wrapper to reach but put a spent ARM in the
prefab slot, and non-erasure means arms are never destroyed, only relocated. The route
forward, mapped: CO-DESIGN of (cell constant, arm shape, end-marker) — the cell's embedded
constant need not be `scDup` and the arms need not be either; if the arm itself carries the
synthesis prefab, the barrier becomes the mechanism. That co-design space is C8's real arena.
Caveats: pool/depth-bounded, single-wrapper words, drop layout fixed by `scQCell_fire`.

### Stage 148: the biodegradable architecture — zero residue, FIFO

C8's co-design probe paid immediately. Eighteen of sixty-four (constant, arm) pairs traverse;
one dissolves Stage 147's barrier entirely: `scBCell acc W = C (C C acc) W` with arms `C C` —
every auxiliary leaf is pure C, so the C-fragment's exact conservation (Stage 117) burns ALL
machinery. The five-fire protocol (`scBCell_fire`, axiom-free, pinned): first arm consumed as
fuel, second passed inward, wrapper dropped behind, nothing else left. `scBWord_two`
(axiom-free, pinned): a two-cell word ends at literally `E W₂ W₁` — end marker promoted with
the harvested wrappers as its ONLY members, in FIFO ORDER, zero residue; the composition even
routes the harvested `W₂` through as the second cell's arm, so data is fuel-safe. Forty stages
of fighting non-erasure, and the resolution is to build the machine from the one combinator
that consumes itself. Re-erection from `E W₂ W₁` is live (`scDup W₂ W₁` reaches the running
cell `C (C C W₂) W₂ · W₁` in two fires — observed, not yet pinned) but mints a junk
accumulator; C8 now reads: from `E W₂ W₁`, erect `scBWord E' [W₂-productions]` with a WORKING
accumulator and a re-armed driver. The remaining gap is real but it is now measured in fires,
not in architecture.

### Stage 149: the fuel law

`scBWord_run` (axiom-free, pinned): `k` leading `C C` cells burn away entirely; the end marker
receives exactly the final two wrappers, in order. The n-cell generalization's price,
probe-measured before proving: wrappers 1..n−2 are consumed as ARMS two rounds after their
cell fires, so they must be arm-compatible (`C C` is; bare `C` is not — completion is exactly
the words with `C C` at all consumed positions), and their information is DESTROYED. A
two-letter fuel alphabet exists (`C (C (C C))` and `C (C C) C` are clean distinct fuels), so
encodings can survive the constraint; what no encoding survives is the information burn —
only the last two symbols arrive as data. C8's endgame is therefore sharpened once more:
either fuel must BEAR information (distinct fuels steering the traversal into distinct
continuations — undesigned), or reading must happen before burning (the dispatch-capable
`scWord` layer feeding the biodegradable fold — a composition question).

### Stage 150: fuel blindness

Information-bearing fuel is closed. Probe: the three clean fuels each reach exactly ONE end
state with ONE member signature — identical across fuels. Pinned (`scBCell_fireB'`,
`scBCell_fuel_blind`, axiom-free): the four-leaf fuel burns in seven fires to bitwise the same
delivered state as `C C`'s five — same arms in, same state out. The biodegradable furnace
erases whatever it eats, structurally. C8's route is now unique: READ-BEFORE-BURN — the
dispatch-capable word (Stage 107) fires the tag before anything burns, the acting arm mints
the production at read time (Stage 144, one fire), the minted pile chains post-hoc into a
queue word (Stage 146, three fires per cell), and the biodegradable layer is the CLEANUP
phase, not the read phase. Every piece is a pinned theorem; C8 is their composition.

### Stage 151: the generation loop — one tag generation is a cycle

`sc_generation_cycle` (axiom-free, pinned): the self-reproducing one-symbol tag `{b ↦ [b]}`
hosts as a genuine `{S,C}` cycle — the encoded configuration (Stage-107 word, `scDup` arms,
`scDup` END MARKER) returns to itself bit-identically in FIVE fires. One generation: read the
cell, regenerate the arms, re-erect the word, return. The END MARKER IS THE RETURN ADDRESS:
`tailInSC`'s marker `S` halts; marker `scDup` loops — the continuation is data. C8 is solved
for the trivial tag, and the solution re-reads the cycle-space thread: the h-/w-cycle zoo of
Stages 96–101 was never mere non-termination — (at least some of) `{S,C}`'s cycles ARE hosted
generation loops. What remains of C8 for NON-trivial tags: the loop must grow (productions
longer than the consumed prefix) or shrink (shorter) rather than return bit-identically — the
generation "cycle" becomes a generation SPIRAL, and the glider (Stage 135) is the existing
specimen of exactly that shape. The design question: a spiral whose per-loop growth carries
the tag rule's productions.

### Stage 152: the attractor — pop until empty, then pulse

`sc_words_decay` (axiom-free, pinned): every `scDup`-ended word configuration decays into the
generation loop — `scRun_step` pops symbols one at a time (the rest-word only rides), and the
empty configuration is three fires from the cycle (`sc_empty_to_loop`). A complete dynamical
description of the family: the Stage-151 cycle is its UNIQUE attractor. The naive multi-symbol
generation loop is dead — probe: the two-symbol configuration's entire 10-state closure
contains the one-symbol loop; it neither cycles at its own length nor halts. The reading for
C8: the pulse is what the marker's rebuild looks like when the harvest is empty; a non-trivial
generation loop needs the marker to rebuild FROM THE HARVESTED PILE instead — and the harvest,
by the fuel law, currently burns. The two constraints have met: C8 = design a marker whose
rebuild consumes the pile as construction material rather than fuel. Everything else about the
generation loop is now theorem.

### Stage 153: the harvest rebuilder — C8's exact address

POSITIVE (`sc_harvest_rebuild`, axiom-free, pinned): from the clean pile `E W₂ W₁`, the marker
`scDup` rebuilds a live biodegradable cell in TWO fires, generic in both wrappers — the
duplicated wrapper landing in the accumulator seat, which for tag words is self-dispatching
rather than junk (tags are C-material; the run's data/machine distinction dissolves for them).
288 designed markers rebuild; `scDup` is the smallest. NEGATIVE: the exact growth step
`config [b] ⟶* config [b,b]` has NO marker to 14 leaves (3,766 candidates) — there the marker
must appear verbatim in the target, i.e., survive its own firing, i.e., quine. C8's address
after six stages of triangulation: reading is solved, minting is solved, rebuilding is solved,
the pile is clean and FIFO — the entire remaining problem is the marker's SELF-PERSISTENCE
through the rebuild. One combinator-design question, stated in one line, with every
surrounding mechanism a pinned theorem.

### Stage 154: the growth step — the spiral's base case

`sc_growth_step` (axiom-free, pinned): with `scQuine = S (C (C C)) (C C)` — scDup's asymmetric
cousin — as marker AND arms, four fires take the one-cell configuration to the TWO-cell
configuration, marker and both arms restored verbatim. The word GREW and everything survived:
the first growth-with-full-survival witness, found only when marker and arms were co-designed
(256 pairs, one hit; all marker-only families were zero). The mechanism is the whole hosting
thread in four fires: pop (two C-fires promote the marker with two arm copies), mint (the
marker's S-fire duplicates one arm while nesting the other into the `C C` prefab), re-erect
(one C-fire). REMAINING: iteration — the two-cell configuration engages its outer cell first
and derails (14-state closure, no third cell). C8's mantle passes to the spiral's induction
step: a configuration family where growth commutes with traversal. The pattern of the whole
campaign — each wall falls to a co-design one notch wider than the last search — suggests the
next widening: co-design the CELL constant with the marker/arm pair (three-way).

### Stage 155: the cell-armed pop — the arm is the program

`sc_cellArm_pop` (axiom-free, pinned): `(CC X) (CC A) (CC B) ⟶⁶ (X A) B` — a `C C`-cell
interrogated by two `C C`-CELLS pops with the arms' contents becoming the next arms; shells
burn. THREE protocols now coexist on the one cell shape, selected purely by arm structure:
`scDup`-arms regenerate (Stage 107), flat `C C`-arms burn as fuel (Stage 148), cell-arms hand
contents forward (here). THE ARM IS THE PROGRAM. Corollaries: the scQuine sliding family's
complete law (`sc_spiral_pop`/`sc_spiral_descends`, pinned) — six fires per level down to the
base, then the probe's universal 14-cycle (closures arithmetic in k: 18/24/30/36). The
iteration diagnosis is now structural: GROWTH (Stage 154) runs on marker-arms; TRAVERSAL runs
on container- or fuel-arms; the spiral needs a configuration that alternates disciplines —
arms that traverse as containers and arrive at the marker as copies. That alternation is C8's
final form, and the content-forwarding protocol is the first mechanism that MOVES information
inward instead of burning it.

### Stage 156: the constructor gap — where the spiral actually stops

The scQuine family's dynamics are BOUNDED, measured cleanly from both directions: from
word-depth 2 the closure reaches depth 3 (the growth step firing), from depth 3 it never
exceeds 3 — the family caps at tower-3 and flows into the universal 14-cycle. The alternation
analysis explains why and names C8's true final form: container-arms STRIP one level per pop
(`sc_cellArm_pop`), the marker's growth adds one WORD cell but restores arms at the SAME
depth, so arm depth falls behind word length by one per generation — the books cannot
balance. A genuine spiral needs a marker that mints for the word AND deepens both arms in one
firing sequence while surviving — a self-reproducing CONSTRUCTOR in the von Neumann sense,
not merely a quine. THE CONSTRUCTOR GAP: everything below it is now pinned theorem (read,
mint, chain, pop in three protocols, clean piles, FIFO, growth-with-survival, complete family
laws for three architectures); everything above it is one design object whose existence is
the remaining content of C8 — and, through the frontier equivalence, plausibly of rung-3
undecidability itself. Probe caveats as always: pool- and depth-bounded searches; the run's
own history (C7, the arm-junk barrier, mid-insertion) says named walls fall to widenings.

### Stage 157: the fourteen-beat pulse

`sc_pulse14` (axiom-free, pinned): the Q-family's universal attractor is a genuine 14-cycle —
twelve C-fires and two S-fires (the arm-duplications that keep the beat alive) — and its
basepoint is the growth step's own output (`sc_growth_to_pulse`). The family trilogy is
complete: slide down by sixes, grow once by four, pulse by fourteens. Tooling milestone: the
fourteen-fire chain was EMITTED by a script that identifies each fire's spine position and
constructor arguments from traced states — the probe now writes the proof, and long concrete
reductions cost nothing to pin.

### Stage 158: the counter — the slow burner read

The aperiodic diverger `S (S S S) C (S C C)` (eight leaves) is a hosted UNARY COUNTER.
Anatomy at 12,000 forced steps (still deterministic throughout): exactly FIVE members at every
checkpoint (fixed registers), head always `C`, and the maximum C-tower height tracks `√step`
to within rounding (32/63/89/110 at steps 1k/4k/8k/12k against 31.6/63.2/89.4/109.5) — the
signature of increment-forever with per-loop cost linear in the count (Σ2h ≈ h² = steps). The
delta alphabet is −1 plus every jump 2..111: long C-grind descents (the scan) punctuated by
S-fire copies of the ever-taller tower (the increment). No delta period up to 400 — aperiodic
BECAUSE the counter never repeats. Two readings recorded: (1) the machine's data lives in
SPINE-LEVEL C-TOWERS with a fixed member skeleton — the architecture Stage 145 flagged as the
open route, already in use by an eight-leaf term; (2) counters are the raw material of Minsky-
machine undecidability constructions — this specimen increments only, but the existence of a
register discipline in `{S,C}` reframes the constructor gap: perhaps the tag/word architecture
is the wrong host idiom and the counter idiom is native. Bounded caveats: 12k steps, one seed.

### Stage 159: twin towers, one clock — the register question

The two-register hunt (n=8 exhaustive: 11 specimens; n=9 sweep continuing in background,
42 hits at time of writing): every specimen with two growing C-towers grows them in LOCKSTEP —
final heights within a few units, ratio ≈ 1 throughout. The counter idiom generalizes (twin
towers are generic in the family — the increment's duplication makes a working copy), but
INDEPENDENT registers — one growing while the other holds or shrinks, the Minsky primitive —
are absent from every specimen found. The register question is now sharp: is lockstep forced
(one clock drives everything reachable by these seeds), or do independent registers appear
at larger seeds or under designed contexts? A steering mechanism would need the machine's
head to consult one tower while preserving the other — dispatch-on-emptiness, which is the
counter idiom's version of the constructor gap. Both idioms (tag/word and counter/register)
now stand one control-primitive short of a Minsky/tag reduction, and it is recognizably the
SAME primitive: conditional behavior on runtime data that survives the test.

### Stage 160: review — and the registry grows two entries

Numbers refreshed (37 modules, ~1,055 theorems, 129 pins, 388 guards, ~21,600 lines, zero
warnings; 41 consecutive autonomous stages). Registry additions, per the Stage-138 rule that
headers are part of every review:

## C7: No two-generation cell synthesis — REFUTED (Stage 146, same-day)
Registered Stage 145 on the mid-insertion obstruction; refuted by the queue cell (child order
was a free parameter). Kept as the run's exhibit that impossibility arguments about MOVES must
quantify over DESIGNS.

## C8: The nondestructive-read problem — OPEN, the program's second frontier
Successively sharpened Stage 146→159: driver self-regeneration → marker persistence through
rebuild → constructor gap (arms strip, growth restores flat) → the kernel: READ WITHOUT
CONSUMING. Tag idiom: a marker that survives its own firing. Register idiom: an emptiness test
that spares its operand. Everything beneath it is pinned; a solution in either idiom yields a
hosted unbounded machine and, via the frontier equivalence, bears directly on rung-3
undecidability. The two open frontiers (bounded intermediates; nondestructive read) are
plausibly one: both ask whether `{S,C}` can consult data without destroying it.

### Stage 161: the one-bit machines — conditional behavior exists, at build time

Census (n=8 exhaustive, 66 pairs; n=9 sweep continuing): term pairs differing in a SINGLE
embedded `C ↔ C C` bit with qualitatively different forced-march signatures. The star: the
COUNTER `S (S S S) C (S C C)` (aperiodic, √step registers) versus `S (S S S) C (S (C C) C)`
(period 5, +15 per period — a linear glider): ONE BIT toggles counter ↔ glider. Others flip
period 13 ↔ 17, 7 ↔ 15, aperiodic ↔ 26-periodic-plateau. `{S,C}` reads embedded bits into
globally different behaviors — dispatch exists at whole-machine scale. The refinement this
buys C8: the bit here is consulted ONCE, at build time (different seeds run differently);
Minsky/tag control needs a bit consulted REPEATEDLY at runtime, surviving each consultation.
The nondestructive-read problem, final phrasing: a RE-CONSULTABLE bit — read many times,
intact after each, with divergent effects per reading. The one-bit census says the effect
side is easy; persistence of the read datum is the whole problem, exactly as non-erasure's
grain predicts.

### Stage 162: the lockstep law

The two-register hunt is complete and exhaustive at n ≤ 9: 149 specimens with two growing
C-towers, and EVERY one grows them in lockstep — final gaps ≤ 3 units over 2,400 steps,
height ratios never below 0.939. No independent registers exist at nine leaves. The census
law and its mechanism: `{S,C}`'s only copying move (the S-fire) creates both towers from the
same operand in the same fire — copies are born equal, and nothing thereafter can consult one
without consuming it (the nondestructive-read problem again, in its register costume).
Registered as the LOCKSTEP LAW (census-grade, envelope: n ≤ 9, 2,400-step marches, forced
seeds): {S,C}'s spontaneous machines have one clock. Independent registers, if they exist,
are DESIGNED objects above nine leaves — and their design problem is C8. Meanwhile the n=10
floor census is rescoped: its per-term cost (300-step marches over 2.4M terms) exceeded the
overnight budget; it continues detached, harvest deferred.

### Stage 163: the read gadget, designed — and a predicate that lied

PAPER RESULT (design, assembled entirely from pinned move types): the READ GADGET —
(1) STASH: an S-fire with the bit at third position leaves the bare bit as a member and nests
a copy into `(g b)`; (2) BUILD: three g-position nests raise a dispatcher `b P₁ P₂ x` with the
bit at its head; (3) DISPATCH: the tag fires, one C burns, different arms act per bit
(`scTagA/B_dispatch`); (4) RECOVER: promoting the stash spills its members and the bit pops
out bare, last. Read-many, intact-after-each, divergent-per-reading — every step an existing
pinned mechanism; what remains is the positional choreography (the f-slot sequencing that
every campaign meets). PROBE INCIDENT, recorded as the sixth predicate lesson: the gadget
search's divergence measure abstracted the bit ACROSS THE WHOLE TERM, so `b = C` mangled
every machinery `C` — 142/161 machines "diverged", including bit-ignorers; a null-case test
would have caught it before the run. Effect markers (distinct designed shapes produced per
branch) are the correct instrument; the demo needs design, not search. Census harvest logged:
986 conditional one-bit pairs at n=9 (66 at n=8).

### Stage 164: the register demo — the re-consultable bit exists

`sc_read_bitC`/`sc_read_bitB` (axiom-free, pinned): one template, `reg reg S (C C)` with
`reg = S bit`. Bit `C` → two fires → `S (C C) (S C S)`; bit `C C` → eight fires →
`C (S (C C)) (C C)`. The outcomes are normal and distinct (#guards via the verified
successor), differ in their register-free parts (null-case checked), and EACH STILL CONTAINS
ITS REGISTER, application-ready for the next consultation. The nondestructive read is REAL:
read, diverge, survive, at four leaves of machinery. What remains for Minsky/tag control is
now the COMPOSITION: consult in a loop (the demo consults once, at the run's start) and WRITE
(change the bit mid-run). The campaign's arc — stash-by-duplication design, two contaminated
predicates caught by null cases, the S-guarded register that made shapes collision-free —
took one day from 'the quine problem' to a pinned read-with-effect.

### Stage 165: the latch — the first pinned control primitive

`scLatch bit = S (C C) (C scDup) (S S bit) scDup` — sixteen fires, all pinned, axiom-free
(`scLatch_run_C`/`scLatch_run_B` + `scModeC_pulse`/`scModeB_pulse`): fire ONE stashes a
register copy inside `(C scDup) reg` (the Stage-163 stash, executing verbatim); fire TEN is
the CONSULTATION (the working copy fires, exposing the bit); the runs diverge into different
perpetual five-beat pulses, each carrying the stashed register as a standing subterm
(`scHasSub` guards; register shape machinery-disjoint by construction). STASH, CONSULT,
DIVERGE, SURVIVE — a set-once latch with a reusable source bit. The design was drawn on paper
at Stage 163 from pinned move-types; the search then found an eight-leaf machine already
running it; the trace was verified fire-by-fire against the design before pinning. C8's
remaining distance after the latch: the RESET (consult more than once — the stash must be
re-opened and re-stashed, the loop of Stage 163's recover step) and the WRITE. The campaign's
contamination ledger reached four: every predicate that touched C-material lied until shapes
were made disjoint; the discipline (null cases + shape disjointness + fire-by-fire reads)
is now as load-bearing as the theorems.

### Stage 166: the consultation loop — twelve reads, register alive

The reset dissolved on contact: `S C C (S S C) scDup` consults its register TWELVE times in
52 forced fires, register present throughout — kernel-certified (`#guard`s replay the march
with `scForcedMarch`, count consultation events with the structural detector `scIsConsult`
— a step rewriting `reg X ⟶ (S X)(bit X)` — and check survival at the end). The bit-`C C`
twin consults fourteen times in 132 leftmost steps (branching; probe-recorded).
`scForced_chained` (`[propext]`, pinned) links marches to `Steps`. C8's ledger: READ ✓
(register demo), LATCH ✓ (set-once mode), LOOPED READ ✓ (here). One primitive remains: the
WRITE — change which bit the surviving register carries, mid-run, by machine action. Pin-rule
violation logged and corrected same-commit: the audit output was on screen and the pin text
still guessed — the rule is READ the audit line, not run it.

### Stage 167: the write — the primitive set completes

`sc_reg_write` (axiom-free, pinned): registers are minted, not mutated — one S-fire with
prefab `S S` produces a fresh register around any bit-source. The nondestructive-read
problem's four primitives now all exist: READ (Stage 164, the register demo), LATCH (165,
set-once mode selection with reusable source), LOOPED READ (166, twelve consultations
kernel-certified), WRITE (here, one fire). C8 reduces to CHOREOGRAPHY: compose looped-read
with write into a Minsky decrement/test or a tag step. The composition is where every
campaign has paid its real costs (position alignment, junk routing, contamination
discipline) — but for the first time since C8 was registered at Stage 146, NO missing
mechanism stands between the program and a hosted unbounded machine. The remaining risk is
that composition itself hides a conservation-law obstruction; nothing found so far suggests
one, and the latch (which already composes stash + consult + diverge + survive across
sixteen fires) is evidence against.

### Stage 168: the decrement's two faces — and the composition's true name

The bare-interface decrement-write is census-dead (2,200 machines ≤ 12 leaves, zero): the
consultation chain exposes the decremented tower at HEAD position, the minting write needs it
at a MEMBER slot, and heads become members only by pre-duplication — the promotion asymmetry,
now blocking from the inside of the composition. The reframe that survives: `{S,C}` ALREADY
implements decrement-and-branch-on-zero, pinned since Stage 152 — as WORD-LENGTH counters:
pop is decrement (`scRun_step`), the end-marker's promotion is the zero-test (`sc_words_decay`
— the attractor entry IS the branch), and the growth step is increment. One register with
dec/test/inc: done. The composition's true name is therefore TWO INDEPENDENT REGISTERS UNDER
ONE DRIVER — and the lockstep law (Stage 162) is exactly the statement that this does not
happen spontaneously. The Minsky reduction runs through designing what no ≤9-leaf machine
exhibits: two clocks. All four control primitives are available as parts; the two-clock
problem is the composition campaign's opening question, and it deserves fresh eyes.

### Stage 169: the n=10 floor, partial harvest

The n=10 forced-excess census ran to ~90% coverage (4.5M of 4.98M terms) before dying without
its final report — the winners list printed only at completion, a tooling design error now
fixed (the relaunched sweep prints hits incrementally, crash-proof). What survived the
checkpoints: MAX FORCED EXCESS ≥ 44 AT n=10. The floor curve across sizes now reads 1 (n=6,
exhaustive), 3 (n=7, exhaustive), 23 (n=8, exhaustive), 15 (n=9, forced-prefix method), ≥44
(n=10, 90% coverage) — superlinear and accelerating, consistent with the doubling speed limit
and the counter/glider readings: forced computation deepens fast with seed size. The pinned
frontier floors (f(6,6) ≥ 7, f(9,10) ≥ 25, f(8,32) ≥ 44) will gain an n=10 point when the
relaunched sweep surfaces its witnesses. Methodology note for the census kit: LONG SWEEPS
PRINT INCREMENTALLY — a final-report-only design loses everything to a late death.

### Stage 170: review — the control campaign, closed as a primitive set

Fifty-two consecutive autonomous stages (119–170). Numbers: ~1,063 theorems, 137 pins, 398
guards, ~21,900 lines, zero warnings. The C8 campaign's final review: registered at Stage 146
as "driver self-regeneration", C8 was successively renamed by its own refutations — marker
persistence (147), constructor gap (156), nondestructive read (160), re-consultable bit (161)
— and then DISCHARGED AS A PRIMITIVE SET in four stages: READ (`sc_read_bitC/B`), LATCH
(`scLatch_run_C/B` + mode pulses), LOOPED READ (twelve consultations, kernel-certified),
WRITE (`sc_reg_write`). What remains of C8 is composition: two independent registers under
one driver, for which the two-clock architecture note (member-configs are independent clocks
under reachability semantics; coupling = the read gadget on member end-states) is the banked
opening. The frontier equivalence stands at all four rungs with a floor curve now reading
1/3/23/15/≥44 across seed sizes 6–10. Discipline ledger for the campaign: six predicate
lessons, four contamination catches, one pin-rule violation caught in-commit, one census
lost to final-report-only output — every one converted to a standing rule. The program's
open questions remain two, and they are the same two as at Stage 160 — bounded intermediates
and the composition — but both now have complete toolkits and named architectures.

### Stage 171: two clocks, by design

`sc_two_clocks` / `sc_independent_registers` (axiom-free, pinned): member-held configurations
reduce independently under a pair-holder — one word-register pops while the other holds, and
the mirror image. The lockstep law binds deterministic single-spine marches; reachability
quantifies over all schedules, so the architecture escapes it outright. The composition now
has its chassis: two registers with dec/test/inc (word length, Stage 152/154 machinery), four
control primitives (Stages 164–167), and independent clocks (here). ONE piece remains between
the program and a hosted two-register machine: THE COUPLING — the driver consulting member
end-states and branching, which is the read gadget aimed at a member instead of a bit. That
single design object now carries the entire weight of: full tag/Minsky hosting, rung-3
undecidability via the frontier equivalence, and with it the resolution of the program's
last goal-level question.

### Stage 172: the coupled zero-test — the branch exists

`sc_ztest_zero`/`sc_ztest_nonzero` (axiom-free, pinned): registers as INERT WORDS
(`scWord S w` — normal forms, stable data), the zero-test read off the word's own head shape.
One template (`scWReg w = S C w`, doubled, with `C C` and `S` as markers): the empty-word
register normalizes in eight fires, the one-cell register in eleven, to distinct normal forms
each carrying its intact register (#guarded: normality, presence). The driver consults a
register's VALUE CLASS nondestructively — the Minsky branch on zero. The composition ledger:
registers with dec (`scRun_step`), test (here), inc (growth step); four control primitives;
independent clocks (`sc_two_clocks`); and now the branch. What remains is ASSEMBLY — a single
machine cycling test→dec→branch on live registers — engineering on top of a complete parts
list, no unknown mechanism anywhere in it.

### Stage 173: test-and-decrement — the Minsky half-step

`sc_testdec` (axiom-free, pinned): from the nonzero word-register (marker `S S`,
machinery-disjoint and `#guard`-verified absent from the machine), sixteen fires reach a
state carrying the DECREMENTED, RE-GUARDED register — the marker's only possible provenance
being the pop itself. Three genuine machines out of 48 naive hits; the provenance null did
the sorting. The decrement completes member-internally (six appR-context fires — the first
pinned path with a mixed-context tail), leaving the new register member-resident where the
write primitive operates. The Minsky HALF-STEP is a theorem. The assembly's remainder:
CYCLE it (half-step output re-entering as input) and the zero-branch exit (Stage 172's
test). Both are choreography over today's pinned pieces; the composition has no unknowns
left, only fire-sequencing.

### Stage 174: the decrement cycles

`sc_testdec_twice` (axiom-free, pinned, with both legs): one machine, two pops — the two-cell
register descends through the `#guard`ed intermediate to the doubly-decremented register,
twenty-six fires, marker provenance intact throughout. The Minsky decrement CYCLES. Tooling:
the theorem was assembled programmatically from the trace (emit → splice → build); concrete
reductions of any length are now one script from pinned. The assembly ledger — half-step,
cycle, zero-branch, independent registers, increment — has ONE seam left: the zero-exit wired
into the cycle. The composition campaign is measured in seams now, not mechanisms.

### Stage 175: the counter-reader — and the final boss, alone at last

The cycle machine on registers 0, 1, 2 reaches UNIQUE normal forms (confluence-consistent,
closures complete) of 26, 28, 29 leaves — three values, three distinguishable halts: a
`{S,C}` function computing on unary register values, with the two-register's NF still
carrying the doubly-decremented register. But the same completeness is the finding's other
edge: the machine always HALTS — it is a bounded counter-reader, not a loop. Every register-
carrying state en route is transient except in the deepest input. The composition campaign
has now converted every mechanism — read, latch, looped read, write, zero-test, decrement,
decrement-cycling, value-dependent halts, independent clocks — and what remains is exactly
ONE thing, the thing the fold campaign met as the quine, the growth campaign met as the
constructor, and the assembly meets as loop persistence: A MACHINE THAT OUTLIVES ITS OWN
STEP. Fifty-six stages of triangulation say this is not one wall among many but THE wall —
`{S,C}`'s single remaining question, standing between bounded hosting (everything above,
theorem) and unbounded hosting (tag/Minsky, undecidability, the frontier's negative side).
Registered as C8-final: THE PERSISTENCE PROBLEM.

### Stage 176: the persistent reader — persistence solved for read-only state

`scReader_period`/`scReader_step`/`scReader_unbounded` (axiom-free, pinned): the front
`S P (C P) (C r)` reproduces itself VERBATIM every seven fires, emitting one accounted junk
block, with the register `r = S S C` consulting twice per period (`#guard`ed: forced march,
consultation count, register presence). The junk rides as trailing members, so the period
lifts to every generation by congruence — the machine outlives its own step, unboundedly,
while interacting with its state. The persistence problem's ledger: a machine can persist
while READING; the remaining question is persistence while WRITING — the reader's recurrence
is verbatim (`Front ↦ Front·J`), and a written state means the recurrence must carry a
CHANGED register while everything else survives. The reader was not designed: it is the
Stage-166 consultation loop's own tail, revealed by periodicity analysis — the calculus keeps
having already built what the program sets out to construct.

### Stage 177: writing recurrences, first pass — decay is not a write

The state-advancing-spiral detector (strip trailing junk, demand exactly one changed subterm
across a period) found 25 recurrences in 162 seeds — and inspection shows every one is
DEGENERATIVE: the changed slot is machinery burning down (`scDup → C`, wrappers stripping),
not a register advancing. The write-shaped filter (both sides register-patterned, value
successor-related) finds none in this envelope. The design analysis sharpens what a writing
reader needs: the persistent reader's consultation fire (`S_red S C X`) already produces
`(S X)` — HALF a fresh register — as a byproduct each period; a writing front must route an
`S S`-prefab (the write primitive's constant, Stage 167) to meet the new bit inside the
period, so the recurrence carries `Front X ↦ Front X' · J` with `X'` minted, not inherited.
The parts touch: the period has the byproducts, the write is one fire, the routing is the
remaining choreography — the same positional dance, one level up. Envelope caveats: 162
seeds, one register family, marches to 60.

### Stage 178: the parametric pulse — and the write's final form

`sc_pulse_parametric` (axiom-free, pinned): the mode pulse cycles in five fires with ANY
cargo — persistence is parametric. The persistence ladder now reads: pulse (state-free) →
parametric pulse (arbitrary inert cargo) → latch (cargo + one read) → reader (cargo +
unbounded reads) → writer (open). And the writer's obstruction has its final form, read off
the reader's fire anatomy: the recurrence is GENERATED by the register's own fires (the
consultation `r X → (S X)(C X)` literally mints the next front's head and second member — the
state is the engine, distributed across its own copies), and machines write FORWARD-ONLY
(products land behind; the front never reads backward; junk re-enters only by burning down).
The writing reader is a GROW/BURN ALTERNATOR — Stage 116's boustrophedon, which the program
set aside as an obstacle description, returns as the design: grow-phase emits computed junk
(the reader), burn-phase re-reads it (the biodegradable machinery), the carry rides
parametric persistence. Every phase-mechanism is pinned; the alternator is the composition.

### Stage 179: the junk is storage — the writer was writing all along

Pure-C-junk persistent fronts are probe-dead (324 seeds, zero) for a structural reason:
duplication-driven persistence copies its own S-engine into every junk block — the junk
inherits the engine, necessarily. But re-reading the reader's junk under that light inverts
the ledger: `J = C P (C r)` is C-HEADED with C-headed spills, and its payload is a REGISTER
COMPLEX — when a burn phase eventually promotes a junk block, its members spill and the
stored register re-exposes. THE JUNK STREAM IS A STACK OF STORED REGISTERS: the persistent
reader has been WRITING all along — one register copy appended to storage per period; what it
lacks is the RETURN (the front never shrinks, so storage is never revisited). The alternator's
missing piece is therefore a TRIGGER: a fueled reader — a front that runs k periods and then
exhausts, burning down into its own storage (Stage 137's fueled machines meet Stage 176's
reader). The writer's specification has moved for the last time: not mint-and-route, not
grow/burn in the abstract, but READER + FUEL — both pinned phenomena, one splice.

### Stage 180: the parking orbit — persistence without growth

C8's persistence problem is now solved TWICE, at both extremes. The reader (Stage 176)
keeps state alive by growing forever; the parking orbit keeps it alive at CONSTANT SIZE:
`scOrb = C A A A A` (A = scDup, 21 leaves) is a forced period-5 limit cycle — every term
has exactly one successor (`scOrb_forced`, kernel-checked), so the orbit is inescapable —
and the cycle turns entirely in the head, so ANY cargo appended on the right rides it
verbatim forever (`sc_park`, `sc_park_forever`: axiom-free, parametric). Better: the orbit
is REACHED BY A READ. The 9-leaf head `scParkSeed bit` consults its `S S bit` register
exactly once (kernel-counted: `SCChained` traces + `scCountConsults` guards) and parks it
in sixteen fires — bit `C` at phase 0, bit `C C` at phase 4 (`scPark_entry_C/CC`). Equal
wall-clock, different phase: THE BIT IS STORED IN THE PHASE of an eternal bounded orbit.
Probe lesson #8 (ledger): the probe reported "bit-dependent cycles"; the cycles are
rotation-equal after register abstraction — cyclic signatures must be compared up to
rotation. What survived the correction is stronger than what the probe claimed.

### Stage 181: the n=10 mountain — the census pays out

The background census (all 4,978,688 ten-leaf terms, forced-prefix marches to depth 300,
crash-proofed and incrementally printed per lesson #5) surfaced its best witness and the
toolkit pinned it the same day: `scMt4T = S (S S) C (S (C S (C C)) C)` (10 leaves) has a
FULLY FORCED 300-step prefix that climbs to 186 leaves at step 257 and hands off to a
142-leaf off-prefix target one checked step later. `scForced_mountain` closes the argument:
no path t→u stays within 185 (`scMt4_no_capped_path`), so every valid intermediate-bound
function clears 186 at (10,142) — `sc_bound_floor_186`, the program's tallest pinned
mountain. The floor ladder now reads f(6,6) ≥ 7, f(8,32) ≥ 44, f(9,10) ≥ 25,
f(10,142) ≥ 186: excess 12 → 44 in two leaves. Bounded intermediates — the frontier
equivalence's live half — keeps looking worse: if the excess keeps tripling per two
leaves, no computable bound survives, and {S,C} reachability is undecidable by
`sc_decidable_iff_bound`. (Technical first: the 300-step kernel march needed
`maxRecDepth 8000`, scoped in a section — the toolkit's first collision with an
elaborator default, resolved without weakening anything.)

### Stage 182: the fate machine — the bit decides eternity

The bounded reader exists, and it settled a bigger question on arrival. `scFate bit`
(12 leaves) holds an `S S bit` register over a duplicator. With bit `C`: seven fires onto
a period-7 cycle, sizes 15–20, that CONSULTS its register once per lap forever — the
consultation consumes a register copy and the duplicating fire re-mints it, closing the
regeneration loop that separated the parking orbit (never reads) from the persistent
reader (never stops growing). `scFate_runs` pins runs of EVERY length. With bit `C C`:
the SAME machine reduces in 36 fires to a kernel-checked normal form. `sc_fate` holds
both halves in one statement: one term, one register — spin or stop. The register is no
longer a passive payload OR a mere branch selector: its content decides whether the
machine's future is finite. Probe data (recorded, not pinned): the bit-`C C` reachable
state space is FINITE — 231 states under every schedule — with the NF its unique sink,
so the halt is schedule-independent, not just leftmost. C8's composition ladder now has
READ → LATCH → WRITE → PERSIST (two ways) → FATE.

### Stage 183: universal fate — every schedule halts, and 36 is the wall

Stage 182's halt half said "a normal form is reachable"; Stage 183 says "nothing else can
happen." New toolkit piece: the RANKED CLOSURE certificate. Emit the complete reachable
state space (231 terms, ≤ 29 leaves), grouped by height so every successor of every member
sits in a strictly lower group; `decide` checks the whole certificate in-kernel; the new
generic lemma `scRanked_bound` (five lines of recursor) converts it into a uniform bound —
no reduction from the seed outlives its rank. The seed's rank is 36 and the leftmost path
REACHES 36, so the wall is sharp: `sc_fate_all_bounded` (no schedule exceeds 36 fires),
`sc_fate_unique_exit` (every stuck reachable term IS `scFateNf`), `sc_fate_universal`
(the conjunction). The fate machine's contrast is now total: bit `C` — runs of every
length; bit `C C` — every maximal reduction, every schedule, dies at one normal form
inside 36 fires. This is the program's first pinned termination-of-all-paths result, and
the certificate is generic: any finite acyclic reachable space can now be pinned the same
way, which turns the capped engine's saturation data into termination theorems on demand.

### Stage 184: the four fates — the fate bit becomes a component

The composition campaign's payoff pattern, now at the level of TERMINATION. The pair
chassis `S c₁ c₂` is inert — `S` with two arguments is no redex — so pair dynamics
decompose completely and MODULARLY: every step is a member step (`scPair_inv`), every
reduction splits member-wise (`scPair_decompose`), walls ADD (`scPair_bounded`:
k₁-bounded beside k₂-bounded is (k₁+k₂)-bounded), and normal members make a normal pair.
Instantiated at the fate machine: (C,·) — one spinning member keeps the pair immortal
whatever sits beside it; (CC,CC) — the pair dies at `S scFateNf scFateNf` behind a SHARP
wall of 72 = 36 + 36 with unique exit. `sc_four_fates` pins the quadrants. The
significance is the method: Stage 183's certificate was checked over 231 emitted states;
the pair's certificate needed NO product space — 53,361 virtual states handled by four
little lemmas. Termination composes. Next question the ladder points at: make one
machine's OUTPUT the other's REGISTER — conditional eternity, the hosting primitive.

### Stage 185: bits are sources — and the relay that houses a fate

Conditional eternity — one machine's output feeding another's fate register — is
IMPOSSIBLE in `{S,C}`, and the impossibility is now an axiom-free theorem. Both fire
rules produce double applications, so no reduction ever ends at an atom or at `C C`:
`sc_bits_are_sources` (the only term reducing to `C C` is `C C` itself). Register
contents are sources of the reduction order — inputs forever, outputs never. Fate, in
this calculus, is decided strictly by initial conditions; there is no gadget that
computes a bit. (This closes the "hosting via computed registers" route; hosting must
route BEHAVIOR, not register values — consistent with every working machine since the
latch reading shape, not value.) The constructive half: `S S C M` fires once into the
housed pair `S M (C M)` — machine and shadow — and the four-fates calculus composes over
it: immortal in 8 fires with a spinning payload (`sc_relay_fates`), and with a halting
payload every schedule dies at machine-and-shadow normal form behind a 73-fire wall
(`sc_relay_wall`) — pinned while the probe's 53,592-state product space stays untouched.

### Stage 186: the chassis isolates — a theorem, not a suspicion

The behavior-routing question from Stage 185's ledger, answered in the negative before
lunch: `sc_pair_reachable_iff` — reachability from `S c₁ c₂` is EXACTLY the product of
member reachabilities, an iff. The chassis isolates perfectly: no schedule, however
adversarial, lets one member's state change what the other can do. `sc_shadow_drifts`
instantiates it at the housed pair: machine and shadow decouple at birth, every
combination of independent progress reachable, no synchronization ever. Two readings:
the isolation is WHY termination certificates compose over the chassis (walls add
because nothing crosses), and it is why the chassis can never host communication. The
routing question is now sharply posed for the only remaining channel: members that share
structure through FIRES — the duplicator's copies, the cell-synthesis line, arm-as-
program. Communication in `{S,C}`, if it exists, is metabolic, not architectural.

### Stage 187: the n=12 mountain — excess 57, the ladder steepens

The graft heuristic — two leaves added around the n=10 winner — outperformed millions of
random samples in 146 tries: `C S S (S S) C (S (C S (C C)) C)` runs a fully forced
400-step prefix to a 291-leaf peak and hands off to a 234-leaf target. `sc_bound_floor_291`
joins the ladder: f(6,6) ≥ 7, f(8,32) ≥ 44, f(9,10) ≥ 25, f(10,142) ≥ 186,
f(12,234) ≥ 291. The peak-to-endpoint excess — the quantity a bounding function must
absorb — reads 12, 44, 57 at n = 8, 10, 12, and the peak-to-SOURCE ratio has gone from
5.5× to 18.6× to 24× the starting size. Verification cost stayed linear (march-400,
maxRecDepth 16000, seconds of kernel time): the toolkit's price scales with the PATH
while the phenomenon's size scales with the state space — the whole reason the
forced-march technology exists. Random phase still sweeping; a taller n=12 mountain, if
one surfaces, is one emit away.

### Stage 188: metabolic assembly — the handoff exists

The isolation theorem said interaction lives in fires or nowhere; seven fires deliver it.
`scAssembly B` — three dead `C C` cells: minter head, minter arm, cargo arm — burns down
by the cell-armed pop (six fires, Stage 156's law reused verbatim), and the freed `S S`
minter executes on the freed cargo (one fire): the product is `S B (S S B)`, the inert
chassis housing the cargo NEXT TO its own freshly minted register. Delivery → execution →
housing; producer cell feeds consumer cell; axiom-free and parametric in the cargo. At
`B = C` the assembled term is a bit sitting beside the register that would spin the fate
machine on it. The composition vocabulary is now: pop delivers, S S mints, the chassis
holds, walls add, fires are the only channel — and each clause is a pinned theorem.

### Stage 189: the fate machine assembles itself — dead cells to universal fate

`scFate b` turned out to be verbatim a pop product — head cell `S (S scDup)`, arm cell
`S S b`, cargo cell `C C` — so `sc_fate_assembly` is a ONE-LINE instantiation of the
Stage 156 pop law: three dead cells, six burning fires, and the machine stands. The full
lifecycle is pinned as a pipeline: dead cells → assembly (6) → fate — spin side reaches
the eternal consulting orbit; halt side reaches `scFateNf`, with the ranked-closure
certificate (237 states, heights 0–42) making it UNIVERSAL: no schedule from the dead
cells exceeds 42 = 6 + 36 fires and every dead end is the one normal form
(`sc_fate_assembly_universal`). `sc_assembly_line` adds recursion to the vocabulary:
assemblies take assemblies as cargo, nested housing from nested shells. Note the shape
of the week: Stage 182 found the machine, 183 certified it, 184 composed it, 185 bounded
its relay, 186 proved the isolation, 188 opened the metabolic channel, 189 closed the
loop — the machine now BUILDS from the same dead matter it burns. The register's bit is
placed in a cell before the pop; bits-are-sources (185) says nothing else was ever
possible: construction chooses fate, computation never does.

### Stage 190: the frame trichotomy — one head, three registers, three futures

The fate frame is not a switch; it is a SPECTRUM SELECTOR. `scFrame r = S (S scDup) r (C C)`
(with `scFate b = scFrame (S S b)` by `rfl` — the campaigns join definitionally) sorts all
3,238 registers up to six leaves into 1,168 halting, 336 cycling, 1,661 growing; and
already at ≤ 3 leaves all three futures are selectable, each pinned in its own currency:
`C` — a FORCED 11-fire halt (the 12-state space is a single line; universal wall by
ranked certificate); `C S` — a period-8 orbit ridden forever inside nine terms
(`scFrame_runs` carries lap membership through every run length); `S S S` — unbounded
growth on a period-7 front with the exact size law `|scGrow n| = 15 + 5n`
(`sc_frame_grow_unbounded`). HALT, ORBIT, EXPLODE. One 8-leaf head realizes the full
behavioral taxonomy of the calculus, register-selected. For the hosting program this is
the instruction-set map the parity question needed: the frame's answer to an input is not
one bit but one of three FUTURES — and the interesting hosting question becomes whether
word-processing machinery can steer a register INTO a chosen class before the frame reads
it. Bits-are-sources says the register cannot be minted from thin air; the trichotomy
census says the classes are dense enough that steering may not need minting.

### Stage 191: unary parity, hosted — the first eight rungs

The steering probe (96 word-sensitive families over ≤2-leaf symbols, none binary-parity)
surfaced the unary law instead: in the fate frame, the numeral `C^k S` HALTS for even `k`
— 11 + 2k fires to a rung-specific normal form — and ORBITS FOREVER for odd `k`, period
7 + k. Verified through k = 10; pinned rung by rung for k = 0..7 (`sc_parity_hosted`).
This is the program's first HOSTED PREDICATE: an input property (parity of a unary
numeral) decided by reachability-observable behavior (eternity vs normal form). The
generic halves are now toolkit: `sc_cycle_forever`/`sc_cycle_unbounded` turn any pinned
cycle into an eternity certificate, axiom-free.

**C9 (the frame parity law).** For every k: `scFrame (C^k S)` reduces to a normal form
iff k is even; for odd k it admits runs of every length (period-(7+k) orbit). Status:
OPEN — pinned for k ≤ 7, probe-verified to k = 10; the orbits are rung-specific (traces
never merge), so a proof needs parametric trace templates (the fire skeleton is visibly
uniform: +2 halt fires and +1 period per rung — a template proof looks feasible), not
descent. The stakes: a proved C9 is an INFINITE hosted predicate family — reachability
in {S,C} deciding parity for all inputs — the first true hosting theorem of the program.

### Stage 192: C9 PROVED — the frame parity law, every k

Registered at Stage 191, closed at Stage 192. The template proof rests on three facts the
traces made visible: (1) THE PRELUDE IS UNIVERSAL — nine fires take `scFrame r` to the
triple `M M M` (`M = r·W`) for every register `r`, axiom-free; (2) `C` IS FLIP —
`C^(m+1) S · y · z ⟶ C^m S · z · y` is one constructor, so k strips sort two arguments by
the parity of k; (3) THE CLOSES ARE PARAMETRIC — even parity puts the dead cargo `W` in
operator position (normal form `C (S W M) M`, exactly 11 + 4j fires, normality by
inversion); odd parity puts the live complex `M` there, locking the machine into
`Φ = M N₁ N₂` on the N-tower with period 2j + 8 (k strips, one duplicating S-fire, six
parametric C-fires). `sc_frame_parity_law`: FOR EVERY k, the frame on `C^k S` reaches a
normal form iff k is even; odd k admits runs of unbounded length. The program's first
complete hosting theorem: an infinite input family whose parity is decided by eternity.
C9: OPEN → PROVED in one stage — the fastest conjecture close of the run, because the
probe data (halt 11+2k, period 7+k) had already written the proof's outline.

### Stage 193: the wrapper ISA — C reads, `C C` calls

The beyond-parity probe found no mod-3 in the small-symbol envelope but exposed something
better: the frame is an INTERPRETER whose instruction set is wrapper depth. C9 was the
one-C instruction (READ: strips flip, parity sorts). The two-C instruction is CALL:
`sc_frame_handoff` (axiom-free, every register) — thirteen fires take `scFrame (W r)` to
`r X X`, `X = (W r) W`: control transfers to the register itself, applied to two copies
of its own wrapped complex. Then the register is the program: executing the dead atom
halts behind a 9-leaf normal form (`sc_frame_shield`, 15 fires); executing the duplicator
orbits forever, period 9 (`sc_wrapper_isa`). Probe lesson #9 joined the ledger: an opaque
placeholder register leaks the moment a fire lands inside it — the generic prefix ends
there (the "24-fire universal shield" the raw probe suggested was really 13 generic fires
plus 11 placeholder-specific ones; the corrected law is stronger AND true).

### Stage 194: the omega instruction — the frame compiles self-application

The wrapper algebra probe returned the run's most striking single law: `W·C·W` is a
COMPILE instruction. `sc_frame_omega` (axiom-free, every register): thirty fires take
`scFrame (W (C (W r)))` to `r r r` — the register applied to itself twice, naked, no
shell, no residue. The frame's instruction set now reads: one `C` = READ (parity by
flips, C9), one `W` = CALL (handoff to `r X X`), `W·C·W` = COMPILE ω. Self-application
is the seed of every fixed-point and looping construction in combinatory logic; the
frame manufactures it from any register on demand. Instantiated at the duplicator the
compiled term is verbatim the generation-loop seed, so `sc_omega_to_loop` chains three
pinned laws into: dead frame → ω in 30 → loop in 3 → eternity in fives. The hosting
program's remaining distance: wire READ's numeral-dependence into COMPILE's choice of
`r` — an addressed fetch-execute — and arbitrary tag-style control flow follows.

### Stage 195: the addressed fetch — a numeral decides who runs

The composition stage the ISA was built for, and it cost ZERO new fires: `sc_dispatch_even`
and `sc_dispatch_odd` are `sc_frame_handoff` followed by C9's strip runs followed by one
S-fire. For the register `C^m · p` — a numeral APPLIED to an arbitrary payload — the
wrapped frame fetches, decodes the address by parity, and executes: even `m` puts the
payload in control (`p X (X X)`, 14 + 2j fires); odd `m` runs the dead complex with the
payload parked as cargo (`X X (p X)`, 15 + 2j fires). One machine shape, an instruction
pointer, a conditional transfer of control — `sc_addressed_fetch`. The frame's ISA now
reads: READ (C9), CALL (handoff), COMPILE (omega), FETCH (this). What remains for
tag-style hosting is sequencing — an executed payload that reconstitutes a new addressed
frame — and the omega instruction manufactures exactly the self-application such a
payload needs.

### Stage 196: the sequencer's first wall — spines don't reconstitute

The fetch-execute cycle's direct architecture is probe-dead: over 666 payloads built from
frame-head and duplicator prefabs (≤ 14 leaves, address-0 dispatch products marched 150
fires under a 300-leaf cap), NO trajectory re-enters the exact frame shape
`FH (W r') W` at the root. The structural reading: dispatch products grow leftward while
the frame must reconstitute at the ROOT with its register and cargo in place — but
Stage 189 already showed how frames actually arrive: as POP PRODUCTS of dead cells, not
as spine rebuilds. The sequencer's correct target is therefore a payload whose execution
EMITS FATE-SEED CELLS — the assembly line running inside the dispatch product — and the
re-entry detector should watch for cell-triples, not root frames. The hosting engine is
one architecture-probe away, and the parts (fetch, assembly, pop) are all pinned.

### Stage 197: machines beget machines — the gene

The sequencer's wall (Stage 196) fell to its own diagnosis: watch for cells, not spines.
The engine is a 14-leaf payload that deserves its name — `scGene t = C (cell FH) (cell t)`,
one cell holding the frame head, one holding the child's register. Under address-0
dispatch the gene EXPRESSES (`sc_gene_express`: nine fires, axiom-free, parametric in t)
into the fate-seed `(cell FH)(cell t)(cell t)` plus two riders, and six lifted pop fires
assemble the child `FH t t` in place: `sc_reproduction`, twenty-nine fires from addressed
parent to standing child, THE PARENT'S GENE CHOOSING THE CHILD'S REGISTER. At `t = W` the
child is verbatim `scFrame scW` — `sc_machines_beget`: one standard addressed machine
reduces to another, riders as stack (R1 is an unfinished frame head awaiting cargo, R2
the spent executed complexes — even the waste is legible). The ISA's first full
revolution: FETCH → EXPRESS → ASSEMBLE → RE-ENTER. What separates this from tag-system
hosting is now only ITERATION — a child whose own register re-encodes a gene — and the
gene is parametric, so the search space is the register slot alone.

### Stage 198: the dynasty — machines beget machines, to any depth

The self-gene search returned the right kind of zero: verbatim quines are IMPOSSIBLE for
single-slot genes (the child's register equals its cargo; an addressed parent needs
`W (S p)` against `W`) — and the fix was in the failure. `scGene2 q` carries THREE cells:
frame head, cargo, and the child's whole addressed register. `sc_lineage` (twenty-one
fires, parametric in the payload): the parent of `scGene2 q` reduces to the parent of
`q` with riders as stack — one C-fire to order the cells, six pops to assemble, on top
of the fetch. And lineage ITERATES: `sc_dynasty` proves by induction that the
generation-n ancestor `scParent (scGene2ⁿ q)` reduces to a term carrying the founder
`scParent q` in head position, n rider-stacks deep. Not self-reproduction — heredity:
a family of real addressed machines, each encoding and assembling the next, certified to
arbitrary depth. Combined with C9 (numerals as data) and the dispatch (numerals as
control), the calculus now demonstrably supports GENERATIONS of machines whose registers
carry programs. The tag-hosting question has become concrete: encode a tag step as one
generation.

### Stage 199: the branch — the payload's numeral selects the successor

Conditional control flow, and again at zero emission cost: `sc_branch_even/odd` compose
the fetch with the payload's OWN strip run — for payload `C^k · y · z`, the numeral's
parity decides whether `y` or `z` takes control, each handed the executed complexes as
arguments. `sc_conditional_dynasty` splices the branch into reproduction: a parent whose
gene carries `C^k g₁ g₂` begets a child that gives control to gene one or gene two by
the numeral — THE MACHINE TREE FORKS ON A NUMERAL. The frame ISA at end of day: READ,
CALL, COMPILE, FETCH, EXPRESS/ASSEMBLE (reproduction), BRANCH — every instruction a
pinned theorem, every composition parametric. The remaining distance to tag hosting is a
single construction: a gene whose branch numerals are STRIPPED FROM A STORED WORD as
generations advance (the word is the tape; each generation reads one symbol and forks).
All the parts exist — words as C-chains, strips as reads, genes as successors.

### Stage 200: the tape — a word, read one symbol per generation

Two hundred stages in, the hosting chassis runs. A word over {even, odd} is encoded as
NESTED BRANCH-GENES (`scTape` — linear size, 21 leaves per symbol), and the addressed
machine consumes it one symbol per generation, 22 fires each: fetch, branch on the
symbol's numeral, and — even symbol — the next gene takes control and BEGETS the next
machine (`sc_gene_anywhere`: the gene is position-independent, firing wherever it lands,
axiom-free); odd symbol — the dead atom takes the head and the machine parks
(`sc_tape_stop`). `sc_tape_run`, by induction on the word: for EVERY all-even word and
EVERY payload, the tape machine consumes the whole word and delivers the founder
`scParent q` in head position. The full pipeline, every fire kernel-certified: a stored
program (the word), an instruction pointer (the numerals), a fetch-decode-execute cycle
(dispatch + branch), reproduction (the gene), and halting (the parked atom). What
remains for full tag-system hosting is the WRITE-BACK — generations that append computed
symbols to the tape — and the metabolic assembly line (Stages 188–189) is precisely a
symbol-writing mechanism awaiting the splice.

### Stage 201: the successor — numerals are writable after all

Bits-are-sources seemed to make symbols read-only; the successor law is the loophole the
hosting program needed. `S_red` with middle argument `C` is the calculus's ONLY
C-chain-extending mechanism — `S f C · r ⟶ (f r)(C r)` — and it is a genuine computed
write: the incremented numeral is minted as an argument beside any continuation
(`sc_successor`, one constructor, axiom-free). `sc_double_increment` preserves parity
and keeps the old numeral as cargo; `sc_routed_successor` delivers the new numeral in
OPERATOR position, ready to strip and branch; `sc_successor_numeral` states it on
`C^k S` exactly. The instruction set closes its arc: the tape READS symbols across
generations, the successor WRITES them, the gene COPIES machines, the branch DECIDES.
Every mechanism of a tag machine now exists as a pinned parametric theorem; what remains
is the single integrated construction — and it is engineering, not discovery.

### Stage 202: the odometer wall — self-increment resists the ω-shape

The counting machine's direct architecture is probe-dead: over all bodies `B` up to eight
leaves (154,088 trials, both k=1→2 and the k=2→3 iteration required), NO `B B · reg(k)`
trajectory re-carries `B B · reg(k+1)` in head position. The successor writes numerals
(201) and omega grants self-application (194), but combining them into a HEAD-POSITION
self-rebuild fails in this envelope — consistent with the calculus's standing
conservation laws (no erasure, forward-only writing, arrival-order rigidity): the
incremented numeral is minted as an ARGUMENT, and hauling it back into the machine's own
address position is exactly the mid-spine re-entry that every wall of this program has
guarded. The two working self-reference architectures remain the pre-built kind: the
dynasty (depth encoded in nested genes) and the tape (symbols encoded in nested
branches). Whether {S,C} admits any UNBOUNDED self-modifying counter — or whether
conservation forbids it and hosting must always pre-build its recursion — is now the
program's sharpest open question. Registered as **C10 (the odometer question)**: does
there exist a term family M with `M ⟶⁺ M·junk` where M's own reachable dynamics DEPEND
on an internal numeral that grows across recurrences? (The persistent reader recurs
without internal state; the tape counts but is consumed; C10 asks for both at once.)

### Stage 203: the second n=12 mountain — excess 69 — and C10's widened negative

Two results, one stage. The census's random phase plateaued at a mountain of a NEW type:
modest peak (87), tiny endpoint (18 leaves) — `sc_bound_floor_87`, excess 69, the
program's highest. The floor ladder now holds two n=12 points (f(12,18) ≥ 87 beside
f(12,234) ≥ 291), and best-witness excess reads 12 → 44 → 69 at n = 8 → 10 → 12: worse
than tripling per two leaves. Meanwhile C10's positive direction took another principled
zero: 70,914 further configurations across three architectures (asymmetric heads
`B₁ B₂ reg(k)`, reversed numerals, cargo slots) — 225k total trials, no self-incrementing
recurrence. The conservation reading strengthens: the successor mints numerals as
ARGUMENTS, and no probed architecture hauls the minted numeral back into its own address
slot while restoring the head. C10 remains open, leaning refuted-in-small-envelopes;
the honest positive hope left is a DESIGNED architecture (not searched), and the honest
negative hope is an invariant on head-restoring reductions.

### Stage 204: the ISA algebra, complete — the cheap omega and the successor call

The exhaustive wrapper-word map (all thirty words of length ≤ 4 over {C, W},
placeholder-register emission with leak detection) settles the frame's instruction
algebra: EVERY word eventually hands control to the register — the word chooses only the
arguments and the price. The table's two novelties, both pinned axiom-free:
`sc_cheap_omega` — the two-letter word `C·W` compiles self-application `(r r) W` in
seventeen fires, nearly half the omega word's thirty; and `sc_successor_call` — the word
`W·C·W·C` compiles `r (C r) (C r)`, THE REGISTER EXECUTED ON ITS OWN SUCCESSOR, every
register, thirty-one fires. The successor call is exactly the C10 primitive: a register
that reads numerals can now be handed its own increment as input by a fixed four-letter
program. The other twenty-six words yield rearrangements of `r`, its wrappings, and
X-complex junk — no third novelty at this depth. The frame ISA is closed under words ≤ 4.

### Stage 205: C10 at equilibrium — the odometer resists design and refutation alike

The successor call gave C10 its best-prepared positive shot, and the shot missed: over
20,134 registers, no `r (C r) (C r)` product re-enters a successor-call frame around
`C r`, and no direct recurrence `r x x ⟶⁺ r (C x) (C x)` exists in the same envelope —
roughly 245,000 configurations across five architectures now, all zero. But the negative
direction closed a door too: the obvious conservation arguments FAIL. The head-atom
ledger shows each increment round consumes an S in mint position, but S-stock is
farmable — the persistent reader already cycles its own S-material through duplication —
so no counting invariant refutes C10. And self-reassembly of a fixed head from argument
material is demonstrably possible (the parity orbits do it every lap, cyclically). C10
therefore sits exactly on the program's edge: the positive needs an S-farming,
head-restoring, argument-incrementing design no small envelope contains; the negative
needs an invariant subtler than any counting. This is what an honest hard question looks
like. Recorded at equilibrium; the n=14 census runs in the background (graft
neighborhoods of BOTH n=12 mountain species, then a 3M random sweep).

### Stage 206: the counting chain — counting is free; regrowth is the question

The sharpest constructive statement below C10, pinned axiom-free. `scChain n y` — the
routed successor iterated, three leaves per increment — delivers the n-fold successor of
ANY numeral to any continuation in exactly 2n fires (`sc_chain_run`), the intermediate
numerals trailing as legible junk; on numerals the delivery is exact addition
(`sc_bounded_odometer`: `y` receives `C^(k+n) S`). So {S,C} counts fluently — bounded
odometers of every depth exist at linear cost. C10 now has its final form: the chain
consumes one prefab per increment, and the question is exactly whether any machine can
REGROW its own prefab stock — a self-refueling counter. The pieces stand assembled on
both sides of the gap: successor mints, chains deliver, genes copy machinery, the reader
farms S-material — and no probed or designed combination closes the loop.

### Stage 207: the n=14 mountain — excess 86

The graft heuristic keeps outrunning brute force: 352 neighborhood tries against the
n=12 champions produced a 14-leaf term whose fully forced 500-step prefix peaks at 366
leaves, with a 280-leaf off-prefix target eight checked steps out (the harvest's wider
BFS beat the census's own logged endpoint — excess 86, not 79). `sc_bound_floor_366`
extends the family; the best-witness excess ladder now reads 12 → 44 → 69 → 86 at
n = 8 → 10 → 12 → 14, and the peak-to-source ratio has reached 26×. Four census
generations in, the pattern is stable: every two leaves of source buy a step-function
increase in what any bounding function must absorb, and the witnesses concentrate in one
family (the `C S S (S S) C ...` spine with numeral-tail mutations) — a lineage of
climbers, which is itself evidence the growth is structural, not accidental.

### Stage 208: the review — ninety stages, the run recounted

Bookkeeping stage. STATUS's header now reads the truth: 36 modules, ~1,231 theorems, 437
guards, 241 pinned axiom footprints, ~25,400 lines, zero warnings, 478 commits, ninety
consecutive autonomous stages (119–208). The arc since the Stage 170 review, in one
breath: persistence solved three ways (growth, orbit, fate), the fate machine certified
universally and compositionally, the floor ladder extended two rungs with a stable
climber family, the frame discovered and its ISA completed and PROVED (C9 for all
inputs), machines taught to reproduce, fork, read tapes, and count — and the program's
open frontier consolidated to exactly two questions: bounded intermediates (the
undecidability route) and C10 regrowth (the self-refueling counter). Both are now
precisely calibrated, which is what a review is for.

### Stage 209: the S-farm study — the family search closes the design gap

The C10 design study fixed the last representational flaw in the odometer search: an
odometer is a FAMILY `F[r]` (the reader's front holds FIVE register copies), and every
previous sweep enumerated fixed terms, which cannot express multi-copy families. The
corrected search enumerates CONTEXTS — terms over {S, C, hole}, one to six holes — and
tests the family law `F[reg k] ⟶⁺ F[reg (k+2)]·junk` at two rungs. Through seven leaves:
302,903 contexts, ZERO (the eight-leaf tier still sweeping in the background). The
design analysis alongside: the reader's consultation DOES mint `C²r` every period — the
raw increment exists in a working machine — but the reader's recurrence depends on
unwrapping those mints back to `r` (the unwrap fires are load-bearing for front
restoration), and re-wiring five coherent copies of an incremented register through one
period exceeds every seven-leaf context. C10's positive now requires either an
eight-plus-leaf family (sweeping) or a genuinely multi-period design (increments
amortized across laps). The question keeps its equilibrium; the search space is now the
RIGHT one.

### Stage 210: the family search closes — C10 has no small-context positive

The eight-leaf context tier finished: 3,000,455 contexts, zero odometers — 3,337,323
families total through eight leaves with up to six register holes, each tested for the
two-rung law `F[reg k] ⟶⁺ F[reg (k+2)]·junk`. Combined with the fixed-term sweeps
(~245k) and the invariant analysis (no counting refutation exists — S-stock farms), C10
now has a clean empirical boundary: NO context family of at most eight leaves
self-increments, while every INGREDIENT (mint, delivery, farming, head-restoration)
exists separately in pinned machines. The remaining positive routes are structural, not
enumerable: multi-period designs (increments amortized across reader laps) and
larger-than-eight-leaf families with designed copy-routing — both beyond honest search,
squarely in theorem-or-counterexample territory. C10 graduates from probe subject to
conjecture proper: the working hypothesis, given the wall pattern of this calculus
(no-pair, no-erasure, bits-are-sources, forward-only), is that C10 is FALSE — {S,C}
conserves its way out of live self-modification — and its refutation will need the
program's subtlest invariant yet.

### Stage 211: the spine dichotomy — every step is a mutation or a call

The invariant program opens with the theorem the five walls were pointing at.
`sc_spine_dichotomy` ([propext] only): view any term as head-atom plus spine argument
list; then every step either MUTATES — head and list survive, exactly one argument steps
in place — or CALLS — the head atom is consumed and the FIRST argument becomes the
program (its head is the new head, its arguments prepend, the fire's products join the
list; both S- and C-call frames pinned exactly). Corollary `sc_call_source`: the
machine's next program is always its first argument. The reading: {S,C} reduction is a
call-stack discipline where the leftmost branch is the return stack. Every wall now has
one explanation — pairing, erasure, bit-production, backward writes, and self-increment
all require something to arrive at head position that was never placed in the a₁-chain.
C10 in this language: can a machine place an INCREMENTED COPY of its own address into
its own return stack? The dichotomy makes the question precise enough to attack by
induction over call sequences — the next theorem of the program.

### Stage 212: head provenance — the return stack, iterated

The dichotomy closes under reduction in nine lines: `sc_head_provenance` ([propext]) —
over any multi-step reduction, the final head atom either SURVIVED from the start (the
whole history was mutations; all computation stayed argument-internal) or was SUPPLIED
by the first argument of some reachable state. There is no third source of control.
Every recurrent machine in the program now has its mechanism named: the reader re-supplies
its front from its consultation product (a₁-chain), the orbits re-supply cyclically, the
dynasty re-supplies through genes — and C10 asks precisely whether a re-supplied head
can carry an incremented address through its own supply chain. The invariant program has
its platform: provenance is pinned; what remains is to track the ADDRESS through the
supply, which is a data-flow refinement of the same induction.

### Stage 213: the numeral speed limit — wall six, quantitative

Address flow resolved into something stronger than tracking: `sc_numerals_are_sources`
([propext]) — NO step produces a numeral, at any depth; the proof is three-pronged (root
fires make double applications; an appL-target numeral would need a produced atom; an
appR-target numeral descends infinitely through its own wrap). Numerals exist only where
they were written — bits-are-sources was the depth-1 shadow of this. The corollary is
the program's sixth wall and its first QUANTITATIVE one: `sc_numeral_speed_limit` — the
maximum numeral depth advances by at most one per fire, because a fresh wrap requires an
atom `C` meeting the x-seat and a fire has exactly one x-seat; over any reduction the
growth is linear in fires (`sc_numeral_speed_limit_run`). For C10: an odometer of period
p advances its address by at most p per lap, so a +2-per-lap odometer spends at least
two of its p fires on mints — mints that consume prefab atoms the machine must ALSO
regrow inside the same p fires. The invariant program's next target is exactly that
budget: fires per lap vs. mints plus regrowth, an accounting that may close C10.

### Stage 214: the cargo law — the rightmost argument survives every fire

The dichotomy's positional corollary ([propext]): the rightmost spine argument of any
term survives every step — verbatim in last position, stepped in place, or, in exactly
one case, displaced: a BOTTOM CALL, a call whose frame consumes the entire argument list
(arity exactly three), which slides the old cargo to second-to-last and installs the
call's product as the new tail. Cargo is never erased, never skipped, never overtaken:
to touch its own tail a machine must burn its arity down to three. This is the theorem
the biodegradable word machines have been obeying since Stage 148 — FIFO is not a design
choice in {S,C}, it is the geometry of the spine. For the hosting arc: a tag machine's
append lands exactly at bottom calls, so the tag step's shape is forced — burn down,
bottom-call with the appended production, rebuild; the walls now WRITE the architecture.

### Stage 215: the stamp — the mint family unified, and the rotation ledger

`S f g x ⟶ (f x)(g x)` read as an instruction: the prefab `g` STAMPS the x-seat.
`g = C` was the successor (201); `g = C C` is THE CELL MINT (`sc_cell_mint`, axiom-free)
— one fire builds a cell of any operand; general `g` stamps arbitrary prefab
applications (`sc_stamp`). With this the identity-tag rotation splits cleanly against
the pinned inventory: the READ half exists (the Stage 148 traversal converts a
head-chain word into FIFO arguments — `scBWord_step` appends each read symbol as the
rightmost argument, exactly where the cargo law says appends live); the WRITE half is
per-symbol cell-stamping (this stage's fire); what remains is THE WALK — a head that
stamps its arguments in turn and folds the cells back into a word chain. The 24,036-head
rotator sweep found no walk within seven leaves; the stamp analysis says the walk is a
multi-prefab design, not a wall. The tag step is now three-quarters pinned machinery.

### Stage 216: the walk resists — and the tag arc's honest ledger

The stamping walk took two principled zeros. Cells-as-arguments rotators: none in 24,036
heads through seven leaves. Args-as-queue walkers: the nine-leaf sweep produced one hit —
which the parametricity check (opaque placeholder symbols, lesson #9) exposed as a
phantom: the "walker" depended on its symbols' own internal fires; with inert symbols the
trace diverges. Parametric walkers do not exist within nine-leaf heads. The tag arc's
ledger, honestly drawn: READ half pinned (the Stage 148 traversal — word to FIFO
arguments), WRITE half pinned (the stamp — cell per fire), WALK open — the queue-advance
that routes each stamped cell aside and brings the next symbol to the x-seat exceeds
every small head, and the counting-chain trick (nested prefabs) stamps the same operand
rather than advancing. The walk is where the tag step now lives; like C10's regrowth, it
wants a designed multi-prefab machine, and the two problems may be the same problem —
both ask a head to interleave PROGRESS through material with PRESERVATION of machinery,
which is exactly the interleaving the six walls constrain.

### Stage 217: the suffix law — no overtaking on the spine

The fueled-walk sweep's zero (78,000 stage-contexts) had a reason, and the reason is the
program's seventh wall ([propext]): `sc_suffix_law` — any argument-list suffix beyond
the call frame survives every step, verbatim or with one element stepped in place.
Products NEVER overtake surviving arguments; output cannot accumulate behind an unread
queue; my detector's target shape was unsatisfiable. The constructive flip side: walk
architectures are FORCED onto the scBWord chassis — queue in the head-chain, products
appended at the tail by per-cell bottom calls — which the Stage 148 machinery already
implements for both halves separately. The entire remaining freedom of the tag step is
one dimension: THE ARM SUPPLY (each cell fire consumes a `C C` arm from the argument
side; sustained rotation needs the arms replenished — from cell contents, from the
appended products, or from pre-built fuel). Seven walls, and each one narrows the design
until the machine is almost dictated: that is either how the construction gets found, or
how its impossibility proof assembles itself.

### Stage 218: the pass-through word — the arm-supply dimension closes

The one-dimensional design space left by the suffix law collapsed in one constructor:
the PASS-THROUGH CELL `C M W` fires on any arm as `(C M W) A ⟶ (M A) W` — the arm hands
through untouched, the symbol appends behind it (`sc_passthrough`, axiom-free). A word
stored as nested C-pairs unrolls at ONE fire per symbol on a SINGLE conserved arm
(`sc_cword_run`), symbols emerging in rotation order — the front of the stored word
lands rightmost, exactly where a tag machine wants it. This retires the Stage 148
chassis's economics (seven fires and one consumed arm per symbol) and closes the arm
question: nothing is consumed at all. The identity tag machine is now a single missing
mechanism: the LOOP CLOSURE — an end-marker that re-packs emitted arguments into a fresh
C-word. And the C-word is the cheapest word representation the calculus admits: one
fire per symbol is a trivial lower bound, and the pass-through achieves it.

### Stage 219: the loop closure resists — repackers are phantoms at six leaves

The end-marker sweep produced five six-leaf "repackers" — and the two-placeholder-set
discipline (lesson #9) exposed all of them: the rebuilt C-word appears for one symbol
alphabet and not another, so the assembly routes through the symbols' own internals.
Parametric repackers do not exist within the swept envelope. What the phantom still
shows: C-word shapes CAN be assembled by fires (the target structure appeared, cells and
all — built from an S-fire's duplication and C-routing); what is missing is symbol-blind
assembly, and the stamp analysis says why it is hard — stamping `C`-applications
requires the symbol in the x-seat and the half-built word as the prefab, which means the
prefab GROWS as the word packs: the repacker needs a growing g-seat, and prefabs in this
calculus are fixed shapes. The loop closure is therefore the same species as C10's
regrowth for the third time: machinery that must grow in step with its own output. The
identity tag machine now has every part but this one, and this one has resisted three
architectures. Suspicion, recorded: the loop closure may REQUIRE the growing-front
technology (the reader's), making the tag machine a reader-variant rather than a cycle —
which would be consistent with every wall and every existing machine.

### Stage 220: the burn — the storage reads itself back

The convergence stage. The reader's junk block, identified at 218 as a pass-through cell,
proves live: `sc_junk_is_cell` (one fire unloads it onto any arm) and `sc_junk_ignition`
(three blocks applied to each other ignite in four fires, ending in the stored register's
CONSULTATION — `S S C` firing on stored material), both axiom-free. The probe trace past
the pin shows the burn does not decay: registers consult, fresh cells form around junk
PAIRS — second-order storage — and the configuration grows reader-like. So the medium the
reader writes is the medium the burn reads, and both behaviors — grow (Stage 176) and
burn (here) — belong to one substance. The alternator (C8-final's last composition), the
tag machine's loop closure, and C10's regrowth now all live in the same place: the
dynamics of the junk medium. The program's next depth is a THEORY OF THE MEDIUM — what
J-streams can compute — and its first question is whether the metabolizing burn is
itself a persistent front (the probe suggests yes: growth with recurring shapes).

### Stage 221: the medium's pulse — a period-12 wave without a front

The burning junk stream has a clock but no face: size deltas settle into an exact
period-12 pattern (+67 leaves per period, sustained through fire 262 and 1,500 leaves)
yet NO verbatim front recurs — the recurrence drifts structurally, junk accumulating
mid-spine the way `frame(S S)` did at Stage 190. So the medium's burn is a genuine
persistent process that the Front·J technology cannot pin: the program's certification
tools cover verbatim recurrence (reader), cyclic recurrence (orbits), and graded
termination (ranked closures) — the burn is a fourth kind, PERIODIC DRIFT, and pinning
it would need trace-template induction like C9's (feasible: the period is short and the
drift is additive). Registered as the medium theory's first concrete target. The week's
convergence holds: one substance, four behaviors — write (reader), park (orbit), burn
(ignition), pulse (this) — and every open question of the program is a question about
what this substance can be made to do.

### Stage 222: the pulse, pinned — the fourth recurrence technology

The periodic drift decoded into verbatim periodicity wearing a disguise: the burn's state
at fire 4 + 12m is EXACTLY `scPulseW m = S · PRE · BLOCK^m · SUF` — the front detector
missed it because the block insertion is mid-spine, before the conserved tail, precisely
where the cargo law says growth must go. The pin is complete and cheap: the Stage 220
ignition target IS phase zero; twelve concrete fires take each phase to the next inside a
six-argument window (`sc_pulse_core`, axiom-free), with everything beyond riding on the
new `scStepsN_appList` lift; `sc_pulse_law` closes all phases and `sc_burn_wave` makes
the junk medium's burn an ETERNAL WAVE — three 14-leaf junk blocks reach every phase of
an unboundedly growing periodic process. The toolkit now certifies four recurrence kinds:
verbatim (reader), cyclic (orbits), graded (ranked closures), and periodic drift (this).
The alternator's grow and burn phases are both pinned persistent processes over one
medium; what remains of C8-final is only their SPLICE — and the splice is now a question
about two pinned waves meeting, not about unknown machinery.

### Stage 223: the alternator, coexistence form — and the gap named FRONT DEATH

`sc_alternator_coexist`: one term in which the reader writes storage forever while the
burn wave consumes storage forever — every joint phase `(n, m)` reachable, by the chassis
and the two pinned wave laws. C8-final's machinery now runs jointly in a single
configuration. What separates coexistence from the full alternator (the grow-phase's own
junk igniting) is exactly ONE mechanism, and this stage's probes named it: FRONT DEATH.
In-place ignition is impossible (junk blocks are inert two-argument cells until they
reach head position — the pass-through's flip side); the immortal reader never yields the
head; and the mortal-reader candidate (the halting bit `C C` in the reader frame) turns
out to be a THIRD wave — the medium is generous with persistence and stingy with death.
A front that runs, writes, and then expires — the fate machine's halt inside a reader —
is the single remaining design target of the C8 campaign, with both endpoint technologies
pinned and waiting.

### Stage 224: the ouroboros — grow feeds burn, in one term

Front death was hiding at three leaves. Put `ρ = S (S S)` in the reader frame and the
machine becomes the OUROBOROS: fire one WRITES the junk block (verbatim reader
mechanics — `sc_ouro_writes`); the register's own consultation fires then duplicate the
written block leftward into operator position; at fire ten THE BLOCK TAKES THE HEAD and
at fire eleven it unloads its stored payload (`sc_ouroboros`, eleven fires, axiom-free).
The alternator's feeding form is real — not two coupled machines, but one machine whose
register CALLS ITS OWN STORAGE. With this, the C8 campaign's ledger closes its last
mechanism column: persistence with growth (reader), persistence without growth (orbit),
fate by register (fate machine), storage as medium (junk-is-storage), the burn
(ignition), the wave (pulse), coexistence (chassis), and now feeding (ouroboros). What
the campaign has NOT produced is the disciplined alternation — grow k, burn k, repeat —
and the ouroboros suggests why: in this calculus grow and burn are not phases to
alternate but one metabolism seen at different moments. The medium theory begins from
that observation.

### Stage 225: the ouroboros wave — three metabolisms, one substance, all pinned

Stage 222's recipe generalized on first contact: the post-splice burn is the family
`C · PRE · BLOCK^m · SUF` (160-leaf block, period sixteen), and the same four-theorem
pattern pins it — entry (forty fires: the write, the feeding, and the first full period
in one chain), core window (axiom-free), rider-lifted law, eternal reach. The junk
medium's every observed behavior is now a certified process: the READER WAVE (period 7,
verbatim recurrence), the BURN PULSE (period 12, periodic drift), and the OUROBOROS WAVE
(period 16, periodic drift). And the ouroboros resolves C8-final's koan: the machine that
writes its own food does not alternate between growing and burning — it eats and grows,
one metabolism, certified forever. The persistence campaign that began at Stage 176 with
"can state outlive the machine's step?" ends with a taxonomy: state outlives by verbatim
growth, by bounded orbit, by fate, by phase, by storage, and now by self-consumption —
and every one is a theorem.

### Stage 226: the review at one hundred eight

Counts refreshed: ~1,265 theorems, 265 pinned footprints, ~26,200 lines, zero warnings,
508 commits, one hundred eight consecutive autonomous stages. The week's shape, seen
whole: the invariant program turned seven probe-walls into five clean theorems and two
design constraints; the constraints forced the pass-through word and then the ouroboros;
the ouroboros closed C8-final; and the template method certified every observed behavior
of the junk medium. Two questions remain open, both now precisely calibrated: BOUNDED
INTERMEDIATES (the floor ladder's excess marches 12 → 44 → 69 → 86 against any
computable bound) and C10 REGROWTH (counting is free, regrowth resists 3.5 million
probes and every design; the ouroboros grows without counting, the chain counts without
growing, and whether any machine does both is the sharpest question this calculus has
produced). The program's next arcs, in standing order: the medium bestiary, an n=16
rung if wanted, and the two frontiers — which now have seven walls, four recurrence
technologies, and a complete ISA to attack with.

### Stage 227: the medium bestiary — copies multiply, depth never grows

The reader frame's full census over registers up to six leaves: 451 halting, 2,153
growing, 162 cycling, 472 undetermined-at-300 — the frame is behavior-complete over its
register slot, echoing the fate frame's trichotomy at Stage 190. And the C10 detector
came back empty in a new, sharper way: across all 3,238 fronts, NO trajectory shows
unboundedly growing numeral depth. The medium's metabolisms — including the three pinned
waves — multiply COPIES of their registers (block counts grow linearly forever) but never
DEEPEN them (max numeral depth is bounded on every observed trajectory). The speed limit
permits one deepening per fire; the medium's geometry never spends it — the wrap-mint
needs a numeral in an x-seat beside an atom-C prefab, and reader-frame dynamics never
assemble that meeting. C10's ledger gains its most structural entry yet: in the one
family of machines that demonstrably sustains eternal computation, the counter never
ticks. The refutation hypothesis strengthens; the invariant that would prove it — "no
recurrent process deepens its own numerals" — now has a natural formulation over the
pinned wave families, where it is CHECKABLE: the wave laws are explicit, so bounded
numeral depth along each pinned wave is a corollary away. The frontier stands there.

### Stage 228: the waves are numeral-free — no-deepening, certified where it counts

The medium's copies-not-depth fact is now theorem for every pinned wave:
`sc_pulse_numeral_free` and `sc_ouroWave_numeral_free` — at EVERY phase of both eternal
waves, maximum numeral depth is exactly zero ([propext], by the spine lemma
`scMaxReg_appList_zero` plus phase induction over the explicit block vocabularies). The
eternal machines of {S,C} run their entire unbounded lives without ever spending the
speed limit's budget: one deepening per fire available, zero ever used. C10's
no-deepening invariant — "no recurrent process deepens its own numerals" — now holds
certified on every pinned eternal process in the program. What remains between this and
a C10 refutation is the leap from THESE waves to ALL recurrences: an invariant proof
that periodic-drift families over numeral-free vocabularies are the only eternal shapes,
or a counterexample that carries a numeral where three and a half million probes found
none. The question is exactly balanced on the best evidence the program can produce.

### Stage 230: C10, formalized — the question is a quantifier swap

The deepening question is now a Lean proposition: `scDeepening := ∃ t, ∀ n, ∃ u,
Steps t u ∧ n ≤ scMaxReg u` — one term, every depth. The formalization exposes its
skeleton: `sc_depth_breadth` proves the SWAPPED form outright (for every n, some term
reaches depth n — the counting chain), so C10 is exactly the question of commuting
∀n∃t into ∃t∀n; and `sc_depth_cost` prices the strong form linearly (n fires minimum
from depth zero — so a witness must deepen forever at bounded amortized cost, which is
precisely what every pinned eternal machine declines to do). The conjecture registry now
holds the question in its final dress: a one-line Prop whose refutation would be the
program's deepest invariant and whose proof would be its most surprising machine.

### Stage 231: the medium reads order — the junk tape

The medium's blocks carry information in their SEQUENCE: over 231 register pairs,
twenty-seven order-sensitive burns — same multiset, different order, different fate.
Pinned at the atoms: `J(CC)·J(S)·J(S)` dies in nineteen fires at a 21-leaf normal form
(`sc_order_halts`, axiom-free) while `J(S)·J(CC)·J(S)` ignites an eternal period-2
growth wave (probe; its compound insert-and-mutate template resists the block recipe and
is recorded unpinned — the medium's first process beyond the current template
technology). The upshot joins the week's convergences: junk streams are WORDS, the burn
READS them, and fate is the readout — the medium is a tape written by machines and read
by its own combustion. The hosting program's word-representation question ("how does a
tape live in {S,C}?") has had its answer in the junk all along: Stage 179 named it
storage, 218 gave it cells, 220 lit it, and now it reads in order.

### Stage 232: the n=16 mountain — the ladder crosses one hundred

Fourth straight graft win, 208 tries: `sc_bound_floor_308` — every valid bounding
function clears 308 at (16, 207). The best-witness excess ladder now reads 12, 44, 69,
86, 101 at n = 8, 10, 12, 14, 16: five rungs, one structural family of climbers
(the `C … S S (S S) C (S (C S (C^j…)) C)` spine with the numeral tail deepening by one
per generation — the family's own parameter is a numeral, which is either a fine irony
or a hint), and kernel cost still linear in the path at march-600. Each rung is another
finger on the scale against bounded intermediates; the family's regularity suggests the
n→∞ law might itself be provable — a PARAMETRIC mountain family with excess growing in
n would refute bounded intermediates outright, and the climbers' shared anatomy is the
place to look. Registered as the ladder's endgame question.

### Stage 233: the corridor — the ladder becomes a staircase in one term

The endgame probe changed the geometry of the whole bounded-intermediates question. The
n=12 climber `scMt5T` is not a mountain — it is a CORRIDOR: its reduction path is forced
for at least sixty thousand fires (probe horizon), oscillating through peaks past 3,500
leaves with dips trailing behind. Since forced means the reachable set IS the path, every
post-peak dip is a certified mountain: the new `scForced_mountain_last` (on-path capped
exclusion) plus a march-2109 kernel decide pin `sc_bound_floor_666` — excess 151 at
(12, 515), from the term that held excess 57 three days ago, with excess 241 and 420
sitting further down the same corridor priced only in kernel time. The endgame's shape
sharpens: if the corridor's oscillation TEMPLATES (a rising wave family), then peak(k)
and dip(k) become theorems, excess(k) → ∞ along one term's corridor, and the bounded-
intermediates question resolves negatively for (12, m)-families — with the frontier
equivalence waiting. The corridor's wave archaeology is the program's next great object.

### Stage 234: the spiral — a fifth recurrence kind, exactly regular

The corridor's archaeology returned the cleanest structure of the run. The n=12
climber's forced path is a SPIRAL: cycles of EXACTLY linearly growing length (spacing
252 + 6k at cycle k), each cycle raising the peak by exactly 25 leaves, adding exactly
one 16-leaf block to the blob's run, and growing each of three towers by exactly one
3-leaf context at a fixed position (verified through eighty consecutive cycles, fires
5,400–44,300, every count exact). The macro-state at peak k is fully characterized:
`C · a₉ · (C · x · T₁ctxᵏ · T₂ctxᵏ · T₃ctxᵏ · B^(42+k))`. This is a FIFTH recurrence
kind — the spiral: linearly growing period, linear growth, exact template — and it is
C9-SHAPED: the parametric proof needs a fixed-fire prelude plus a six-fire-per-block
processing lemma iterated k times, exactly the strip-run pattern that proved the parity
law. Registered as **C11 (the spiral law)**: Φ(k) ⟶^(252+6k) Φ(k+1) for all k. Its
consequences, mapped honestly: C11 proves the corridor INFINITE (scMt5T has no normal
form; its floor staircase never ends — a PARAMETRIC floor family, infinitely many pinned
floors from one theorem); but corridor excess is linear-plus-constant in the dip size,
so C11 alone improves the bounded-intermediates constants, not the asymptotics — the
undecidability endgame still needs superlinear excess, which must come from elsewhere
(deeper climber families, or corridors that crash). The spiral proof is the program's
next major formalization; every piece is de-risked and exact.

### Stage 235: the spiral is a word machine — the corridor and the chassis are one

The cycle arithmetic is exact: every spiral cycle is SIX FIRES PER BLOCK, no remainder
(spacing 252+6k = 6·(42+k) with 42+k the block count — verified across eighty cycles).
The spiral is therefore a WORD MACHINE: the blob's block run is a tape, the cycle is one
full traversal at six fires per symbol, and each traversal appends one block (+16), one
tower layer (+3×3), and twenty-five leaves of peak. The program's two grand arcs have
converged at the bottom: the corridor that carries the floor ladder IS the tag-chassis
architecture (a walker on a self-extending word), discovered not by design but inside
the census's best climber. The C11 proof plan is now concrete: (1) extract the six-fire
block-step lemma (walker · block · rest ⟶⁶ walker' · rest · output — pass-through-family,
needs a blob-spine tracker); (2) the Φ(k) Lean family over the exact template; (3) the
traversal induction (block-step × (42+k), rider-lifted) and the cycle close. C9's proof
was this shape at period 7+k; C11 is the same theorem grown up — and with it, the
corridor's infinity, the parametric floor family, and the fifth recurrence technology.

### Stage 236: the spiral family, anchored — C11 has a formal ground floor

`scSpiral j` is now a Lean definition matching the corridor's exact template — and its
vocabulary is the PASS-THROUGH FAMILY: the tower grows by `(C C)·(C ·)` per cycle, the
blocks are C-headed cells, the whole spiral is built from the same three-leaf grammar
that runs the reader, the ouroboros, and the tape. `sc_spiral_anchor` (axiom-free):
forty-four fires take the n=12 climber exactly onto `scSpiral 0`. `scSpiralLaw` is the
registered formal target — every cycle in 30 + 6j fires — and its proof plan is fully
concrete: twelve fixed fires, a six-fire run-block lemma iterated 3 + j times with the
tower riding passively, rider lifts throughout. One probe near-miss caught by exact
assertion (TWO distinct 16-leaf blocks, not one — the honest-assembly discipline again).
When scSpiralLaw lands, the corridor is infinite, the climber has no normal form, and
the floor staircase becomes a single parametric theorem.

### Stage 237: the spiral turns — two cycles certified, one lemma left

The spiral's first two turns are kernel facts: `sc_spiral_turn0` (thirty fires) and
`sc_spiral_turn1` (thirty-six — the 30 + 6j schedule, live), both axiom-free, with
`sc_spiral_reach2` chaining the anchor through both. The family definitions survived
contact with the corridor exactly. `scSpiralLaw` — and with it the corridor's infinity
and the parametric floor staircase — now rests on a single remaining lemma: the six-fire
run-block step, whose statement the two concrete turns bracket from both ends. The
program's chapter arithmetic: five recurrence technologies, two registered conjectures
each one lemma or one idea from resolution, and a hundred nineteen consecutive stages.

### Stage 238: the third turn — the spiral's true anatomy

Three consecutive schedule points are now kernel facts (30, 36, 42 fires — `sc_spiral_
turn2`, all axiom-free, 152 fires chained from the climber). And the fire-trace analysis
corrected the mechanism: the block run NEVER ignites — it rides as passive suffix exactly
as the cargo law dictates — while every fire churns the blob's four leading arguments.
The cycle is HEAD METABOLISM: front matter burns, the tower passes through the mill and
re-emerges one layer taller, a fresh run-block is minted at the burn's bottom, the front
rebuilds. The schedule's 6j is six fires per TOWER LAYER; tower depth and block count are
locked at +1 per cycle, so arithmetic alone could never separate the two readings — the
probe discipline's oldest lesson, now at theorem scale. The spiral is the program's first
pinned process whose period grows because its own state does: it re-reads everything it
has ever written into its tower, every cycle, forever. C11's remaining lemma is therefore
a TOWER-MILL lemma (six fires per layer, layers passing through the burn), and the three
certified turns bracket its statement exactly.

### Stage 239: the mill read — C11's proof architecture, exact

The turn-diff (depth-normalized, three certified turns as data) exposes the tower-mill's
mechanism: the cycle's middle is a run of THREE-FIRE C-TRIPLETS visiting the tower's
layers — `C_red` on `(C TWR)`-pairs at descending wrap-levels — with TWO passes per
layer (a down-pass stripping toward `T₀` and an up-pass rebuilding one layer taller):
six fires per layer, as the schedule demanded. The alignment obstacle is also now exact:
the cycle's fires reference tower-wraps at EVERY level (not just the top), so the mill
lemma is not a single rider-lifted core like the waves — it is a TWO-PHASE LAYER
INDUCTION, C9's strip-run-and-rebuild shape with the tower in place of the numeral. The
C11 proof is therefore: anchor (pinned) + fixed prelude + down-pass induction over j
layers + mint + up-pass induction + fixed close, each phase's fires readable off the
certified turns. Nothing about it is unknown anymore; it is a day of careful Lean. The
spiral keeps the medal for most-structured object of the run: a machine that mills its
own history, two passes a layer, six fires a memory.

### Stage 240: THE MILL LAWS — C11 proved; the corridor is infinite

The spiral dissolved. Its engine is a two-counter machine `G a m = T_a · (C T_a) · T_m`
over the layer grammar `L x = (C C)(C x)` and a nine-leaf core — and everything the
program had named separately (B₁, Y, the tower, the junk block) turned out to be
tower-terms in disguise. Two six-fire laws, both axiom-free and parametric in EVERYTHING:

  THE DESCENT   (L x)·(C (L x))·y ⟶⁶ x·(C x)·y
  THE TURNOVER  K·(C K)·M ⟶⁶ M·(C M)·(L M)·B₂

The turnover is the heart: at counter zero the core fires and the counter is rebuilt as
a COPY of the tower — one duplication, which is why six fires suffice at every scale —
while the tower gains a layer and one junk block falls out. From these: the cycle law
(`6(m+1)` fires per revolution — C11's content, PROVED), the eternal spiral
(`sc_mill_eternal`: k revolutions for every k), the anchor identification
(`sc_spiral_is_mill`, by decide), and the headline corollary `sc_corridor_unbounded`:
THE 12-LEAF CLIMBER'S REACHABLE SET IS UNBOUNDED — certified end to end, 44 anchor fires
plus pure law. C11: registered at Stage 234, proved at Stage 240. The spiral joins C9 as
the second conjecture closed by template, and the mill joins the fate machine, the
reader, and the gene as the fourth named engine of the calculus — the one that counts
its own age in layers, rebuilds its counter from its tower, and never stops.

### Stage 241: the corridor census — the statistical mechanics of term space

The approved landscape survey, delivered. Exhaustive at n=10 (all 4,978,688 terms,
800-fire horizon): 67.1% reach normal form, 32.8% branch into nondeterminism, and
0.147% — 7,311 terms — are CORRIDORS: fully forced for at least 800 fires, of which
3,148 blow a 1,500-leaf cap outright. The n=12 sample (300,000 terms) shows the same
phase at 0.17%. The corridor phase is rare, stable across sizes, and ENORMOUS inside:
median corridor peak 1,048 leaves at n=10 (max 1,670) — ten-leaf terms routinely forced
through thousand-leaf skies. Three readings. First: the floor ladder's rungs were vast
underestimates — thousands of corridors each carry floors at the 1,000+ scale, and the
mountain censuses were sampling this phase without knowing it. Second: the spiral/mill
is not a miracle — forced eternal machines are a solid phase of term space, which makes
mill-like engines the EXPECTED anatomy of deep {S,C} dynamics. Third, and sharpest: the
bounded-intermediates endgame is now a FINITE SCREEN — scan the 7,311 corridors for one
whose path crashes far below its running peak (superlinear drop); one crashing corridor
plus the on-path mountain technology would break the linear-excess barrier that the
spiral could not. The towers-are-normal lemmas (this stage's feat) lay the forcedness
groundwork for pinning whatever the screen finds.

### Stage 242: the mill is forced — the only path, parametrically

The existence laws became uniqueness laws: `sc_mill_descent_forced` and
`sc_mill_turnover_forced` ([propext]) — with normal payloads, every state of both mill
laws has exactly one successor. The proof technique is itself a small milestone: the
first PARAMETRIC forcedness in the program (all previous SCForced facts were decide-
checked on concrete chains), possible because every live redex in the mill has a
concrete head with the opaque towers confined to argument seats, so `scSucc` computes by
structural simp against the payloads' normality. With `SCForced_append` the revolutions
concatenate; the parametric staircase — every mill peak an on-path mountain, at every
scale, in one theorem — is now pure assembly over pinned parts.

### Stage 243: the crash screen verdict — the corridor phase is linear, and the frontier flips

The finite screen ran to completion: all 7,311 n=10 corridors, deep-marched 4,000 fires,
ranked by peak-to-later-dip drop. THE VERDICT: no crasher exists. Maximum drop anywhere
is 211 (peak 628 → dip 417, ratio 1.51 — and the witness is the Stage 181 census
champion's own family); maximum peak/dip ratio anywhere is 2.50, achieved only on
20-leaf transients. The mill's own asymptotic ratio is 3 (peak 31+9m against dip 28+3m).
Within the entire exhaustively-known corridor phase, EXCESS IS LINEAR IN THE ENDPOINT
with constant ≤ ~3.

This flips the working hypothesis of the decidability frontier. The program spent forty
stages accumulating floors "against bounded intermediates" — but every floor was linear
in its endpoint, and the census now says linear is ALL THERE IS at n=10. The honest new
position: the evidence favors a computable bound of the form f(n, m) ≈ 3m + g(n) — and
by the frontier equivalence, a PROOF of any such linear law would make {S,C}
reachability DECIDABLE. The endgame question inverts from "find a crasher" to "prove
the linear law": does every {S,C} reduction admit a path whose intermediates are
bounded by C·(|t| + |u|)? Registered as **C12 (the linear-excess law)** — the program's
third live conjecture, and the first on the DECIDABLE side of its central question.
Both directions now have concrete attack surfaces: C12 via standardization-style
arguments over the call-stack discipline (the seven walls constrain what a path can
do), refutation via corridors at n ≥ 12 where the phase may behave differently.

### Stage 244: the no-normal-form principle, and C12 at two generations

Two results. THEORY: `sc_forced_forever_no_nf` — an infinite family of nonempty forced
chains, each ending where the next begins, traps every reduction: everything reachable
from the family's start still steps, so no reachable normal form exists. With the rider
lemma (`sc_forced_rider`: forcedness survives normal riders), the deep-spine root-
vanishing (`scSuccRoot_deep_nil`), and the parametric forced mill runs, every ingredient
for instantiating the principle on the corridor is pinned — the instantiation (ridden
revolutions as the chain family) is the one assembly step left before "the census's best
climber has NO normal form" becomes a theorem. EVIDENCE: the n=12 crash screen — 1,500
corridors deep-marched — returns the SAME maximum drop as n=10 (211, the same climber
family), ratio distribution median 1.23, p95 1.71, max 3.44. The linear-excess law C12
is two-generation stable with constants: no corridor at either size exceeds ratio 3.5,
against the mill's own asymptote of 3. The frontier's decidable side keeps firming.

### Stage 245: THE CLIMBER NEVER RESTS — `sc_mt5T_no_nf`

The corridor no-NF instantiation closed. The invariant that makes it work is SPINE
DEPTH: every state the mill ever visits has left-spine depth ≥ 3 (`SCSpine3`), so no
rider — junk block, junk stack, or the outer carrier — can ever complete a root redex.
Forcedness therefore survives arbitrary stacking (`sc_forced_riders`, and the mirror
carrier lemma), the revolution is forced as a named whole (`scMillRevStates_forced`:
from `G 0 m` the entire cycle of `6(m+2)` fires is the ONLY reduction), and the chain
family — anchor march, initial descent, then one ridden revolution per generation —
satisfies the no-normal-form principle. `sc_mt5T_no_nf`: every term reachable from the
twelve-leaf climber `S (S S C (S C) (S (C S (C C)) C))` still has a step. The corridor
is not just unbounded (Stage 240); it is INESCAPABLE. This is the program's first
pinned non-normalization of a census-found wild term, and the strongest possible form
of the two-regime picture: the climber's entire reachable set lives outside the
normal-form phase. Axioms: [propext, Quot.sound].

### Stage 246: THE PARAMETRIC STAIRCASE — `sc_corridor_excess`

The floor ladder, at all scales at once. `sc_corridor_excess`: for every `d` there are
`u, w` with `scMt5T →* u →* w` and `|w| + d ≤ |u|` — the full-dress peak right after
generation `j`'s turnover (`141 + 25j` leaves) stands `24 + 6j` above the ground state
it then descends to (`117 + 19j`). The size ledger is exact: towers weigh `9 + 3m`,
`G a m` weighs `28 + 6a + 3m`, junk blocks 16 each. The hand-built ladder rungs
(f(6,6)≥7 through the corridor mountain's excess 151) measured single peaks with
per-instance marches; this theorem covers every rung above them in one stroke. What it
does NOT yet say is the *must-pass* form (every path from the climber to `w` visits a
`≥ |u|` state) — that needs the reachable-set characterization (every reachable term
lies on the family), which the no-NF principle's induction already contains and which
would also make reachability FROM the climber decidable. That extraction is next.

### Stage 247: THE CORRIDOR, EXACTLY — `sc_mt5T_reach_iff`

The no-NF principle's induction knew more than it said: extracting its membership
invariant gives `sc_forced_family_mem` (everything reachable from a forced family's
start lies on the family), and with the converse this becomes an if-and-only-if:
**a term is reachable from the twelve-leaf climber iff it is a generation start or on a
generation's forced chain.** The wildest term the census found — 60k+ forced fires,
unbounded growth, no normal form — has the TAMEST possible reachable set: a single
path, in closed form. This sharpens the two-regime picture into an irony worth
recording: wildness in {S,C} (so far) is not chaos but pure rigidity. The three open
follow-ons: (a) pinned decidability of reachability-from-scMt5T (sizes grow with
generation, so the iff reduces membership to finitely many checks); (b) the must-pass
staircase (the iff makes "every path passes the peak" immediate — there IS only one
path); (c) C12 theory — whether every corridor is this rigid is exactly the question
the linear-excess law now hangs on.

### Stage 248: reachability from the climber is DECIDABLE — `scMt5TReach_decidable`

The punchline of the corridor arc. With the reachable set in closed form and a size
floor per generation (nothing in generation `j+2` weighs less than `59 + 16j`), the
membership question needs only the first `|u| + 2` generations — a terminating,
certified scan (`scMt5TReach`, with `scMt5TReach_iff` and a `Decidable` instance).
The term that the crash screens crowned wildest — no normal form, unbounded growth,
60k+ forced fires — is now the term whose reachability problem is COMPLETELY SOLVED.
The moral for C12 and the frontier: in {S,C}, the wild terms found so far are wild in
size only; dynamically they are the most predictable objects in the space. If C12's
linear-excess law holds because EVERY corridor is a mill in disguise (rigid, forced,
characterizable), then reachability is decidable not despite the corridors but
because of them. That is now the sharpest available formulation of the program's
central question.

### Stage 249: the six champions are corridors — and C13 is born

The ideonomy pass, run over the corridor arc's new inventory, opened with an
empirical question: are the n=12 crash-screen drop-leaders G-machines like the mill?
The probe answered harder than expected: **all six are fully forced — zero branch
points in 6000 fires — with revolution periods growing arithmetically** (+6/cycle for
four of them, +4/cycle for two — the +4 pair suggesting a leaner layer grammar than
`L x = (C C)(C x)`). Pinned: 500 consecutive forced fires apiece.

**C13 (THE RIGIDITY CONJECTURE), registered**: every {S,C} term that avoids both
normal form and branching — every corridor — is eventually a G-machine: its reachable
set is a finite prefix plus a parametric family of forced revolution chains. C13
would give corridor terms decidable reachability by the Stage 245–248 pipeline
(family → size floor → bounded scan), and with the census phases (NF: decidable by
normalization; BRANCH: the remaining question) it is now the sharpest route to full
decidability. C12 (linear excess) would follow from C13 with mill-style size ledgers.

Ideonomy residue (ranked leads): (a) classify two-leaf layer grammars admitting
descent laws — the +4-period champions should yield a second, smaller mill; (b) check
whether the climber's growing towers settle C10 (scDeepening) — the mill's `T m` has
unbounded depth, so if scDeepening's depth notion matches, C10 resolves POSITIVE off
the shelf; (c) the BRANCH phase: probe whether branch points reconverge (local
confluence statistics) — if corridors are rigid and branches reconverge, the whole
space may be tamer than the frontier assumed.

### Stage 250: THE CLIMBER NEVER DEEPENS — `sc_mt5T_flat`, and C10 narrows

The C10-via-towers lead resolved NEGATIVE, and the negative is a theorem: the mill's
towers are `(C C)(C ·)`-nests, not numerals (`C^n S`), and a register-shape calculus
over the closed-form reachable set shows `scMaxReg u ≤ 1` for every state the climber
ever reaches (`sc_mt5T_flat`; corollary `sc_mt5T_not_deepening`). The corridor
trichotomy is complete and pinned: the climber is size-UNBOUNDED (`sc_corridor_
unbounded`), dynamically RIGID (`sc_mt5T_no_nf`, `sc_mt5T_reach_iff`), and numerically
FLAT (`sc_mt5T_flat`). What this teaches about C10: corridor engines of the mill
species cannot deepen — their growth lives in layer-nesting, and layers are not
registers. A C10 witness, if it exists, must either be a corridor of a genuinely
different species (the +4 family's C-CHAIN counters are structurally closer to
numerals — `C^k(base)` differs from `C^k S` only in its base — but their chains bottom
out at compounds, so they too read `scIsReg = none` at every wrap) or live in the
BRANCH phase. C10 leans harder false; the sharpest attack now: prove flatness for
EVERY corridor species (C13 would industrialize this), leaving only BRANCH terms as
candidate deepeners.

### Stage 252: the BRANCH phase decomposes — confluence plus an 88% norm

Two facts reshape the third phase. First, from the shelf: {S,C} is orthogonal and the
repo already holds full confluence (SCConfluence.lean: parallel reduction, triangle,
diamond, strip) — so branch points always reconverge and BRANCH is not about
divergence of ARMS but about termination. Second, the probe: of 600 n=10 BRANCH terms,
**88.2% leftmost-normalize within 1000 fires, 10.5% grow past 2500 leaves (divergent
growers — the C13 suspicion: embedded G-machines), 1.3% linger small.** The
decidability picture now factors as: NF phase (67%) + normalizing BRANCH (~29% of all
terms) decidable by normalization-and-compare under confluence; corridors (0.15%)
decidable if C13; the residue — divergent-growing BRANCH (~3.5% of all terms) — is
where any undecidability must hide, and where the corridor pipeline (find the engine,
pin the family) is the obvious siege engine. C10's last refuge shrinks to the same
residue.

### Stage 253: the residue is NOT corridors — the S-storm regime

The C13-collapse hope for the divergent residue is dead, and the negative is sharp:
forty n=10 divergent growers, marched with a size cap — median forced-fraction 0.00
over their late fires, zero fully-forced tails, 31/40 blowing past 12,000 leaves
within 500 fires. The residue is massively BRANCHING exponential growth (S-duplication
storms), not corridors in disguise. Consequences: (a) C13's scope is clarified, not
refuted — it governs forced terms, and the storms are its complement; (b) the
decidability question's hard core is now named: the S-storm regime — confluent,
exponentially growing, maximally branchy (~3.5% of terms at n=10); (c) C12's role
sharpens — the crash screens measured single marches, but taming the storms needs the
ALL-PATHS excess bound: does ANY reduction path from a storm ever dip below the
linear-excess floor? The mountain machinery (paths must pass peaks) meets its real
test here. The space now has THREE dynamic regimes: normalizers (fast, ~96% overall),
corridors (rigid, decidable-by-pipeline), storms (branchy, open) — and the program's
central question lives entirely in the third.

### Stage 254: storm anatomy — the drop law, and C14

The storms are explosive but SHALLOW: across 150 random walks over 25 n=10 storms
(fuel 600, size cap 12k), the maximum path drop was 23 leaves and the median 5 —
against corridor drops of 200+ — while late branching width runs to hundreds of
redexes per state (median 167, max 444). Every choice in a storm goes up; the
regime's danger is width, not depth.

**C14 (THE STORM FLOOR), registered**: in the storm regime, path drops are bounded —
every reduction path from a storm term of size n has excess bounded by a slowly
growing g(n) (the data suggests g(10) ≲ 25). C14 is a decidability mechanism: if no
path from t ever dips more than D below its running peak, then deciding t →* u needs
only the finite state space of size ≤ |u| + D. The full decomposition of the central
question is now: normalizers (decide by normalization + confluence), corridors
(decide by the 245–248 pipeline, industrialized by C13), storms (decide by C14's
floor + bounded search). C12 remains the cross-regime linear form; C14 is its
storm-local, all-paths sharpening — and the all-paths quantifier is exactly what the
crash screens (leftmost-only) could not see. Verification pressure should go to
adversarial path search: can a C-heavy pocket inside a storm be steered into a deep
dig? 150 random walks say no; a targeted search is the next falsification attempt.

### Stage 255: THE LINE — `sc_mt5T_line`

Any two states reachable from the climber are comparable under reduction: the
reachable set is one infinite road, totally ordered. This is forcedness stated in its
purest order-theoretic form, and it makes every must-pass claim about the corridor a
one-liner: the peak at generation `j` and any later state are both on the road, so
whatever reaches past the peak went through it — there is nowhere else to go. Beside
`sc_mt5T_no_nf` (the road never ends), `sc_mt5T_reach_iff` (the road in closed form),
`scMt5TReach_decidable` (the road is searchable), and `sc_mt5T_flat` (the road never
deepens), the corridor's portrait is complete. Contrast is now the program's sharpest
image: a corridor is an infinite LINE; a storm is an infinite TREE that hardly ever
descends; and the calculus is confluent, so even the tree's branches all lead to the
same places.

### Stage 256: the adversary cannot dig — C14 fortified

The falsification attempt failed convincingly. Beam search steering always toward the
smallest successors (beam 10, 100 steps, sampled width 25) from storm peaks of
700–1500 leaves achieved digs of at most 26 leaves, median 6 — about two percent of
peak size, and no deeper than random walks found. The storm floor is not an artifact
of path choice: descent in a storm is structurally unavailable, not merely unlikely.
C14's mechanism firms up: S-duplication puts copies of every C-redex's future into
multiple positions, so firing a C (the only shrinking move) somewhere is always
outweighed by the S-material it leaves behind. A proof shape suggests itself — a
weighted size measure in which every storm-regime step is non-decreasing (the cargo
law's machinery, aimed at weights instead of counts). That is C14's formal target.
Must-pass note: the planned all-paths mountain theorem is SUBSUMED — THE LINE plus
the closed form already give it (there is only one road, so every route to the ground
passes the peak by definition).

### Stage 257: THE SWAPMILL — species two, core laws

The +4-period champions' engine, decoded and pinned. The counter is a bare C-chain
`C^k B`; descent is rider ping-pong (`sc_swap`, `sc_swap2`, `sc_swap_run` — one fire
per layer, two per net pair, riders home on even chains); the turnover is three fires
through the driver `S ((C S) C) C`, and its output is the FIRST mill's own driving
pattern `T·(C T)` plus the junk seed `C (C T)` (`sc_swap_turnover`). Two structural
surprises worth their weight: (a) both species run on the same `x·(C x)` self-
application pattern — the "mill" may be one phenomenon with many layer grammars, which
is exactly what C13 needs; (b) the driver lives inside the chain's ten-leaf base — the
engine carries its own blueprint, which is how the turnover can regrow the tower. Cost
ledger: species one pays 6 fires per 3-leaf layer; the swapmill pays 2 per 1 — the
leanest G-machine seen, and a hint that the G-machine space has a nontrivial
efficiency frontier (what is the cheapest possible eternal growth in {S,C}?).

### Stage 258: the swapmill cycle — regrowth is free

`sc_swap_cycle` composes turnover and descent parametrically in both the layer count
and the base: `3 + 2j` fires from the driver over `C^{2j} B` to `B·(C T)·(C (C T))` —
and `C T` is literally the next tower. Species two's regrowth mechanism is thereby
explained exactly: the turnover's junk seed `C (C T)` pays the growth, the descent
never touches the base, and the tower gains its layer by BEING WRAPPED, not by being
rebuilt. (`sc_swap_reseed` then shows the concrete base handing its riders forward in
two fires, exposing the 8-leaf junk block the probes saw in every valley.) Contrast
with species one, where each descent layer costs six fires of active machinery: the
G-machine efficiency frontier now has two data points, 6-fires/3-leaves and
2-fires/1-leaf, and the swapmill's trick — growth by wrapping — looks like the floor.
Methodology note for the placeholder rule: C-wrapped distinct tips LEAK in species-2
traces (the protocol peels C's); S-headed tips are the safe choice there.

### Stage 260: THE UNIT DROP LAW — the arithmetic beneath the storm floor

`sc_unit_drop`, the eighth wall: no {S,C} fire loses more than one leaf (S-fires
never shrink; C-fires drop exactly one). Total descent along any path is bounded by
its C-fire count. The companion probe closes the mechanism: late storm states hold a
median of NINE C-redexes (range 0–27) against S-stocks up to 77 — and the adversarial
dig maximum from Stage 256 was 26, matching the C-inventory almost exactly. The drop
budget IS the C-redex inventory. C14's formal target is now concrete: show that in
the storm regime the standing C-redex stock (plus whatever a descent exposes) stays
bounded — a potential-function argument over redex counts, with sc_unit_drop as its
per-step ledger. Between the unit drop law and the C-inventory, the storm floor has
gone from an empirical surprise to a mechanism with named parts.

### Stage 261: the descent speed limit, and the cold fragment

`sc_descent_speed` (the unit drop law, integrated): over `n` fires at most `n` leaves
are lost — the dual of the numeral speed limit, and a lower bound on the fire count of
any shrinking reduction. The probe behind it introduces THE COLD FRAGMENT — the
sub-relation of non-growing fires (C-fires, plus S-fires whose third argument is a
single leaf). Exact BFS over the cold fragment from storm states TERMINATES, fast:
cascades of at most 14 rounds, digs 0–13 with median 9 — the C-redex inventory again,
now as an exact computation rather than a correlation. The C14 proof shape that
emerges: any path's dig = cold moves it makes minus hot gains it suffers; cold supply
is consumed 1:1 and only hot fires (each costing ≥ +1) mint new cold moves — so no
schedule profits. What remains for a proof is the minting rate: bound how many cold
moves one hot fire can create (S duplicates x, so ≤ the C-redexes inside x plus one
boundary effect — a countable, local quantity). That is wall-shaped, and it is the
next formal target.

### Stage 262: THE COLD LAW — `sc_cold_law`, the ninth wall

C-fires never mint C-redexes: the inventory `scCInv` is non-increasing across every
C-fragment step. The proof's engine is a three-way shape ledger — atom `C`, C-headed
one-app, C-headed two-spine are mutually exclusive, and a C-fire converts the redex
it consumes into AT MOST one of these shapes one level up — so the invariant
`Cinv + isC3` never rises. With the unit drop law this gives the storm floor's cold
half: a C-only cascade from `t` consumes a non-increasing inventory while shrinking,
which is exactly why the exact cold-fragment BFS terminates in ≤ 14 rounds. C14's
remaining formal debt is now ONE lemma: the hot minting bound (an S-fire increases
`scCInv` by at most `scCInv x + 2`, x its duplicated argument) — measured, mechanism
understood (duplicated content + two boundary nodes), wall-shaped. The minting probe
also suggests the endgame inequality: hot fires pay ≥ +1 size for ≤ Cinv(x)+2 minted
drops, and Cinv(x) < |x|, so no reduction schedule can convert growth into unbounded
descent faster than linearly — C12's linear-excess law, derived rather than observed.

### Stage 263: THE MINTING LAW — `sc_minting_law`, the tenth wall

Across ANY fire, `scCInv + scIsC3` grows by at most the leaf growth plus two. The
S-fire's mint is dominated by its own duplication (`scCInv_succ_le_leaf`: inventory
sits strictly below leaf count — every redex owns a distinct application node), the
C-fire's is paid by the shape it destroys, and congruence rides on the cold law's two
facts, now proved for the full relation. **C14's per-step ledger is closed**: descent
comes only from C-fires (unit drop law), C-fires consume inventory without minting
(cold law), and inventory is minted only by growth, at a bounded exchange rate
(minting law). What separates this from a C14 PROOF is one integration step: summing
the ledger along an arbitrary path still lets inventory-purchased drops accumulate
linearly in total growth — the observed floor (digs ≈ initial inventory, ~2% of peak)
is TIGHTER than the walls yet imply. Either a sharper exchange-rate (the +2 boundary
mints seem almost never realized: median hot mint was 0) or a locality argument
(minted redexes sit inside the duplicated copy, where firing them cannot undo the
duplication that paid for them) is the remaining gap. That locality observation — the
mint is in the copy — is registered as the C14 attack vector.

### Stage 265: the mint is dig-inert — locality confirmed

The C14 attack vector, measured: across 96 hot fires in storm walks, the achievable
cold descent (`cold-dig`, computed exactly by BFS before and after each fire) rises
by MEDIAN ZERO — p90 two, maximum six — even though hot fires duplicate whole
subtrees of inventory. The minted redexes are nearly dig-inert: they sit inside the
duplicated copy where firing them shrinks the copy but cannot undo the duplication
that paid for it. Combined with the per-fire cost of ≥ +1 leaf, the exchange rate is
ruinous for any digging schedule: pay ≥ 1 up, receive ~0 (at most 6) of future down.
THE FLOOR THEOREM's empirical form: dig(t) ≤ cold-dig(t) + small·(hot fires), with
cold-dig(t) ≤ a few × scCInv(t). The formal version needs a copy-tracking argument
(where a redex lives relative to the duplication boundary) — registered as the C14
endgame, alongside the cheap integrated corollary of the minting law (path version,
next). C12 note: this locality is exactly why observed excess is linear with a SMALL
constant, not merely linear.

### Stage 266: the integrated minting law

`sc_minting_run`: over `n` fires, `Cinv + isC3` grows by at most the net leaf growth
plus `2n` — the tenth wall, summed along arbitrary paths. The per-path ledger is now
formal end to end: `sc_descent_speed` caps how fast leaves can fall; `sc_minting_run`
caps how fast the currency that pays for falling can be minted. The gap between these
walls and the observed floor (digs ≈ initial inventory) is the copy-tracking locality
argument, C14's endgame, next-arc scale.

### Stage 267: THE RIDDEN REVOLUTION — the swapmill's biography in one law

`sc_swap_revolution`: under ANY rider stack, `4j + 9` fires take the driver over an
even tower to the driver over the tower-plus-two, emitting the junk pair `(C C, J₁)`
in front of an untouched stack. The decomposition (cycle → reseed → trigger → second
descent → reseed → REBIRTH) exposed the engine's secret: the junk block
`J₁ = (C driver)(C C)` is a PARKED COPY OF THE DRIVER, and the rebirth fire unparks
it while the twice-wrapped old tower `C (C T)` becomes the new tower. Growth by
wrapping, rebirth by unparking, junk as self-blueprint — species two is not just
leaner than the mill, it is more elegant: the machine IS its own waste product. For
C13 this is the strongest structural evidence yet: both species' junk carries the
driver pattern, which suggests the general G-machine form is "driver + tower +
self-seeding junk," a shape one could plausibly ENUMERATE. The trichotomy pipeline
(forced → family → no-NF → decider) now has everything it needs at the swapmill's
core level; the remaining work is the anchor from scChamp170 and the forced/family
assembly — mill-1's Stages 242–248, replayed on species two.

### Stage 268: THE SWAPMILL IS ETERNAL — `sc_swap_eternal`, `sc_swap_unbounded`

The second engine's eternity, pinned: every revolution count is realized from any
tower height under any rider stack, and the fifteen-leaf pure seed has an unbounded
reachable set. Species comparison, now fully formal on both sides: the mill grows 3
leaves per layer at 6 fires each from a 12-leaf wild seed; the swapmill grows 2
leaves per revolution of `4j+9` fires from a 15-leaf pure seed whose junk is its own
driver. C13's evidence is now two complete engine cores. Remaining for the second
trichotomy: the forced version of the revolution (spine-3 argument — every swapmill
state is left-deep, same as the mill's), the chain family, and the champion anchor.

### Stage 269: THE FORCED SWAPMILL — the phases admit no alternatives

Every phase of the ridden revolution is now SCForced: the ping-pong run at every
layer (`scSwapRun_forced` — the alternating-rider chain with its last/ne plumbing),
and the four concrete phases each by one simp. Axiom footprint dropped to bare
[propext] for the phase lemmas. What remains for the second trichotomy is pure
assembly against generic theorems proved once at 244–248: compose the forced phases
into the forced revolution (SCForced_append × getLastD bookkeeping), define the
family, and instantiate family-membership, no-normal-form, and the bounded-scan
decider. Species two will then match species one theorem for theorem — C13's
strongest form of evidence short of the classification itself.

### Stage 270: THE FORCED REVOLUTION — `sc_swap_rev_forced`

All `4j + 9` fires of the swapmill's revolution are forced, composed from the five
phase chains with their handoffs. The remaining assembly for the second trichotomy is
now exactly what Stages 245–248 did for the mill: chain family (revolutions with
riders), the generic no-NF principle, family membership, size floor, bounded-scan
decider. Species two's laws needed no new ideas at any point past the probe — C13's
"one phenomenon, many grammars" reading strengthens with every reused lemma.

### Stage 271: THE SWAPMILL NEVER RESTS — the second corridor, exactly

Species two's portrait, completed to match species one theorem for theorem:
`sc_swapseed_no_nf` (no reachable normal form) and `sc_swapseed_reach_iff` (the
reachable set in closed form — one road). The entire 245+247 pipeline instantiated
verbatim: same generic principle, same membership theorem, same spine-3 invariant,
same rider machinery. What took nine stages for the mill took five for the swapmill
(257, 258, 267, 269–271), zero of them requiring a new idea — the strongest possible
demonstration that C13 is a CLASSIFICATION PROGRAM: find the engine, name the phases,
run the pipeline. Remaining for full parity: THE LINE, flatness, and the bounded-scan
decider for the seed (all mechanical), plus the champion anchor connecting scChamp170
to the pure engine. The G-machine picture after two species: driver + tower + junk
that is a parked copy of the driver — a shape begging to be enumerated.

### Stage 272: THE LINE, GENERIC

Total order is not a fact about the mill — it is a property of forced chain families,
and now a generic theorem (`sc_forced_family_line`). The swapmill's line came as a
one-line instance. The generic pipeline now contains: forcedness transport (riders,
carriers, stacks), family membership, no-normal-form, total order — every structural
theorem the first trichotomy needed, engine-independent. The per-engine residue is
exactly: the phase laws, the size ledger, and the decider's bounded scan.

### Stage 273: the second decider — parity achieved

`scSwapReach_decidable`: reachability from the swapmill seed, certified. Species two
now matches species one on every structural theorem: eternal, no normal form, closed-
form reachable set, total order, decidable reachability. The corridor program's
central claim — that corridors are DECIDABLE TERRITORY — now has two independent,
fully-machine-checked instances built from one generic pipeline. The remaining
species-specific item is the champion anchor (scChamp170 → the pure engine), and the
remaining structural item for the whole program is the storm floor (C14's copy-
tracking lemma). Then: assembly.

### Stage 274: THE CHAMPION NEVER RESTS — the anchor lands

`sc_champ170_no_nf`: the census's fifth drop-champion (a wild twelve-leaf term) has
no reachable normal form — anchored into the swapmill family in twenty-two forced
fires, then carried forever by the stack-generalized family (`scSwapFam` over any
inert base stack, a strictly more reusable form than the mill's hardcoded one). The
program now has TWO wild census terms with complete non-normalization proofs, built
from two engine species and one shared pipeline. C13's next probe target: the
remaining four n=12 champions (d211, d209, d206, d205) — species one, species two,
or a third grammar? The +6-period trio should be mills; d205's mixed signature is
the interesting one.

### Stage 275: the species census — grammars multiply, motifs repeat

Typing the five remaining n=12 champions against both pinned engines: NONE match
exactly — but their internals decompose into the SAME two motifs. d159 runs the
swap-driver `S ((C S) C) ·` with a richer layer grammar (`(C (C C))(C ·)` wraps) and
junk blocks that are whole tower snapshots — its stack is a staircase of shrinking
copies, a tape that records the engine's history. d211 is mill-family: its 249-leaf
core is woven from `scMillK` material. C13's refined picture: the G-machine SPACE is
generated by a small set of driver/layer motifs composed in different ways — species
are points in a grammar lattice, not isolated inventions. The classification program
should enumerate motif compositions, not machines.

### Stage 276: the floor probe — the inventory IS the dig, except when it's double

The sharpest C14 measurement yet: pairing each storm state's C-redex inventory with
its adversarially-achievable dig, TWELVE of fifteen match EXACTLY (margin zero) — the
inventory is not merely a bound but the realized value. The three exceptions (margins
−1, +5, +14) refine the law: hot fires can duplicate C-rich subterms and spend the
copies, roughly doubling the achievable dig in the worst observed case. The walls
explain the exchange precisely: each duplication of `x` costs `|x|−1 ≥ Cinv(x)`
leaves, so re-spent inventory is PRE-PAID — net descent below start ≤
`Cinv(t) + 2·(hot fires)`, where the `+2` is the boundary-mint allowance of the
minting law. C14's endgame is now exactly ONE sharpening: show the boundary mints
(measured median zero, max two) cannot be harvested indefinitely — either they are
S-guarded (the minted redex sits under an S that must fire hot to expose it, re-paying
the toll) or a κ-multiplicative floor (`dig ≤ 2·Cinv + c`) suffices for the bounded
search and can be proved by charging each re-spend to its duplication. The
decidability consequence is unchanged either way: peaks on any path to `u` stay below
`|u| + κ·Cinv + c`, and the state space under that bound is finite.

### Stage 277: the κ-floor falsified — duplication compounds

The falsification sweep worked as designed, against us: at n=12, digs of 48 against
inventory 11 (≈4.4×) and 25 against 6 (≈4.2×) kill both the additive and the
constant-multiplicative floors. The mechanism is compounding: a hot fire duplicates a
C-rich subterm, a second hot fire duplicates the copy, and each generation of copies
is spendable — dig grows like inventory times duplication DEPTH, not inventory times
a constant. **C14 is hereby restated (v2)**: the achievable dig from `t` is bounded
by a depth-weighted inventory — `Φ(t) = Σ over C-redexes of 2^(S-argument nesting)`
or similar — OR, more conservatively, the program should retreat to C12's original
bounded-intermediates form (peaks on any path from `t` to `u` bounded by a computable
`f(|t|,|u|)`), which the crash screens support with linear f and which suffices for
decidability by finite search. Perspective: even the worst observed dig is ~5% of
state size — the storm floor is real as a PHENOMENON; what fell is only the simplest
formula for it. The walls (unit drop, cold, minting) all survive untouched; they were
never strong enough to imply the constant floor, which is exactly why the probe could
falsify it without contradicting anything pinned.

### Stage 278: Φ falls too — and C12 becomes the single named gap

The depth-weighted potential died on the same state as the κ-floor: the fatal
duplications come from S-redexes that only COMPLETE later (an S waiting for its third
argument), invisible to any static count over the current term. This is not a defeat
so much as a clarification — the static-potential program was always a bid to prove
C12 locally, and its failure modes now map exactly onto why C12 is genuinely global.
Formal state of the endgame, now pinned: `scLinearExcess` (C12 as a Prop: some affine
endpoint-size bound covers some path between any reachable pair) and `sc_c12_decides`
(C12 ⟹ reachability decidable, via Stage 132's backbone). Everything the program has
measured supports C12 with small constants: crash screens (no drop past 211 at two
sizes), corridor ledgers (exact linear excess), storm digs (~5% of size). The
program's central question is, formally and precisely, C12's truth.

### Stage 279: the C12 landscape — a flat bulk with rare, affine mountains

Direct measurement of the quantity C12 bounds: for random starts at n=8–10, the
minimal path-peak needed to reach each target (iterative-deepening capped BFS over
548 reachable pairs) has MEDIAN EXCESS ZERO — most reachability facts need no climb
at all — and maximum 4. The mountains (f(8,8) ≥ 31, Stage 132's exhaustive minimax)
are rare tail objects invisible to sampling; the tail evidence lives in the crash
screens, which measured exactly the deep-drop terms and found excess bounded by
roughly 3|t| at both n=10 (exhaustive over corridors) and n=12. Synthesis: the C12
landscape is a flat plain with sparse mountains of observed-affine height, and every
mountain so far is an ENGINE (corridor structure — which the pipeline decides
independently). The refined attack: prove C12 restricted to the tame bulk (where the
walls plus normalization should give small bounds), and handle the mountainous tail
by C13's classification — decidability would then assemble regime by regime without
ever needing a uniform static potential. The missing heavy compute: exhaustive
minimax at n=10 to pin f(10,10) (the 6→8 jump was 1→23; corridor theory predicts
~3n ≈ 30–40, explosive growth would predict ≫100 — a discriminating experiment).

### Stage 281: THE DRIVER LAW — the first family-level theorem

`sc_driver_law` (axiom-free): the swap-driver's three-fire turnover is parametric in
its third slot — `S ((C S) C) X T ⟶³ (T (X T)) (C (X T))` for ANY `X`. The swapmill
is `X = C`; d159 (decoded: heavier slot `C (C C)`, +4-leaf layers, snapshot junk
that carries the driver motif in its base, revolution periods +4) is `X = C (C C)`.
This is what C13's classification should look like at maturity: not per-species
pipelines but family-level laws with species as instances. The driver motif's
universal grammar: pick a slot X, pick a layer grammar for the tower, and the
turnover, the self-application pattern, and the junk-carries-the-blueprint property
all come along. The enumeration attack on C13 now has its first axis.

### Stage 282: the discriminating experiment — mountain height plateaus

The exhaustive n=10 minimax landed: over ALL 4,978,688 ten-leaf terms, the maximum
excess (minimal path-peak minus target size, ten-leaf targets) is **20** — BELOW the
n=8 value of 23. The witness is a tight little mountain: `S S C (S ((C C)(S S C))) C`
must climb to 30 leaves before collapsing to a pure-C ten-leaf residue, through a
reachable set of just 70 states. (Caveats, recorded: the sweep skipped terms whose
capped reachable sets exceeded 90k states and used a 12-quiet-caps early stop —
mountains hiding inside heavy storms or with very slow approaches would be missed.)
The diagonal f-ladder now reads: excess(6)=1, excess(8)=23, excess(10)=20 —
PLATEAUING, not exploding. Combined with the corridor ladder (excess growing at
~0.32·|target| along engine structure), everything remains consistent with an affine
`f(n,m) ≈ m + 3n + c`. C12 has now survived: exhaustive diagonals at three sizes, the
corridor ladders, two crash screens, and the storm-dig program. The conjecture is as
strongly supported as probes can make it; what remains is proof, and the proof's
known shape is regime-by-regime assembly (bulk-normalization + engine-classification
+ the affine tail).

### Stage 283: the species-3 descent, and the ideonomy pass — the C13 grid

`sc_l3_descent` (axiom-free): d159's layer strips in four fires with riders home —
no parity, unlike the swapmill's ping-pong. Species 3's core is now two laws deep
(family driver law + own descent law), confirming the classification's economy.

**Ideonomy pass (due).** The C13 grid as it stands: an engine = (driver slot X) ×
(layer grammar L) × (junk policy). Observed points: the swapmill (C, bare C-chain,
junk-is-parked-driver), the mill (its own driver family — mill-K deserves the same
family-level treatment as the swap-driver got), d159 (C (C C), L₃, junk-is-tower-
snapshot). Generated leads, ranked: (a) derive the MILL's laws from a family law the
way the swap family now works — if both driver motifs admit slot-parametric laws,
the enumeration is two axes shorter; (b) the SLOT-X REVOLUTION: how much of Stage
267's seven-phase composition is X-generic? The reseed and rebirth used B's
concrete shape — parametrize B over the layer grammar and the whole trichotomy may
become a functor over the grid; (c) junk policies seem binary (blueprint vs
snapshot) — is that forced by the no-erasure wall? A snapshot IS the only other
thing the machine has to emit; (d) the grid predicts UNSEEN species — enumerate
small (X, L) pairs, synthesize seeds, and check which run; a predicted-then-found
species would be C13's strongest possible evidence.

### Stage 284: THE METRONOME — predict, synthesize, find, pin

The C13 grid passed the strongest test a classification can face: PREDICTION. Seeds
synthesized for unseen grid points behaved exactly as the grid says — the heavier
slot `X = C (C C)` runs eternal with +8-fire periods; igniting slots (`C S`, `S C`)
branch out of the corridor phase — and the grid point `X = C C` yielded a genuine
DISCOVERY: a fixed-period oscillator. `sc_metro_law`: seventeen fires return the
nineteen-leaf core EXACTLY, one junk pair emitted — a fixed point modulo emission.
`sc_metro_eternal`: pumping forever under any riders. Both theorems are FULLY
AXIOM-FREE — the metronome's eternity is pure computation, no propext, no
Quot.sound. Taxonomically this is a new dynamic class: mills climb (growing periods),
the metronome pumps (constant period) — the corridor phase contains both clocks that
tick faster and clocks that tick steadily, and the grid found the steady one before
any census did. C13's classification now has: two driver families, three layer
grammars, two junk policies, two period regimes — and a demonstrated ability to
enumerate its own unknown corners.

### Stage 286: the metronome's trichotomy — three portraits, three regimes

The third complete portrait (no normal form, closed-form reachable set, certified
decider), first-try green, one block — for a machine that did not exist in any
census and was found by asking the grid what lives at `X = C C`. The pipeline's
maturity is now measurable in stage-counts: mill nine stages, swapmill five,
metronome ONE. Portraits by period regime: climbing (mill, swapmill) and pumping
(metronome) both fall to the same generic theorems, which is evidence that the
pipeline axis of C13 (every corridor engine yields family/no-NF/decider) is
regime-independent. The classification's remaining empirical frontier: the mill-K
driver family (four undecoded champions) and the grid sweep at scale.

### Stage 287: THE MILL FAMILY LAW — both motifs are families

`sc_millfam_law` (axiom-free): the mill's turnover is slot-parametric too — `K_z`
turns over with layer `z (C M)` for any `z`, and `scMillFamK (C C) = scMillK` by
`rfl`. The two driver motifs that account for every engine the census ever surfaced
are now BOTH one-law families. C13's mature form: the corridor phase is generated by
two slot-parametric cores (the swap driver and the mill core), each with its layer
grammar determined by its slot, each with junk that carries its own blueprint, each
yielding the full portrait by the generic pipeline. The enumeration of {S,C}'s
eternal machines has become a two-parameter family study — which is about as far
from "wild, unclassifiable behavior" as a rewriting system can get, and is exactly
the structural rigidity the decidability case rests on.

### Stage 288: the grid census — engines live exactly at pure-C slots

All twenty-two slots of at most three leaves, over both family cores, forty-four
synthesized seeds: SIX run eternal (swap: C, C C, C (C C); mill: C, C C, C (C C)),
every slot containing an S ignites into the branch phase, and the metronome
(swap × C C) is the ONLY pump in the entire grid. A new engine surfaced as a
by-product: the light mill (mill core × C slot, period +2 per revolution — leaner
than the original mill's +6). **C13 sub-conjecture (the purity law), registered**:
these families' eternal engines are exactly their pure-C slots — S in a slot always
eventually ignites. If the purity law holds, the engine space is indexed by binary
trees (Catalan-countable), each slot yielding its climber (or, at exactly one known
point, a pump), each engine decidable by the pipeline. The corridor phase would then
be, in the strongest sense, a CATALOG.

### Stage 289: the purity law falsified both ways — and the pump family opens

The 4-leaf sweep (160 seeds) broke the purity law in both directions, instructively.
Pure-C slots that BRANCH: exactly the left-heavy ones (`(C C)(C C)`, `((C (C C)) C)`,
`(((C C) C) C)`) — they are completable spines (a C-headed two-spine slot fires the
moment the protocol applies it: `scIsC3` again, now as an ignition criterion).
S-slots that RUN: several, including a +4 climber and a fast-grower — an S survives
if the protocol never feeds it a third argument (argument starvation). **Purity law
v2, registered**: slot compatibility is SHAPE-based — the slot must never complete a
redex in any position the protocol places it (applied to the tower: needs
`scIsC3 X = 0` and not an S-two-spine; as payload: needs its applications to stay
starved). And the discovery: TWO NEW PUMPS — swap × `C ((C C) C)` at period ~8 (twice
as fast as the metronome) and swap × `C (C (C C))` at period ~19. The pump class is a
FAMILY, not a point; fixed-period eternal machines populate the grid. Also: a new
heavy climber (mill × `C (C (C C))`, +10/revolution). The catalog grows, the
classifying criteria sharpen, and every new engine is pipeline-decidable on arrival.

### Stage 290: THE TENSTROKE — pumps are a pinnable class

`sc_ten_law` (axiom-free): the second fixed-period engine — a twenty-six-leaf core
returning exactly every TEN forced fires, emitting four riders per stroke. The
metronome method (locate the recurring core, verify the bare fixed point, emit
mechanically) transferred without modification: pumps are now a CLASS with a
production process, not curiosities. Taxonomy note: pump periods (10, 17, ~19) and
emission signatures (pairs vs quadruples) vary freely; what unifies them is the
fixed-point-modulo-emission shape — `StepsN p CORE (CORE · junk)` — which is also
the easiest possible input to the trichotomy pipeline. The corridor catalog now
holds: three fully-portraited engines, two family laws covering two driver motifs,
two pinned pumps, and a purity-v2 shape criterion under test.

### Stage 291: THE PUMP PRINCIPLE — the class closes

`sc_pump_eternal` ([propext] only): any core with a fixed-point-modulo-emission law
pumps forever — the tenstroke's eternity followed in one line, and every future pump
inherits it. The pump class is now methodologically CLOSED: grid prediction finds
them, core extraction + mechanical emission pins them, the principle makes them
eternal, and the metronome-style trichotomy (Stage 286's one-stage pattern) gives
each its full portrait on demand. Between the two family laws (climbers) and the
pump principle (pumps), the corridor phase's known dynamics are covered by exactly
THREE generic theorems — which is the shape C13 needed to be true in.

### Stage 292: CONSERVATION — the bulk may not need C12 at all

A structural realization with probe corroboration. {S,C} is NON-ERASING (C permutes,
S duplicates; no rule discards a subterm), and for non-erasing orthogonal systems the
classical conservation theorem gives WN = SN: a term with any path to normal form
has NO infinite paths. Probe: the greedy-grow strategy (always take the LARGEST
successor — the anti-normalizing adversary) terminated on 300 of 300 sampled
normalizers, longest run eighteen fires, peaks at most start+19. Consequences for
the assembly, restructured: (a) normalizing terms are strongly normalizing, hence
have FINITE reduction graphs, hence decidable reachability by exhaustive search — no
C12 needed for the 96%; (b) corridors are engines, decidable by pipeline (three
generic theorems); (c) C12's burden shrinks to reachability FROM the storm residue
only. **The conservation theorem for {S,C} is hereby the program's next major
formalization target** — the SCPar machinery in SCConfluence.lean (parallel
reduction, triangle, diamond) is exactly the classical toolbox for it, and its
payoff is the single largest piece of the decidability assembly.

### Stage 293: THE CLIMB PRINCIPLE — four theorems cover the corridor phase

`sc_climb_eternal`: the pump principle's growing twin — a graded fixed point modulo
emission climbs forever. The swapmill re-derives in one line. Final count for the
corridor phase's dynamics: TWO principles (pump, climb) over TWO family laws (swap
driver, mill core). Every eternal machine found or predicted — mill, swapmill,
metronome, tenstroke, d159, the light mill, the heavy climbers — is an instance of
four generic theorems. C13's mature statement is within sight: every corridor is a
climb-or-pump instance of a slot-parametric core family.

### Stage 294: the conservation arc opens — foundations and the route decision

SN founded (`SCSN` via accessibility; subterm laws axiom-free; SN ⟹ WN). **The route
decision, recorded.** Three candidate proofs of WN ⟹ SN were weighed: (a) full
residual/projection theory (Lévy–Huet; the classical orthogonal-systems route) —
most general, heaviest to formalize; (b) perpetual-strategy (an effective strategy F
with "t non-SN ⟹ F(t) non-SN"; conservation follows by running F on a WN term) —
medium weight, needs a perpetuality proof with duplication bookkeeping; (c) the
{S,C}-SPECIFIC route: prove SN by structural induction using the walls — the
conjecture-shaped kernel is a CRITICAL LEMMA: if `a`, `b`, and (for redex roots) the
contracted result are SN, then `app a b` is SN — i.e., root fires cannot manufacture
divergence from SN parts. In non-erasing {S,C} the S-fire's result `(f x)(g x)` is
built from SN parts whose interactions are again root fires of smaller standing —
suggesting an induction on a measure mixing `Acc` on parts with redex counts. Route
(c) is chosen FIRST (walls available, no new theory; fall back to (b) if the
critical lemma resists — 3-attempt rule applies).

### Stage 295: THE ROOT EXPANSION LEMMAS — conservation's heart, first-try green

`sc_sn_S_step` and `sc_sn_C_step`, axiom-free: SN of the contractum forces SN of the
redex. The route-(c) insight held exactly as designed — inner phases die inside SN
components, and any root fire lands on a reduct of the contractum. What remains for
WN ⟹ SN is the congruence expansion (`step a a'` with `SN (a'·b)` ⟹ `SN (a·b)`),
where the stepped component must be joined against arbitrary inner futures — the
strip lemma's job, and it is already pinned in SCConfluence. The conservation
theorem, which two stages ago was "the program's next major formalization target,"
is now one induction away.

### Stage 296: shape stability, and the conservation route sharpened by failure

`sc_steps_S2`/`sc_steps_C2` (axiom-free): two-spines are shape-stable componentwise.
And an honest accounting: pushing the expansion induction (`step t u → SN u → SN t`)
through the congruence cases exposed the classical regress — SN does not pull back
along joins, so "the contractum of a raced-ahead reduct is a reduct of what the
stepped side sees" gives SN in the WRONG direction. This is precisely why textbook
conservation goes through residual projection. The analysis bought two things: (a)
the route is now EXACTLY scoped — project an infinite path over the expansion step,
with stalls bounded by finite developments; and (b) a decisive simplification found
on the way: in {S,C}, the residuals of a SINGLE redex remain PAIRWISE DISJOINT
(descendants of one occurrence never nest — duplication makes siblings), so
contracting one residual never duplicates another, the residual count strictly
decreases, and FINITE DEVELOPMENTS IS TRIVIAL for the family the proof needs. The
remaining machinery is honest but elementary: positions, one-redex residual
tracking, and the single-step projection lemma. Next-arc scale, cleanly bounded.

### Stage 298: THE SN-CLASS DECIDER — every regime has its mechanism

`sc_sn_decide`: reachability from any strongly normalizing term is decidable, by
well-founded recursion over the successor lists. The assembly's formal state, in one
line each: BULK — decidable modulo conservation (WN ⟹ SN, one residual argument
out); CORRIDORS — decidable outright (three portraits, two family laws, two
principles, prediction-capable grid); STORMS — decidable modulo C12 (`sc_c12_decides`
pinned, evidence exhaustive at n≤10). Every regime now has its decidability
mechanism formally in place. The program's remaining mathematical content is exactly
two hypotheses: conservation (elementary, scoped, next arc) and C12-on-storms (hard,
affine-supported, the prize's true core).

### Stage 299: the finite-development kernel — derivations as data

The conservation proof's last structural need is a MEASURE of remaining development
work, and Props can't carry measures — so `SCParD` is `SCPar`'s Type-level twin,
with the FD weight `mu` (duplicating slots count double), the weightless identity,
step-derivations behind `Nonempty`, and the canonical complete-development
derivation `toDev`. The battle plan, recorded for the assembly: (1) the dichotomy —
a step aligned with a derivation strictly decreases `mu` (the aligned constructions
are written out in the Stage-299 planning notes: contracting a root S-redex converts
`1 + f + g + 2x` into `f + g + 2x`); an escaping step joins via the triangle at a
properly-advanced target; (2) `P(u) := every par-predecessor of every subterm of u
is SN`, by step-accessibility of `u` outer, dichotomy-measure inner, with the
subterm-jump closed by congruence-lifting the step to `u` itself; (3) `sc_sn_expand`
from P, then WN ⟹ SN by walking the witness backwards. Three lemmas, all scoped.

### Stage 300: THE PROJECTION METHOD — the residual-free route, founded

The conservation proof reorganized itself overnight into something far better than
the planned residual machinery. Fix an innermost redex σ (arguments normal): its
occurrences in ANY term are pairwise disjoint, nothing ever fires inside one, and it
never occurs in its own contractum (the S-case is structural, not size-based —
contracta can be larger). Collapse all occurrences with one recursive function
(`scProj`), count them with another (`scCount`). The per-step ledger (next stage):
any step either contracts an occurrence — the projection stalls and the count drops
by exactly one — or projects to at least one real step, with any freshly-assembled
occurrences paid for by the count. From the ledger: SN transfers back from the
projection (lexicographic on (Acc of the image, count)), and WN ⟹ SN falls by strong
induction on the witness length, since projecting a normalizing reduction shortens
it by at least the occurrence count. No positions, no residuals, no derivation
measures — counting and recursion. Stage 300 of the program; the round number
landed on the right stage.

### Stage 301: THE PROJECTION LEDGER — conservation's hardest lemma, done

`sc_proj_ledger`: every step, accounted against a fixed innermost redex — stalls
drop the count by one; real steps project to at least one image step with assembled
occurrences paid by the count. The S-fire's duplication is absorbed by the
inequality's slack (the doubled occurrences only strengthen the right side), and
freshly-assembled occurrences at contractum boundaries land in the image branch with
their own fire appended. Two lemmas remain for WN = SN: the SN-transfer (lexicographic
on the image's accessibility and the count) and the backward walk along a witness.

### Stage 302: CONSERVATION — WN = SN, and the bulk is decidable

The program's largest single theorem: `sc_wn_sn` — in {S,C}, a term with any path to
normal form has no infinite paths. Non-erasure, made formal at last, by the
projection method invented three stages ago: fix an innermost redex, collapse its
occurrences, account every step (stalls consume the count, real moves descend the
image, assembled occurrences pay their own way), and walk any witness backward. The
corollary the assembly wanted: `sc_wn_decide` — reachability from ANY weakly
normalizing term is decidable. The three-pillar map of the central question now
reads: PILLAR ONE (the normalizing bulk, ~96% of terms): **decidable, proved**.
PILLAR TWO (corridors): decidable, proved, classified (two family laws, two
principles, three portraits, prediction-capable grid). PILLAR THREE (storms):
decidable conditional on `scLinearExcess` (C12), the one remaining law, with
exhaustive evidence at every feasible size and a closed per-step ledger. One
conjecture stands between this program and the decidability of {S,C} reachability.
A methodological note for the record: the audit caught a Classical.choice leak
(omega discharging non-arithmetic goals classically) — the axiom discipline is not
ceremony; it found a real contamination the same hour it appeared.

### Stage 303: the phase boundary is absolute

`sc_storm_closed`: storms only reach storms — with conservation, the map's phase
boundary is a wall crossed in one direction only, and the open territory is exactly
storm-to-storm reachability. The frontier's sharpest formal statement, recorded:
the function f(n) := the maximum over reachable pairs of size ≤ n of the minimal
path-peak EXISTS (each pair's minimum is finite, pairs are finite) — C12's content
is precisely that f is COMPUTABLE, and any computable bound whatsoever (affine or
not) feeds the Stage-132 backbone. Equivalently: deciding SCWN itself is the open
question in another coat (a normalization bound for WN terms would decide WN; C12
would supply one). One question, many coats — all of them storm-shaped.

### Stage 305: the two curves — peaks stay flat, lengths explode

The session's discriminating data, exhaustively at n ≤ 8 (n = 9 lower bounds, full
resolution running): the MINIMAL-PEAK curve (what decidability needs) stays flat —
excess 1, 23, 20 at n = 6, 8, 10 — while the NORMALIZATION-LENGTH curve explodes:
max leftmost lengths 4, 15, 150, ≥ 284, with WN-path peak excesses 4, 34, 98, ≥ 182.
Reading: leftmost reductions take wild detours (the length curve is the busy-beaver
shadow of the calculus), but SOME path stays low — exactly C12's claim, and the two
curves' divergence is the cleanest evidence yet that the claim is about path CHOICE,
not path existence. Also this stage: `scSteps_to_proj` pins the projection tower
(t →* P t →* P² t …); the ideonomy's tower angle for proving C12 was probed in
planning and honestly demoted — creations re-enter through the same compounding door
that killed the static potentials. C12 remains the last conjecture, now with its
shape precisely mapped: a path-STEERING theorem (why can a wanderer always be
replaced by a low road?), not a path-existence bound.

### Stage 307: THE DEV TOWER IS COFINAL — and the double triangle

`sc_dev_cofinal` ([propext] only): every reachable term par-reaches some iterate of
the development tower — one computable rendezvous line per term. The scoped
eighty-line dev-monotonicity grind collapsed to a single line: `triangle (triangle
h)`. What this gives the C12 program: reachability t →* u now FACTORS — u rejoins
the tower at some level k, so deciding reachability reduces to (a) the tower's
geometry (computable per term: sizes of dev^k t) and (b) the rejoin distance (how
far u must reduce to hit the tower, and at what peak). The steering conjecture,
sharpened: the rejoin is cheap (the strip lemma bounds it by u's own par-distance
from t), so the remaining question localizes in the TOWER's profile — which for
storms grows monotonically (no C12 problem: deciding u ∈ tower-ancestry is a size-
bounded check against a growing line)... the subtlety is that u may rejoin AHEAD of
where it left. Next: formalize the rejoin bound via the strip lemma and test whether
tower-factored reachability is already a decision procedure for a subclass.

### Stage 309: the length curve goes vertical — 15,044 steps at nine leaves

The n=9 resolution sweep: 59 late normalizers hid beyond the fuel-300 cap, and the
true maximum leftmost normalization length at NINE leaves is **15,044 steps** (fuel
20,000, size cap 1,500; 14,898 persistent non-normalizers ≈ 2% of the 732k terms).
The two-curves picture is now four orders of magnitude wide: normalization LENGTH
runs 4, 15, 150, 15044 (n = 6..9) while minimal reachability PEAKS run 1, 23, 20
(n = 6, 8, 10). Consequences: (a) any decision procedure routed through
normalization-length bounds needs a function growing at busy-beaver-like empirical
rates — such L(n) exists (conservation makes every WN length finite) but its
computability is exactly the open question in yet another coat; (b) C12's
peak-bounded search is the only route whose bounding function looks TAME — the flat
peak curve is the program's most valuable empirical fact; (c) a nine-leaf term that
works for fifteen thousand steps before settling is a magnificent specimen — the
n=9 busy beaver of {S,C} — and deserves identification and a pinned certificate
next session (its identity is recoverable by re-running the sweep with logging).

### Stage 312: the monotone majority — most storm facts need no detour at all

The witness-shape probe: of 60 storm-to-storm reachable pairs (random walks,
n=10 sources), **34 admit witnesses whose peaks never exceed the target's own
size**, 10 more need one leaf of slack, 2 more need two — 77% within `|u| + 2`.
The remaining quarter need deeper detours (bounded by the C12 evidence, unknown
exactly here). Reading: the storm phase's reachability is MOSTLY monotone — paths
that only build — and the detour-needing minority is where C12's content
concentrates. Refined statement suggested by all curves together (corridor
ledgers, the flat diagonal, this probe): peaks ≤ |u| + g(|t|) with g flat-to-affine
— the excess lives on the SOURCE side, as transient machinery that gets built,
used, and dismantled (the mountains are engines; engines are transients).

### Stage 313: THE BEAVER'S CORRECTION — the diagonal plateau is dead

The n=9 busy beaver, fully profiled, and the correction it forces. The specimen:
`S C C (S ((C C) C)) (S S)` — nine leaves, 15,044 leftmost steps to a nine-leaf
normal form, leftmost peak 357, and a pure STORM throughout (15,029 of its steps
are branch-points, width up to 33 — not a corridor). Exhaustive capped BFS proves
its pair needs **minimal peak > 59: diagonal excess ≥ 51 at n=9**, versus 23 at
n=8. **Stage 282's "mountain height plateaus" is hereby RETRACTED**: the n=10
sweep's blow-up skips and early-stop heuristics evidently hid exactly the beaver-
class pairs; the honest diagonal is 1 (n=6), 23 (n=8), ≥ 51 (n=9), with n=10
unknown. What survives, corrected: the peak curve GROWS but remains four orders of
magnitude below the length curve (≥51 vs 15,044 at the same n); C12's affine form
is still compatible (the three points sit near ~6n) but is no longer
probe-favored over faster growth — the discriminating measurement is now the
beaver pair's EXACT minimal peak (known range (59, 357]; best-first search
exhausted 4M states below peak 200 without finding the target, so the true value
may sit high). The program's empirical center of gravity shifts: from "peaks are
flat" to "peaks grow slowly and path-choice is combinatorially deep" — C12 is
alive but harder than the plateau made it look.

### Stage 315: the micro-beavers, exact — and a second heuristic blind spot

Exact computations, no heuristics, and each one teaches. The n=7 beaver
(`S (S (S S)) S S S`, 15 steps) is a terminating GROWER: its normal form has 40
leaves and its exact minimal peak is 40 — zero excess over the target, perfectly
monotone. The n=8 beaver (`S S C (S (S S) S) C`) corrects the record twice: its
true length is **1,723 steps** (the earlier "150" was an artifact of the size-400
cap — second heuristic blind spot exposed this arc), and its EXACT minimal peak is
**61** against endpoint sizes (8, 22): excess 39. Corrected curves: lengths 4, 15,
1723, 15044 (n = 6..9); beaver-pair excesses (over max endpoint): 0, 39, > 50.
The excess function is genuinely growing and pair-class-sensitive; C12-affine
remains compatible (39–50 at n = 8–9 fits slopes ~5n) but the margin is thin, and
the n=9 exact value (hunt running) now discriminates sharply. Methodological law,
twice-bought this arc: EVERY capped sweep must report its truncation set — silent
caps manufacture plateaus.

### Stage 317: the hunt's verdict — the peak curve is steep

The background hunt exhausted its 30M-state budget: the n=9 beaver pair is
unreachable at cap 92 (28.1M states explored) — **minimal peak > 92, excess > 83**,
known range (92, 357]. The beaver-pair excess sequence now reads: ~0 (n=7), 39
exact (n=8), > 83 (n=9) — roughly DOUBLING per leaf, not affine. Honest restatement
of the frontier: **C12's affine form (`scLinearExcess` as literally stated) is now
probe-DISFAVORED**; what remains supported is the general computable-bound form
(any computable f feeds the Stage-132 backbone — `sc_decidable_of_bound` never
needed affinity), for which the evidence is existence-shaped rather than
growth-shaped. The two-curves gap narrows to two orders of magnitude (>83 vs
15,044) — real but no longer astronomical. The corrected empirical picture, three
sessions of falsification deep: normalization lengths explode super-exponentially;
minimal peaks grow fast (possibly exponentially); the decidability question rides
entirely on whether the peak function — which provably exists — is computable, and
no probe can settle computability. The program's empirical phase on this question
has likely reached its natural limit; what remains is mathematics.

### Stage 318: the reservoir falsified — minting is the engine of descents

The walls-side hope died on exact data: the n=9 beaver's peak holds THIRTY-THREE
C-redexes, yet its descent performs 11,543 drop-fires (n=8: inventory 10, drops
1,088). The standing inventory is two orders too small; the descent is funded by
CONTINUOUS RE-MINTING — roughly 300 interleaved S-fires duplicate C-rich subterms
whose heads are then burned, over and over. The C14-era reading inverts: the
minting law's "+2 boundary terms and duplication" — measured median-zero in random
storms — are the dominant mechanism in long descents. Consequence: no wall bounding
drops by standing inventory can exist; descents are genuine long computations
(structure converted to drips through a mint-burn cycle), and the beaver is a
nine-leaf term performing a fifteen-thousand-step computation. The universality
direction is now LIVE, not a sanity check.

### Stage 319: THE EMBEDDING AUDIT — universality, taken seriously at last

Stage 200-era walls said "no computer here"; the engines and the beaver force a
re-audit, ingredient by Minsky ingredient. WRITABLE COUNTERS: exist — the engine
towers (`C^k B`, `L^k K`) are written by turnovers, one layer per cycle. ZERO-TEST
DISPATCH: exists — descent from `C^{k+1} B` fires the chain's head; from `C^0 B`
fires B's own head; DIFFERENT redexes, DIFFERENT continuations (the swapmill's
reseed is literally an if-zero branch). LOOPING CONTROL: exists — the drivers.
CODE-AS-DATA: exists — junk-carries-the-blueprint (rebirth by unparking). This is
uncomfortably close to a two-counter machine skeleton, and the honest ledger says
so. THE IDENTIFIED OBSTRUCTIONS, in order of depth: (1) THE HALT-CONFIGURATION
PROBLEM: reachability is exact-term; no-erasure means consumed program-states pile
up as garbage riders whose exact shape encodes the run — so the target term u
cannot be computed from the machine without predicting the run, breaking the
undecidability reduction. Not airtight (C-fires do consume head-atoms; size is not
history), but no known encoding evades it. (2) CONFLUENCE: all branching converges,
so encoded computation must be deterministic-per-configuration — fine for Minsky,
but it means dispatch must be positional, not chosen. (3) The numeral walls
(numerals-are-sources) block only LITERAL `C^k S` counters — engine towers evade
them, so these walls do NOT obstruct. VERDICT: the program's lean survives on
obstruction (1) alone, and the next arc must resolve it one way or the other:
either prove THE HISTORY WALL (a formal statement that any reduction's target
determines its garbage — e.g., a conserved/monotone trace quantity making halt
configurations run-length-dependent), or find the encoding trick that launders
garbage into a computable target (e.g., machines whose garbage is
self-normalizing into a predictable shape — the metronome's uniform pairs show
PERIODIC garbage is predictable!!). The metronome observation cuts AGAINST the
obstruction: engines with regular emission have COMPUTABLE garbage. A Minsky
machine built from metronome-regular components might have predictable-enough
traces. The question is genuinely two-sided for the first time since Stage 253.

### Stage 320: THE PIVOT — the undecidability side acquires a full parts list

The deciding analysis, run to completion, and the ledger must say it plainly: every
ingredient of a two-counter machine embedding now has a demonstrated {S,C}
realization. (1) COUNTERS: engine towers, written by turnovers. (2) ZERO-TEST
DISPATCH: chain-head vs base-head firing (the reseed). (3) STATE-CHAINING: the
swapmill architecture is literally COUNTDOWN-THEN-CALL — its base `B_P = (C C)((C
P)(C C))` unparks an ARBITRARY payload P and hands it the tower; P can be another
driver. (4) READABLE MEMORY: the ping-pong descent engages its first riders every
cycle — junk is a tape, not just ash. (5) BURNABLE GARBAGE: the halt-configuration
obstruction (Stage 319's load-bearing hope) falls to the beaver itself, which burns
357 leaves to 9 — garbage can be whittled to small residue by routing heads into
fires, so a machine that ends by burning its trace can have a COMPUTABLE halt
configuration. What stands between the parts list and undecidability is
ENGINEERING: composing the gadgets so they do not interfere (confluence forces the
encoded machine to be reduction-faithful; the burn phase must not ignite early; the
dispatch must be exact). The program's lean is hereby suspended: the question is
genuinely open in both directions, and for the first time the UNDECIDABILITY
construction is the ranked next arc. If it succeeds: {S,C} reachability is
undecidable, universal computation lives in the storm phase, and C12 is false. If
it fails against a wall: that wall is the decidability proof's missing piece. Either
way, the program wins.

### Stage 321: THE COUNTDOWN-CALL LAW — universal components, pinned

`sc_call_law` and `sc_park_law` (both axiom-free): the swapmill's reseed and rebirth
were never about the swapmill — they are `scCall P` (base holding any payload P,
applies riders then leaves P) and its inverse (unpark any parked P). The machine
shop now has its first two universal parts, and `scSwapB = scCall scSwapJ1` exhibits
the swapmill as the SELF-referential instance (P = the driver's own parked copy).
The construction path forward: a program is a chain of parked payloads
`(C P₁)((C P₂)(…))`; the countdown consumes a tower, calls P₁, which either loops
(re-parks itself, climbing) or dispatches to P₂ (the zero-branch) — a two-instruction
control flow, realized. Next: THE STATE-SWITCH — a payload that calls DIFFERENT
successors depending on whether its tower is empty (the if-zero the whole embedding
needs), built from scCall + the descent's head-dispatch.

### Stage 322: THE ERASURE OBSTRUCTION — non-erasure blocks true if-zero

The keystone probe, and it cuts back toward decidability with a mechanism. Two facts:
(1) DISTINGUISHING is trivial — 984 small (z0,z1) pairs route to different normal
forms through a fixed context. (2) ERASING is impossible — over all contexts E ≤ 3
leaves, the minimum reachable size of `(E W)` for an inert blob W is exactly |W|+1:
a normal argument is NEVER shrunk. A true if-then-else must DISCARD the untaken
branch; {S,C} cannot discard, so every if-zero test leaves its untaken branch in the
term as garbage. Over an N-step machine run, branch-garbage ACCUMULATES — the halt
configuration encodes the entire branch history, exactly the Stage-319 obstruction,
now with a proof-shaped cause (non-erasure, the same property that gave conservation).

**THE COUNTERPOINT, held honestly:** the beaver burns 357→9, so garbage CAN shrink —
but only ACTIVE garbage (redexes firing their own heads away). Inert code (a parked
branch payload) cannot be burned from outside; it burns only if IGNITED (placed in a
spine position where an enclosing fire exposes its redexes). So the embedding question
sharpens to one point: **can dispatch route control to KA while IGNITING KB into a
self-burning cascade?** If yes → true (garbage-collecting) if-zero → undecidable. If
no → branch-garbage is inert → accumulates → halt-config encodes history → the
reduction is not history-independent → decidability lean RESTORED, now mechanistic.

**Registered: C15 (THE PERSISTENCE WALL)** — a normal subterm in argument position
has its leaf count as a lower bound on every reduct until it is IGNITED (moved to
spine position by an enclosing fire); and ignition requires an enclosing redex whose
own head-atom pays for it. Formalizing C15 makes "branch-garbage is inert unless
deliberately ignited" a theorem, and the embedding's fate turns on whether the
machine can afford the ignition tax on every branch. This is the sharpest the
frontier has ever been posed.

### Stage 323: the S-count delta law, and a correction to C15

Correction stage. The Stage-322 intuition ("erasable = C-only; active = needs S,
which is conserved and so blocks erasure") over-reached: **S-count is not conserved**
— the S-rule duplicates its third argument, so `countS` GROWS by `countS x − 1` per
S-fire (`sc_countS_S`, pinned). C-fires preserve it; S-fires on S-free arguments burn
one S (`sc_countS_burn`). So the erasure asymmetry the ignition probe found (C-chains
burn in head position, S-chains grow) is REAL empirically but is not witnessed by any
linear conserved quantity — duplication is a genuine S-source. C15 (the persistence
wall) is accordingly WEAKENED to a conjecture about ARGUMENT-position inertness only
(a normal subterm that never reaches head/spine position persists), which the
Stage-322 min-size data supports but which no longer implies an erasure obstruction
to embedding (branches CAN be ignited in head position). Net: the embedding question
is MORE open than Stage 322 suggested — the undecidability side lost its cleanest
obstruction. The honest frontier: build the if-zero-with-burn gadget and see whether
the burn tax (S-fires needed to erase a branch) can be paid within a bounded-size
schedule, or whether paying it re-grows the term (the duplication that burns S also
copies whatever the S was applied to). That self-defeating loop — burn requires
duplicate requires grow — is the undecidability side's next obstacle and the
decidability side's next hope.

### Stage 324: the burn-tax — erasability is an S-density property

The deciding probe, and it keeps the embedding door open. Feeding a branch blob three
atoms in head position: pure S-chains do NOT net-erase (min-size ≈ countS + 4 — the
S's fire but duplication regrows), while S/C-MIXED blobs DO net-erase to a CONSTANT
(size 5, independent of blob length for length ≥ 7). So garbage collection is
possible — but only for code of bounded S-density; high-S-density code is
burn-resistant. The embedding constraint is now quantitative: branch payloads must be
C-heavy enough to be collectable yet carry enough S to compute. Whether that window
is nonempty for a full instruction set is the open question, and no single probe will
close it.

**The equivalence, stated (the frontier's true shape).** These are the same question
in four coats: (i) {S,C} reachability is decidable; (ii) {S,C} weak normalization
(`SCWN`) is decidable; (iii) no Minsky machine embeds with halting = normalization;
(iv) no universal computation lives in the storm phase. (i)⟺(ii): reachability
decides WN (reach a normal form?) and — via `sc_wn_decide` — WN-with-witness decides
reachability; the gap is only the witness, which an embedding would make
halting-hard. The program has, in effect, REDUCED the Wolfram-adjacent question to
the decidability of weak normalization for {S,C} — a single, sharp, classical
property — and proved every OTHER phase decidable. That reduction is the program's
headline result, independent of which way WN-decidability finally goes.

### Stage 325: the reachability reduction — Stage 324's equivalence, corrected

Building the reduction as a theorem exposed Stage 324's overreach: a WN-decider
settles the bulk and the storm→WN direction but NOT storm→storm, so "four coats of
one question" was too strong. The corrected, pinned truth: `sc_reach_dec_of_either_wn`
— `Steps t u` is decidable whenever either endpoint weakly normalizes; the sole
undecided region is storm-to-storm. That is the program's precise deliverable, and
it is sharper than an equivalence: reachability is decided EVERYWHERE except one
explicitly-delimited phase, and the residual open question is the decidability of
reachability among non-normalizing terms — where the burn-tax data (Stage 324) says
garbage collection is possible but S-density-constrained, keeping both outcomes live.
The Wolfram-adjacent question is thereby reduced to a single, named, phase-local
problem, with everything around it proved.

### Stage 327: the length handle was already in hand — a duplication caught

A slice attempt that the file itself corrected: bounded-length reachability
(`∃ k ≤ n, StepsN k t u`) is decidable — but this was already pinned at Stage 121 as
`scReachWithin_decidable` (via the `scReachFrom` enumerator). The re-derivation was
reverted to keep the file free of redundant cruft. The recognition is the content:
the frontier has TWO decidable-given-a-computable-bound handles, both already
established — the PEAK bound (`sc_decidable_of_bound`, Stage 132, the backbone) and
the LENGTH bound (Stage 121). Storm reachability is decidable iff EITHER a computable
peak bound or a computable length bound exists; the two-curves data (Stage 305/313)
shows the length bound grows far faster (busy-beaver-like, ≥15,044 at n=9) than the
peak bound (≥83 at n=9), so the PEAK formulation remains the only tame-looking route
— exactly where the program already stood. No new slice; a confirmation that the
frontier's formal handles are complete and the open content is purely the existence
of a computable bound.

### Stage 328: the gadgets compose — the crux is history-encoding branch garbage

The construction probe, and it advances the undecidability side concretely. The
decrement-and-zero-test gadget works cleanly: a bare descent of a C-tower `C^k B` fed
two riders is FORCED (deterministic), settles in 2–3 fires with peak = size + 3
(bounded per-step garbage), and its terminal head atom DISTINGUISHES the counter's
zero-ness — `C` at k=0, `S` at k>0 — a usable if-zero. Combined with the swapmill
(increment, one uniform junk pair per revolution — O(1) per step) and the
countdown-call (procedure call, Stage 321), the machine-shop parts all exhibit
BOUNDED per-step garbage.

**The crux, now isolated to one property.** A run's total garbage is O(N) (linear —
the expected shape of a computation's tape), which is fine; undecidability breaks only
if the garbage is UN-COMPUTABLE from the final counters. Uniform garbage (swapmill
pairs, metronome pairs) carries only a count → computable → halt config computable →
would give undecidability. The sole obstruction is that an if-zero test leaves the
UNTAKEN BRANCH as garbage, and successive tests take different branches → NON-UNIFORM,
history-encoding garbage. **C16 (THE UNIFORM-GARBAGE CONJECTURE), registered:**
storm-to-storm reachability is decidable iff every {S,C}-realizable machine's garbage
is computable from its halting counters — equivalently, iff branch-garbage can always
be made uniform (or burned to canonical residue). The burn-tax data (324) says
low-S-density branches CAN be burned; whether a full instruction set fits in the
burnable-branch window is the last open question, and it is a CONSTRUCTION question —
resolvable only by building the machine or proving the window empty. The empirical
program has reached the point where the next step is a formal construction attempt or
a genuinely new theorem, not another probe.

### Stage 329: the complementarity — erasable code cannot compute

The construction sprint's decisive finding, and it swings the lean back toward
decidability with a mechanism. Concretely: a dispatch keeps BOTH branches (non-
erasure), and the untaken branch is collectable ONLY if S-free (C-chains burn in head
position; S-flags explode). Formally: `sc_sfree_SN` — S-free terms strongly normalize
in ≤ leafCount steps (every fire is a C-fire dropping one leaf). So pure C is
permutation, not computation. **C17 (THE COMPLEMENTARITY), registered:** no {S,C}
subterm is simultaneously (a) collectable-as-garbage-in-context and (b)
computationally nontrivial — erasability requires S-freeness, S-freeness forces
strong normalization. If C17 can be lifted from "a branch payload" to "the untaken
branch of an embedded machine's dispatch", it PROVES no universal machine embeds with
computable garbage: every S-bearing (computing) instruction dispatched-away-from
leaves un-collectable garbage, so halt configurations encode the S-bearing execution
trace, un-computably → the embedding's reduction fails → storm reachability decidable.
The gap between C17-for-payloads (proved) and C17-for-embeddings (needed) is the whole
remaining frontier: indirection tricks (S-heavy instructions referenced by S-free
pointers, dereferenced elsewhere) might route the S-material out of the garbage. So
the final question is sharp: **can {S,C} express computation through S-free
indirection?** — and the pinned SN of pure C says the indirection layer itself cannot
compute, only point. This is the strongest decidability argument the program has, one
lifting-theorem short of a proof.

### Stage 330: the S-erosion limit — the complementarity, quantified

The indirection probe confirmed the predicted answer: routing one entry of a table
with a C-selector leaves the non-selected S-heavy entries with their full S-count
(no indirection collects them). Quantified by `sc_countS_erosion`: over n fires at
most n S's erode, and each erosion requires an executed S-redex. Joined to
`sc_sfree_SN` (S-free code is SN/trivial), the picture is now a tight vise:
- To DISCARD an S-heavy branch you must erode its S's → you must RUN it (fire its
  S-redexes), at ≥ one fire per S.
- Running a branch is executing it — the opposite of discarding it — and if the
  branch is a storm, running it never terminates.
- So constant-cost if-then-else (take one branch, drop the other cheaply) is
  IMPOSSIBLE; every discarded branch must be run to completion, at its own
  (busy-beaver-unbounded) cost.

**The frontier, at its sharpest.** An embedded machine cannot have bounded per-step
cost: each dispatch either leaves the untaken branch as permanent S-garbage
(halt-config encodes the trace, un-computable → reduction fails → decidable) or runs
it to collect it (per-step cost unbounded, and divergent if any instruction is a
storm → machine ill-defined). Neither horn yields a clean undecidability reduction.
This is not yet a proof of decidability — a sufficiently clever encoding might thread
between the horns (WN-only instructions with amortized branch-running) — but every
concrete gadget and every pinned wall now points one way. The program's considered
lean, after taking the undecidability side as seriously as it could (Stages 319–330):
**{S,C} reachability is very likely decidable, and the obstruction to universality is
the erasability-computation complementarity** — a term cannot both be thrown away and
do work.

### Stage 332: the devil's advocate defeated — running branches costs a busy beaver

The last honest crack for undecidability: a WN-only machine that RUNS (rather than
parks) each discarded branch, collecting it by normalization. Measured: the worst-case
cost of collecting a discarded S-bearing WN instruction of size n is the BUSY-BEAVER
curve — 4, 15, 1723, 15044 leftmost fires at n = 6, 7, 8, 9 (peaks 10, 41, 203, 357).
So per-instruction collection cost is unbounded AND non-uniform (each instruction's
run length is its own busy-beaver value). Consequences:
- A machine that collects branches by running them has per-step cost that scales as a
  busy-beaver function of instruction complexity — no bounded (finite-control)
  schedule exists, so it is not a finite-state machine in any usable sense.
- The run lengths are non-uniform, so the accumulated timing still encodes which
  branch ran when — the history leaks back in through the collection cost itself.
Both horns of the vise are now closed against a clean undecidability reduction:
PARK the branch → permanent S-garbage encodes the trace; RUN the branch →
busy-beaver, non-uniform, unbounded per-step cost that also encodes the trace. No
{S,C} machine escapes the erasability-computation complementarity. The program's
lean is now firm: **{S,C} reachability is decidable; the calculus hosts no universal
machine; the obstruction is that a term cannot be both thrown away and made to
compute.** This remains a considered case, not a closed proof — the storm→storm
decidability theorem is the honest open problem — but every avenue the undecidability
investigation opened (319–332) has been closed by a pinned wall.

### Stage 333: the decidability case — an honest theorem-sketch for storm→storm

What a full proof of storm→storm decidability would need, and where the program's
pinned results sit against it. The one sufficient target is unchanged since Stage 132:
a COMPUTABLE intermediate bound `f` with `t →* u ⟹ StepsLe f(|t|,|u|) t u`
(`sc_decidable_of_bound`, pinned, closes everything). The complementarity arc reduces
the plausibility of the alternative (undecidability) to near zero but does NOT yet
build `f`. The honest decomposition, three lemmas, status marked:

  (L1) STORM STRUCTURE [OPEN]. Every storm's reachable set is "engine + bounded
       transient": eventually a forced corridor (climb/pump) modulo a bounded-size
       branching prefix. Supported by the census (all wild census terms are corridors
       or reach them) and the classification (two driver families, prediction grid);
       NOT proved in general — the genuine open core.
  (L2) NO HIDDEN COMPUTE [ESSENTIALLY PROVED, as a case]. A storm cannot compress
       unbounded reachability information into bounded terms, because erasing/
       rewriting S-material costs ≥ its count in executed fires (sc_countS_erosion,
       sc_burn_cost) and erasable code is trivial (sc_sfree_SN). Formal walls exist;
       lifting them to "reachable-set membership is size-bounded-checkable" is the
       remaining formal step.
  (L3) BOUND ASSEMBLY [MECHANICAL given L1+L2]. From engine-structure (L1) + no-hidden-
       compute (L2), the minimal path-peak for a reachable pair is bounded by a
       computable function of the endpoints (engine periods + transient sizes), feeding
       the Stage-132 backbone.

So the program stands at: L3 mechanical, L2 walled (case-strong), L1 the true open
problem — and L1 is exactly C13 (every corridor is a G-machine) generalized to storms.
The Wolfram-adjacent question is thereby reduced, with full verification of everything
around it, to ONE structural conjecture: the reachable set of any {S,C} term is an
engine-plus-bounded-transient. That is the program's final, honest frontier.

### Stage 334: bounded-orbit decidability — L1's first storm slice

`sc_bounded_orbit_decide`: a term whose entire orbit stays within a size cap has
decidable reachability, even if it branches and cycles forever. This is the first
concrete decidability result for a class that is neither the SN bulk nor the forced
corridors — a genuine (if degenerate) storm slice, and L1's engine-plus-bounded-
transient specialized to "the whole orbit is the transient." The decidability
frontier is now stratified: SN (proved) ⊂ bounded-orbit (proved, Stage 334) ⊂
eventually-corridor (the champion anchor, Stage 274) ⊂ ??? ⊂ all storms (L1, open).
The gap that remains open is exactly UNBOUNDED-orbit storms that are not corridors —
which, if the classification (C13-generalized) holds, do not exist: every unbounded
storm would be eventually-engine. So L1 = "every unbounded-orbit term is eventually a
climb/pump engine," and the proved slices bracket it from below.

### Stage 335: the eventually-corridor theorem — the bracket climbs

`sc_forced_prefix_decide` generalizes the champion anchor (Stage 274) to arbitrary
forced prefixes: any term that reduces along a forced (deterministic) chain to an exit
state with decidable reachability, itself has decidable reachability — reach(t) =
{prefix} ∪ reach(exit) (`sc_forced_prefix_reach`, from the forced-head lemma). Where
Stage 274 hard-coded scChamp170 → swapmill, this covers ALL forced-prefix-into-
decidable terms in one theorem. The proved decidability bracket now reads:
SN ⊂ bounded-orbit ⊂ forced-prefix-into-decidable ⊂ … ⊂ all reachability-pairs (L1).
Every wild census term the program ever found sits inside this bracket (each is forced
into an engine family). L1's open residue is precisely: BRANCHING storms with
unbounded orbit that never become forced — whose existence the classification (C13-
generalized) denies. The program has now PROVED decidability for every term-class it
has ever exhibited; the open problem is whether an un-exhibited class exists.

### Stage 336: the residue is real — a correction to Stage 335

An honest probe corrects an overclaim. Random sampling (n=9–11, 400 terms) classifies
as: 92% SN, ~7% BRANCHING-UNBOUNDED (grow AND keep branching forever), ~0.5% each
forced-grow and bounded. A verified residue specimen `S(SS)C((SS)(CS))SS` grows
10→7987 with branch-width median 735, branching throughout — a genuine term OUTSIDE
the proved bracket (not SN, not bounded-orbit, not eventually-forced). **Stage 335's
"every wild census term sits in the bracket" was true but misleading:** the census
CHAMPIONS were selected for being forced (corridors), so of course they're in the
bracket; RANDOM storms are overwhelmingly branching-unbounded and are NOT. So L1 as
stated ("every unbounded-orbit term is eventually a forced engine") is FALSE — these
storms branch forever while growing. Corrected picture:
- The proved decidability bracket (SN ⊂ bounded-orbit ⊂ forced-prefix) covers ~92%+
  plus the corridor sliver, but NOT the ~7% branching-unbounded storms.
- Those storms remain subject to the COMPLEMENTARITY (no universal machine: the
  erasure/erosion walls apply to every term) — so the no-computation CASE stands —
  but their reachability has NO proved decision procedure. They are the true, honest
  open core of storm→storm.
- L1 must be restated as the bare open problem: is reachability among branching-
  unbounded storms decidable? The classification does NOT reduce them to corridors;
  confluence makes their (tree-shaped, reconverging) reachable sets structured but not
  obviously finitely-describable. This is where the genuine difficulty lives, and the
  program should stop implying otherwise.

### Stage 338: ideonomy — the VAS placement, and a near-complete decider

An ideonomy pass over the one open problem (branching-storm reachability) produced its
sharpest reframing yet and a working two-sided procedure.

FIVE LENSES: (1) co-semidecidability — reachability is semi-decidable; decidability ⟺
non-reachability is too ⟺ computable SEPARATION CERTIFICATES exist; reframe L1 as "is
the wall-algebra COMPLETE?" (2) vector abstraction — every fire is an exact vector
update on (leaf, countS, #C-redex, #S-redex, spine); concrete reachability ⟹ abstract
VAS reachability, giving sound non-reachability certificates. (3) THE VAS PLACEMENT
[the capstone] — a Minsky machine = counters + zero-test (undecidable); remove the
zero-test → VAS (DECIDABLE, Mayr/Leroux); the complementarity PROVED {S,C} has no
clean zero-test, so the storm phase sits on the VAS side of the exact decidable/
undecidable line. This is WHY the complementarity should imply decidability. (4)
Kruskal/WQO — trees under homeomorphic embedding are WQO; potential finite description.
(5) bounded-width slice.

THE PROBE (Lens 2, concrete): feature-vector infeasibility as a non-reachability test.
On 249 random pairs — 89 truly reachable (forward search certifies), 156 of ~160
non-reachable pairs CORRECTLY certified non-reachable by feature-infeasibility, only 4
in the gap. **The two-sided procedure (forward search ∪ feature-certificate) resolves
98% of pairs.** The 4 unresolved are where the over-approximation is too coarse or the
depth budget too small — exactly the residue where genuine VAS-reachability (not the
cheap feature check) would be needed.

CONSEQUENCE. The decidability lean firms further and gains a classical anchor: {S,C}
reachability behaves like VAS reachability — decidable in principle, resolvable in
practice by invariants-plus-search — precisely because the complementarity bars the
zero-test that would make it Minsky-undecidable. **C18 (THE VAS CONJECTURE),
registered:** {S,C} reachability reduces to (is inter-decidable with) reachability in a
vector addition system, via the feature-vector abstraction refined to faithfulness;
if C18 holds, decidability follows from Leroux's theorem. This is the most promising
route to closing L1 the program has found, and it ties the whole undecidability
investigation (the complementarity) to a named classical decidability result.

### Stage 339: the first non-reachability certificates

From the ideonomy pass: `sc_sfree_not_reach` and `sc_cfree_not_reach` — an S-free
source cannot reach an S-bearing target, and dually for C — because atom-freeness is
preserved along reduction. These are the first pinned instances of the certificate
algebra (Lens 1): the provable, non-reachability half of the two-sided decider whose
practical form resolved 98% of random pairs. They are narrow (only atom-presence
separation), but they establish the shape: a preserved property yields a sound
non-reachability test. The completeness of this algebra — enough certificates to
separate EVERY non-reachable pair — is exactly L1/C18 restated in certificate form,
and the VAS placement (Stage 338) predicts the complete algebra is the VAS-feasibility
check (which the probe showed catches 156/160 non-reachable pairs — the atom-freeness
certificates are two coordinates of that vector test).

### Stage 340: the feature check is sound but not faithful — C18 refined

Closing the Stage-338 gap: the feature-feasible-but-unresolved pairs (13 collected)
remain unreached after 150k-state deep search — 0 turned out reachable-deeper. So
they are genuine over-approximation cases: the cheap 5-coordinate feature vector
(leaf, countS, #C-redex, #S-redex, spine) is SOUND as a non-reachability test (a
missing feature-vector always certifies correctly) but NOT FAITHFUL — some genuinely
non-reachable pairs pass the feature check inconclusively. Refinement of C18: the
naive feature abstraction is a proper over-approximation; faithfulness needs finer
certificates. The natural finer certificates are the program's own STRUCTURAL WALLS
(head-provenance, cargo, suffix, no-pair) — qualitative separations the quantitative
feature vector cannot see. So the certificate algebra is two-tiered: quantitative
(counts/features, catch most) + structural (walls, catch the qualitative residue).
C18 restated: the JOINT algebra (features + walls) is complete — every non-reachable
pair is separated by some quantitative or structural certificate. The 13 gap pairs
are the concrete test set for whether the pinned walls close the quantitative gap;
that is the next probe. Honest status: the two-sided decider is sound both ways and
resolves ~98% cheaply, but completeness (C18) is unproven and the naive features
alone are demonstrably insufficient.

### Stage 341: rich features close the gap empirically — but soundness is the catch

The 13 gap pairs: all confirmed non-reachable (400k-state search), and ALL 13
separated by a richer feature vector (base counts + max-depth + depth-2 subterm-
pattern multiset). So the two-sided HEURISTIC decider with rich features resolves
100% of the sample — no non-reachable pair evaded it. Strong empirical support for
C18's spirit (a finite feature battery separates every non-reachable pair).

THE CATCH, recorded honestly. Feature-set-membership is a SOUND non-reachability
certificate only if the feature is PRESERVED under reduction (an invariant); the only
preserved features are atom-freeness (countS=0, countC=0 — Stage 339). Rich features
(subterm patterns, counts) are NOT preserved — they change every fire — so "richfeats(u)
absent from the shallow reachable feature-set" is a HEURISTIC flag, not a proof (a
deeper reduct could realize it; and for growing storms the feature-set never
stabilizes, so bounded search can't saturate it). The 400k-search confirmation shows
the heuristic did not LIE on this sample, but it is not a certificate. So the honest
two-tier picture: (i) SOUND certificates = atom-freeness (proven) + structural walls
(proven) + genuine VAS-reachability of the update system (not the cheap set-
membership); (ii) HEURISTIC resolvers = rich-feature membership (empirically 100% but
unsound). C18 = the sound algebra is complete, and remains open; the rich-feature
success says the TARGET is plausibly separable, not that the current tools prove it.

### Stage 342: ideonomy II — the WSTS lead, and its precise obstruction

Second ideonomy pass, on the sharpened question (a SOUND storm-decidability route).
Four fresh lenses: (A) well-structured transition systems — decidable coverability by
backward analysis if reduction is embedding-monotone over a WQO (Kruskal); (B)
backward reachability (the convergent direction for growing storms); (C) regular-tree-
language reach-sets; (D) quotient by confluence. Lens A had the leverage and a
concrete probe.

THE PROBE: is {S,C} reduction embedding-monotone (a→b, c⊵a ⟹ c→*d, b⊴d)? Result:
gentle/congruence embeddings hold (128/128), but ADVERSARIAL inside-insertion FAILS
36/284 (~13%) — and every failure is a HEAD-SPINE insertion (inserting a node into the
active head turns a's redex into a different one, so b never re-appears). So {S,C} is
NOT a WSTS under naive Kruskal embedding: applicative reduction has a privileged head
position that homeomorphic embedding ignores.

THE LEAD, honestly qualified. The obstruction is localized and structural (head-spine
only), which points to a HEAD-PROTECTED order — an embedding that may lengthen argument
subtrees but not the head spine. Under such an order reduction might be monotone
(argument-insertions commute with head-redexes via the cargo/suffix walls), restoring
WSTS and giving decidable coverability. The open sub-questions: (i) is the head-
protected embedding still a WQO? (restricting an embedding can break well-quasi-
ordering); (ii) is reduction actually monotone under it? Both are genuine and
untested. C19 (THE WSTS CONJECTURE), registered: {S,C} reduction is a well-structured
transition system under a head-protected tree embedding, whence coverability
(reach-something-embedding-u) is decidable. This is a NEW sound-decidability route,
distinct from the VAS route (C18), and the two may combine (VAS is a WSTS).

### Stage 343: C19 refuted for the natural embedding family — the critical-boundary theme

The head-protected order resolves the WSTS question negatively. Fixing the head atom
AND arity recursively collapses the embedding to term ISOMORPHISM (useless as an
order), and terms of distinct arity are pairwise incomparable — an infinite antichain
(S, S·, S··, …), so any arity-protecting order is NOT a WQO. Combined with Stage 342
(head-FREE Kruskal embedding breaks monotonicity via head-spine insertion, ~13%), the
two WSTS requirements are INCOMPATIBLE for {S,C}: monotonicity demands protecting the
head/redex-site (fixing arity); a WQO demands free arity growth. No embedding in the
natural family is both. **C19 is refuted for the natural embedding family** — the WSTS
route does not close L1 directly (a cleverer non-embedding wqo is not excluded, but
none is in hand).

THE CRITICAL-BOUNDARY THEME (meta-finding across C16–C19). {S,C} reachability keeps
landing EXACTLY on the boundary of every decidability framework: it is VAS-LIKE but for
the head-position twist (C18); WSTS-LIKE but for the arity/monotonicity tension (C19);
Minsky-LIKE but for the erasure/complementarity bar (the whole undecidability arc).
Each framework's decidable and undecidable sides are separated by precisely the
property {S,C} sits on. This is not bad luck — it is the structural signature of a
system at the computational-complexity frontier, and it is likely WHY the decidability
question is genuinely hard rather than resolvable by importing one theorem. The honest
program-level statement: reachability is REDUCED to storm→storm with full verification
around it; storm→storm is a critical-boundary problem resisting VAS, WSTS, and
static-invariant attacks alike; the considered lean stays decidable (complementarity),
unproven.

### Stage 344: ideonomy III — the reachable image is SEMILINEAR (C18 re-strengthened)

The Gunkelian wide sweep's payoff (Lens 8). The reachable feature-image
{(leafCount, countS) : t →* u}, projected, is SEMILINEAR: for each leaf value the
reachable S-counts form a THIN band (0–8 wide) that drifts LINEARLY with leaf at a
FIXED slope and steps by a FIXED period. One storm's steady-state band is the exact
line countS = leaf (slope 1.000, width 0); others are thin fixed-slope periodic bands
— each a linear set, their union semilinear. This is the DEFINING signature of a VAS
reachability set (Leroux: VAS reach-sets are exactly the semilinear sets). After C19
(WSTS) was refuted, this RE-STRENGTHENS C18 (the VAS route) with the right kind of
positive evidence: on the semilinear axis {S,C} looks like it is on the DECIDABLE
side, not the boundary.

THE CONCRETE ROUTE THIS OPENS. If reach(t)'s feature-image is semilinear AND its
description is COMPUTABLE from t (the slope/period/offset extractable — the corridor
ledgers already give exactly such linear laws for engines), then feature-membership
becomes PRESBURGER-DECIDABLE — a SOUND non-reachability certificate (unlike the
heuristic set-membership of Stage 341), because Presburger membership is decidable and
the semilinear image is the true reachable projection, not a bounded-search
approximation. Combined with a finite exceptional prefix, this is a genuine sound
decision-procedure skeleton. C18 sharpened to C18': the map t ↦ (semilinear
description of reach(t)'s feature-image) is computable; whence storm reachability is
Presburger-decidable on the feature abstraction, and faithful if the feature set is
rich enough (the open faithfulness question from Stage 340–341). The ideonomy insistence
paid: the critical-boundary system looks decidable-side on the semilinear axis.

### Stage 345: the band is thin, linear, bounded-width across storms

Batch test of the semilinear signature (20 storms): the reachable (leaf, countS) image
is a thin band of BOUNDED transverse width (16/20 with max-width ≤ 12, all ≤ 20, NOT
growing with leaf) drifting at a well-defined PER-STORM slope (0.34–1.0, a near-
continuous spectrum of S-density growth rates across storms). Bounded width + fixed
slope per storm = the geometric signature of a linear set; the union over the storm's
structure is semilinear. This is a NECESSARY condition for VAS-reachability structure
and it holds robustly (caveats: 2D projection, bounded-search width may under-count,
4/20 thicker). The per-storm slope is an emergent invariant — the storm's asymptotic
S-per-leaf ratio — which is exactly the kind of quantity the corridor ledgers compute
in closed form for engines. So the computability question (C18') is sharpened to: is
this slope (and the band's period/offset/width) extractable from a bounded prefix of
t's orbit? — the next probe, and the hinge on which a SOUND Presburger decider turns.

### Stage 346: C18' ≡ L1 — semilinear-law-computability IS storm-stabilization

The prefix-extraction hinge: early-window slope predicts late-window slope in only
15/24 storms (median diff 0.042, max 0.260). The asymptotic band-slope is a genuine
invariant, but it is approached through a VARIABLE-LENGTH TRANSIENT — a fixed prefix
cannot reliably read it. So the semilinear law is not naively prefix-extractable;
extracting it requires ADAPTIVE convergence-detection (run until the band stabilizes),
and whether that convergence is guaranteed within a COMPUTABLE bound is exactly the
question of whether the storm settles into its engine/band structure — which is L1.

**THE UNIFICATION (the stage's real content).** C18' (the semilinear description of
reach(t)'s feature-image is computable) and L1 (every storm's reachable set is an
engine-plus-bounded-transient) are THE SAME PROBLEM: both are "every storm converges
to a computable (semilinear / engine) steady state within a computable bound." The
semilinearity work (344–345) did not bypass L1 — it gave L1 a precise QUANTITATIVE
FORM: the steady state is a thin linear band, and the open question is the computable-
boundedness of the transient before it. The program's open frontier is therefore ONE
problem, now sharply stated three equivalent ways: (reachability) is storm→storm
decidable; (structure) does every storm stabilize computably; (geometry) is the
reachable feature-image a computable semilinear set. All three are the same critical-
boundary question, and the transient-convergence bound is its irreducible core.

### Stage 347: the unbounded-jump obstruction — the bound must be global

The honest attempt on the convergence bound, following the when-stuck protocol. Two
natural local strategies, both refuted: (a) a size-based transient bound (Stage 346:
transients are variable, no size predicts them); (b) an inductive affine band
invariant `countS ≤ a·leaf+b` (an S-fire adds `countS(x)−1`, requiring
`countS(x) ≤ a|x|−a+1`, false whenever x is S-heavy). Their common cause, now a pinned
theorem: `sc_countS_jump_unbounded` — for every B, a single fire raises the S-count by
≥ B (duplicating an arbitrary argument). So NO per-step / inductive / local invariant
can confine the reachable band; its boundedness is a GLOBAL, emergent property of
reach(t), not a step-preserved one.

WHAT THIS TELLS THE PROOF. The convergence bound (≡ C18' ≡ L1) cannot be obtained by
the program's workhorse method — a monovariant or inductive invariant checked per
step. It requires a GLOBAL argument over whole reduction sequences. This is exactly
the character of VAS reachability (Leroux's proof is global — semilinear inductive
invariants over the whole run, not per-step), which re-affirms C18 as the RIGHT frame:
the missing theorem is a global semilinear-invariant argument, and the per-step walls
(the program's strength) are provably insufficient alone. The 3-attempt protocol
verdict: the convergence bound is not reachable by local means; the next real attempt
must import or build the global (VAS/Leroux-style) machinery — a genuine, large,
next-order undertaking beyond per-step probing.

### Stage 348: ideonomy IV — the coverability construction terminates (the global method lives)

The Gunkelian global-argument sweep's payoff (Lens 7). Embedding-subsumed forward
exploration — expand a term unless an ANCESTOR embeds into it, in which case accelerate
the growing loop — TERMINATES on all 8 tested storms, with TINY pruned trees (5–27
nodes, depth 4–7). This is Kruskal's tree theorem delivering: no infinite ancestor-
embedding chain exists, so the tree is finite by König. So the Karp–Miller / VAS-native
COVERABILITY CONSTRUCTION has its enabling property for {S,C} — a finite canonical
object representing the accelerated reachable structure. This is the first GLOBAL
method (Stage 347 proved local methods insufficient) that actually produces a finite
object for storms, and it dovetails with the semilinearity (Stage 344): the accelerated
ancestor-embedding loops ARE the linear bands.

C20 (THE ACCELERATION ROUTE), registered. The decision-procedure skeleton: (i)
embedding-subsumed exploration terminates → finite coverability tree [Kruskal, CONFIRMED
empirically; needs Kruskal in the proof assistant to formalize]; (ii) each subsumed
loop accelerates to a semilinear band [matches Stage 344]; (iii) reachability =
membership in the finite union of accelerated bands [Presburger-decidable]. THE ONE
GAP: soundness of subsumption — pruning t' because ancestor t⊴t' is sound only under
WSTS-monotonicity, which fails on head-insertions (~13%, Stage 342). So the route needs
HEAD-AWARE acceleration (subsume only on head-preserving embeddings, accelerate head-
changing branches separately). This is the sharpest, most concrete decidability route
the program has produced: a finite construction (Kruskal) + semilinear bands (probed)
+ one identified soundness gap (head-awareness). It unifies every ideonomy thread —
VAS (C18), WQO/Kruskal (finiteness), the head-obstruction (C19), semilinearity (C18').

### Stage 349: the acceleration crux — a redex-site-protected, Higman-tail embedding

C20's crux, probed and sharpened. The two naive embeddings sit on opposite horns:
full Kruskal embedding TERMINATES (Stage 348) but is UNSOUND (head-insertion breaks
monotonicity); arity-preserving head-aware embedding is SOUND but does NOT TERMINATE —
storm arity grows unboundedly (7/12 storms, one reaching spine-length 123), so the
arity antichain kills the WQO. Neither alone gives a sound terminating acceleration.

THE RESOLUTION SHAPE (the precise remaining target). What C20 needs is a MIDDLE
embedding: protect the redex SITE (head atom + first three arguments, pointwise —
excluding exactly the Stage-342 head-insertion failures, so monotone/SOUND) while
Higman-embedding the argument TAIL (args 4+ as a subsequence — allowing arity growth
under a WQO, so TERMINATING). By Higman + Kruskal + Dickson this composite is a WQO;
by redex-site protection it is monotone. The one genuine subtlety: reduction
REORGANIZES the spine (S f g x → (f x)(g x) drops top-arity 3→2 and moves the head),
so "redex-site protected" must be shown STABLE under the simulating reduction — the
real, subtle, open heart of C20, and now its precisely-stated form. This is bona fide
WSTS-for-combinators research: the acceleration route is viable iff the redex-site-
protected/Higman-tail embedding is reduction-monotone, which is the sharpest single
question the whole decidability program now rests on.

### Stage 350: the fractal obstruction — why WSTS-style acceleration resists {S,C}

The decisive monotonicity test of the redex-site-protected + Higman-tail embedding
(⊴*: same head, first-3 args pointwise, tail Higman-subsequence): it IMPROVES over
naive Kruskal (30/333 ≈ 9% failures vs ~13%) but is still NOT reduction-monotone. The
failures are diagnostic: growing an argument (even a leaf, C → (C S)) inserts material
that reduction PROMOTES into a protected argument-position of a SUBTERM — e.g. b
expects `x` in arg-1 of a sub-redex, but the grown-in `S` has been shifted there, and
the heads mismatch. So top-level redex-site protection is not preserved by reduction,
because reduction reorganizes spines at every level and promotes tail material inward.

THE STRUCTURAL VERDICT. The monotonicity obstruction is FRACTAL / self-similar: sound
subsumption would require protecting redex sites at ALL depths simultaneously, which
collapses the embedding to term isomorphism (Stage 343: non-WQO, non-terminating);
any finite-depth protection leaks (non-sound). This is the precise, deep reason {S,C}
resists the WSTS/acceleration route (C19, C20) — not a missing trick but a self-similar
tension: the exact VAS/WSTS boundary property recurs at every level of the term tree.
C20 refined to its true difficulty: it needs an embedding that handles inward
promotion — equivalently, a WQO monotone under a spine-reorganizing rewrite — which is
genuine open WSTS-for-higher-order-rewriting research, not a probe-scale fix. The
program has now characterized the open problem's hardness at three converging levels:
no local invariant (Stage 347), no naive WSTS (C19), and no finite-depth acceleration
(this stage) — all the same fractal critical-boundary obstruction.

### Stage 351: THE FRONTIER MAP — the decidability program's standing reference

Consolidation of the open frontier after the ideonomy arc (338–350). The Wolfram-
adjacent question is REDUCED, with full machine-checked verification of everything
around it, to a single problem stated in provably-equivalent forms, and that problem's
hardness is now precisely characterized.

THE ONE OPEN PROBLEM (equivalent framings, all proven inter-reducible in the ledger):
 · REACHABILITY: is storm→storm reachability decidable? (all other phases: DECIDED)
 · STRUCTURE (L1): does every storm's reachable set stabilize to an engine-plus-
   bounded-transient within a computable bound?
 · GEOMETRY (C18'): is reach(t)'s feature-image a computable semilinear set?
 · CONVERGENCE: is the transient before the semilinear band computably bounded?

WHAT IS KNOWN ABOUT IT (the characterization):
 + POSITIVE: the reachable feature-image IS semilinear (thin fixed-slope periodic
   bands, Stage 344–345) — the VAS-decidable-side signature; embedding-subsumed
   exploration TERMINATES (finite Kruskal trees, Stage 348).
 − OBSTRUCTIONS (why it is hard, at three converging levels):
   (1) no LOCAL invariant confines it — per-step feature jumps are unbounded
       (sc_countS_jump_unbounded, Stage 347);
   (2) no NAIVE WSTS — monotonicity (needs head/arity protection) and WQO (needs free
       arity growth) are incompatible (C19, Stage 342–343);
   (3) no FINITE-DEPTH acceleration — the monotonicity obstruction is FRACTAL,
       recurring at every subterm depth (Stage 350).
 = All three are one self-similar critical-boundary tension: {S,C} sits exactly on the
   VAS/WSTS/Minsky decidable-boundary at every level of term structure.

THE DECIDED TERRITORY (machine-checked, [propext, Quot.sound]):
   reduction (either-endpoint-WN decidable), conservation (WN=SN), the corridor
   classification (two family laws, climb+pump, three trichotomies, deciders), the
   complementarity walls (no universal machine), the certificate algebra (atom-freeness
   separations), and the decidability bracket (SN ⊂ bounded-orbit ⊂ forced-prefix).

THE ROUTES FORWARD (all next-order, beyond probe scale):
   (a) formalize Kruskal/WSTS/VAS machinery in the proof assistant and prove C20 via a
       reduction-monotone spine-aware WQO (deep, and the fractal obstruction says the
       WQO must handle inward promotion);
   (b) a global Leroux-style semilinear-separator argument (C18);
   (c) a genuine mathematical breakthrough on the convergence bound.
   None is reachable by the probe-and-per-step-invariant methodology, which the program
   has now provably exhausted (Stage 347).

### Stage 352: ideonomy V — the strategic verdict, and the Mathlib assessment

Running the whole status through ideonomy with the Mathlib question live. The
decision-relevant lens: FORMALIZATION gaps (a library can close) vs MATH gaps (it
cannot).

THE MATHLIB ASSESSMENT (project-level decision, recorded):
 · The CORE (reduction-monotone structure / the fractal obstruction) is a MATH gap:
   the WQO we need does not exist yet (naive embeddings provably non-monotone at every
   depth). No import supplies an untrue theorem.
 · The heavy target theorems our routes would need — Kruskal's tree theorem, VAS-
   reachability (Leroux) — are almost certainly NOT in Mathlib (Kruskal unformalized
   there to my knowledge; VAS reachability formalized nowhere). So Mathlib does not
   unblock the routes forward either.
 · Mathlib offers WQO infrastructure + Dickson's lemma, but even the bounded-arity
   slice needs tree-embedding = Kruskal, not Dickson — so that slice stays blocked too.
 · COST: Mathlib is Classical.choice-pervasive; importing it forfeits the program's
   [propext, Quot.sound] purity for every dependent result.
 VERDICT: do NOT import Mathlib. It buys little against the actual bottleneck (a
 mathematical idea) and costs the axiom discipline. It is the right tool only once the
 math exists, not to find it.

THE LAST FRESH HYPOTHESIS, REFUTED. "Storms = engine + bounded halo" (growth-loops
forced, branching a bounded reconverging halo): all 10 tested storms' embedding growth-
loops BRANCH heavily (width median 46, max 190) — branching is pervasive, woven into
the growth mechanism, not a transient halo. Consistent with Stage 336; storms are
genuinely branching-unbounded, not disguised corridors, even in their loops.

THE MATURE VERDICT. Across five ideonomy passes and ~35 probes, the open core has been
established as a genuine MATHEMATICAL gap — pervasively branching, non-monotone at
every depth, semilinear-shaped but with a computably-unbounded transient — that no
probe-scale idea cracks and no available library unblocks. The autonomous probe-and-
formalize methodology is genuinely exhausted on the core. What remains is either a
human/research mathematical breakthrough (reduction-monotone structure, or a global
Leroux-style argument) or a multi-month from-scratch formalization of Kruskal/VAS — and
the fractal obstruction (Stage 350) suggests even Kruskal would not suffice. The
program's result stands complete and verified: the Wolfram-adjacent question REDUCED,
with full machine-checked verification of everything around it, to one sharply-
characterized, VAS-anchored, critical-boundary open problem.

### Stage 353: ideonomy VI — the shared representation is the right (small) state space

A genuinely fresh, decisive finding. Every prior framework treated terms as TREES,
which explode; under maximal sharing (hash-consed DAG), the explosion is almost
entirely illusory. Measured along a storm: tree size 10 → 15,593 while DAG-nodes
(distinct subterms) grow only 9 → 245 — SUBLINEARLY in fire count (DAG/fires ratio
FALLS 9 → 0.82), with tree/DAG compression WIDENING without bound (1× → 64×). The
storm's real state is ~60× smaller than its tree and grows far slower.

WHY, AND WHAT IT MEANS. Uniform garbage (the swapmill/metronome junk pairs, all
identical) shares to O(1) DAG nodes; the counter (tower C^k) shares to an O(k) chain.
So the DAG IS the VAS/pushdown configuration made concrete — the semilinear structure
(Stage 344) lives natively in the shared representation, where uniform emission
collapses and only the genuine counters remain. This reframes the whole decidability
problem: the RIGHT state space is the shared DAG, not the tree, and there the effective
complexity is dramatically lower (sublinear-in-fires, ~linear-in-counter). It does not
finitize (DAG still grows), but it strongly reinforces the VAS route (C18) and tells
any future decision procedure to work on DAGs — the tree explosion was a
representation artifact, not intrinsic complexity. C21 (THE SHARING CONJECTURE),
registered: a storm's DAG-complexity grows linearly in its counter (polynomially in
fires), so reachability, posed on the shared representation, has polynomially-bounded
state — the tractable-if-decidable form of the problem.

### Stage 354: ideonomy VII — the relevant-logic connection (and a warning)

The most consequential connection of all the passes, and one that CHECKS the lean.
Under Curry–Howard, combinators are implicational axioms: S : (A→B→C)→(A→B)→A→C
(contraction+application), C : (A→B→C)→B→A→C (permutation), K : A→B→A (weakening).
{S,C} lacks K — and the complementarity (Stages 329–332) already PROVED {S,C} cannot
erase, i.e. cannot express K, i.e. has no weakening. So {S,C} is exactly the
NON-ERASING / RELEVANT fragment of combinatory logic: contraction (S) and permutation
(C) without weakening (K). This is not an analogy; it is the identity of the system.

WHY IT MATTERS — BOTH WAYS. Relevant logic is the classical home of exactly this
critical boundary:
 · UNDECIDABLE PRECEDENT: Urquhart (1984) proved full propositional relevant logic R
   UNDECIDABLE — a system built on the same contraction-without-weakening structure as
   {S,C}. This is the FIRST external evidence that {S,C} reachability could be
   genuinely UNDECIDABLE, and it names the mechanism (rich contraction structure
   encoding computation). It is a serious counterweight to the decidable lean, and
   intellectual honesty requires flagging it: the lean should soften from "very likely
   decidable" to "genuinely uncertain, with classical precedent on both sides."
 · DECIDABLE TECHNIQUE: decidable relevant fragments are proven via KRIPKE'S LEMMA — a
   sequence/multiset WQO (Dickson-flavored, weaker than full Kruskal) tailored to
   contraction structures. This is a technique BUILT for our exact features and may
   sidestep the fractal obstruction (which killed the tree-embedding WQO), because it
   orders the CONTRACTION MULTISET, not the tree.

THE REFRAMED FRONTIER. {S,C} reachability is a reduction/reachability problem in
relevant combinatory logic, sitting on the Urquhart decidable/undecidable boundary.
The critical-boundary theme (C16–C20) now has a NAMED classical instance where the
question went undecidable — which both explains the persistent hardness and warns the
answer may be undecidable. The two concrete research imports: Kripke's-lemma multiset-
WQO (decidable-side tool, sidesteps the fractal tree obstruction) and Urquhart's
geometric encoding (undecidable-side tool, a template for an actual undecidability
proof via contraction). This is the richest, most actionable fresh direction the
ideonomy arc has produced, and it relocates the problem from "unclassified hard" to
"a known-hard boundary with a literature and techniques on both sides."

### Stage 355: the Kripke multiset angle — a SOUND order at last (ideonomy skill, for real)

Probed via the installed ideonomy-plain skill (tuple: substitution · tree-finding ·
atlas / autonomy · predictability · longevity — genuine machinery, not YOLO). The
Kripke insight — order the CONTRACTION MULTISET, forgetting head position — was tested
as multiset-subterm-inclusion subsumption (prune c if ancestor a has M(a) ⊆ M(c)).

RESULT, two-sided:
 + SOUND: monotonicity holds 0/341 failures — the FIRST sound subsumption order the
   program has found (tree-embedding was 13% unsound, composite 9%). Structurally
   guaranteed: M(a) ⊆ M(c) forces a to be a subterm of c, so c fires a's redex intact.
 − NOT A WQO: subsumed exploration does NOT terminate — all 6 storms blew the 40k-node
   cap with unsubsumed chains to depth 106. The condition is monotone precisely
   because it is strong (forces containment), and non-terminating precisely because it
   is strong (rarely fires). Complementary to tree-embedding (terminating-unsound).

THE IDEONOMY-GUIDED NEXT MOVE (substitution on the alphabet-fineness dimension; tree-
finding the order-variant lattice). The order relation has a TREE of variants by
alphabet fineness: coarsest = atom-counts N^2 (WQO by Dickson, but unsound/over-
approximating, Stage 340); finest = all-subterms (sound, non-WQO, this stage);
Kripke's lemma lives in BETWEEN — a multiset over a FINITE alphabet (subterms up to a
bounded depth/shape) that is Dickson-WQO (terminating) yet fine enough to stay sound.
SUBSTITUTE "all subterms" → "subterms up to depth d": finite alphabet ⟹ WQO ⟹
termination; does soundness survive? That is the precise Kripke sweet-spot probe, and
the whole route turns on it. Genuine progress: we now HAVE soundness (new asset) and
the remaining task is a WQO refinement that preserves it — exactly what Kripke's lemma
is engineered to deliver.

### Stage 356: THE SWEET SPOT EXISTS — a sound AND terminating order at d≤2

The ideonomy-guided substitution (alphabet-fineness dimension) hit. Depth-d-truncated
multiset subsumption, swept over d:
   d=1: monotonicity 0/198 fail, terminates 4/4 storms
   d=2: monotonicity 0/181 fail, terminates 4/4 storms
   d=3: 0/168 fail, terminates 2/4
   d=4: 0/207 fail, terminates 1/4
So at SMALL depth (d≤2) the order is BOTH sound-monotone AND terminating — the first
order in the whole program with both (tree-embed: terminating-unsound; full-multiset:
sound-nonterminating; d≤2: both). Termination degrades as d grows (finer → fewer
subsumptions), confirming the Kripke/Dickson picture: the finite depth-d alphabet is a
WQO, and small d keeps subsumption firing while the containment structure keeps it
monotone.

WHAT IS AND ISN'T ESTABLISHED (rigor, after prior over-claims). ESTABLISHED: a
sound-monotone, terminating COVERABILITY construction w.r.t. ⊑_d exists at d≤2 — the
enabling layer C20 needed, which no prior order supplied. NOT YET ESTABLISHED: that
this decides EXACT reachability. Monotonicity (WSTS-compatibility) is necessary but the
full decision procedure's exactness needs: (i) the coverable set at d≤2 correctly
bounds reach(t), and (ii) exact membership recovered via the semilinear band
(Presburger) within each accelerated class. Small d is COARSE, so ⊑_d-coverability is
weaker than exact reachability — the gap must be closed by the band arithmetic. C20
upgraded: the acceleration route now has a working sound+terminating coverability layer
(d≤2); the remaining step is exact-reachability recovery (coverability + Presburger
band membership), and its decision-soundness must be verified against ground truth —
the next probe. This is the first time the route has had a functioning enabling layer,
and it came from the installed ideonomy skill's substitution operator.

### Stage 357: correction — the sweet spot decides COVERABILITY, not (yet) reachability

The decision-soundness test of Stage 356 was ILL-POSED, and its absurd output (≈100%
"false negatives", 39617/39635) is the diagnostic: I tested whether truly-reachable
terms are ⊑_d-covered by the SMALL ancestor-representatives of the pruned tree — but
big reachable terms are trivially not contained in small ancestors, so the number
measures nothing about soundness. The test conflated coverability with reachability-
membership. It tells us nothing; discard it.

THE CORRECTED, SOBER READING. A sound-monotone + terminating subsumption (the d≤2
sweet spot, Stage 356) gives, by the standard WSTS backward algorithm (Abdulla),
decidable COVERABILITY: "can t reach some term c with M_d(c) ⊒ M_d(u)?" That is a
GENUINE decidable property (e.g. "can t reach a term containing pattern u") — a real
result if the WSTS conditions formalize. But coverability is NOT reachability. And the
gap between them is exactly the classical VAS gap: for vector addition systems
coverability is easy (WSTS backward), reachability is Leroux-hard (decades, Ackermann-
complete). The relevant-logic/VAS placement (Stages 338, 354) PREDICTS this: {S,C}
storms behave like a VAS, so we should expect coverability to fall to the sweet-spot
WSTS method while exact reachability stays at the hard VAS-reachability frontier.

HONEST NET (tempering Stage 356's near-victory framing). What the ideonomy sweet spot
genuinely delivers: a route to decidable COVERABILITY for {S,C} storms (sound+
terminating d≤2 subsumption → backward WSTS). What it does NOT deliver: exact
reachability, which remains at the VAS-reachability frontier (the genuine hard core,
now with a precise classical name and complexity). This is real progress — coverability
decidability is a nontrivial theorem and a first for the storm phase — but it is not
the full decidability, and the gap is a named, decades-hard classical problem, not a
probe-scale fix. The program's honest standing: reachability reduced to storm→storm;
storm→storm coverability plausibly decidable (sweet spot); storm→storm exact
reachability = VAS-reachability-hard.

### Stage 358: d=2 monotonicity survives adversarial (natural-pair) testing

Verifying the coverability result honestly (not gentle grows). On NATURAL pairs (a, c)
drawn from actual storm orbits with M_d(a) ⊑ M_d(c), a≠c — the adversarial test that
exposed tree-embedding at Stage 342: d=2 monotonicity holds 40/40 (0% fail); d=3 shows
1/24 (4%) — finer truncation is slightly less monotone, consistent with the sweet-spot
picture (d=2 is the robust point). Small sample (natural ⊑_d pairs are rare), so this
is empirical support, not proof — but it is the adversarial test tree-embedding failed,
and d=2 passes it.

STANDING OF THE COVERABILITY ROUTE (the ideonomy arc's concrete deliverable). d=2
truncated-multiset subsumption is: sound-monotone (0% gentle, 0/40 natural),
terminating (4/4 storms), finite-alphabet (Dickson-WQO). That is a genuine WSTS
candidate ⟹ a route to decidable COVERABILITY for {S,C} storms ("can t reach a term
whose depth-2 pattern-multiset dominates u's") — a first for the storm phase. Exact
reachability remains VAS-reachability-hard (Stage 357). The ideonomy arc (passes I–VII
+ the installed skill) net result: it did NOT crack exact reachability, but it (a)
placed the problem on the relevant-logic/VAS classical boundary (Urquhart), (b) found
the reachable geometry is semilinear, (c) found the shared-DAG state is the right
small representation, and (d) produced a concrete WSTS/coverability route via the d=2
sweet spot. Real structural advances around a core that stays hard — which is exactly
what systematic idea-generation is supposed to yield at a genuine frontier.

### Stage 359: RETRACTION — d=2 is not monotone at scale; the coverability route falls

Before formalizing (Mathlib import started), I stress-tested the load-bearing crux —
and it broke. d=2 truncated-multiset monotonicity, tested heavily (450 natural
adversarial pairs, ALL successors of each a, larger terms): FAILS 2.22% (10/450). The
earlier 0/40 (Stage 358) and 0% gentle-grow (356) were SMALL-SAMPLE ARTIFACTS. So d=2
is NOT reduction-monotone, NOT a WSTS, and the coverability result DOES NOT hold at
d=2. The Mathlib import was aborted mid-clone (crux false ⟹ target theorem false ⟹
formalization would fail correctly at the monotonicity lemma). Core reverted, still
builds pure (78 jobs).

THE CORRECTED PICTURE (retracting Stages 356–358's coverability claim). Across the
multiset family: the FULL multiset is genuinely sound/monotone (structural: M(a)⊆M(c)
forces containment) but NOT a WQO (non-terminating); every TRUNCATED (WQO/terminating)
version LEAKS monotonicity (~2%+ at d=2, worse at d=3). So NO order in the family is
both monotone and a WQO — neither exact reachability NOR coverability falls to the
WSTS/multiset method. The critical-boundary tradeoff (sound XOR terminating) is
confirmed FUNDAMENTAL for this approach, not an artifact to be tuned away by depth.

WHAT SURVIVES THE ARC (honest). The ideonomy passes' STRUCTURAL findings stand and are
real: the relevant-logic/VAS placement (Urquhart boundary, C18/C54), the semilinear
reachable geometry (C18', Stage 344), the shared-DAG small state space (C21, Stage
353). What does NOT survive: any decidability ROUTE — the coverability route (356–358)
is retracted, and exact reachability remains VAS-reachability-hard. The discipline that
mattered: stress-testing the crux BEFORE the expensive Mathlib formalization caught a
false lemma and saved building infrastructure for a theorem that isn't true. Net of the
whole ideonomy+Mathlib episode: richer structural map, no new decidability, one false
hope caught and retracted. The program's verified result (reduction + complementarity +
full characterization) stands exactly where it did; the storm core is hard on every
axis probed.

### Stage 360: the constructive attack — counters are CLEAN; the wall is two-counter independence

A fresh arc, opposite in method to 319–359: instead of hunting a decision ORDER (WSTS/
multiset, all of which failed sound-XOR-terminating), try to BUILD the Minsky machine
and see exactly where it breaks. If two counters with inc/dec/zero-test compose into a
persistent storm with a fixed halt term, {S,C} reachability is undecidable; if a
specific gadget provably can't compose, that impossibility is the decidability proof's
missing lemma. Either way the frontier sharpens. (Method note: all results this stage
are SIMULATOR-level — a leftmost/BFS reducer validated against the pinned `scLatch_run_C`
and `scModeC_pulse` theorems — NOT yet Lean-pinned. This is a probe stage.)

THE COUNTER GADGETS ARE ALL CLEAN (bounded-junk), refuting the working assumption that
non-erasure forces per-step junk accumulation (Stages 322–332) — for COUNTERS. With the
tower numeral `N_k = (C C)^k · base` and the dup `D = S (C C) (C C)`:
 · INCREMENT: `C (C C) C · N_k ⟶* N_{k+1}` EXACTLY, no spare, 2 fires, verified k=0..5.
   This kills the "must-copy-to-prepend" intuition: you do NOT duplicate the counter to
   add a layer — a pre-made `C C` is PERMUTED into head position and the scratch leaves
   are dropped by C-fires (unit-drop law). Prepend is a permute+drop, not a copy.
 · DECREMENT/PEEL: `N_k D D ⟶⁷ N_{k-1} D D` — 7 fires strip one layer, driver survives.
 · COLLECT (the striking one): `N_k D D ⟶* ` a FIXED 11-leaf normal form `C D D`, the
   SAME residue for ALL k=0..7 (7k fires). A tower of any height burns to k-INDEPENDENT
   residue. So counter-junk does NOT leak the trace — the Stage-332 busy-beaver leak was
   about arbitrary DISCARDED BRANCHES (control), never about the structured tower
   counters, which self-collect to constant.
 · ZERO-TEST DISPATCH: base `x = C (C C C) (C C C)` routes nonzero (tower present) and
   zero (bare base) to DISTINCT head actors with ≤4 leaves of bounded junk (exhaustive
   dispatcher search: 1698 realizations, min junk 4).

So inc, dec, zero-test, AND garbage-collection are each individually clean. This
LOCALIZES the open obstruction: it is NOT the counter arithmetic (clean) and NOT
per-step junk (collectable) — it is the CONTROL LOOP persisting, i.e. C8-final / the
persistence problem (Stage 175), and specifically TWO-COUNTER INDEPENDENCE.

THE UNIFICATION (the stage's real content). A Minsky machine needs two counters that
are independently inc/dec/tested under a DETERMINISTIC program. Three separately-recorded
obstructions are now seen to be ONE:
 · LOCKSTEP LAW (Stage 162, census n≤9): every spontaneous two-tower machine grows both
   towers in lockstep — S-fires mint both counters from one operand in one fire.
 · C19 (Stages 342–343, WSTS): monotonicity needs head/arity PROTECTION (a forced
   schedule); a WQO needs FREE arity growth (schedule freedom) — incompatible.
 · The Stage-171 escape (`sc_two_clocks`): independent registers exist ONLY because
   reachability quantifies over SCHEDULES — member-held configs pumped by choosing which
   redex fires.
These are the same tradeoff: INDEPENDENCE REQUIRES SCHEDULE NONDETERMINISM, but a
deterministic embedded machine must FORCE its schedule, and forcing re-binds lockstep.
Put the other way: to get two independent counters you must leave the schedule free, but
then reachability's existential (`∃ path`) lets the encoded machine take runs the real
Minsky machine never would — breaking faithfulness. Determinism kills independence;
nondeterminism kills faithfulness. This is C19's sound-XOR-terminating tradeoff and the
relevant-logic contraction boundary (Stage 354), now visible at the GADGET level as
determinism-vs-independence.

STATUS. No undecidability proof (two-counter independence not achieved) and no
decidability proof (the tradeoff is not yet a theorem that INDEPENDENCE-under-forced-
schedule is impossible). But the frontier is sharper than the 319–332 "if-then-else"
framing: the open question is precisely **can two counters be made independent under a
forced (deterministic) schedule?** — equivalently, does any schedule-forcing that
separates two counters break confluence-faithfulness? Registered as C22 (THE
INDEPENDENCE OBSTRUCTION): {S,C} admits clean one-counter loops but no two counters that
are simultaneously (a) independently controllable and (b) faithfully forced — and C22,
if proved, is the decidability proof's missing lemma (one clock ⟹ VAS-with-one-counter
= semilinear = decidable, matching the Stage-344 semilinear geometry). Ranked next: (1)
attempt a forced two-counter step and locate the exact interference (does inc of counter
A perturb counter B's height, as lockstep predicts, even member-held?); (2) if
interference is forced, that IS C22 — formalize the single-clock bound; (3) the honest
map update either way. The counter-cleanliness results (inc/dec/collect/dispatch) are
worth Lean-pinning regardless — they are true, small, and correct the junk-accumulation
framing.

### Stage 361: the forced two-counter probe — sequential composition is FREE, the loop is the wall; counters PINNED

The experiment Stage 360 ranked first, run three ways under the FORCED (leftmost-outermost)
schedule, using the repo's own `scSucc` as the reducer (its head is the leftmost redex — no
separate simulator this time; probe scripts are committed under `probes/`).

FIRST, A CORRECTION TO STAGE 360. The collect residue of `N_k D D` is NOT the 11-leaf
`C D D`: under leftmost reduction — and by confluence (`SCConfluence.lean`) the normal
form is unique whatever the schedule — `N_k D D ⟶* N_0` in `16 + 7k` fires. The k-independent
residue is the ZERO NUMERAL ITSELF, 7 leaves. The `D D` driver is a RESET: it counts the
head counter down to zero and burns itself out. Stage 360's k-independence claim stands;
its residue was mis-recorded.

THE CLEAN GADGETS ARE NOW THEOREMS, uniform in k (the tower is an opaque subterm in every
fire, so one explicit chain proves all k), pinned in `Audit.lean`:
 · `sc_tower_inc k` : `C (C C) C · N_k ⟶² N_{k+1}` — axiom-free.
 · `sc_tower_peel k` : `N_{k+1} D D ⟶⁷ N_k D D` — axiom-free.
 · `sc_tower_ride k w` : `N_{k+1} D D w ⟶⁷ N_k D D w` — axiom-free. The peel is a HEAD
   operation; anything to the right rides along untouched.
 · `sc_tower_collect k` : `N_k D D ⟶* N_0` — by induction on k over the peel, base case the
   16-fire forced burn `base D D ⟶¹⁶ base` (chain-certified). [propext, Quot.sound].
 · `sc_zero_dispatch w` : `base w ⟶³ w (C C C) C` — the zero counter hands control to its
   argument. `sc_zero_dispatch_nonzero u` : `base (C C u) ⟶⁷ C u C` — axiom-free.
 · `sc_countdown_dispatch a b` : `N_a D D N_{b+1} ⟶* C N_b C`, a NORMAL FORM, for all a, b.

THREE PROBES. (1) THE CONTEXT CENSUS: all 22,666 two-hole contexts of ≤6 leaves, holes
filled with two towers over DISTINCT bases (identity-tracked, so a `C`-swap is not mistaken
for a lockstep event), leftmost-marched over an 8-point (a,b) grid, every change of the
(A-height, B-height) state recorded with its residual context. Result: every context whose
event chain touches BOTH counters with single-counter moves (344 of them) does so by
CONSUMING the towers as combinators — the head `C C` of a tower with spine arguments fires
as a permuter — and every such chain ends in lockstep or loss. At this size there is no
non-degenerate two-counter step. (2) THE SEQUENTIAL FACTS, then pinned as above: a counter
is operated on only at the HEAD; with `D D` as driver a second counter to the right is a
passenger (`sc_tower_ride`); when A hits zero the base dispatches on B, which is
decremented ONCE and parked in a normal form. So under the forced schedule the program
"while A>0: A-- ; then B-- ; halt" is a theorem. The member-held pair `S (N_a D D) (N_b D D)`
under leftmost runs A to zero, then B to zero: STARVATION order, not lockstep — the
Stage-171 two clocks tick sequentially when the schedule is forced. (3) THE TRANSFER SEARCH:
layouts `A M B`, `A B M`, `A M B M'`, `A M M' B`, `A B M M'` with A at the head, machinery
M, M' over all {S,C} terms (single member ≤7 leaves, pairs ≤6 leaves total), leftmost-marched
120 fires over a 6-point grid, asking whether B EVER gains a layer while A is still present.
Result: 49,976 layouts; 615 reach a TRANSIENT transfer state — B reads b+1 while A reads
a-1 — uniformly over the grid, and every one of them does it the same way: the machinery
carries a `C C` PREFAB (`A (C C) B M`, `A (C (C C) C) B M`, `A (S (C C) C C) B M`, …) which
A's peel permutes onto B's head; the prefab-topped B is then a `C C`-headed term WITH SPINE
ARGUMENTS, so it fires as a permuter within a few fires and the layer is gone. STABLE
transfers — end state (normal form or fuel) still reading (a-1, b+1) — ZERO of 615. The
weaker "B ends at b+1 whatever became of A": 0 of 615. Typical end state: A burned to
zero, B back at b, everything a normal form. The classes "B+ with A unchanged" and "B+ with A
merely present" are EMPTY: B never gains a layer except at A's expense of exactly one — the
only way a `C C` ever reaches B is A's peel permuting a prefab, never a minted one.

THE READING. C22's "independence" splits in two. INDEPENDENCE-AS-SEQUENCING (operate on A,
then on B, each untouched while the other is worked) is FREE and now pinned. What is missing
is INDEPENDENCE-AS-RETURN: after operating on B, control must come back to A with B's new
value preserved — the LOOP. The head-counter architecture forces the operand to be the head
and the driver to be its arguments; the driver regenerates itself (`D D → C C D (C C D) …`)
by burning the layer it peels, and a transfer (peel A, prepend to B) needs a `C C` layer
MINTED per step and routed onto B rather than burned. Under the forced schedule every
minted `C C` in the census fires as a permuter before it can land on a tower. That is the
gadget-level shape of the lockstep law: S-fires mint, C-fires burn, and leftmost order
burns first. C22 is refined to: **{S,C} under a forced schedule admits clean one-counter
loops and clean sequential two-counter programs, but no two-counter step that RETURNS to
the first counter with the second incremented** (the transfer step). Refuting C22 now
means exhibiting one transfer step; proving it means showing a minted `C C` cannot be
parked on a tower before the leftmost schedule fires it.

### Stage 362: THE LOOP DETECTOR — minting is not the wall; every loop LOSES layers (C23, THE LAYER LAW)

Stage 361 ranked the minting question first: can an S-fire deliver a `C C` onto a tower as an
inert member, out of the leftmost redex's reach? Answered in one line and PINNED
(`sc_dup_mint`, `sc_tower_mint`, axiom-free): `D u ⟶² C (C C u) u` for every u, so
`D N_k ⟶² C N_{k+1} N_k`. The S-fire's `g x` copy lands as an ARGUMENT; the head copy fires
once as a permuter and parks the incremented counter inside an inert `C _ _`. Minting is
free — at the price of a COPY of the old counter beside the new one, in a normal form with
no driver left. So the wall is not minting either. It is what comes next: disposing of the
copy and returning control, inside a LOOP.

THE LOOP DETECTOR (`probes/stage362_loop_detector.lean`). A counter loop, whatever its
machinery, is a CONTEXT RECURRENCE with a height change: abstract every leftmost state into
(context with tower holes, tower heights) and look for the same context twice with
different heights. Contexts are built from MACRO leaves Σ = {S, C, `C C`, D, INC} plus the
holes, so 10-leaf machinery like `D D` is reachable at 3 macro leaves. Uniformity over a
grid of (a,b) is required (a faithful loop is value-independent). Sanity: `A D D` is found
as the period-7 Δ=−1 loop. Two modes: STRICT (exactly one tower per hole) and JUNK-TOLERANT
(all towers are holes; Δ is the height VECTOR's change).

RESULTS at ≤5 macro leaves (46,410 one-hole and 36,562 two-hole contexts, 150 fires):
 · STRICT one-counter: 835 uniform loops, ALL Δ=−1 (peel variants). Increment loops: 0.
 · STRICT two-counter: 503 uniform loops, 253 with Δ=(−1,0) and 250 with Δ=(0,−1) — one
   counter peeled, the other riding along. Transfer (−1,+1): 0. B-only increment: 0.
 · JUNK-TOLERANT: 2,602 one-counter and 5,836 two-counter loops, now including rotating
   tower spines (`N_x N_y N_z → N_y N_z N_{x−1}`, period 2) and LOCKSTEP loops where both
   counters peel per period (`D (A B) D`, period 6, Δ=(−1,−1,0 | −1,0,0)) — the Stage-162
   lockstep law seen by the detector. Positive components DO occur (Δ=(−2,0,+1), 33 loops):
   a layer MOVES from one tower onto another — but only as part of a rotation that burns two.
 · THE INVARIANT. Total tower height per period: −1 in all 2,602 one-counter loops; −1
   (1,242) or −3 (4,594) in all two-counter loops. NEVER ≥ 0. Every exact-context loop
   found strictly LOSES layers. Crux test at 6 macro leaves (one-hole, 787k contexts):
   833,910 contexts, 61,965 uniform loops, EVERY one with total Δ = −1 per period; loops with Δ ≥ 0: ZERO.

Registered as **C23 (THE LAYER LAW)**: under the forced schedule, every exact-context loop
of {S,C} strictly decreases total tower height. Why it should hold (a proof sketch, not a
proof): a `C C` layer lands on a tower only by an S-fire whose third argument IS that tower
(`S f (C C) x` or `S (C C) g x`), which necessarily COPIES the tower; exact recurrence
means the copy must be gone by the period's end; a copy of height h can only be burned
layer by layer as a head with arguments, costing h layers, or dispatched (its base becomes
`(C C C) C` junk that changes the context). Net per minted layer: 1 − h ≤ 0, and the base
disposal pushes it below zero. C-fires only permute layers between towers or burn them.
C23 ⟹ C22: a Minsky transfer loop needs net 0 and an increment loop needs net +1; neither
exists, so two counters cannot be independently driven under a forced schedule. C23 is the
single-clock lemma in its sharpest form to date: a conservation-with-loss law for the one
kind of data {S,C} counters are made of.

### Stage 363: THE PREFAB LAW — the kernel of the layer law, pinned

Stage 362 ranked first: pin the one-step structural claim behind C23. Done, and the claim
came out cleaner than sketched. Count two things in a term: `scCCs t`, the occurrences of
the node `C C` anywhere, and `scLayers b t`, the occurrences of `(C C) w` with `w` a tower
over base `b` — nested, so a tower of height k contributes k, and every layer is in
particular a `C C`. Then track every fire (Stage 363 section of `SCDecidability.lean`; six
new `Audit.lean` pins; build clean, zero warnings):

 · **K1 — C-fires never create a `C C`**: `scStepC_CCs : SCStepC t u → scCCs u ≤ scCCs t`.
   A C-fire permutes or burns; the only `C C` it can assemble (`C C y C → C C y`) is one it
   just took apart.
 · **K2 — S-fires create `C C`s only by copying**: `scStepS_CCs : SCStepS x t u →
   scCCs u ≤ scCCs t + scCCs x + (if x = C then 2 else 0)`, where `SCStepS x` is the S-fire
   at any depth indexed by its duplicated argument `x` (new). The new `C C`s are the copies
   inside `x`, plus at most two assembled from bare `C`s in the degenerate case `x = C`.
 · **K3 — C-fires create layers only by spending FREE prefabs**: `scStepC_free :
   scCCs u + scLayers b t ≤ scCCs t + scLayers b u` (the free count `scCCs − scLayers` never
   rises under a C-fire), for any base `b` that is normal. So the inc gadget `C (C C) y N →
   C C N y` does not make a layer from nothing: it converts a free `C C` into one.
 · **The prefab law assembled** (`sc_prefab_law`): any step that RAISES the `C C` count is
   an S-fire, and the rise is bounded by the `C C`s inside its copied argument. Supporting:
   `scStep_split` (every step is a C-fire or an S-fire on some argument, axiom-free),
   `scIsTower_no_step` (towers over a normal base are normal), and the little grammar of
   steps (results are applications, never `C` and never the bare node `C C`).

What the law says about counters: EVERY layer a machine ever puts on a tower traces back to
a `C C` that an S-fire copied out of its argument. Layers cannot be made; they can only be
copied and then moved by permutation onto a tower. That is the mechanism behind the
loop detector's census (Stage 362): to net a layer, a loop must copy `C C`s, and the
copies come embedded in whatever argument was duplicated — in the natural drivers that
argument is the driver `D` itself (which is why `D D` regenerates) or the counter (which
is why minting leaves a copy of the counter behind, `sc_dup_mint`).

A bound that is NOT true, found while pinning: "a C-fire creates at most one layer". A
single C-fire can land a prefab inside a subterm AND complete that subterm into a tower
under an enclosing free `C C`, for two at once (the failing congruence case). Dropped;
K3 is the correct statement — layers are paid for one-to-one by free prefabs, however many.

What remains for C23 (the layer law proper): the DISPOSAL half. In an exact-context loop,
the S-fire copies that supply the prefabs also copy whatever else sits in the duplicated
argument; for the context to recur exactly those extra copies must be consumed, and
consuming a tower copy of height h burns h layers. Making "consumed" precise — a residual
or provenance argument across a period, Stage 217's provenance machinery is the likely
tool — is the open step.

### Stage 364: THE COPY-FREE INCREMENT and THE ENGINE SEARCH — C23 survives its sharpest test yet

Stage 363 ranked the disposal half of C23 first, resting on "minting copies the counter."
Working the leaf accounting of a would-be transfer engine first showed that premise is
FALSE, and then tested the law where a counterexample would actually live.

THE ACCOUNTING. In an exact-context loop with s S-fires copying arguments x_i and c C-fires,
leaves give Σ|x_i| = s + c + 2·ΣΔ, S-leaves give Σ countS(x_i) = s (each period copies exactly
as many S's as it fires), and C-leaves give Σ countC(x_i) = c + 2·ΣΔ. A transfer engine
(ΣΔ = 0) with one S-fire per period therefore copies an argument with EXACTLY ONE S and at
least three C's including a `C C` — D-shaped. Nothing here forbids it.

THE COPY-FREE INCREMENT (pinned, axiom-free): `sc_inc2 : C (C (C C)) u C ⟶³ C C u` for every
u, so `C (C (C C)) N_k C ⟶³ N_{k+1}` (`sc_tower_inc2`). Three C-fires land a layer on a
MIDDLE argument, spending one free `C C` (K3) and three bare `C`s, copying nothing. The
counter need not be duplicated to be incremented; Stage 362's `sc_dup_mint` was one route,
not the only one. The landed layer is undone by any further argument (`sc_inc2_undone`:
`C (C (C C)) u C w ⟶⁴ C w u`), so the gadget must sit in argument position — which is
exactly where a driver would place it. The disposal argument as sketched in Stage 363 is
therefore incomplete: what a transfer engine must dispose of is not a copy of B but the
SECOND COPY of whatever S-fire supplied the 5-leaf prefab, and that copy contains no tower.

THE ENGINE SEARCH (`probes/stage364_engine_search.lean`): the Stage-362 loop detector over
an alphabet built for engines — S, C, `C C`, `C C C`, both increment prefabs (`C (C C) C` and
`C (C (C C))`), and SEVEN D-shaped drivers `S p q` with p, q ∈ {C, C C, C (C C)} (13 atoms, so
5 macro leaves reach ~25 real leaves of machinery, well past the earlier censuses),
junk-tolerant, uniform over a 3-point grid, 150 fires:
 · one counter, ≤4 macro leaves: 44,980 contexts, 5,808 uniform loops, all total Δ = −1;
 · two counters, ≤5 macro leaves: 625,458 contexts, 192,424 uniform loops, total Δ = −3
   (119,434) or −1 (72,990); loops with total Δ ≥ 0: ZERO.
With the copy-free prefab available and every small D-shaped driver on the menu, no context
nets a layer. C23 (THE LAYER LAW) now rests on 270,000 loops across four censuses and on
the pinned kernel (K1–K3). What it still lacks is the proof of the disposal half, whose
correct form is now clear: **in an exact-context loop, the second copy made by each S-fire
must be consumed, and consuming it costs at least as many C-fires as it holds `C`s — and
those C-fires are permutations that disturb the very frame the landed layer needs.** The
`sc_inc2_undone` shape is the mechanism: the prefab lands a layer only when nothing follows
it, and a driver that keeps running must put something after it.

### Stage 365: THE GROWTH CENSUS — junk or no junk, nothing grows a counter

The gap in C23's evidence, named at the end of Stage 364: every census demanded that the
context recur EXACTLY, but a Minsky embedding does not need that — the Stage-176 persistent
reader sheds one junk block per period and never recurs exactly, and junk could be collected
at the end the way `D D` collects a tower. So C23 as tested might be true and irrelevant.

Two attempts. (1) RECURRENCE MODULO JUNK by homeomorphic embedding — the earlier abstract
state embeds in the later one, holes to holes, matched heights compared. Correct, and
useless in practice: the unmemoized embedding is exponential on some state pairs and the
4-macro-leaf census burned ten CPU-hours without finishing. Killed; the detector is kept in
the probe file for single-term use. (2) THE GROWTH CENSUS, which needs no notion of recurrence
at all: run every context 400 fires and record, per counter, the maximum height any tower
over that base ever reaches (copies included), and the fire at which the running maximum
was last raised. A one-shot prefab landing gives +1 (615 such in Stage 361) or, when the
context carries prefab-rich atoms like `S (C (C C)) (C C)`, +2 to +4 in the first few fires.
A machine that increments a counter in a loop — with or without junk — keeps raising the
maximum, so its last raise is LATE.

RESULTS (`probes/stage365_growth_census.lean`, 13-atom engine alphabet, ≤4 macro leaves,
400 fires, 3-point grid):
 · one counter: 44,980 contexts; max rise histogram +0: 33,150, +1: 9,546, +2: 2,117,
   +3: 164, +4: 3. Of the 2,284 contexts reaching +2, the maximum was last raised at fire
   ≥ 40 in ZERO of them (≥ 100: zero). 14 contexts still running at fuel; none climbing.
 · two counters: 10,298 contexts; +2 on some counter in 582; last raise at fire ≥ 40: ZERO.
   3 still running at fuel; none climbing.
Every rise is a one-shot supply from the context (`E4 A`: the mint fire's two prefabs land,
then burn; `B (E4 A) E4`: +3 by fire 10, then −2 by the end). The 5-macro-leaf two-counter
run is appended below.

READING. This closes the junk gap at the tested size: the layer law's content is not an
artefact of demanding exact recurrence. Whatever bounded-junk machines exist at ≤4 macro
leaves of the engine alphabet, none of them nets layers over time. C23 is therefore
re-stated in the form that matters for embeddings: **under the forced schedule, no {S,C}
machine raises the height of a tower counter unboundedly — every rise is bounded by the
prefab material present in the initial term.** In the K1–K3 vocabulary: prefabs are copied
by S-fires, but every copy made is burned before the next landing.

**The 5-macro-leaf run, appended (300 fires, 625,458 two-counter contexts).** Rise
histogram tops out at +4 on one counter (11 contexts each way) and (3,2)/(2,3) jointly;
39,724 contexts reach +2; the maximum was last raised at fire ≥ 40 in 641 of them and
≥ 100 in 26. Those "late climbers" were rerun individually at 3,000 fires on a wide grid
(counters up to 8): the rise NEVER exceeds +3, does not grow with fuel, and the fire of the
last raise grows LINEARLY with A's initial height — six fires per layer in `B (E2 A E5) E4`
(48, 60, 72, 84 for a = 2, 4, 6, 8). The mechanism is the Stage-361 sequential program:
A counts down to zero, then the base dispatches and the context's prefab atoms (E2, E4)
land once on B and burn. Delayed one-shots, not growth. A slower rerun of the whole 5-leaf
census at 900 fires with a wider grid is running; it flags only rises ≥ 5 or last raises
≥ 200 and will be appended.

**Appended (Stage 368): the 900-fire, 5-point-grid rerun of the 5-leaf census.** 625,458
contexts, counters up to 6: 39,748 reach +2; last raise at fire ≥ 40 in 671, ≥ 100 in 30,
≥ 200 in a handful; 854 still running at fuel 900. The fifteen with a late raise or a total
rise ≥ 5 are all bounded by their prefab atoms — `E4 A E4 (E4 B)` peaks at +3/+2 by fire 35
from three E4 atoms and ends at (−2, −2); `E2 (A E4) (E4 B)` peaks at fire 203 and then runs
700 more fires without another raise. Tripling the fuel and widening the grid changed no
conclusion: every rise is a one-shot supply, delayed at most by A's countdown.

### Stage 366: THE SCOPE CORRECTION — C23 is a law about ONE numeral; the mill's towers grow; the crux is junk

Asked to go for a breakthrough, the first move was to check the one assumption the whole
360–365 arc rested on: that the `(C C)^k` tower is THE counter. It is not. The repo already
holds two machines that raise a counter unboundedly under the forced schedule, and neither
uses `(C C)^k`:
 · the Stage-158 COUNTER `S (S S S) C (S C C)` grows right-nested `C (C (C …))` chains over
   the base `S C C` — depth 11 at step 100, 63 at step 4,000 (√step, as recorded then);
 · THE MILL (Stage 240, `sc_mill_eternal`, PINNED) grows layers `L x = (C C)(C x)` over its
   nine-leaf core — about 35 layers by step 4,000 — shedding one junk block `scMillB2` per
   revolution as a trailing spine argument: `scMillG 0 m ⟶* scMillG 0 (m+k) · B2^k`.
The `(C C)^k`-layer counter used from Stage 360 on sees chains of length 0 and 1 in both.
Every census of Stages 361–365 measured towers over two fixed bases and one layer shape, and
the growth census (Stage 365) was blind to exactly the towers that grow.

CONSEQUENCES. C23 (THE LAYER LAW) stands as evidence about the `(C C)^k` numeral system —
clean numerals that collect to zero, increment in two fires, and do not grow in loops — but
it is NOT the single-clock lemma and does not bear on C22 as claimed in Stages 362–365: an
embedding would use mill towers, where increment-forever is a theorem. The Stage-159 "twin
towers, one clock" and the Stage-162 lockstep law were already the two-counter question in
the mill encoding. The honest unification is older and sharper than C23:

**THE JUNK–GROWTH TRADEOFF.** Numerals that can be incremented under the forced schedule
(mill layers, `C^k` chains) shed junk on every increment; numerals that collect cleanly
(`(C C)^k`, `D D ⟶* N_0`) cannot be incremented in a loop (C23). The prefab law (K1–K3)
says why the two cannot be combined: a layer is only ever a copy, and the copy's twin must go
somewhere — into junk (mill) or into the burn that undoes the loop (C23). This is the
Stage-319 HISTORY WALL (garbage encodes run length) and the C19/C22 tradeoff, now located at
the level of the numeral itself.

THE CRUX, therefore: can the junk be laundered? If some term E EATS a block and returns to
itself — `E B2 ⟶*_leftmost E` — then by congruence `E B2^k ⟶* E`, a halting state that
turns into E clears its history, and the history wall has a hole. THE EATER SEARCH
(`probes/stage366_eater_search.lean`): all 129,958 terms of ≤ 8 leaves as E, 120 fires,
exact (`E B2 ⟶* E`) and eventual (`E B2 ⟶* R`, `R B2 ⟶* R`): ZERO of each. (Sanity: `C C x`
eats a bare `C` in one fire.) Note that the junk block is inert (`scSucc scMillB2 = []`) but
becomes an ACTOR when given an argument — it is the mill's own core, C-parked — so eating it
means re-running and then fully consuming a mill core: at least its four S leaves must fire,
by `sc_countS_erosion` (a fire lowers the S-count by at most one), so no eater is C-only.
The ≤ 9-leaf search and the persistent reader's junk are appended below.

WHAT THIS STAGE IS. Not a proof and not a construction: a correction of scope that turns five
stages of `(C C)^k` results into what they are — the CLEAN half of a tradeoff — and points
the program at the question that actually decides the undecidability route: whether any
engine's junk has an eater. The `D D` collector (Stage 361, `sc_tower_collect`) shows that
laundering IS possible for `(C C)^k` towers — the clean numeral's junk-free loops and its
collector are the same fact — so the question is sharp: is there a numeral that both grows
and launders?

**Appended: the 9-leaf and reader-junk searches.** The mill's block against all 862,118
terms of ≤ 9 leaves: ZERO exact eaters, ZERO eventual eaters. The persistent reader's junk
block `scRdrJ` (Stage 176, the other pinned engine that sheds per period) against all
129,958 terms of ≤ 8 leaves: ZERO and ZERO. Registered as **C24 (THE LAUNDERING
CONJECTURE)**: no junk block shed by an engine that grows a counter under the forced
schedule has an eater — no term E with `E J ⟶* E`, nor any R reachable from `E J` with
`R J ⟶* R`. C24 is the Stage-319 history wall in its precise, testable form: a halting
configuration cannot clear its own history, so the reachability target of an embedded
machine depends on the run length. Together with C23 (clean numerals do not grow) it makes
THE JUNK–GROWTH TRADEOFF a two-part conjecture, each part with a census behind it and a
pinned mechanism (K1–K3; `sc_countS_erosion` for the S-fire cost of eating) beneath it.

### Stage 367: IDEONOMY ON THE TRADEOFF — where the twin goes; THE EATERS; dead junk launders

With the evidence saturated (C23, C24) and the wall a proof or a construction, the ideonomy
skill was turned on the tradeoff itself (operators drawn: substitution, dimension-
identification, abstraction-lift; organons: list, state-machine). Its artifact, kept here
because it reorganized the arc:

THE STATE MACHINE OF ONE INCREMENT. Every increment copies the counter (an S-fire copies its
whole third argument) and the copy's TWIN must land somewhere. Its possible fates:
 · BURNED-IN-LOOP — consumed by C-fires, the context returns exactly; the `(C C)^k` loops
   (C23). Height lost, no net growth.
 · WORKING-COPY — becomes the next revolution's descent counter; THE MILL: (a, m) → (m, m+1).
   One clock: a is never independent of m.
 · TRAILING-JUNK — the burnt driver core appended as a spine argument; mill `B2`, reader `J`.
   The target then depends on run length.
 · STORAGE — the junk block IS a register (Stage 179's reader). Still run-length sized.
 · EATEN — trailing junk consumed by a head that returns to itself. No incoming edge found
   for engine junk (C24).
The forbidden transition TRAILING-JUNK → EATEN is the whole conjecture.

DIMENSIONS the increment step varies on, each a substitution to test: numeral MATERIAL
(`(C C)^k`, mill layer, `C^k` chain, word cell, and the non-structural option the repo has —
a bit stored in the PHASE of the parking orbit, Stage 180); junk PLACEMENT (trailing, which
leftmost never revisits while the head runs; nested in a member, which the Stage-178 burn
phase re-reads); junk ANIMACY (the mill's block is a SEED — give it an argument and it runs
a mill; dead junk would be bare atoms); SCHEDULE (every eater search used the leftmost path;
reachability quantifies over all paths); SOURCE (the mill and the counter were found by
census; nobody has DESIGNED an engine with its junk shape chosen).

THE LIFTED SHAPE: a process that must preserve information, whose every step of progress
makes a residue, and whose acceptance test demands a residue-free end state — Landauer's
bound with no heat sink. Reversible computing lived with exactly this and Bennett's answer
was UNCOMPUTATION: keep the history, copy out the answer, run the history backwards to
consume it. In {S,C} the history is the trailing junk and the backward run is a consuming
phase — the eater again, with a design hint: lay the junk down in the shape the consuming
phase reads.

THE EATERS (first substitution: junk animacy, seed → atom). Eaters EXIST for dead junk, and
are now PINNED (axiom-free): `sc_eat_C : C C x C ⟶ C C x` (682 eaters of a bare `C` among
20,134 terms of ≤ 7 leaves); `sc_eat_S : C (S (C C)) (C C) · S ⟶³ C (S (C C)) (C C)` (five
eaters of a bare `S`); `sc_eat_CC : C (C C) (C C) · (C C) ⟶² C (C C) (C C)` (five eaters of
the `C C` block). And the general law `sc_eater_clears : E J ⟶* E → ∀ k, E J^k ⟶* E`, so
`sc_S_trail_clears`: a trail of k bare S atoms is cleared for every k. C24 is therefore
re-scoped to what the searches actually tested: SEED junk — the C-parked engine cores — has
no small eater; dead junk does. The design target is now precise: an engine that grows a
counter and sheds ATOMS.

THE EATABLE-JUNK CATALOG (`probes/stage367a_eatable_junk.lean`, all 20,134 terms of ≤ 7
leaves as E, leftmost, 60 fires; exact = `E J ⟶* E`, eventual = via a fixed point R):

    junk J          exact  eventual  example
    --------------  -----  --------  --------------------------------------------
    C               682    2815      C C x  (1 fire)
    S                 5       3      C (S (C C)) (C C)  (3 fires)
    C C               5     148      C (C C) (C C)  (2 fires)
    C C C             2       6      S C (C C) (S S C)  (15 fires, S-bearing)
    S S               0       2      via R = C (C (C C) (C (C (C S C) C))) (C (C (C S C) C))
    S C               0       0      —
    D = S (C C)(C C)  1       0      C (C C C) (C C C) = the TOWER BASE  (8 fires)
    mill B2           0       0      (862,118 terms ≤ 9 leaves, Stage 366)
    reader J          0       0      (129,958 terms ≤ 8 leaves, Stage 366)

The base eats the driver: `sc_eat_D : base D ⟶⁸ base` (pinned; Stage 361's zero-burn
`base D D ⟶¹⁶ base` was two eats), so `base D^k ⟶* base` for every k (`sc_D_trail_clears`).
Eatability tracks the S-content and the arity of the block: atoms and C-only blocks are
eaten by C-only eaters; `S`-bearing blocks (`S S`, `S C`, the engine cores) resist —
`S C` has no eater at all at this size, and `S S` only an eventual one.

SUBSTITUTION 2 — schedule: leftmost → any path (bounded BFS, `scReachCapped`). The mill's
block against all 550 terms of ≤ 5 leaves, depth 18, size cap 60: ZERO hits. The atom `S`
against 3,238 terms of ≤ 6 leaves: exactly the two leftmost eaters, no others. Where the
forced march finds no eater, no other schedule does either at this size — confluence pulls
the paths back together, and C24 is not an artefact of the leftmost restriction.

SUBSTITUTION 3 — numeral material: `(C C)^k` → the MILL layer `(C C)(C ·)`, over the mill's
core and a marked variant, alphabet {S, C, `C C`, D, K, P, `C K`, `C P`}
(`probes/stage367b_mill_loops.lean`; 200 fires; hours of runtime — mill-shaped terms are
large): one counter ≤ 4 macro leaves, 10,640 contexts, 3,091 uniform exact loops, ALL Δ = −1;
two counters ≤ 5 macro leaves, 147,298 contexts, 76,108 uniform loops, Δ ∈ {−1, −2}, none
≥ 0. So the mill numeral obeys the same law as `(C C)^k` in EXACT loops: it grows only by
shedding. THE ATOM-SHEDDING DETECTOR (`probes/stage367c_atom_shedding.lean`: recurrence
modulo trailing bare S/C arguments, same alphabet and sizes) — identical counts, none ≥ 0:
at this size no mill-numeral engine grows while shedding only atoms.

SUBSTITUTION 4 — the CORE: an atom-cored tower, so that the burned copy ends as eatable
junk. First attempt with bare `C` as the core is a lesson recorded: `C C C` then IS the
height-one numeral, every prefab in the alphabet reads as a tower, and the detector reported
615 zero-delta and 13 plus-one "loops" — the visible ones all single C-fires rotating
prefabs. Rerun with core `C C` (inert, a pinned eater, not a subterm of any alphabet atom)
and a rerun of the atom-core search printing only the +1 cases are running; appended below.

Core `C C`, ≤ 4 macro leaves, one counter: 15,084 contexts, 1,203 uniform loops, Δ ∈ {−1, −2,
−3}, none ≥ 0. The eatable core does not buy growth at this size; the 5-leaf run (474k
contexts) and the +1 rerun are pending.

Core `C C`, ≤ 5 macro leaves, one counter: 474,354 contexts, 45,015 uniform loops, Δ ∈ {−1,
−2, −3}, none ≥ 0. And the atom-core +1 cases, rerun with their states printed: all thirteen
are a `C C` prefab from the machinery landing on a bare head `C` that counted as a
height-zero tower — e.g. `C X (C C C) X → C C C X (C C C) X` with `X = S (C C) (C C C)` —
and the term normalizes 23 fires later. Artefacts, on the record.

STAGE VERDICT. Four substitutions tested; none produced growth with launderable junk.
Eaters exist for dead junk and are pinned; seed junk resists at every size reached; the
mill numeral cannot grow in exact loops any more than `(C C)^k` can; an eatable core does
not change that. THE JUNK–GROWTH TRADEOFF stands with both halves censused (C23, C24) and
its mechanism pinned (K1–K3, the eaters, `sc_countS_erosion`). What the ideonomy pass
leaves as the live construction route is the one substitution NOT yet run: junk PLACEMENT
— an engine that drops its residue where the Stage-178 burn phase re-reads it, Bennett's
uncomputation in {S,C} — and, on the proof side, the S-budget identity Σ countS(x_i) = s
for exact loops, which is what makes every self-reproducing driver D-shaped.

### Stage 368: THE COPY BUDGET pinned; junk placement inside the mill tested; the macro eater search

THE COPY BUDGET (Stage 368 section of `SCDecidability.lean`, six `Audit.lean` pins). A path is
RECORDED fire by fire (`SCPath t u l`: `none` for a C-fire, `some x` for an S-fire that copied
`x`; every counted path is a recorded path, `scPath_of_stepsN`, by `scStep_split`). Then,
exactly:
 · THE LEAF IDENTITY `scPath_leaf`: `|u| + #fires = |t| + Σ|x_i|` — every fire consumes one
   leaf as its head; only S-fires put leaves back, and only as copies.
 · THE S IDENTITY `scPath_countS`: `countS u + #S-fires = countS t + Σ countS(x_i)`.
 · For a LOOP (`SCPath t t l`): `sc_loop_copies_its_fires` — the copied leaves number exactly
   the fires; `sc_loop_S_budget` — the S-fires copy exactly as many S leaves as there are
   S-fires. This is why every self-reproducing driver is D-shaped: one S, copied once per
   period, and why `D D` is S-neutral while the mill (three S-fires, five S's copied per
   revolution) must export the surplus as junk.
 · `sc_growth_costs_copies`: a path gaining `2Δ` leaves copies `n + 2Δ` in `n` fires;
   `sc_eating_costs_S_fires`: a loop `E J ⟶* E` fires at least `countS J` S's.
These are the accounting laws the whole 360–367 arc reasoned with, now theorems.

JUNK PLACEMENT (`probes/stage368b_junk_placement.lean`): the mill's residue `B2` inserted into
each slot of the mill state `T_1 (C T_1) T_2`, 700 forced fires. Trailing (the mill's own
choice): cycles, 14 blocks by fire 700. Inside the copy `(C T_1 B2)`: DERAILS — heights frozen,
never cycles again. Before the copy `(C B2 T_1)` or between the towers `T_1 B2 (C T_1) T_2`: the
block IS consumed — and the cycle dies with it (heights frozen at [2,1,0] / [1,0,2], the term
churning without counting). A dead `C C` block instead: before the copy it is absorbed and
the mill carries on shedding as usual; between the towers it rides along as a passenger;
inside the copy it derails into a machine that copies `C C`s (53 by fire 700). Bennett's
uncomputation does not come for free here: the descent can eat the seed only by ceasing to
be a mill. THE MACRO EATER SEARCH (`probes/stage368a_macro_eater.lean`: heads over the
15-atom driver alphabet at ≤ 4 macro leaves against `B2` and the reader's `J`, exact,
eventual, and a weaker KILLER test — does `E J` normalize with no more S than E) is running;
appended below.

THE MACRO EATER SEARCH, results. The mill's seed block against 6,990 heads of ≤ 3 macro
leaves and 260,115 of ≤ 4 (15 driver atoms, so 20–30 real leaves), 200 fires: exact eaters
0, eventual eaters 0, and — the weakest test — KILLERS 0: no head even normalizes `E B2` to a
term with no more S than E. The mill's junk is not merely uneaten; nothing small kills it.
The READER's block is different in kind: exact 0, eventual 0, but 660 killers among 6,990
heads (`BASE E4 · J ⟶* C C C`, `KILL BASE · J ⟶* C C (C C C)`, …): fed the right head, the
reader's junk dies into a C-only block, at the price of the head. Its only S-source is the
register `S S C`, which copies whatever it is fed; the mill's block carries a whole core.
So junk comes in GRADES — dead (eaten), killable (the reader's), and seed (the mill's) —
and C24 is sharpest for the seed grade. A search for eaters MODULO dead junk (`E J ⟶* E d₁…d_k`
with E eating each `d_i`), which is what a two-phase launderer looks like, is running.

EATERS MODULO DEAD JUNK — the two-phase launderer shape, `E J ⟶* E d₁ … d_k` with E eating
every `d_i`: the reader's block against 6,990 heads of ≤ 3 macro leaves and 260,115 of ≤ 4:
ZERO; the mill's block at ≤ 3: ZERO. Killable junk can be killed, but the killer does not
survive to kill again, at any size reached.

STAGE VERDICT. The accounting is now theorems (the copy budget). Placement inside the mill
kills the mill. Seed junk has no eater, no killer, and no two-phase launderer among a quarter
million driver-built heads; killable junk has killers but no persistent one. C24 stands with
its grades named. What the copy budget adds to the proof side: `sc_loop_S_budget` fixes the
S-shape of any launderer — an eater of a block with σ S's must, per block, fire σ more S's
than it copies — and `sc_loop_copies_its_fires` fixes its leaf economy exactly. A proof of
C24 for the seed grade would show these two budgets cannot be met while the head returns.

### Stage 369: THE TRADEOFF MAP — the standing reference for the constructive arc (Stages 360–368)

One problem: is storm→storm reachability in {S,C} decidable? The constructive arc attacked it
from the undecidability side — build the two-counter machine and see where it breaks — and
ended with the wall relocated and named. This section is the reference; the stage entries
above are the record.

THE OBJECTS.
 · Numerals. `(C C)^k base` (Stage 360; increment `C (C C) C · N ⟶² N⁺`, copy-free increment
   `C (C C (C C)) N C ⟶³ N⁺`, collector `N D D ⟶* N_0`, all pinned). Mill layers `(C C)(C ·)`
   over a nine-leaf core (Stage 240). `C^k` chains over `S C C` (Stage 158). Word cells and
   the phase-stored bit (Stages 172, 180). ALWAYS ASK WHICH NUMERAL: a counter result is a
   result about one encoding (Stage 366).
 · Drivers. `D D` (S-neutral, zero residue, peels `(C C)^k`). The mill core K with partner P
   (three S-fires and five S's copied per revolution; residue `C K P`). Every self-reproducing
   driver is D-shaped because a loop's S-fires copy exactly one S each on average
   (`sc_loop_S_budget`).
 · Junk, in GRADES. Dead (atoms, `C C`, `C C C`, `D`): eaten by pinned eaters, cleared in any
   quantity (`sc_eater_clears`). Killable (the reader's block): 660 one-shot killers, no
   persistent one. Seed (the mill's block): no eater, killer, or two-phase launderer among
   ~1.1 million heads up to ~30 leaves, under any schedule.

THE LAWS (pinned).
 · The prefab law K1–K3 (Stage 363): C-fires never create a `C C` and never raise the free-
   prefab count; S-fires create `C C`s only as copies of the duplicated argument. Layers are
   copied and moved, never made.
 · The copy budget (Stage 368): `|u| + #fires = |t| + copied leaves`; `countS u + #S-fires =
   countS t + copied S's`; a loop copies exactly its fires; growth costs copies; eating costs
   S-fires.
 · The gadgets: increment, peel, ride-along, collect, dispatch, the sequential two-counter
   program `N_a D D N_{b+1} ⟶* C N_b C`, the minting fire `D u ⟶² C (C C u) u`, the eaters.

THE CONJECTURES (censused, unproved).
 · C23 (THE LAYER LAW, Stage 362, re-scoped 366): under the forced schedule no exact-context
   loop nets a `(C C)^k` layer — ~270,000 loops, none ≥ 0 — and the same for mill layers
   (Stage 367, 79,199 loops). Growth censuses over ~1.3 million contexts and up to 900 fires:
   every rise is a one-shot prefab supply.
 · C24 (THE LAUNDERING CONJECTURE, Stage 366, graded 368): no engine's SEED junk has an
   eater. Killable junk has no persistent killer either.
 · C22 (THE INDEPENDENCE OBSTRUCTION, Stage 360) is where these meet: two counters that are
   both independently driven and faithfully forced. The mill is a one-counter machine whose
   second tower is a copy reset every revolution (Stage 366); Stage 162's lockstep law is the
   same fact by census.

THE TRADEOFF. Numerals that collect cleanly cannot grow in a loop; numerals that grow shed
junk per increment; the junk that growth sheds is seed junk, and seed junk is not laundered.
The mechanism is one sentence: a layer is a copy, an S-fire makes two, and the twin goes
either into the burn that undoes the loop or into a residue that nothing eats. Bennett's
uncomputation — lay the history down so a consuming phase reads it back — is the only known
shape for evading it, and inside the mill the descent eats the residue only by ceasing to
count (Stage 368).

WHAT WOULD MOVE THE PROBLEM.
 · Undecidability side: ONE of — a growing numeral whose residue is dead-grade; a persistent
   killer for the reader's grade; an eater for the mill's block above 30 leaves; a
   non-leftmost path that launders (bounded BFS found none, but only to depth 18).
 · Decidability side: a proof of C24 for the seed grade from the two loop budgets — an eater
   must fire σ more S's than it copies while returning to itself — or a proof of C23 for the
   mill numeral, which is the single-clock lemma in the encoding that actually grows.
 · Either side: the history wall (Stage 319) is now C24. A reachability target cannot be
   fixed by a machine whose run length is written in seed junk; the reduction needs a
   numeral system on the other side of the tradeoff, and none has been found.

METHOD NOTES FOR THE NEXT ARC. Probes live in `probes/` and run with `lake env lean`; commit
them with the stage. Validate a detector on a known machine before trusting a census (the
peel loop; the mill). Never use a bare atom as a tower core. Homeomorphic embedding is
correct and exponential — do not census with it unmemoized. Output is buffered until Lean
finishes; estimate runtime from term size, not context count (mill-shaped terms cost hours).

### Stage 370: IDEONOMY ON THE TRADEOFF MAP — the trichotomy; the Stage-158 counter is a junk-free grower

Three ideonomy passes over the Stage-369 map (tuples: lift + cross-domain with a chart; substitution
+ cross-domain with a spectrum; dimension-identification + tree-finding with a tree). One fact was
checked first because a chart cell depended on it: the Stage-158 COUNTER `S (S S S) C (S C C)` has
EXACTLY FIVE spine members through 6,000 forced fires — three `C`-chains over the three-leaf base
`S C C` and two fixed members of 10 and 8 leaves (`probes/stage370_counter158_members.lean`).
All growth is in the chains; two are twins (75 and 77 at step 6,000), the third is the working
copy being burned. It is a JUNK-FREE GROWER with locked twins.

THE TRICHOTOMY. An S-fire makes two copies; the twin has three fates, and each fate is one of
the map's conjectures:
 · BURNED — no growth. Exact loops that burn the twin lose layers (C23; true by census for
   `(C C)^k` and mill layers, FALSE as a universal — the Stage-158 chains grow).
 · KEPT — growth in LOCKSTEP. The twin is a second live counter (Stage 158, Stage 159's twin
   towers), or the next driver (`D D`: the twin of `D` is the next `D`), or inert storage
   (the reader, Stage 179). This is C22.
 · EXCRETED — growth with SEED JUNK. The mill: working copy burned, driver's twin excreted as
   a parked core. This is C24.
Growth forbids burn; independence forbids keep; a fixed target forbids excrete. The Minsky
cell — one counter, burned twin, no junk — is the empty one.

JUNK VIRULENCE is a spectrum, not three grades: self-erasing (impossible here) — inert (atoms,
`C C`, `D`: eaten in 1–8 fires) — digestible (the reader's block: 660 one-shot killers) — toxic
(the mill's block: derails any machine it is placed in) — infectious (a `C C` in the mill's copy
slot: 53 copies by fire 700). Every position was measured under the forced schedule only.

THE TREE surfaced two empty leaves that are one idea: a grower whose excreted core is its own
next driver — junk-neutral excretion, the `D D` principle applied to growth. The mill excretes
a core because its cycle needs one and the twin tower delivers two. The copy budget fixes the
design: two S-fires per cycle, a two-S driver copied once, the tower copied once
(`sc_loop_S_budget`). Not yet tried; it is the construction the arc never ran.

Method corrections to the map: state every conjecture with its numeral and its schedule; the
Stage-158 counter joins the map as the KEPT cell's witness; the lifted shape is the garbage
theorem of conservative logic (Fredkin–Toffoli), with the eater standing in for Bennett's
backward run.

### Stage 371: THE SELF-FEEDING GROWER SEARCH — negative at four macro leaves; the chain numeral is undetectable

The construction Stage 370 named: a grower whose excreted core is its own next driver. Searched
as exact-context loops with Δheight ≥ 0 over a 14-atom alphabet carrying the mill's parts (K, P,
`C K`, `C P`), its excreted block `B2` as an atom (a spare core the context can hold), and four
two-S drivers (`S (S C C) (C C)`, `S (C C) (S C C)`, `S S (C C)`, `S (S C) C`) so two S-fires per
cycle can balance the S budget (`probes/stage371_grower_mill.lean`, 56,084 one-counter contexts
of ≤ 4 macro leaves, 250 fires).

Two modes, because the first run taught something. COUNTER mode demands uniform behaviour from
three starting heights; that is right for a counter with an input and wrong for a grower — the
Stage-158 counter itself, present in the chains alphabet as the 4-leaf context `S (S S S) C A`,
is seen growing (Δ = +3 over its towers from the zero start) and then EXCLUDED because it runs
only from its own start. GROWER mode: one start, no uniformity, every Δ ≥ 0 loop printed with
its states.
 · Mill layers over K — counter mode: 15,565 loops, all Δ = −1; grower mode: 6,759 loops, all
   Δ = −1. No self-feeding grower at this size.
 · `C`-chains over `S C C` — counter mode: 26,500 loops, Δ ∈ {−1, −2}; grower mode: 7,326 loops
   with Δ ≥ 0 (+2: 3,112; +3: 4,212), EVERY ONE a period-1 artefact: in this numeral a layer is
   a bare `C` applied to anything, so a single C-fire's permuter reads as a layer gained. The
   chain numeral cannot be censused by the detector; the Stage-158 counter's growth must be
   measured by member structure (Stage 370), not by this abstraction. Method note added.

The five-macro-leaf mill run with a reduced nine-atom alphabet (459,354 contexts) is launched
and will be appended.

**Appended: the five-macro-leaf mill run.** Nine atoms (S, C, `C C`, D, K, P, `C K`, `B2`,
`S (S C C) (C C)`), grower mode, 474,354 one-counter contexts: 69,367 uniform loops, every one
Δ = −1. No self-feeding grower up to five macro leaves of mill machinery with a spare core
available. Together with Stage 372 (no single-copy descent, no layer eater), the construction
the tree pointed at has no instance in the space the tools can reach.

### Stage 372: NO SINGLE-COPY DESCENT, NO LAYER EATER — the mill's second core is structural

Working the mill's six fires by hand locates the residue exactly: fire 2 (`S C (C K) P →
C P ((C K) P)`) wraps the SECOND core copy around P's twin. The second core exists because the
descent (`sc_mill_descent`) needs two tower copies — the second copy's layers are consumed as
permuters while the first peels. So the self-feeding grower reduces to one of two gadgets:
 (1) a SINGLE-COPY DESCENT — a fixed Z with `L x Z y ⟶* x Z y`, replacing the second copy;
 (2) a LAYER EATER — a head Z with `Z (L x) ⟶* Z x`, peeling an ARGUMENT tower and surviving.
Searched (`probes/stage372_single_copy_descent.lean`), each required to work for two different
x so no accident of one core counts, sanity-checked against the real two-copy descent (6 fires)
and the `D D` head-side peel (7 fires):
 · single-copy descent, mill layers, Z ≤ 8 leaves (129,958): ZERO; `(C C)` layers: ZERO.
 · layer eater, mill layers, Z ≤ 9 leaves (862,118): ZERO; `(C C)` layers: ZERO.
A tower in argument position is inert; to lose a layer it must be made the head and given an
argument, and no small head that does so comes back to itself. Layers are peeled only by the
tower acting — `N D D`, the mill's own descent — never eaten from outside at this size. The
mill's second core is therefore not a design accident but the cost of descending with the
tools that exist: one copy to peel, one to permute with, and the survivor's core is the junk.
The self-feeding grower would need a descent gadget that does not exist below ten leaves.

### Stage 373: THE PEEL LAW — a layer is lost only when the tower itself acts (pinned)

Stage 372's census finding — towers are peeled only by acting, never eaten as arguments —
is a one-fire structural fact, and it is now a theorem, the complement of the prefab law.
K1–K3 (Stage 363) say where layers COME FROM: copies of `C C`, landed by a C-fire that spends a
free prefab. The peel law says where layers GO (Stage 373 section of `SCDecidability.lean`,
four `Audit.lean` pins, footprint [propext, Quot.sound] throughout):
 · `scStepS_layers_mono` — an S-fire never destroys a layer.
 · `scStepC_layers_drop_le_one` — a C-fire destroys at most one.
 · `scStepC_peel_of_drop` — a C-fire that loses a layer is a PEEL: its redex is
   `C C N z → C z N` with `N` a tower over the base and `z ≠ C`; the tower is the HEAD.
   (`SCPeel b` is the new relation: that redex at any depth.)
 · `sc_layer_lost_is_peel` — for any step: if the layer count falls, the step is a peel.
A tower in argument position is never touched by a fire except to be permuted or copied
whole. It loses a layer only after being made a head and given something other than a `C`
(a `C` it eats and stays: `sc_eat_C`). This is why no head of ≤ 9 leaves eats layers off an
argument tower (Stage 372), why the `D D` driver and the mill both work by putting the tower
at the head, and why the mill needs two copies: the only peeler in the calculus is the tower
acting on itself, and something must supply its arguments.

Together the two laws bound every path's layer arithmetic: layers rise only by copying `C C`s
and landing prefabs; they fall only by peels. For an exact-context loop this gives Δheight =
(copied layers) + (landings) − (peels), each term now a count of a pinned event kind. The
disposal half of C23 is the statement that the peels forced by disposing of the copies
outnumber the landings; that is the one inequality still without a proof.

Method note, for the record: a bare `simp [h] at hd` that closes a goal can pull in
`Classical.choice`; the program's footprint standard caught it at `#print axioms`, and explicit
`simp only` lemma lists with `Decidable.em` case splits restore the clean footprint.

### Stage 374: THE OCCURRENCE LAW, S-half — towers are born by copying; bases can be assembled

The third local law, attempted in full and pinned in the part that is true. `scTowers t`
counts the maximal tower occurrences over the program's base. The draft claim "a C-fire never
creates a tower occurrence" is FALSE: a C-fire can ASSEMBLE the height-zero tower — the base
itself — from its parts, `C C (C C C) (C C C) → C (C C C) (C C C)` (`sc_base_assembled`,
axiom-free), and so can an S-fire, as `f x` or `g x`. Layers cannot be made (K1–K3); bases can,
from the eatable blocks `C` and `C C C`. Pinned (Stage 374 section, three `Audit.lean` pins):
 · `scStepS_towers_ge` — an S-fire adds AT LEAST the towers inside its copied argument;
 · `scStepS_towers_le` — and at most two more, the excess only assembled bases;
 · the counting lemmas beneath them: a tower is one occurrence; the count is superadditive
   on applications and subadditive up to one; S-headed spines and S-fire results are never
   towers; a term that steps is not a tower.
The C-half (a C-fire destroys an occurrence only as a DISPATCH, the base at the head) is left
unpinned this stage: its statement must now allow assembly, `Δ(towers) ∈ {−1, 0, +1}` with +1
only from parts and −1 only from a dispatch, and the proof is the same case analysis one
level larger.

THE THREE-LAW ARITHMETIC of any path, as it now stands (each term a pinned event kind or a
bounded remainder):
   Δ(layers) = copied layers + landings − peels                (Stages 363, 373)
   Δ(towers) = copied towers + assemblies − dispatches         (Stage 374, S-half pinned)
   |u| + #fires = |t| + copied leaves;  countS u + #S-fires = countS t + copied S's   (Stage 368)
The disposal half of C23 is the inequality  peels ≥ landings + copied layers  on exact loops;
the occurrence law was meant to supply it through  dispatches = copied towers + assemblies
and "a dispatched occurrence was peeled to zero first". That last clause is about a single
occurrence's history, not a count, and is the residual-tracking step the local laws do not
reach. Named, bounded, and the only thing standing between the pinned laws and C23.

### Stage 375: THE DISPATCH LAW — a tower occurrence dies only when the base itself acts (pinned)

The C-half of the occurrence law, in the form Stage 374 showed to be true. `scTowers` counts
maximal tower occurrences over the program's base; a C-fire moves it by at most one in either
direction (`scStepC_towers_le`, `scStepC_towers_ge`), gains one only by ASSEMBLING the base at
the redex (Stage 374), and loses one only as a DISPATCH — the base is the redex head,
`base w → (C C C) w (C C C)` (`SCDispatch`, `scStepC_dispatch_of_drop`). With the S-half:
`sc_tower_lost_is_dispatch` — for ANY step, if the occurrence count falls, the step is a
dispatch. Peels do not change the count (the peeled tower continues one layer shorter); an
eaten `C` does not; a tower moved to the head by a permuter does not. Footprint
[propext, Quot.sound] throughout, four `Audit.lean` pins.

The root case is one lemma (`scTowers_Cred`) proved by the additive method: the count is
superadditive on applications and subadditive up to one (Stage 374), so the fire's effect is
read off the three arguments, with the only drop in the branch `C (C C C) (C C C) z` — the
base with an argument. The congruence cases have one subtle branch: the inner fire can drop
the count while the enclosing `C C` completes a tower over its result, and the count still
drops by one; the dispatch is the inner one, and the proof recurses.

THE LOCAL LAWS ARE NOW COMPLETE, and every path's counter arithmetic is pinned event by event:
   Δ(layers) = copied layers + landings − peels            (prefab law 363, peel law 373)
   Δ(towers) = copied towers + assemblies − dispatches     (occurrence law 374–375)
   |u| + #fires = |t| + copied leaves;  countS u + #S-fires = countS t + copied S's   (368)
Every increase is a copy or an assembly from parts; every decrease is a peel or a dispatch;
and each of those four is a named redex shape at some depth. On an exact-context loop all
three left sides are zero, so peels = copied layers + landings and dispatches = copied towers
+ assemblies, exactly. The disposal half of C23 is then the single clause: **an occurrence that
is dispatched was peeled to height zero first**, so that peels ≥ Σ (heights of dispatched
occurrences at their birth) ≥ copied layers — the step from counts to histories.

Method notes, two: (1) `omega` closing a non-arithmetic goal by contradiction reaches for
`Classical.choice`; write `exfalso` first. (2) `repeat' split` cannot use facts hidden in
disjunctive hypotheses; additive lemmas on the counting function replace it.

### Stage 376: THE GROWTH BOUND — a counter grows at most by the `C C`s copied along the way (pinned)

The occurrence-tracking route was assessed before being built, and the assessment changed the
target. Even with "a dispatched occurrence was peeled to zero first" proved, the identities of
Stages 363–375 bound growth on an exact loop by the landings on the SURVIVING tower, and those
by the free prefabs copied — not by zero. A proof of C23 would still need to show that copied
prefabs cannot be extracted from their twins and landed while the context is restored, which
no local law addresses. So the theorem pinned this stage is the one the laws actually give,
and it is the theorem behind every census rise (Stage 376 section, three `Audit.lean` pins,
footprint [propext, Quot.sound]):
 · `scPath_CCs` — along any recorded path the `C C` count rises at most by the `C C`s inside
   the copied arguments, plus two per S-fire that copies a bare `C` (K1 and K2 lifted to paths).
 · `SCCtx` (contexts with holes), `SCCtx.fill`, `SCCtx.holes`, and `scCCs_fill`: the `C C` count
   of a filled context is the count with `S` in the holes plus one filler-count per hole, for
   any filler that is not `C`. `scCCs_tower`: a tower's `C C`s are its height plus the base's.
 · **`sc_growth_bound`**: a tower of height `a` in a one-hole context that reaches the SAME
   context at height `b` satisfies  b ≤ a + Σ_S (CCs in x_i) + 2·#{S-fires copying C}.
   `sc_growth_needs_copies`: the same from a counted path.
Every rise the growth censuses recorded (Stages 365, 367) was a one-shot supply of copied
prefabs; this is now the reason, as a theorem for ANY numeral whose layers are `C C` nodes and
any context. It does not make the bound zero on a loop: that is exactly C23's remaining
content — the copies' twins — and it is now stated as the gap between a pinned inequality and
a censused conjecture, rather than as a missing proof technique.

### Stage 377: THE GAP CENSUS — the three-law identity measured on live machines

Every fire classified by the pinned event kinds (S-copy with its copied `C C`s and layers;
C-landing; C-peel; C-neutral; assembly; dispatch) along real leftmost traces, and the identity
Δlayers = copied layers + landings − peels checked term by term (`probes/stage377_gap_census.lean`):

    machine                              fires  S   Δlayers  copied+land−peel   ΔCCs  copied CCs  twins never landed
    -----------------------------------  -----  --  -------  ----------------   ----  ----------  -------------------
    MILL, 12 revolutions                   468  36   (n/a: mill layers)          +60      192            132
    COUNTER `S (S S S) C (S C C)`, 2000   2000  89        0   0+0−0                 0        0              0
    D D peel, N_5 → N_0 (5 peels)           35   5       −5   0+0−5                −5       10             15
    D D collect to N_0                      51   7       −5   0+0−5                −9       12             21
    one-shot riser `E4 N_2`                  3   1       +3   2+2−1                +3        4              1
    minting fire `D N_2`                     2   1       +3   2+2−1                +3        4              1
    sequential `N_2 D D N_3` to NF          37   4       −3   0+0−3                −9        6             15

The identity holds exactly in every row where the `(C C)^k` numeral applies. Three readings:
 · THE COUNTER USES NO `C C` AT ALL. Its `C^k` chains copy zero `C C` nodes in 2,000 fires: the
   prefab law, the peel law, and the growth bound are silent about that numeral — a growing
   counter that lives entirely outside the `(C C)`-layer theory. Any general claim about
   {S,C} counters must cover chains separately.
 · THE TWIN WASTE IS LARGE. The mill copies 16 `C C`s per revolution and keeps 5 (its new layer
   and its excreted block); `D D` copies 2 per peel and burns all of them plus the layer. In no
   trace does a copied `C C` land on the surviving tower except in the one-shot riser, where
   the landing costs a tower copy that then peels.
 · THE GROWTH BOUND IS FAR FROM TIGHT on real machines, and C23 is the claim that on a loop it
   collapses to zero. The gap census gives the quantity to watch: `copied CCs − ΔCCs`, the twins
   that never landed. C23 ⟺ on an exact `(C C)^k` loop, every copied `C C` is a twin.

### Stage 378: IDEONOMY ON THE APPROACH — the normalization fork

Three tuples over the program's basic approach (negation, combination, substitution with a
timeline and an atlas; abstraction-lift in the secondary draws). The finding is a NEGATION of
one definitional property — "with a FIXED halting target":

**Exact reachability is blocked by two walls; weak normalization has only one.** A machine that
halts with a trail of inert junk blocks has NORMALIZED. The mill's block is a normal form, and
so is every trailing residue five arcs found. So the mill-style counter — whose growth is a
theorem (`sc_mill_eternal`) and whose junk was the whole obstacle — is admissible in a reduction
from a halting problem to WEAK NORMALIZATION of {S,C}. C24 (laundering) and the history wall
apply to a fixed target; they do not apply to "does t reach a normal form". The remaining wall
on that problem is C22 alone — independence/lockstep in the growing encoding — and for a tag
system rather than a two-counter machine the control question is one queue plus a dispatch,
not two independent counters. The program holds the parts: mill towers (240), the four control
primitives (164–176), the zero-test dispatch (172), the biodegradable FIFO (Stage 140s).

THE TIMELINE OF SIBLINGS: Kripke 1959 (R→ decidable: contraction without weakening tamed by a
WQO — Curry's lemma bounds the copies a proof needs); Minsky/Landauer 1961; Araki–Kasami 1977
(reset nets: reachability undecidable, coverability decidable); Mayr 1981 / Kosaraju 1982 (VAS
reachability DECIDABLE); Urquhart 1984 (R undecidable); Abdulla–Jonsson 1996 (lossy channels);
Leroux 2011. Every decidable sibling bounds copying by a WQO or an inductive invariant; every
undecidable one gained a reset or a transfer. {S,C} has doubling and no erasure — the affine-net
position: coverability decidable (Stage 357), reachability open, no sibling suggesting it is
decidable. The program has never spent a stage on the normalization fork.

THE ATLAS (rewriting / WSTS / proof theory / conservation / computability / geometry pages)
agrees on one invariant: copying is the only source of growth, heads are the only sink, and the
two obstructions are what a FIXED TARGET does to that budget. The proof-theory page names the
route on the reachability fork that matches a decidable sibling — a CURRY LEMMA FOR REDUCTION:
if t reaches u then some path copies each subterm boundedly (the copy budget is the one pinned
fact of that shape). The conservation page names the invariant behind five arcs of "junk":
consumption is by heads only; a block is disposable exactly when it can be brought to the head
with enough arguments, repeatedly, without spawning more than it removes.

RECOMMENDATION. Fork B: attempt a reduction from a known undecidable halting problem to weak
normalization of {S,C}, junk allowed, with mill towers for counters or a queue for a tag
system, treating C22 in that encoding as the single remaining question. Fork A (exact
reachability) keeps the Tradeoff Map and its named quantity and waits for either a Curry lemma
or a construction that fork B may yield as a by-product. Method: the forced march is
normalizing, so weak normalization is a single deterministic machine's halting — the existing
loop and growth detectors are normalization oracles on finite prefixes and transfer unchanged.

### Stage 379: FORK B opens — the specification, and the first gadget gap is sharp

The normalization fork has a design document (`docs/superpowers/specs/2026-09-19-normalization-
fork-design.md`): target theorem — weak normalization is undecidable for {S,C}, by a reduction
from 2-tag halting in which `M halts on x ⟺ enc(M, x) reaches a normal form`; machine model — a
two-stack queue machine over the program's words (`scWord`: σ₁-cell `C C · rest`, σ₂-cell
`C (C C · rest)`); a gadget inventory naming what is pinned (pop-and-dispatch
`scWord_step_false/true`; persistent traversal `scRun_step`; push `sc_tower_inc`; write
`sc_reg_write`; zero test; the mill counter; the fate machine as the one-bit case) and what is
open (persistent dispatching arms; the reversal loop; production append; the halting arm); a
six-step composition plan; and three failure modes, of which C22-in-this-encoding is the one
wall the fork keeps.

THE FIRST OPEN GADGET, censused (`probes/stage379_dispatch_arms.lean`): arm pairs `(β₁, β₂)`
such that, for BOTH symbols and two test words each, `scWord E (c :: w) β₁ β₂ ⟶*` a state whose
spine is `scWord E w β₁ β₂ · junk`, junk allowed and recorded. Arms ≤ 4 leaves, 10,404 pairs:
ZERO. Arms ≤ 5 leaves, 302,500 pairs: exactly ONE — `(D, D)`, zero junk, the pair `scRun_step`
already pins, which discards the symbol. No pair of DIFFERENT arms persists at this size, and no
persistent pair leaves symbol-dependent junk. The dispatch itself is pinned and free; what does
not exist below six leaves per arm is a pair that both remembers which symbol it read and
survives to read the next. That is the composition gap of Stage 175 (the persistence problem)
met again from the normalization side, and it is where fork B's first construction must go.

**Appended: one arm fixed to `D`.** The other arm over all 20,134 terms of ≤ 7 leaves, in both
orders (40,268 pairs): the only persistent pair is again `(D, D)`. At this scale, persistence
across both symbols forces both arms to be the self-copier, and the self-copier forgets. The
first construction of fork B is therefore a designed object, not a censused one: a pair that
persists AND differs needs more than seven leaves in at least one arm, or a different
architecture — identical arms with the effect carried elsewhere (the spec's step 2: a second
word as payload, the symbol read off which arm becomes the head).

### Stage 380: ARM-PAIR AUTOMATA — no finite-state control in the arms below six leaves

The dispatching arms need not return to themselves: with arms `(D, X)` a σ₁-cell leaves
`rest X X` and a σ₂-cell leaves `X D rest`, so the arm pair is a CONTROL STATE and the word is
an input tape. The right object is a finite closed orbit of arm pairs under both symbols — a
finite automaton reading the word, junk allowed — which is exactly the control a tag machine
needs (`probes/stage380_arm_automata.lean`).

A first detector with a fixed probe tail reported 72 closed orbits of 3–8 states among 10,404
seeds. Every one was an artefact worth recording: the σ₂-cell traversal hands the REST of the
word to an arm, arms such as `S C C` copy it, and the "states" were arms holding copies of the
tail — the reader's junk-is-storage (Stage 179) mistaken for control. With two different tails
required to give the same transition and the end marker forbidden inside the new arms: arms ≤ 4
leaves, 10,404 seeds, closed multi-state orbits ZERO; arms ≤ 5 leaves, 302,500 seeds, ZERO. The
only closed orbit is the one-state `(D, D)`, which forgets.

Two formulations of fork B's first gadget — a self-returning differing pair (Stage 379) and a
finite orbit of pairs (this stage) — have no instance with arms of at most five leaves, nor with
one arm `D` and the other of at most seven. What persists forgets; what remembers absorbs the
word and does not persist. This is C22 in the queue encoding: the control cannot both carry a
bit across a pop and survive the pop, at these sizes. The fork's next step is a designed control
above seven leaves, or a third architecture in which the state lives in a register the arms
consult (the fate machine's latch, Stage 182) rather than in the arms themselves.

**Appended: macro arms.** Arms built from the 16-atom driver alphabet at ≤ 3 macro leaves (up to
~25 leaves), paired with `D`, with themselves, and with `C C` — 42,320 seeds, tail-independent,
marker forbidden in states: 99 closed multi-state orbits. Classified by strong connectivity:
ZERO strongly connected; all 99 have a sink. Every one has the same shape, e.g. seed
`(S (C C) (C (C (C C))), D)`: reading σ₁ sends the pair to `(D, D)` forever; reading σ₂ sends it
to `(X, X)` forever; both are absorbing. The arms record the FIRST symbol and then forget all
later ones — the Stage-161 "bit consulted once, at build time", here at run time but still
once. There is no re-consultable control in the arms at these sizes: what a queue machine
needs is exactly the strongly connected orbit, and none exists below ~25 leaves of arm.
FORK B's first gadget is therefore empty in three formulations (self-returning pair, finite
orbit, macro orbit), and the wall it meets has a name already: C8's re-consultable read, i.e.
C22 in the queue encoding. The fork keeps its spec; its next move is a designed control that
stores the state in a consulted register (the fate machine's latch) rather than in the arms.

### Stage 381: THE BLIND-ARM LEMMA, and readers that see the second symbol

Why the arms of Stages 379–380 could not both remember and persist is a one-fire theorem
(`scWord_true_swap`, axiom-free): a σ₂-cell at the head with arms `(β₁, β₂)` fires ONCE into the
σ₁-cell with the arms swapped. So the two symbols differ only in which arm acts, and with EQUAL
arms they are the same term one fire apart (`scWord_blind`, `scWord_blind_future`): a word read
by identical arms leaves no trace anywhere — not in the arms, not in the rest, not in any
passenger. The symbol survives a pop only if the arms differ.

Yet identical arms CAN read past the first symbol, because their action produces two different
continuation arms. THE WORD-MEMORY CENSUS (`probes/stage381_word_memory.lean`): every head of ≤ 6
leaves (3,238) against the fourteen words of length ≤ 3, in three placements (`H (word)`,
`word H H`, `word H D`) and two end markers, first at 300 fires, then validated at 5,000 fires
with fates classified (normal form / repeated state / size blow-up / running):
 · `word H H` with `H = C (S S S) C`, marker `S S`: the word normalizes exactly when its SECOND
   symbol is σ₂ — at lengths 2, 3, 4 uniformly (`gg11gg11gg11gg11` at length 4); length-1 words
   grow. The head skips one symbol and decides on the next.
 · `word H H` with `H = C (S (S S)) C`: at length 3 decides on the third symbol; at length 4 the
   rule involves symbols two through four (`gggg11gg11gg1111`).
 · `H (word)` with `H = S (S S C) C`: decides on a pattern of symbols one and two
   (`g1ggg111` at length 3, `g1gg1gggg1ggg111` at length 4).
 · with the mill core as marker, several heads run past 5,000 fires without normalizing, growing,
   or repeating a state — eternal-looking but unclassified.
These are the first readers in the program whose FUTURE depends on more than one symbol. The
open question, answered by the Nerode analysis appended below, is whether any of them keeps
reading — a reader with a recurrent, undecided state — or whether each decides at a fixed
depth and freezes, which would be the one-shot read of Stage 380 delayed by one symbol.

**Appended: the Nerode classes (prefixes ≤ 3, suffixes ≤ 2).** They do not freeze. With
`C (S S S) C` as both arms: four classes among the fourteen prefixes, two of them UNDECIDED —
the one-symbol prefixes, as the second-symbol rule requires, and the prefixes `ftt`, `ttt`, whose
future still depends on what follows (the suffix `ff` sends them eternal, every other short
suffix normalizes). So the surface rule "normalizes iff the second symbol is σ₂" is broken at
`fttff`: the reader carries a live state three symbols deep. `C (S (S S)) C`: seven classes,
SIX undecided — nearly every prefix of length ≤ 3 leaves the future open. `S (S S C) C` in the
`H (word)` placement: seven classes, six undecided. These are readers with several live states,
built from identical arms of five or six leaves, and they are what Stage 380's arm-pair census
could not see: the state does not live in a persistent arm PAIR but in the evolving whole. The
depth profile — whether undecided prefixes exist at every length, i.e. whether the reader is
recurrent — is appended below.

**Appended: the depth profile, the marker, and what the reader actually does.** Nerode classes
for `C (S S S) C` at lengths 4–7 (suffixes ≤ 3): 7, 12, 20, 38 — growing without sign of a bound.
But with an INERT marker (`C`, or the tower base) every word normalizes and there is one class at
every length: the "memory in the future" belonged to the marker `S S`, a live combinator once it
holds two arguments, running a second computation on what the traversal left behind. Method
note: `S S` is not an inert end marker; use `C` or the base.

What the traversal leaves behind is the finding. With marker `C`, `word(w) H H` for `H = C (S S S) C`
normalizes to a PARKED PAIR `C A_w B_w` whose components record w[1..] — the first symbol never
matters (the blind-arm lemma), everything after it does: distinct residues by length 1..8 are
1, 2, 3, 6, 15, 26, 52, 94, largest 7 to 28 leaves. The components are small pieces including
genuine words over the base `C C C` in the program's own cell encoding (`word[]`, `word[f]`,
`word[t]`) and fragments (`S C C`, `C C`, `C (C C (C (C C C)))` — a σ₂-cell over a mill layer).
A five-leaf arm pair is a TRANSCRIBER: it consumes an input word and writes an unbounded, nearly
injective record of it into storage, with no persistence machinery at all — the arms' own
evolution is the machine and it ends in a normal form. This is the reversal step of the
two-stack queue (spec, step 3) found rather than built, in a mixed encoding. Stage 382 searches
for a transcriber whose output is a clean word.

### Stage 382: CLEAN TRANSCRIBERS — none below seven leaves; the mixed one stands

The Stage-381 transcriber writes its record in a mixed encoding (words over `C C C` beside
fragments). A queue machine needs the output to be a traversable word again. Search
(`probes/stage382_transcriber.lean`): arm pairs `(β, β)`, `(β, D)`, `(D, β)` for β ≤ 6 leaves,
9,714 pairs, inert marker `C`; the residue must decode as `scWord base v` — as a whole, or as a
component of a parked pair `C A B` — over one base and one position for all fourteen test words
of length ≤ 3, with at least four distinct outputs. ZERO. (The Stage-381 pair's residues all
decode individually, 14 of 14, but across different bases and positions — that is what "mixed
encoding" means.) No recognized law — reverse of the tail, the tail, the reverse, the identity —
appears at this size.

Where fork B stands after four stages: its control cannot live in a persistent arm pair
(379–380: the blind-arm lemma, pinned, says why); its memory CAN live in the residue a traversal
leaves (381: the transcriber, unbounded and nearly injective); and the residue's encoding is not
yet one the machine can read back (382). The queue machine's cycle is therefore: traverse the
front word with transcribing arms, leaving a parked record; unpark the record and traverse it
with arms that transcribe it back into a word. Whether a pair of transcribers exists whose
composition is a clean word-to-word map is the next question, and it is a search over pairs
of arm pairs — the composition of two Stage-381 objects — rather than over single arms.

### Stage 383: THE ARM CALCULUS — and the first persistent multi-state reader (pinned)

Pop-and-park is free: with inert atoms as arms, `word(σ₁::w) S C` normalizes to `S C · word(w)`
and `word(σ₂::w) S C` to `C S · word(w)` — the symbol recorded as the ORDER of two arms in front
of the parked tail (6,382 such pairs ≤ 5 leaves; this is the dispatch theorem itself). The only
question is relaunch, and working it by hand gives the calculus behind every census of this
fork. Three laws, all axiom-free and uniform in the word and the arms:
 · SWAP (Stage 381): a σ₂-cell fires once into the σ₁-cell with the arms swapped.
 · ROTATE (`sc_arm_rotate`): an arm that is a σ₂-cell over a payload, `C (C C v)`, acting first
   brings the word back to the head with arms `(β, v)` — five fires, one wrapper unwrapped.
 · REFILL (`sc_arm_refill`): the self-copier `D` acting first brings the word back with `(β, β)` —
   seven fires.
Define the countdown family `A 0 = D`, `A (k+1) = C (C C (A k))`. Then the arm pair `(A i, A j)`
is a finite automaton over the word, with the transition table (verified by simulation,
`probes/stage383_countdown_reader.lean`, and given by the two laws):

    state     --σ₁-->      --σ₂-->
    (A0,A0)   (A0,A0)      (A0,A0)      the blind sink
    (A0,A1)   (A1,A1)      (A0,A0)
    (A0,A2)   (A2,A2)      (A0,A1)
    (A1,A0)   (A0,A0)      (A1,A1)
    (A1,A1)   (A1,A0)      (A1,A0)
    (A1,A2)   (A2,A0)      (A1,A1)
    (A2,A0)   (A0,A1)      (A2,A2)
    (A2,A1)   (A1,A1)      (A2,A0)
    (A2,A2)   (A2,A1)      (A2,A1)

Nesting depth never increases — reads unwrap, `D` copies — so every reader built this way is
eventually absorbed; that is the sink structure Stage 380 found (its arms were too small to
contain `A 1`, seven leaves). But depth is RESTORED by refill, and the σ₂ column has a cycle:
**`(A2,A2) → (A2,A1) → (A2,A0) → (A2,A2)`** — a counter modulo three that survives its reads.
PINNED: `sc_reader_cycle` (three σ₂ reads return the pair in twenty fires, for every rest of the
word), `sc_reader_cycles` (every `3k` σ₂'s, for every `k`), and `sc_reader_drains` (four σ₁'s
take `(A2,A2)` to `(D, D)`). The first persistent, multi-state, re-consultable reader in the
program — C8's "bit consulted repeatedly at run time" (Stage 161) exists, for a counter mod 3
over one symbol.

What it lacks is exactly what the laws forbid: σ₁ reads drain the depth and nothing re-wraps an
arm. Wrapping is `C (C C ·)` — a prefab landing plus a `C`, i.e. a K3 event — so a robust reader
needs a re-wrapper supplied by copying: the mill's incrementer `P` (`P x j ⟶⁴ x (C x) (C C (C x)) j`)
produces `C x` and a mill layer around it, and sheds junk, which the normalization fork permits.
Fork B's control is therefore a countdown reader plus a refuelling incrementer, and the next
gadget is the composition: an arm pair whose σ₁-read is answered by a `P`-copy that re-wraps.

### Stage 384: THE RELAUNCH LAW — where a new arm pair can come from (pinned); no re-wrapper

The countdown reader generalizes: `(A k, A k)` is a counter modulo `k+1` for every `k` —
`k` σ₂ reads rotate it down to `(A k, A 0)` and one more refills it (`sc_reader_down`,
`sc_reader_cycle_k`, axiom-free, uniform in `k`, the rest of the word and the marker). Stage
383's missing piece was a RE-WRAPPER: an arm whose σ₁ read restores the depth a rotate spends.
Two censuses, both empty:
 · re-wrapper search (`probes/stage384b_rewrapper_fast.lean`): pairs `(A i, X)`, `(X, A i)`,
   `i ∈ {1,2}`, `X ≤ 3` macro leaves over {P, K, D, C, C C, C P, C K, A0, A1, A2} (the mill's
   incrementer and its parts included), all 30 words of length ≤ 4: 8,880 pairs, 1,200 normalize
   on every word, ZERO keep the arm depth at or above its start on every word;
 · strongly connected arm automata (`probes/stage384c_strong_automata.lean`, Stage 380's
   detector with the countdown arms `D, A1, A2` as partners): 12,660 macro seeds (162 closed
   orbits), 19,428 seeds with `X ≤ 6` leaves (48 closed), 101,376 seeds with `X = 7` leaves
   (252 closed) — every closed multi-state orbit has a sink; ZERO strongly connected.
   (Rerun at Stage 385 without the detector's marker-in-arms check, which had rejected arms
   containing `S S`: 162 / 60 / 380 closed orbits, again all with sinks, zero strongly connected.)

The law behind the zeros is now a theorem. Fork B's control state is the arm pair `(W, Y)`
behind the word. By the spine dichotomy every step that lands `word(σ₁::w) W Y` has one of nine
sources (`SCRelaunchSource`, `sc_relaunch_law`) and every step landing `word(σ₂::w) W Y` one of
seven (`SCRelaunchSource2`, `sc_relaunch_law_true`):

    mutation      an arm (or the word's rest) stepped in place — never the forced step
    RELAUNCH      C word Y W  → word W Y          the arm calculus: both arms were already arguments
    TRANSCRIBE    S word g W  → word W (g W)       the second arm is a COPY of the first under g
    PUSH σ₁       C (C C) W (word w) Y → C C (word w) W Y        the word grew by a cell
    PUSH σ₂       C C W (C C (word w)) Y → C (C C (word w)) W Y  a wrapper born AT THE HEAD, applied
    PUSH+COPY     S (C C) g (word w) Y;  S C g (C C (word w)) Y   pushes whose first arm copies the word
    EAT-C         C C (word w) C W Y → C C (word w) W Y
    ASSEMBLY      S C g C W Y → C C (g C) W Y   (only when word w = g C — a corner of the marker)

Consequences for the reader problem. A relaunch never builds an arm: the new pair is two terms
that were already arguments (`RELAUNCH`), or a copy of one of them under a fixed `g`
(`TRANSCRIBE`), or the word itself grew. A wrapper `C (C C ·)` — the unit of state the countdown
reader spends per read — is created only as a σ₂ PUSH, at the head and already applied to its
first arm, where the next fire consumes it as a rotate; a stored wrapper must be copied whole.
So under σ₁ reads the total wrapper depth of the pair is non-increasing except through copies of
an arm that already carries it — and copying makes the arms equal (refill), which the blind-arm
lemma says forgets. This is C22 in the queue encoding, now with the mechanism pinned: what
persists (copies) forgets; what remembers (wraps) is spent. The census zeros are its instances.

What is NOT excluded, and is the next question: relaunch by DELIVERY — `C (word W) J Y → word W Y J`
with the word parked as an argument and the arms delivered separately (this is pop-and-park
followed by unpark; it appears in the law as the `RELAUNCH` case of a longer spine) — and
control kept in the WORD rather than the arms: a σ₂ PUSH is a wrapper born at the head, so a
machine that re-reads what it pushes (the two-stack reversal) stores its state as cells, which
the pinned pushes and pops move freely. The reader-as-arms formulation is closed; the
reader-as-stack formulation is open and is what the fork B spec's reversal loop needs anyway.

### Stage 385: THE NEW-ARGUMENT LAW and THE TWIN-FIRST LAW (pinned); control in the word

With arms-as-control closed, fork B's state must live in the words: the reversal step
`word(c::w) β₁ β₂ V ⟶* word(w) β₁' β₂' (cell_c · V) J⃗` with `V` the back stack in the third slot.
Two structural laws, both from the spine dichotomy, say what such a step must look like.

THE NEW-ARGUMENT LAW (`sc_new_argument_law`): after any step `t → u`, every spine argument of
`u` is (i) a spine argument of `t`, (ii) a spine argument of an argument of `t` (released when that
argument was called), (iii) a one-step reduct of an argument of `t` (a mutation, never the forced
step while the head has a redex), or (iv) `g x` for two arguments `g, x` of `t`. Case (iv) is the
ONLY way a new argument is built: **an argument enters another argument only by being copied.**
Heads never become arguments; arguments never nest except as the `g x` of an S-fire.

THE TWIN-FIRST LAW (`sc_twin_first`): a cell `C C V` that is new among the arguments (not an
argument before, not released from one, not a reduct of one) is `g x` with `g = C C`, `x = V`, the
step is `S f (C C) V rest → f V (C C V) rest`, and the twin `V` immediately precedes the new cell
in the spine. Pushing onto the back stack copies the back stack, and the copy lands in front.

Consequences, worked by hand and checked symbolically (`probes/stage385_pushperm_symbolic.py`,
`probes/stage385_pushhead_symbolic.py`; inert markers `b` partner, `r` word, `V` back stack):
 · to relaunch with the pushed cell in the third slot and the twin behind it, the S-fire's first
   argument must carry the word and both arms already packed: `S (C (C r Y X)) (C C) V ⟶³
   r X Y (C C V) V` — by the new-argument law the packing `C (C r Y X)` exists only if `r` was
   COPIED into an argument (a transcription) and then wrapped by three more S-fires, each with
   its own junk copy: a reversal step costs ≥ 5 S-fires and leaves copies of the word, of both
   arms and of the back stack as junk;
 · no arm pair ≤ 5 leaves is a persistent pusher (`probes/stage385_reversal_step.lean`: orbit
   closed under both symbols, back stack grown at every transition, uniform over two tails):
   0 among 312,904 seeds; a first run that rejected every arm containing the marker atom `S` was
   discarded — two differing tails already reject word-copying arms;
 · no head `H ≤ 8` leaves does it in one go: `H b r V ⟶* r X Y cell(V) …` has zero solutions
   among 129,958 heads (any `X, Y` free of `r, V`);
 · with an opaque partner no head rebuilds itself: a head is consumed as it fires and a copy of it
   as an argument must be `g x` from arguments — so persistent differing arms must each contain
   the other's material, the pattern the arm-pair censuses (379, 380, 384c) never found small.

The mill shows the way out (Stage 240, `sc_mill_turnover`): its program `K` sits at the CORE of
the numeral it copies, and the turnover `K (C K) M ⟶⁶ M (C M) (C C (C M)) B2` copies the tower
`M` — program included — and excretes a program copy `B2 = C K P` as junk. Program-in-the-data:
what persists is copied whole, and the copy carries the instructions. For fork B this suggests
cells that carry their own instruction and twin (a σ-cell `C C ·` whose payload is `Y (C Y) ·`),
so that popping a cell runs an instruction that pushes production cells each carrying copies of
the program taken from the twin, with the mill's K/P machinery as the template. The reader
problem (which production) is then decided not by the arms but by which instruction the popped
cell carries — the word is the program tape, and the alphabet is the set of instructions.

### Stage 386 (design, in progress): THE SELF-CARRYING CELL — verified primitives

Symbolic-marker searches close the small cases of every "instruction pushes a cell" shape:
no template pusher `Y Z b r V ⟶* r X⃗ (C Z V) …` among 862,118 heads `Y ≤ 9` leaves; no
continuation `Z r (b r) V ⟶* r X⃗ (C T V) …` after the word-copier skeleton `C (C (S Z))` among
1,506,568 `Z ≤ 8` leaves over {S, C, T} (`probes/stage385_*_symbolic.py`). The gadget is large
because it must be a quine: the instruction rebuilds itself from a twin it carries. Design so far
(`probes/stage386_design_checks.py`, every line checked by simulation with inert markers):

    CELL FORMAT      C (T D X C) · rest        T instruction body, D = C C T its DELIVERER,
                                               X the junk slot's content absorbed as payload,
                                               C a spare atom carried as a resource
    POP              C (T D X C) rest J V … → T D X C rest J V …       (one C-fire)
    DELIVER          S (C C Φ) (C C) D J ⟶⁷ Φ T D J                    (a bare T out of D; spare D)
    ASSEMBLE         Φ := S (C (C S) p) (C C);  Φ T ⟶⁴ p (C C T) (T (C C T))
                                               one S-fire, NO junk: the copied T goes into T D'
    WRAP (resource)  S f C X → f X (C X)       an external C atom serves as g
    REFILL           S f C C → f C (C C)       one C atom copied yields a C and a C C
    RELAUNCH         C S cell rest V A → S rest cell V A → rest V (cell V) A
                                               the twin V lands in the junk slot (twin-first)
    STATE FORMAT     word X V junk…            X = last twin, V = back stack; a 1-payload cell
                                               C (·) over a stack is inert, a 2-payload C X Y V fires

Constraints the design must respect, all consequences of the pinned laws: external arguments
can only be swapped in the first two positions (C-heads) or copied (S-heads), so junk created in
front must be consumed by the next head as its first argument or nested as a payload — every
S-fire's `f x` copy is therefore designed to be the material the continuation needs (the
assembler uses the copied `T`; the wrap uses the carried `C`); a loose copy `T D' X'` of the
instruction is a live redex and must normalize on its own once it runs out of arguments.
Open: the continuation `p` after ASSEMBLE, which must swap `rest` behind the absorbed twin,
nest the twin and a refilled `C` into `T D' X C'` (two S-fires), wrap with `C` (one S-fire), and
reach `C S cell rest V`. Estimated 30–40 leaves; to be synthesized phase by phase with the
symbolic simulator, then pinned as a StepsN theorem uniform in `rest`, `X`, `V`.

### Stage 387: THE MILL ROAD — the inserting layer, the read-and-push cell, and THE FLIP (pinned)

Trying the mill's own format (a read word with an exact copy of itself as baggage, eaten in
lockstep) as the carrier for pushes gave three pinned gadgets and one wall.

INSERTING LAYER (`scInsCell A x = S (S (C C A) C x)`, `sc_insert_layer`, 4 fires, axiom-free):
`Q (C Q) y ⟶⁴ x (C x) A y (C Q y)`. Read with its shadow, the layer relaunches the rest with a
shadow REBUILT from a copy of `x`, an item `A` inserted in front of the third word, and the old
shadow parked behind `y` as a register. Found by census: 292 such layers ≤ 9 leaves
(`probes/stage387_mill_layer_push.py`), the plain mill layer `C C (C x)` among 361 no-ops. It
refutes Stage 385's claim that no new junk can ever land behind the live slots: the copy `g x`
of an S-fire lands directly behind `x`. Its junk, however, is a copy of the whole remaining word
inside a register, and since the cell is not a normal form the register reduces to a running
copy of the machine — junk that computes. Layers that push ONTO the third word (`C a y` nested)
do not exist ≤ 8 leaves (2,245,415 cells, `stage387_push_onto.py`), nor do instruction layers in
the exact mill format (`X sh m y ⟶* m (C a y) m`, 637,763 heads ≤ 8, `stage387_mill_instruction_layer.py`).

READ-AND-PUSH CELL (`scReadPush a W' = S (C (C (C W'))) (C a)`, `sc_read_push`, 4 fires, axiom-free):
in format F1 = `W B J⃗` (read word at the head, back word first, dead junk behind),
`scReadPush a W' B ⟶⁴ W' (C a B) B`. A cell of the read word pops itself and pushes the cell
`C a ·` onto the back word; the stale copy of `B` lands behind the new back word as dead junk;
F1 is stable, the word has linear size, and every term involved is a normal form. This is the
spec's reversal step for the front word, with junk exactly where the normalization fork allows it.
The mechanism: the rest `W'` sits INSIDE the S-fire's first argument, and the head's own
arguments are laid down before the copied back word — that is how the copy is beaten to the front.

THE FLIP (`sc_pushed_read_flips`, 3 fires): the pushed cells are necessarily external-rest,
`C a B'` (a new argument is `g x`, so a pushed cell is `(C a) B` and nothing deeper). Reading one
in F1 with its natural pusher `a = C (C S (C p))` gives `B' X (C p X)`: the stale back word in
FRONT of the new one — format F2. Census (`stage387_pushed_cell_read.py`, 637,763 instructions
≤ 8 leaves): F1 → F1 zero, F1 → F2 eighteen (45 for two-level cells), F2 → anything ZERO. The
argument behind the zeros: an S-fire places the copy of the back word right after the head's own
arguments, and an external rest is behind the back word before the fire, so it is behind the copy
after; a junk slot in front of the back word can only be swapped one place or copied, never past
the back word. So the back word can be written but not read: after one pushed cell is consumed
the machine is in F2 and stops. THE WALL OF FORK B IN THIS ENCODING: READING WHAT YOU WROTE.

Status of the mill road. Positive: the front-word reversal step is pinned and clean. Negative:
the pushed word cannot be read back by cells of the same kind, and converting a pushed cell into
an own-rest cell needs five S-fires per cell with five stale copies to sink. This is C22 in yet
another guise — the two words cannot both be live — and it is now a sharp, checkable statement:
does any instruction read a cell in F2, i.e. relaunch `a J B' X ⟶* B' … (C p X) …` with only
bare copies elsewhere? None ≤ 8 leaves; the ordering argument says none at all unless the junk
slot is consumed as a head, which is a copy of the back word running.

### Stage 388: THE ITEM STACK — the forced march as a stack machine; the two-run search (negative)

INSERTING CELL (`scInsertCell A W' = C (C W') A`, `sc_insert_cell`, 2 fires, axiom-free, no junk):
`C (C W') A I⃗ ⟶² W' A I⃗`. A word of inserting cells is a program that pushes constants onto the
external list; at its end the core `C` hands control to the top item, `C I₁ I₂ I₃ → I₁ I₃ I₂`
(`sc_core_handoff`). Every term involved is a normal form and nothing is copied.

Read together with the spine dichotomy (`sc_spine_dichotomy`), the new-argument law and the
twin-first law, this is a clean description of the forced march as a machine:
 · the HEAD is the program word: pop-only (a cell fires and exposes its rest);
 · the EXTERNALS are one stack: push by insertion (own material laid down in front, free),
   pop by running the top item as the new head (the core's handoff);
 · S is "copy the third item, apply the second to it, run the first"; C is "swap items 2 and 3,
   run the first"; items are arbitrary terms, so the stack alphabet is infinite, but every new
   item is `g x` of two present items.
Fork B's question — is weak normalization undecidable — is exactly whether this machine can
hold two live stacks. The head word is pop-only; pushing onto it means nesting it, which copies
it (twin-first) and leaves the stale copy in front, and the stale copy blocks the next read
(THE FLIP, Stage 387). Pushing onto an external word has the same twin. So both routes to a
second live stack pass through a stale copy in the top position, and no small instruction reads
past it.

TWO-RUN SEARCH (`probes/stage388_twin_run.py`): if the pushed word is launched mill-style with its
own shadow, `B (C B) Y`, a pushed cell fires as `a sh B' Y` with `sh = C (C a B')` — its twin — so
the twin can be run deliberately, once by the head and once from the shadow. Instructions
`a ≤ 8` leaves (637,763) relaunching `B'` with `C p Y` and only bare copies elsewhere, in the
F-formats or in the mill format `B' (C B') (C p Y)`: ZERO.

Where the program stands after the mill road. Pinned and clean: read-and-push for the front word
(`sc_read_push`), insertion (`sc_insert_cell`, `sc_insert_layer`), handoff (`sc_core_handoff`),
the countdown readers, the arm calculus. Closed by law and census: control in the arms
(relaunch law), a second live word by pushing (twin-first + the flip), small instruction layers
in the mill format. The remaining constructive route is the turnover that converts a pushed word
into an own-rest word — five S-fires per cell with five stale copies to sink — and its cost is
exactly the cost the copy budget predicts. The decidability side is untouched by all this:
nothing found contradicts C22, and every wall met is C22 in a new guise.

Addendum (Stage 388b). The turnover route decomposes into two phases and the first is free:
DESTRUCTIVE READ (`sc_destructive_read`, 3 fires, no copies): a pushed cell with instruction
`C (C C p)` pops itself and lays its symbol `p` behind the top external, `C (C C p) q B' X ⟶³
B' q p X`, so a pushed word `C a₁ (C a₂ (… K₀))` reads down to `K₀ X pₙ … p₁` — its symbols as
an item stack, innermost on top, which is the order in which an own-rest word must be rebuilt.
The second phase, REBUILD, is where the twin bites: wrapping the word so far costs one S-fire per
level (four levels for `S (C (C (C W))) (C a)`; no rest-last own-rest cell `Z W' B ⟶* W' (C a B) B`
exists ≤ 9 leaves, 3,802,525 candidates), and every S-fire leaves the stale copy of the word so
far in front, between the new word and the next item; stale copies can be swapped one place, never
past the item. So the pushed word can be read (destructively) and the front word can push, but
the read symbols cannot be re-nested without the stale copies accumulating between the live word
and its input. This is the sharpest form of the wall reached: THE TWIN BETWEEN — after every
copy the stale copy sits between the live word and what it needs next.

### Stage 389: THE P/K CYCLE (pinned) and C25, THE HALVING LAW — pushed words read back at half speed

The twin between has a partial answer: kill the stale copy with the NEXT read. Two-level cells
`C (C a) ·`, two formats — F1 `W B J⃗` (back word first) and F2 `W X B J⃗` (a scratch item, then
the back word) — and two instructions:

    PUSH g = C S g      F1 → F2   C (C (C S g)) W' B     ⟶⁴  W' B (g B)        (`sc_push_cell`)
    KILL   = C (C S)    F2 → F1   C (C (C (C S))) W' X B ⟶⁵  W' B (X B)        (`sc_kill_cell`)

PUSH lays `g B` down behind the copied back word; the stale copy is the scratch. KILL copies the
back word to the front and pushes the scratch onto it as `X B`, which is dead when `X` is a
two-level word (`sc_killed_is_dead`: one frozen fire, then stuck). So (PUSH, KILL) is one push
with nothing but dead junk (`sc_pk_cycle`, 9 fires), all cells are normal forms, and — the point —
pushed words consist of PUSH- and KILL-cells, which are external-rest, and CAN BE READ BACK
(`probes/stage389_pk_cycle.py` reads a pushed word of four cells and hands off through the core).
Own-rest front words may also use INSERT h (`sc_insert_cell`) followed by two KILLs.

C25, THE HALVING LAW. A PUSH-cell read in F2 pushes onto the scratch (verified), and no
instruction ≤ 8 leaves reads a cell in F2 and pushes onto the back word (Stage 387 census; the
ordering argument: the scratch can be swapped one place or made S's `g`, never passed). So every
push must be followed by a KILL, which pushes nothing: a word of external-rest cells pushes at
most one cell per two cells read. A front word of `2m` cells yields a back word of `m` cells, which
yields `m/2`: every run of the two-word machine halts after logarithmically many rounds. This is
the constructive content of C22 in the queue encoding: the copy that every push makes must be
paid for with a read, and reads are the only budget.

What would refute C25: a two-level instruction that, read in F2, relaunches the rest with the
back word grown and the scratch dead behind it; or a pushed structure whose single read yields
two pushes (a frozen pair `C (C a) (C (C a')) B` yields one). Both are searchable and both are
empty at ≤ 8 leaves.

Also noted: the core handoff needs a fresh back word. `C C h` as core gives `B_new J h` (F2 with a
dead scratch and `h` as the new back word), but `h` must contain the next core: fresh cores
cannot be created, only nested in advance or copied.

Addendum (Stage 390): the second refuter of C25 is empty. Frozen pushed structures `C (C a) P`
over the rest, read in F1 (`probes/stage390_double_push.py`): 2,311,932 structures (`a ≤ 4`
leaves, payload `P ≤ 6` leaves over {S, C, p, q}) and none yields two cells over the back word in
one read; the frozen pair `C (C (C S)) (C (C q)) B Y ⟶⁴ B Y (C (C q) Y)` yields exactly one push
and the F2 state that needs a KILL. C25 stands at every size searched. The halving law is now the
program's sharpest statement of C22 on fork B: pushes cost copies, copies cost reads.

### Stage 391: THE ADVANCE LAW (pinned) and the kernel of C25 — the stale-first argument

`sc_advance_law`: a call that is not a mutation, with spine arguments `f g x rest`, produces
`args(f) ++ x :: (g x | g) :: rest`. So in one fire the first argument becomes the head, the second
stays second or is nested, ONLY THE THIRD ADVANCES, and everything behind the third is preserved
as a block behind at least two arguments. Two consequences carry every ordering argument of
Stages 385–390:
 · an argument moves toward the head only by being third, one place at a time, and every fire
   that moves it consumes as head whatever was first;
 · the copy made by `S f g x` lands immediately after `x`.

THE STALE-FIRST ARGUMENT (the kernel of C25, informal but now mechanical). After a pop the rest
word `r` is the first external. Any S-fire whose copied argument is the back word `b` has the
spine `S f g b …`, so `f` and `g` are exactly the externals ahead of `b`. As long as `r` is ahead
of `b` — which holds until a C-fire `C h r b → h b r` with own `h` swaps them — `r ∈ {f, g}`: either
`f = r`, the relaunch `r b (g b)` with the stale copy FIRST, or `g = r`, the frozen relaunch
`f b (r b)` in which `r`'s first argument is fixed as the current `b` forever. If instead `b` has
been swapped ahead of `r`, own material can push repeatedly (`f b (g b) r`, swap, push, …:
verified, `probes/stage391_roles.py`) but the rest word is buried behind the stale copies and the
live word, at a position ≥ 4 from which, by the advance law, it returns to the head only if the
arguments ahead of it are consumed as heads — and those are stale copies and the pushed word,
whose running is the machine re-executing its own output. So: a read pushes at most one cell
before the rest is relaunched stale-first or frozen, and in the stale-first format the only
S-fire on the back word is the KILL. C25 follows for every cell family whose rest is external.

What a full formalization needs: a model in which some arguments are "program" (closed material
that may run) and some are "data" (the words, which must not run mid-read); the advance law and
the new-argument law then give the invariant "the rest word is ahead of the back word or buried".
The `SCV` variable terms (Stage 3xx) are the right carrier — variables never fire.

### Stage 392: THE STALE-FIRST LAW, formalized (pinned over variable terms)

The kernel of C25 is now a theorem. Over `SCV` — {S,C} terms with opaque variables, which never
fire — the spine dichotomy ports verbatim (`scv_spine_dichotomy`), and the STALE-FIRST INVARIANT
`StaleInv r b t` says: the spine head is an atom; among the spine arguments the rest word `var r`
sits ahead of the back word `var b`; and `b` occurs nowhere but as that one argument.

`scv_stale_first`: from a stale-first state, ONE STEP either preserves the invariant or is one of
five EVENTS —
    headVar    the head becomes a variable (a relaunch if it is `r`; the back word running if `b`)
    nestB      the back word is the `g` of an S-call (nested, applied — it runs later)
    freeze     the rest is the `g` of an S-call: `f b (r x)`, the rest frozen with its argument
    copy       the back word is COPIED, `S f g b`, and then `f = var r ∨ g = var r`
    overtake   a C-call `C f r b → f b r` puts the back word ahead of the rest.
Footprint [propext, Quot.sound]; the mutation case uses that variables never step and steps
create no variables (`scvStepAt_var_fixed`, `scvStepAt_var_back`, `scv_step_hasVar`).

Reading. In any read (the head is the cell's instruction, the rest first, the back word behind)
the first time the back word is copied, the rest is the copy's `f` — the relaunch, and the copy
lands FIRST (`r b (g b)`: the stale-first format) — or its `g` — the frozen relaunch, whose first
argument is the back word as it was. The only other way out is a C-call that swaps the back word
ahead of the rest, after which own material may push, but the rest then sits behind every copy
and, by the advance law, returns to the head only if those copies run. This is the mechanism
behind the flip (Stage 387), the halving law (Stage 389), and the two empty refuter censuses.
What remains informal is the one clause about the overtake branch — that copies running is
re-executing output — which needs a program/data distinction the calculus itself does not make.

### Stage 393: the stale-first law iterated; NO GROWTH AT RELAUNCH (pinned)

`scv_stale_first_steps`: along any reduction from a stale-first state, either the invariant holds
at the end or there is a first event — a state where the invariant still holds, one step that is
one of the five events, and the remainder of the reduction. `scv_relaunch_first_arg`: a step from
a stale-first state whose new head is the rest word gives the rest a first argument that is the
back word itself or a term free of it. Footprint [propext, Quot.sound].

Together with the one-step law this is the formal content of C25's kernel: in a read, until the
first event, the rest is ahead of the back word; the first copy of the back word has the rest as
its `f` (relaunch, stale copy first) or its `g` (freeze); and any relaunch made while the
invariant holds hands the rest no grown back word. What is NOT covered — the residual of C25 —
is the continuation after a freeze, a nesting or an overtake, where the rest sits behind data
items and, by the advance law, can come forward only as the third argument of calls whose
callee is data (re-executing output) or by the one clearing move `S c D r → c r (D r)`, which
nests one data item over a copy of the rest. A full proof of C25 is a second invariant for that
phase — the count of data items ahead of the rest never drops from two — and it is the next
formal target; no counterexample was found by hand.

### Stage 394: THE BURIED LAW (pinned) — the residual of C25 closed for the overtaken phase

`Buried r b t`: the head is an atom; among the spine arguments, the first one containing the rest
word `r` sits at index `p`, and at least two of the arguments before it contain the back word `b`
(`SCV.dcount`). A PROGRAM STEP is one whose callee, if it is a call, is free of `b` and has an
atomic head. `scv_buried_step`: a program step preserves `Buried`; `scv_buried_steps`: so does any
run of program steps; `scv_buried_not_relaunched`: a buried state's head is never `var r`.
Footprint [propext, Quot.sound]. The proof is the advance law in disguise: a call consumes the
first three arguments; the callee is a program so it carries no `b` and no `r`; the second and
third arguments are laid down again ahead of the rest, so the data count ahead of `r` never
drops; and non-erasure (`scv_step_hasV_iff`) keeps every containment fact through mutations.

C25's proof structure is now: (i) stale-first phase — while the rest is ahead of the back word
the invariant holds until the first event, a relaunch hands the rest no grown word, and the
first copy of the back word has the rest as `f` (stale-first) or `g` (freeze)
[`scv_stale_first`, `scv_stale_first_steps`, `scv_relaunch_first_arg`]; (ii) buried phase — once
two data items are ahead of the rest, no program run relaunches it [`scv_buried_steps`]. What
connects them is the bridge: after an overtake (`h b r`, one data item ahead) a push puts a
second data item ahead (buried), and the only other moves keep one item ahead or clear it by
nesting it over a copy of the rest, `S c D r → c r (D r)`, after which no bare back word exists
and no cell can be pushed onto it. The bridge is one more one-step lemma over the same
invariants (a state with exactly one data item ahead of a bare rest either stays so, becomes
buried, or clears with the back word consumed); it is the last unformalized clause of C25.

Addendum (Stage 394b): the exact residual of C25, after working the post-event phase by hand.
A relaunch is a call whose callee is r-HEADED: the bare rest, a frozen carrier `r Y⃗` (first
argument fixed at freeze time: the back word or a `b`-free term), or a LATENT carrier such as
`C r Y` made by copying the rest (`S f C r → f r (C r)`), which relaunches as `C r Y Z → r Z Y`.
The only way a grown word (a program head over `b`) reaches the rest's first argument is a
fire `S (C r) G b → C r b (G b) → r (G b) b` with a latent carrier first, `G` second, the bare
back word third. That spine is impossible: own material is always laid AHEAD of every existing
external (a call lays the head's own arguments before the externals), while `C r` is created
right BEHIND the rest, so no own-origin `G` can sit between `C r` and `b`; the only terms that
can sit there are earlier copies of the rest, `r X`, which are r-headed and hence ungrown. So
the missing lemma is THE OWN-ORIGIN ORDER: along a run, every argument that was laid down from
the head's own material precedes every argument that existed before it. With it, the bridge
closes and C25 is a theorem: in a read, the rest is relaunched with a first argument that is
the back word itself, a `b`-free term, or an r-headed term — never a pushed word. Recorded as
the next formal target; every piece below it is pinned.

### Stage 395: GROWN items and CLEAN states (pinned) — C25's residual is one callee shape

A GROWN argument is a program head over the back word (`SCV.grown`: carries `b`, not `r`, atomic
head). A state is CLEAN when its head is an atom, no argument is grown, and every frozen carrier
`r Y⃗` has an ungrown first argument. Pinned, footprint [propext]:
 · `scv_clean_relaunch`: a step from a clean state whose new head is the rest word gives the rest an
   ungrown first argument — the bare rest takes the call's third argument (an old, ungrown item), a
   frozen carrier takes its own fixed first argument;
 · `scv_clean_call`: a call from a clean state whose callee is a program FREE OF `r` lands in a clean
   state, or in a buried one (the grown item is born as `g x` behind the copied data item `x`, both
   ahead of every argument holding `r`), or in a dead one (no argument holds `r` at all);
 · `scv_step_not_grown`: no step ever turns an ungrown term grown (non-erasure plus the fact that a
   variable-headed term steps only internally).

C25's proof is therefore complete except for ONE callee shape: a call whose callee is a program
that CONTAINS the rest word — a latent carrier such as `C r` or `C G r`, made by copying the rest —
and that copies a data item. The initial state is clean (the rest and back word are bare, nothing
grown); clean is preserved by every r-free program call and by mutations; buried and dead are
absorbing; a relaunch from clean is ungrown. What remains is to show that the latent-carrier call
either relaunches at once with an ungrown argument (it does: `C (C r Y) g x → C r Y x g → r x Y`,
first argument `x`, the old data item) or lands in a buried state — which is the own-origin order
argument, now confined to one lemma about one callee shape.

### Stage 396: C25 MODULO THE LATENT LEMMA (pinned) — the closing theorem of the halving law

The machine is abstracted to CALLS on spine argument lists: `IsCall t u f g x rest` is exactly
the call case of the spine dichotomy (`scv_isCall_of_step`), a PROGRAM callee is free of the
back word with an atomic head, and the phase space is `Clean ∨ Buried ∨ Dead`.
 · `scv_clean_relaunch'`, `scv_buried_call`, `scv_dead_call`: relaunches from clean states are
   ungrown; buried and dead states are preserved by program calls;
 · `scv_buried_no_relaunch`, `scv_dead_no_relaunch`: buried and dead states cannot relaunch;
 · `scv_phase_run`: the phase space is preserved along program runs, given THE LATENT LEMMA;
 · `scv_c25_of_latent`: along any program run from a clean state, a relaunch hands the rest an
   ungrown first argument.
Footprint [propext, Quot.sound].

THE LATENT LEMMA (`LatentLemma r b`, the single remaining hypothesis): a program call from a
clean state whose callee CONTAINS the rest word keeps the state in the phase space. Its C-call
half is immediate (no term is created, and the callee's arguments are free of `b`); its S-call
half is the own-origin order: a latent carrier at the front, with an own program second and a
bare data item third, cannot be assembled, because own material is laid ahead of every existing
argument while latent carriers are born behind the rest. Everything else in C25 is a theorem.

For the record, the whole of fork B's constructive route now rests on this: the two-word
machines push at most one cell per two reads because every push either relaunches the rest
stale-first, freezes it, or buries it, and the only unproved step is that a copy of the rest
cannot be turned into a relauncher that receives a pushed word.

### Stage 397: THE LATENT PUSH (pinned) — C25's residual is the unreachability of one spine pattern

`scv_latent_call`: from a clean state, a call whose callee is a program CONTAINING the rest word
keeps the state clean — unless it is a LATENT PUSH: an S-call whose second argument is a program
free of the rest and whose third argument is a data item free of the rest (`LatentPush`). The
C-call half creates nothing; in the S-call half the only way the new item `g x` is grown is
exactly that pattern. `scv_c25_of_no_latent_push`: along any program run from a clean state in
which the pattern never appears at the front of the spine, every relaunch hands the rest an
ungrown first argument. Footprint [propext, Quot.sound].

So the halving law's kernel is now a theorem conditional on a single unreachability claim:
    [f, g, x, …] with f a program holding r, g a program free of r, x a data item free of r
never heads the spine of a state reachable by program calls from a clean state. Its proof is
the own-origin order — own material is laid ahead of every existing argument, latent carriers
are born behind the rest, so between a latent carrier at the front and the bare data item there
can only be earlier copies of the rest, never an own program. That lemma needs birth-order
tracking of arguments and is the one item left in fork B's formal ledger.

### Stage 398: THE LATENT PUSH IS NOT FOUND — census and over-approximate reachability

Two direct tests of the one open hypothesis of C25 (`NoLatentPush`) and of C25's conclusion.
 · `probes/stage398_latent_push_census.py`: every closed instruction `a` up to 10 leaves run on
   `a r b` with `r`, `b` opaque (and up to 8 leaves with two extra opaque junk arguments), under
   the forced march until the callee is data (forbidden), the head is stuck, or the rest is
   relaunched. 5,840,806 + 129,958 runs: latent pushes 0; GROWN RELAUNCHES 0; ok relaunches
   3,706,520 + 82,908; the remainder data callees, stuck, or beyond the fuel.
 · `probes/stage398_abstract_reach.py`: an over-approximation in which the adversary may choose,
   at every call, the head atom and either any own program up to K leaves as callee or the
   front item; sound for unreachability. Own callees ≤ 3 leaves: no latent push within 7 calls
   (7.9 M states); ≤ 2 leaves: none within 10 calls (11.4 M states); both stopped at the memory
   limit.
C25's kernel holds on every run examined, and the pattern that would refute its last lemma is
unreachable in every bounded over-approximation tried. The own-origin argument stands as the
explanation; its formalization remains the open item.

### Stage 399: IDEONOMY → C26 (THE CONWAY ROUTE) infeasible in the P/K format; the fate spectrum; THE σ₁ DANCE; a Stage-389 correction

Ideonomy over the whole program (substitution × notation × cycle) named two untried moves: a
ONE-register target (Conway's generalized Collatz maps, undecidable with a single integer register,
which would sidestep C22), and DISCOVERY of computation by census instead of design. Both run.

**C26 (THE CONWAY ROUTE), registered and found INFEASIBLE in the P/K format (Stage 399b).** Claim: one
numeral format supports ×k (S-copy, then sequenced reads onto one shared back word), ÷2 (a P/K read
pass — the halving law as a gadget) and mod p (the arm counter). Probes `probes/stage399_c26_*.py`:
 · ÷2 ITERATES FOR FIXED n (`stage399_c26_halving`): front words `[P(C (C a_m)), K, …]` push the next
   word; the F1 core `H(h) = C (C C S) h` (`H(h) N j J → N h S j J`) hands off, back words nested in
   advance `y_k = H(y_{k+2})`; words 8 → 4 → 2 → 1 run four passes in 74 head steps and the full
   leftmost-outermost march reaches a normal form. UNIFORM iteration fails: no self-reproducing core
   `D D N j J₁ J₂ →* N (D D) …` among 861,122 D ≤ 9 leaves, no quine core `T N j … →* N T …` among
   5,840,806 T ≤ 10 leaves; readable generations with t P-types ≤ t − 1 (`stage399_c26_uniform_alphabet`),
   so a uniform halver needs a payload alphabet growing like log n.
 · ×k FAILS (`stage399_c26_copy_read`): copiers exist (1,635 M ≤ 7 leaves, smallest `S C S`), but after a
   read pass the copy sits at depth m + 2; 636 post-read states × 3,238 cores ≤ 6 leaves: 0 successes.
   A folding kill `K* W' X B J R → W' B T R`: 0 among 861,122 instructions ≤ 9 leaves (`stage399_c26_kstar`).
 · mod p FAILS TO COMPOSE (`stage399_c26_arm_compose`): arms behind the back word are buried per push;
   arms ahead (`W b1 b2 B J`): 0 pushers among 3,007,888 instructions ≤ 8 leaves; arm-as-pusher: 0 among
   323,175 ≤ 7 leaves.
 · ONE MECHANISM, NOT NEW: every push lays one data item in front of everything behind the back word, and
   program calls never lower the count — the Stage-394 buried invariant (`scv_buried_step`). Only the
   head and the new back word are unburied, so a one-register machine still has nowhere to keep control.
   C26 escapes C22 on paper only.

**CORRECTION to Stage 389 (verified twice).** The killed scratch is NOT dead in general.
`sc_killed_is_dead` proves one step, `C (C a) rest B → C a B rest`, but `C a B rest` is a C-redex:
`C (C (C S g)) rest B → C (C S g) B rest → C S g rest B → S rest g B → rest B (g B)` — a PUSH-topped
scratch RE-RUNS the stale word. Only a KILL-topped scratch sticks (as `S r B`). "(PUSH, KILL) leaves only
dead junk" is false; for fork B's WN reduction, junk that re-executes must itself be shown to normalize
(in the 8 → 4 → 2 → 1 halving run it does, with stale copies re-running the machine to its end). The
pinned theorems are unaffected; their commentary is corrected in the Lean source.

**THE FATE SPECTRUM (Stage 399a, `probes/stage399_fate_spectrum.py`).** 102,301 contexts (every one-hole
context ≤ 7 leaves, plus E·N and N·E for E of 7 leaves) × 6 numeral families (tower `N_k`, `C^k S`, mill
`scMillT k`, all-σ₂ word, all-σ₁ word `(C C)^k S`, `scChain k S`) × k = 0..40: 25,166,046 leftmost-outermost
runs, fuel 4000 (unknowns re-run at 40000; 2.4 M survive, mostly scChain); divergence certified by
snapshot-embedding recurrence (sound: orthogonal and non-erasing, so WN = SN).
 · CERTIFIED mod-2 fates exist, and every one is C-chain parity: `S (C C) S (H C) C` on `C^k S` (even k
   halts in 2k+5 steps, odd k an exact cycle of period k+4); `H (C (S (C S)) C)` on `scChain k` (odd k halts
   with quadratic step counts, even k ≥ 2 an exact cycle of period 2k+10). The Stage-158 parity register,
   read out naturally.
 · No certified period ≥ 3. Residue-periodic STEP COUNTS are common (7,503 C-chain classes; periods 2, 3,
   4, 6 in scChain); several apparent period-2 fates were fuel artifacts at 200,000 fuel.

**THE σ₁ DANCE (Stage 399c, `probes/stage399_sig1_dance.py`) — the one irregular lead.** The 6-leaf context
`H (S (C S C)) S` on σ₁ words: `w_k (S (C S C)) S`, `w_0 = S`, `w_{k+1} = C C w_k`. Independent normalizer,
fuel 200,000: HALTS exactly for k ∈ {0–9, 11, 12, 14, 15, 20, 21, 25, 27, 28, 30, 32, 35, 37} within k ≤ 40
(and, per the census, 41, 46, 50, 51, 62, 64, 65, 72, 75, 82–84, 86, 89, 94, 95, 97 up to 100) — halting
runs are short (≤ 2,100 steps, normal forms ≤ 200 leaves); every other k explodes in size (`S S S …`)
between 736 and ~335,000 steps. NO period is visible. The trace is ARITHMETIC: the spine is a tuple of σ₁
numerals `N_j = (C C)^j S` (a numeral with arguments is a rotator, `C C u v w → v w u`), and the run is a
subtractive register machine — pairs `N_a N_{a−1}` count down in lockstep, remainders are handed on
(k = 9: `S N8 N7 N7 N6 → S N0 N0 N6 N6 → S N6 N6 N5 N5 → S N0 N0 N4 N5 → … → normal form`); the fate is
decided when that arithmetic ends, in a normal form or in the explosion.
Divergence of the non-halting k is NOT certified (the snapshot-embedding certificate, and a subterm search
≤ 40 leaves over the first 551 steps of k = 10, found none).

MATERIALITY. The family `{w_k (S (C S C)) S}` is a regular tree language. If the normalizing {S,C} terms
formed a regular tree language (as Waldmann proved for pure S), the halting set in k would be eventually
periodic. So **C27 (THE σ₁ DANCE CONJECTURE), registered: the set {k : w_k (S (C S C)) S has a normal
form} is not eventually periodic** — which would make {S,C} weak normalization NON-REGULAR, a clean
separation from Waldmann's theorem for S, and the first natural (undesigned) evidence of arithmetic in
{S,C} beyond parity. Two things are needed: a divergence certificate for the exploding k (recurrence in a
subterm of the explosion, or a regular recurrence set in the C1(a) style), and the dance's recurrence —
the map on numeral tuples — extracted and proved. Prior art: none found in a first search linking
Conway/Collatz maps or non-regularity of normalization to K-free fragments.

### Stage 400: THE σ₁ DANCE DECODED — a clocked piecewise-affine map; C27 becomes arithmetic

`probes/stage400_sigma1_decoded.py`. The run of `w_k (S (C S C)) S` is an explicit integer map.
 · THE NUMERAL CALCULUS. With `N_j = (C C)^j S`, a numeral with two arguments is a DECREMENTING ROTATOR:
   `N_{j+1} a b ⟶² a b N_j` (`C C N_j a b → C a N_j b → a b N_j`), and `N_0 = S`. After 13 steps the run
   stays inside the numeral-generated fragment, where it is the two-rule calculus
       (n+1) a b → a b n          0 a b c → a c (b c)
   from `0 (k−1) (k−2) (k−2) (k−3)`. NC fates = {S,C} fates for k ≤ 40 (exact agreement).
 · PHASE 1 = A CLOCKED MAP. States `0 a b c d` (head S, four numeral arguments) recur; the macro-step F lowers
   c by exactly one (a clock: the orbit has k − 2 steps) and is piecewise affine:
       T(p,q,s) = (q−p, s−p) if p ≤ q, s;  (s−q, p−q−1) if q < p, q ≤ s;  (p−s−1, q−s−1) otherwise
       F(a,b,c,d) = (T(a−1,b−1,c−1), c−1, d)     a, b ≥ 1
                    (T(b−1,c−1,d−1), c−1, d−1)   a = 0, b ≥ 1
                    (c, d, c−1, d−1)             a = b = 0
                    (c, a−1, c−1, d)             a ≥ 1, b = 0
   T is THE TRIPLE COUNTDOWN — the front triple rotates with its head decremented, so each three rotations
   lower all three by one until a head reaches 0: subtract the minimum, drop it (a fully subtractive step).
   F agrees with the NC run at all 35,490 grid points (a, b, d < 14, 1 ≤ c < 14) where the run returns to
   the four-numeral shape; the other 182 (a = 0, d = 0) are never met on orbits (0 hits for k ≤ 6000).
 · THE HALTING CRITERION. k halts ⇔ the orbit ends (c = 0) at (a, b, 0, d) with a·b = 0 — exact for
   3 ≤ k ≤ 400 against the NC fates except k ∈ {4, 6, 15} (endings (1,1,0,0), (1,2,0,1), (7,4,0,7), which
   halt through the second phase), and no false positives. Predicted halting k ≤ 6000: 362 (per thousand:
   131, 58, 42, 51, 46, 34). Every ending with a, b ≥ 1 beyond k = 15 exploded within the caps.
So **C27 is now arithmetic**: modulo (i) divergence of the a, b ≥ 1 endings (the second phase: a recursive
process from `0 a b 0 d`, not yet decoded) and the three small exceptions, the halting set is
{k : the F-orbit of (k−1, k−2, k−2, k−3) ends with a·b = 0}, and C27 says that set is not eventually
periodic. Next: certify phase-2 divergence; pin the rotator law, the 13-step entry and F's four cases in Lean.

### Stage 401: THE σ₁ DANCE PINNED (Lean) — and the halting set has density zero

`Universality/SigmaDance.lean` (new module; 16 audit pins, footprints ∅ or [propext, Quot.sound]):
 · `sc_num_rotator` / `sc_num_rotate`: `N_{j+1} a b ⟶² a b N_j` (axiom-free), `scNum_eq_scWord`.
 · THE TRIPLE COUNTDOWN `sc_triple_countdown`: `N_{p+m} N_{q+m} N_{s+m} R ⟶^{6m} N_p N_q N_s R`; stopping
   forms `sc_triple_first/second/third` (6m, 6m+2, 6m+4 steps) and `sc_triple_T` (the map T, exact count).
 · THE ENTRY `sc_dance_entry`: `N_{k+3} (S (C S C)) S ⟶^13 S N_{k+2} N_{k+1} N_{k+1} N_k` (axiom-free).
 · THE FOUR CASES OF F with exact step counts: `sc_dance_AA` (9 + T), `sc_dance_AZ` (5), `sc_dance_ZZ` (6),
   `sc_dance_ZA` (12 + T); `sc_dance_F_stepN`, `sc_dance_orbit`, and `sc_dance_run`: under `scOrbitOk`
   (the orbit avoids a = 0, d = 0) the term reduces to the F-orbit's end state with c = 0.
   `sc_dance_run_20` kernel-checks k = 20 (`⟶* S S S S N_11`); `#guard`s: the Lean predicate reproduces the
   probe's predicted halting set for k ≤ 200, and `scOrbitOk` holds for every k ≤ 1000.
 · Open in Lean: `scOrbitOk` for all k; phase 2 (a·b = 0 ⇒ normal form; a, b ≥ 1 ⇒ divergence).

DENSITY (`probes/stage401_dance_density.c`): 1,549 predicted halting k ≤ 10⁵; per 10⁴: 477, 190, 138, 142,
130, 104, 108, 102, 89, 69 — H(K) ≍ √K, density → 0. This gives C27 a proof shape that needs no
fine structure of F: an eventually periodic set with infinitely many members has positive density (and
bounded gaps), so **C27 ⇐ (infinitely many k halt) ∧ (the halting set has density zero)**. The first
needs an infinite provable family of a·b = 0 endings plus "a·b = 0 ⇒ halts"; the second needs phase-2
divergence on a density-one set of endings.

### Stage 402: PHASE 2 CERTIFIED to k = 6000 — the σ₁ halting set is known exactly there

Probes `probes/stage402_*.py` (shared library `stage402_lib.py`; `stage402_ez_sat.py` alone needs python-sat).
 · PHASE 2 decoded (`stage402_phase2_decode`): from `0 a b 0 d` the head keeps relaunching F-orbits over a
   growing tail of compound items while the numerals shrink, then settles into a periodic macro-cycle whose
   items grow by a fixed context per cycle. One family proved by hand, uniformly: THE J-CHAIN — with
   `J = 0 G 0`, `G = 1 (1 1) 0`, `X2 = 0 (0 0) (0 J 0)`, `X3 = 0 X2`, `B = 0 X2 (0 X3)`,
   `X_{i+1} = 0 X_i (B (0 X_i))`: `0 J 0 X_i R ⟶^{i+11} 0 J 0 X_{i+1} Q R` for all i ≥ 5 (checked i ≤ 80);
   it absorbs 373 of the 1,809 phase-2 endings with k ≤ 2000.
 · NO FINITE ZOO: 91 distinct attractor labels for k ≤ 6000 (41 used once), still appearing (19 by k = 100,
   64 by 2000, 91 by 6000) — a uniform proof via finitely many families is not available.
 · REGULAR RECURRENCE SETS (`stage402_certify`), Endrullis–Zantema in grammar form: a closure of symbolic
   spine configurations (exact head steps incl. the F/T hand lemmas, exact case splits, enlarging folds and
   truncations) that never needs the arbitrary tail — every member has a head step inside the set, so an
   infinite leftmost-outermost reduction, so no normal form. CERTIFIED: 1,806 of 1,809 endings with
   k ≤ 2000 (the other three are k = 4, 6, 15, which halt) and 3,827 of 3,827 with 2001 ≤ k ≤ 6000; sets
   of 491–5,075 configurations; replayed independently; 630 sampled members ran 20,000 steps unstuck.
   Re-run here for k ≤ 300: reproduced.
 · THE OTHER DIRECTION (`stage402_ab0_halts`): all 362 endings with a·b = 0 and k ≤ 6000 normalize, in ≤ 4
   NC steps each.
 · Failed routes, recorded: subterm loops `s ⟶⁺ C[s]` (none, k = 10, 34 — the divergence is in the head);
   Endrullis–Zantema automata by SAT: UNSAT ≤ 7 states for k = 10 (positive control SAT at 5).
 · Phase-2 starts in general (`stage402_phase2_grid`, a, b, d ≤ 40): 6,958 halt, 58,447 certified divergent,
   195 unresolved; infinite halting families `0 a b 0 0` and `0 (d+1) 1 0 d`; orbit endings avoid the
   halting starts except k = 4, 6, 15 — observed, not explained.
RESULT. For 3 ≤ k ≤ 6000 the halting set of `w_k (S (C S C)) S` is EXACTLY
    {k : the F-orbit of (k−1, k−2, k−2, k−3) ends with a·b = 0} ∪ {4, 6, 15}      (365 values),
by Lean (`sc_dance_entry`, `sc_dance_run` under the `#guard`ed `scOrbitOk`) plus the 5,633 machine-checked
recurrence sets and 362 normalizations. C27 remains open: it needs the statement for all k — infinitely many
a·b = 0 endings, and density-one divergence (no uniform phase-2 argument yet).

### Stage 403: THE DIAGONAL — a two-parameter route to C27 that avoids the chaotic slice

THE ONE-PARAMETER SLICE IS HARD. The C map (`probes/stage401_dance_density.c`) to k = 3·10⁵: 2,696 predicted
halting k, H(K) ≈ 4.9 √K steadily (1,549 at 10⁵). No quadratic family `A t² + B t + C` (A ≤ 12, |B| ≤ 30,
|C| ≤ 40) hits more than 8% of its terms; no geometric family either. Endings (a, b) are typically ≈ k/2
(median min(a, b) ≈ 0.55 k), not √k-sized; F is not injective. The √K law has an end-game reading — once the
clock c is below a and b, F subtracts c + 1 from both (`T`'s third case), a triangular-number descent that
lands exactly on 0 with probability ≍ 1/√k — but an infinite provable family of halting k would need control
of a chaotic subtractive orbit. Parked.

THE TWO-PARAMETER SLICE (`probes/stage403_diagonal_slice.py`). Regularity is a statement about all terms, so
any regular family of test terms will do. Take `S N_a N_1 S N_d` (NC `0 a 1 0 d`), 2 ≤ d ≤ 40, 0 ≤ a ≤ 70:
    HALT exactly at a = 0 and on THE DIAGONAL a = d + 1 (plus a = 1, 3 at d = 2 and a = 1 at d = 6);
    EVERY point with a > d + 1 CERTIFIED DIVERGENT (0 exceptions); two unresolved points below the diagonal.
 · The diagonal, by hand (uniform in d, e = d − 1): `0 (d+1) 1 0 d ⟶⁸ 0 (d d) e e e ⟶ d d e (e e) e`, the
   triple countdown to `0 0 0 (e e) e`, then `e e e Y` (Y = `0 (e e) e`) counts down to `0 0 0 Y ⟶ 0 Y (0 Y)`:
   head-stuck with normal arguments. The triple countdown is an EQUALITY TEST — T returns (0, 0) exactly on a
   tie — and the diagonal is the tie `a − 2 = d − 1`.
 · Above the diagonal (m = a − d − 1 ≥ 1): the test fails into `0 m 0 ((e+m) e) e`, then THE DESCENT
   `0 m 0 ((y+m) y) (m−1)^j e ⟶* 0 m 0 ((y−1+m) (y−1)) (m−1)^{j+1} e` down to y = 0, then a growth phase.
THE PROOF SHAPE. If a deterministic finite bottom-up tree automaton recognized WN, give each numeral its state
q(N_d); by pigeonhole there are d₁ < d₂ with q(N_{d₁}) = q(N_{d₂}) and q(N_{d₁+1}) = q(N_{d₂+1}); then
`S N_{d₂+1} N_1 S N_{d₁}` (above the diagonal: diverges) and `S N_{d₁+1} N_1 S N_{d₁}` (on it: halts) get the
same state — contradiction. So **C27' (THE DIAGONAL LEMMA): for all d ≥ 2 and a ≥ d + 2, `S N_a N_1 S N_d`
has no normal form** would, with the diagonal halting (hand-proved above, from pinned lemmas), prove that
{S,C} weak normalization is NOT a regular tree language — in contrast to Waldmann's theorem for pure S.
The one open piece is C27', uniform in (m, e): the descent is uniform; the growth phase after it
(`0 m 0 (m 0) (m−1)^e e`) carries copies of m − 1 and is the natural target for an induction on m.

### Stage 404a: THE DIAGONAL HALTS (pinned) and NON-REGULARITY MODULO C27' (pinned)

`Universality/SigmaDance.lean`, Stage 404 section; 8 audit pins, footprints [propext, Quot.sound] or less.
 · `sc_diag_run`: `S N_{e+2} N_1 S N_{e+1} ⟶^{12e+21} S Y (S Y)`, `Y = S (N_e N_e) N_e` — the two triple
   countdowns are ties (`sc_triple_third e 0 0`, `sc_triple_first e 0 0`); `sc_diag_nf`: ⟶^{12f+35} the normal
   form `scDiagNf f` (`scDiagNf_normal`: no successors). **`sc_diagonal_halts`: for all d ≥ 2,
   `SCWN (S N_{d+1} N_1 S N_d)`** (the repo's `SCWN`: reaches a term with no one-step successors).
 · `SCAutomaton` (finite deterministic bottom-up tree automaton over {S,C} terms: `n` states, leaf states for
   S and C, a binary transition, an accepting predicate) with compositional `run`; `RecognizesWN`:
   `accept (run t) ↔ SCWN t` for every t.
 · A constructive pigeonhole (`sc_pigeonhole`, `sc_numeral_collision`: d₁ < d₂, both ≥ 2, with equal state
   pairs on (N_d, N_{d+1})), and the closing theorems
       `sc_wn_not_regular_of_diagonal (hdiv : ∀ d a, 2 ≤ d → d + 2 ≤ a → ¬ SCWN (S N_a N_1 S N_d)) :
          ¬ ∃ A : SCAutomaton, A.RecognizesWN`
       `sc_wn_not_regular_of_C27Diagonal : C27Diagonal → ¬ ∃ A : SCAutomaton, A.RecognizesWN`.
So **{S,C} weak normalization is not recognized by any finite tree automaton, modulo C27' alone** — the
program's cleanest conditional theorem, and Waldmann's contrast for pure S made precise. C27' is certified
for every (a, d) with d ≤ 40, a ≤ 70 (Stage 403); the uniform proof is Stage 404b.

### Stage 404b: C27' ON A STRIP OF WIDTH 10,000; the residue C27'' is chaotic again

`probes/stage404_*.py`. THE DESCENT LAW (hand, checked at 9,322 points): with e = d − 1, m = a − d − 1 ≥ 1,
`0 a 1 0 d ⟶^{(3e²+17e+22)/2} U_m (m−1)^e e`, `U_m = S N_m S (N_m S)`; one descent stage is 3y + 4 steps,
independent of m. The head never reads the tail beyond B(m) items: B(1) = B(2) = 2, B(3) = 1, B(m) = 0 for
m ≥ 4 (so the hoped-for induction on m through the tail copies does not exist). CERTIFIED (grammar-form
recurrence sets, replayed): U_m diverges for every 4 ≤ m ≤ 10,000, plus the m ≤ 3 cases with their tails —
so **C27' holds for every d ≥ 2 on the strip d + 2 ≤ a ≤ d + 10,001**, and (hand, via the eventual
periodicity of q(N_d)) every tree automaton recognizing {S,C} WN has more than 10,001 states. Direct census
d ≤ 80, a ≤ 160: all 9,322 points above the diagonal certified, the diagonal halts. What remains is
C27'': U_m diverges for all m ≥ 4 — a one-parameter family that re-enters the chaotic F-orbit and phase-2 zoo
(203 attractor families by m = 10,000). Parked in favour of Stage 405.

### Stage 405: THE EQUALITY TESTER — a designed family where halting is exactly a = d

The lesson of 404b: choose the test family so that the off-diagonal side hides the offset in an argument the
head never reads. The triple countdown's first-min case gives `N_d N_a N_d R ⟶^{6d} S N_{a−d} S R` for a ≥ d.
With R = P Q: at a = d, `S S S P Q → S P (S P) Q → P Q (S P Q)`, one fixed closed term; above, with
x = a − d ≥ 1, `N_x P (S P) Q → P (S P) N_{x−1} Q`, where N_{x−1} can ride unread. Search
(`probes/stage405_pq_search.py`, 475 pairs at |P| ≤ 6, |Q| ≤ 5): smallest **P = S C C (C S C), Q = C (C C S)**:
`P Q (S P Q)` normalizes and `P (S P) z Q` repeats its head spine as a prefix after 18 steps for an opaque z
(a head loop, valid for any tail). End to end (`probes/stage405_equality_tester.py`), 1 ≤ d ≤ 30, 0 ≤ a ≤ 60:
**`N_d N_a N_d P Q` halts exactly when a = d** — every other point, below the diagonal too, carries a head-loop
certificate. The pigeonhole needs a single state collision q(N_{d₁}) = q(N_{d₂}) (d₁ < d₂): the terms at
(a, d) = (d₂, d₁) and (d₁, d₁) get the same state, one diverges and one halts. Both obligations are now FIXED
facts (one normal form; one head loop with an opaque argument) plus the pinned countdown — so the
non-regularity of {S,C} WN should be provable UNCONDITIONALLY (conservation `sc_wn_sn` turns the infinite head
reduction into ¬ SCWN).

### Stage 406: {S,C} WEAK NORMALIZATION IS NOT REGULAR — PROVED (unconditional)

`Universality/SigmaDance.lean`, Stage 406 section; 12 audit pins; headline footprint [propext, Quot.sound].
With U = C S C, P = S C C U, Q = C (C C S) and the equality tester `scEq a d = N_d N_a N_d P Q`:
 · THE LOOP: `sc_pq_entry`: `P (S P) R ⟶^{13} L R` and `sc_pq_cycle`: `L R ⟶⁵ L R` for EVERY argument list R,
   where `L R = C U (C (C U)) (C (C (C U))) (C U (C (C U))) R` — an exact head 5-cycle that never touches R.
 · `sc_cycle_not_sn` (a term on a cycle is not SN, by Acc induction) and `sc_not_wn_of_cycle` (via the
   conservation theorem `scSN_of_wn_reduct`: a term reaching a cycle has no normal form).
 · `sc_eq_tester_run`: `scEq (d+x+1) d ⟶^{6d+16} L [N_x, Q]`; `sc_eq_tester_tail` + `scEqNf_normal`:
   `scEq d d ⟶^{6d+21}` a normal form. **`sc_eq_tester`: for d ≤ a, `SCWN (scEq a d) ↔ a = d`** (all d, incl. 0).
 · **`sc_wn_not_regular : ¬ ∃ A : SCAutomaton, A.RecognizesWN`** — no finite deterministic bottom-up tree
   automaton accepts exactly the weakly normalizing {S,C} terms. Proof: two numerals N_{d₁}, N_{d₂} (d₁ < d₂)
   share a state, so `scEq d₂ d₁` and `scEq d₁ d₁` share a state; one loops, one halts.
CONTRAST: Waldmann (2000) — the normalizing pure-S terms ARE a regular tree language. Adding C destroys
regularity: C lets the triple countdown compare two numerals, and equality of unary numerals is the
textbook non-regular relation. (Prior art: none found in a first search; to be checked before any claim.)
STATUS OF C27. As originally stated — the σ₁ dance's halting set is not eventually periodic — C27 remains
OPEN (the slice is pseudo-random, H ≈ 4.9 √K; certified exactly to k = 6000). Its purpose, non-regularity of
{S,C} WN, is now a theorem by a different family. C27' (the S N_a N_1 S N_d diagonal) remains open outside
the certified strip; it is no longer needed.

### Stage 407a: PRIOR ART for `sc_wn_not_regular` — adjacent work, result appears new

`docs/prior-art-sc-nonregularity.md` (subagent report; sources listed, read-vs-abstract marked). Verdict (b):
 · No decidability or undecidability result for WN/SN of {S,C} (or any K-free, I-free basis) was found, so
   non-regularity does not follow trivially. It IS trivial for {S,B,C,I} (λI-complete, Waldmann's thesis §3.10;
   Church: λI normalization undecidable).
 · Closest: Endrullis, de Vrijer, Waldmann, "Local Termination: Theory and Practice", LMCS 6(3:20), 2010, §7 —
   the normalizing set is regular iff the Nerode relation has finitely many classes; **Example 7.4** (verified
   verbatim here: rules `a(b(x)) → x`, `c(c(d)) → c(c(d))`) is an orthogonal non-erasing first-order TRS whose
   normalizing set is non-regular by a tie between two unary counters — the generic analogue of the equality
   tester. So the TECHNIQUE is folklore; the {S,C} INSTANCE — the minimal extension of Waldmann's S by the
   permutator C, with an explicit small witness and a machine-checked proof — appears new.
 · Not yet read: "Dance of the Starlings" (Barendregt, Endrullis, Klop, Waldmann 2017) — read before any claim;
   Bimbó (2011) beyond the TOC; Curry–Feys. Consider asking Waldmann or Endrullis whether it is folklore.
 · Honest framing: a minimal separation (S regular, S + C not), not undecidability. Venues: WST extended
   abstract; FSCD (with the Lean development); LMCS / IPL note; arXiv cs.LO first.

### Stage 407b: THE RELATION SPECTRUM — comparators, slope 2, sums, and a QUADRATIC halting set

`probes/stage407_*.py` (heavy runs on the remote server lefford). Census: all two-numeral trees ≤ 6 leaves
(29,762 families) and ≤ 7 leaves (397,154), each numeral in 1–3 holes, grid a, d ≤ 24; divergence only by
certificate (subterm-snapshot recurrence / head-prefix repetition), never by fuel. Most survivors are
dominated by uncertifiable explosions; 97 have ≤ 10 unknown points.
 · COMPARATORS (natural, 7 leaves, zero unknowns to d ≤ 24, a ≤ 60): `N_a N_d N_d (S (C C) C)` halts iff
   a ≥ d (the a < d side a head-prefix repetition `H0 ⟶⁶ H0 N_Y`); siblings give a ≥ d − 1, a ≤ d + 1, a ≤ d + 2.
   A smaller witness than Stage 406's tester for the same non-regularity pigeonhole.
 · SLOPE 2 (designed): two new router chains (checked symbolically with opaque arguments) run a SECOND
   triple countdown behind the first, comparing N_{a−d−1} with a third copy of N_d: `W_le` halts on
   d + 1 ≤ a ≤ 2d + 1, `W_ge` on a ≥ 2d + 1, and `W_eq = S W_le W_ge` (45 leaves) halts exactly on
   **a = 2d + 1** for a ≥ d + 1 (d ≤ 40, a ≤ 90; re-run here d ≤ 16, a ≤ 40: 0 violations). Divergence always
   ends in the tail-independent 5-cycle of Stage 406. The sum tester `V_eq` halts exactly on a = d + e + 1
   (d, e ≤ 12, a ≤ 30). CAVEAT: this is SEQUENTIAL reuse of copies of N_d — every countdown is still
   lockstep; it is not two numerals at different rates. (Lean shape needs WN(S u v) ⇔ WN u ∧ WN v.)
 · THE TRIANGULAR DESCENT (census-found, 10 leaves): `Q0 = N_d N_a N_d N_a (C C C) (S (C C))`.
   ENTRY `N_d N_a N_d N_a R ⟶^{6a+2} S N_{d−a} N_{d−a−1} N_a R`; ROUND `S N_P N_{P−1} N_{Q+1} R ⟶^{6Q+13}
   S N_{P−Q−2} N_{P−Q−3} N_Q R` (P ≥ Q + 3) — S COPIES THE COUNTER, one copy is spent in a triple countdown
   against P, the other survives decremented: **P falls by Q + 2 while Q falls by 1** — a loop in which two
   numerals fall at DIFFERENT RATES. After a rounds: r = d − T(a) − 2a (T(a) = a(a+1)/2), and the endgames are
   fixed facts in r. Verified (zero unknowns): d ≤ 300, a ≤ 30 and the parabola bands for a ≤ 40 (re-run
   here: 3,250 points, 0 violations): Q0 diverges exactly when d − T(a) − 2a ∈ {−6, −4, −3, −1, 1}
   (4 ≤ a < d); Q1 (`… (C (C C C)) (C S C)`) exactly when it is ∈ {2, −17}.
 · **C28 (THE TRIANGULAR TESTER), registered**: the Q0 rule holds for all a. Then the largest divergent d in
   column a is T(a) + 2a + 1 — quadratic — so Q0's halting relation is NOT SEMILINEAR (a Presburger set's
   column extrema grow at most linearly). Lean route: entry + round induction + fixed endgames (feasible);
   the Presburger step is a paper argument.
 · FOR C22 / C23: the descent is consistent with both (nothing is incremented; both counters only lose
   layers), but it refutes any naive "numerals always fall in lockstep" reading: duplication lets one counter
   meter another's descent. It also means fork A's one-clock-⇒-semilinear intuition cannot be a statement
   about halting sets of numeral families.
 · Not found: divisibility, 2^d, a = d² beyond the triangular family; a single-term exact slope-2 line (no
   router of shape `n z m` among 206,134 ≤ 9 leaves).

### Stage 408: THE TRIANGULAR DESCENT PINNED — C28 PROVED (the Lean half), for all a

`Universality/SigmaDance.lean`, Stage 408 section (≈ 650 lines, 20 audit pins, footprints [propext, Quot.sound]
or less). `scQ0 a d = N_d N_a N_d N_a (C C C) (S (C C))`, `scTri` = T(a) = a(a+1)/2.
 · `sc_tri_entry` (6a + 2 steps), `sc_tri_round` (6Q + 13), `sc_tri_rounds` / `sc_tri_descent`:
   `scQ0 a (T a + 2a + x + 1) ⟶^{6a+2+Σ} S N_{x+1} N_x S (C C C) (S (C C))` for EVERY a — S copies the counter
   each round and the two numerals fall at different rates (P by Q + 2, Q by 1), now a theorem.
 · Endgames: `sc_tri_end_big` (r = y + 3 → normal form in 6y + 27), `sc_tri_end_two`, `sc_tri_end_one`
   (r = 1: `H ⟶^{13} H V C`, a head state recurring with extra arguments — new general lemmas
   `sc_rep_not_sn` / `sc_not_wn_of_rep`, generalizing Stage 406's cycle lemma).
 · **`sc_tri_tester a r : SCWN (scQ0 a (T a + 2a + r + 1)) ↔ r ≠ 0`** and
   **`sc_tri_column a : ¬ SCWN (scQ0 a (T a + 2a + 1)) ∧ ∀ d > T a + 2a + 1, SCWN (scQ0 a d)`**.
 · **`sc_tri_full a d (a < d) : SCWN (scQ0 a d) ↔ d − T(a) − 2a ∉ {1, −1, −3, −4, −6}`** (stated additively) —
   the complete halting rule for EVERY a < d, with no small-a exceptions (the probe's "4 ≤ a" was
   conservative). Proof: an invariant `scTriDiv` preserved by legal rounds (induction on the counter), the
   exits at counter ≥ 4 into five halting chains `S S N_B N_C X Y`, and nine fixed exits at counters 1–3
   decided by a verified leftmost-outermost runner (`scLORun`, `scLORun_sound`). Independently re-checked
   here by simulation on 344 points (a ≤ 7): 0 disagreements.
CONSEQUENCE (paper argument, not formalized). In column a the largest non-normalizing d is T(a) + 2a + 1
(`sc_tri_column`), quadratic in a. For a semilinear (Presburger-definable) set of pairs the column-wise
maximum of the complement, where finite, is eventually bounded by a linear function on each residue class —
so **the relation {(a, d) : a < d, scQ0 a d normalizes} is not semilinear**. With Stage 406 this gives two
rungs: WN in {S,C} is not regular (unconditional, formal), and it decides a non-Presburger relation on
numerals (formal up to the standard semilinear-set lemma).

### Stage 409: "Dance of the Starlings" read — the prior-art gap closed

Barendregt–Endrullis–Klop–Waldmann (2017), read in full: a survey of CL(S); no discussion of {S,C} or any
one-combinator extension of S (only CLI = {I,S,B,C}, for λ-translations). Nearest remark: Question 34 —
experiments suggest the terminating S-terms are NOT regular in λ-calculus, in contrast to CL(S). Verdict for
`sc_wn_not_regular` unchanged: adjacent work, the {S,C} instance appears new. The paper draft (a Claude doc)
cites it in §8. `docs/prior-art-sc-nonregularity.md` updated.

### Stage 410: THE REFILL QUESTION — can a stash be spent against a counter without being consumed?

The next rung above Stage 408 (quadratic, self-metered) is a PRODUCT: a loop σ(P, Q, M) ⟶* σ(P − f(M) − c, Q − 1, M)
with the stash M intact and f depending on M, iterated from numerals it would decide d ≈ a·m — one rung above
semilinear in two independent variables, and the first genuine "inner loop re-run from a stash". Three independent
probes, all negative in the searched space; one structural law emerges.
 · THE SYMBOLIC AFFINE-LOOP CENSUS (`probes/stage410_lib.py`, `probes/stage410_affine_loops.py`; outputs
   `probes/stage410_affine_loops_*.out`, `probes/stage410_maps_*.jsonl`, run on lefford). A symbolic reducer over
   numerals whose index is a linear form in opaque P, Q, M (signs decided under a dominance order, all 6 orders run),
   with the triple countdown as a macro step (checked against `sc_triple_T` on 2,688 symbolic triples) and loop
   detection by SHAPE RECURRENCE, the round's self-map read off in generic coordinates (one per numeral occurrence).
   Sanity: Q0's round re-found as (P, Q) ↦ (P − Q − 2, Q − 1) in 6Q + 13 steps; 602 symbolic events and 513 generic
   rounds verified at concrete values. Census: 3-hole trees ≤ 7 leaves (477,430 families × 6 orders, 4.9M events),
   2-hole trees ≤ 7 (462,453), S-templates `S X₁…X₅` ≤ 9 leaves (1,231,497). Distinct iterable off-diagonal maps:
   192, of exactly three kinds — COPY PUMPS (135: a numeral stored inside a gadget is re-emitted each round by
   `C x N z → x z N`, `u_k ↦ u_f + c`, constant round cost, growing tail — nothing accumulates); SELF-METERED
   JORDAN-2 MAPS (7, Q0's kind: `u₁ ↦ u₁ − u₂ − 1, u₂ ↦ u₂ − 1`, smallest witness the FOUR-LEAF `N_P (N_Q N_M) S`
   under Q ≫ M ≫ P, where Q and M fall by P + 1 while P falls by 1); ROTATIONS (2, linear part of order 3, cube a
   translation). REFILL-DECREMENT (a fixed coordinate feeding another's decrement) = 0 on A, A², A³, and the
   coordinate-free invariant-functional test fires 0 times. The largest Jordan block at eigenvalue 1 is 2 everywhere.
 · THE NUMERIC THREE-HOLE CENSUS (`probes/stage410_census3.py`, lefford): see the addendum below.
 · FUELED MACHINES WITH PASSENGERS (scratch screen, this session): spines of one closed 5-leaf normal form (the
   Stage 137 "machine" position) with fuel N_q, stash N_m, target N_d and at most one extra leaf — 76,032 families,
   2,028 whose halting set depends on all three numerals; every boundary that is not linear is a bounded parity
   pattern (values ≤ 8) or the sparse scatter of isolated divergence points of the chaotic zoo. No boundary grows
   like q·m.
 · THE GLIDER CARRIES A STASH (hand experiment): `p p p N_m C` with the Stage 135 glider `p = S (C (S S))` recurs
   every 8 steps with N_m INTACT at the head and emits one junk argument per generation containing a spent,
   decremented copy. So a self-reproducing head preserves a stash where the S-loop cannot — but the glider never
   halts and its junk contains gliders, so it is a stash carrier, not a halting chassis.
 · **C29 (THE SELF-METERING LAW), registered**: in every exact loop on numeral states of {S,C}, a numeral whose
   value is subtracted from another's is itself strictly decremented every round (or overwritten by one that is);
   a fixed numeral influences others only by copying. Mechanically: a value is read only by the triple countdown,
   which destroys the minimum; S copies a counter intact, but returning the surviving copy to spine position 3 for
   the next S-fire makes it rotate once as head (`N_{j+1} a b → a b N_j`); gadget-stored copies re-emit without
   decrement but only into tail positions, never as a countdown's subtrahend. CONSEQUENCE if C29 holds: the unipotent
   part of every loop map has Jordan blocks ≤ 2, so halting boundaries of numeral families are at most QUADRATIC —
   the numeral-state regime cannot multiply, hence cannot host a Minsky machine. Stage 408's quadratic would be the
   ceiling of this regime, and the undecidability question (if it has a positive answer) lives outside spines of
   numerals: in self-reproducing heads (the glider, the G-machines of C13) that halt on fuel — which is C22 again,
   seen from the stash side.

### Stage 411: THE PURE-S VERDICT — pure S hosts NO Simulation of a universal computer (all three pinned cells closed)

`Universality/PureSVerdict.lean`; 10 audit pins; footprints [propext, Quot.sound] or none. Write-up: `docs/pure-s-verdict.md`.
The session's goal was the prize question itself: prove that a universal computer can be encoded in pure S, or that it
cannot. Two pieces had sat uncomposed since Stages 2 and 116: Goal 3 (`stepsDecidable` — pure-S reachability is
decidable by an executable, certified procedure) and `Simulation.transferDecidable` (reachability is EQUIVALENT across a
Simulation, so deciding the host decides the source). Stage 116 drew the consequence for `{S,C}` and left the pure-S cell
registered "open (prize-adjacent)". Composed, it is the verdict:
 · `RS.PureS.stepsDecidable` (Goal 3 on the RS carrier); **`Simulation.decideSourceReach : Simulation A RS.PureS → ∀ a a',
   Decidable (A.Steps a a')`** — ANY Simulation into pure S is an executable decider for its source's reachability.
 · `RS.Tag.normalForm_iff` (tag normal forms = the empty word or words shorter than the deletion number),
   `RS.Tag.normalizes_iff` (a word halts iff it reaches one of the finitely many short words — `haltWords`, a concrete
   list), `RS.Tag.decideNormalizes`; **`tagHaltingDecider` / `finTagHaltingDecider`**: a Simulation of a finite-alphabet
   2-tag system into pure S decides that system's HALTING problem. Minsky 1961 / Cocke–Minsky 1964 (external): some 2-tag
   system has undecidable halting. So no computable Simulation of it into pure S exists.
 · `UniversalNorm.toReach`, `UniversalConv.toReach`: both other cells CONTAIN a Simulation, so all three
   `Universal* (RS.Tag T) RS.PureS` cells fall together. The Stage-4 table's pure-S row vs Tag — "open (prize-adjacent) /
   open, expected FALSE / open" — is now REFUTED / REFUTED / REFUTED at the pinned class.
 · `normTransfer`: a BARE normalization-preserving encoder (no Simulation) plus Waldmann 2000 (taken as the explicit
   hypothesis `hW : ∀ t, Decidable (RS.PureS.Normalizes t)`) decides the source's halting — the spec's background fact
   made exact; independent of Goal 3.
 · `convTransfer`: the same for convertibility, with decidability of the word problem for CL(S) as the explicit
   hypothesis `hC`. That word problem is RTA open problem #97 (Barendregt 1975), still listed open; Stage 4 narrowed it to
   convertibility of two non-normalizing S-terms. The bare-encoder Conv cell is EQUIVALENT to its undecidability — the one
   sense in which "S encodes a universal computer" is undecided, and it is a 50-year-old open problem, not a gap here.
THE COMPUTABILITY PIN, made concrete. The repository cannot state "enc is computable"; it can observe footprints. Every
transfer is a `def` producing a `Decidable` (as a Prop the content would evaporate — `p ∨ ¬p` is classically free), and a
choice-free closed `Decidable` term is a program. So: a Simulation whose own footprint is choice-free yields a choice-free
decider. The contrast is pinned too: `bareEncNorm_trivial`'s oracle encoder — the 2007-dispute cheat — depends on
`Classical.choice`. The non-computable encoding is exactly the one the footprint flags. (Stage 3's "registered limitation"
is thereby discharged as far as it can be without a computability theory: the metatheoretic step is Lean's constructive
core, one sentence, and it is the ONLY external step on the Reach side besides Minsky.)
REMARK (paper-level, not checked): the README's Stage-16 sentence ("non-injective or fails to preserve paths") was about SK
as source. For a counter-augmented (acyclic) universal tag system an injective, path-preserving, computable encoding into
pure S EXISTS trivially — grade words by `|w| + L·n`, rank within grades, and map rank i to the i-th term of one infinite
pure-S reduction (`c1a` + `no_pure_S_cycle` make the terms distinct). It encodes nothing. So `PathEncoding` refutations are
statements about cycles only, and `bwd` is the whole of the question — with `bwd`, the answer is no.
STATUS. **Reach / Norm / Conv for pure S against any universal reference: REFUTED at the Simulation class** (machine-checked
transfer + Minsky). **Norm for bare encoders: REFUTED** (+ Waldmann). **Conv for bare encoders: OPEN = RTA #97.** The
Wolfram-prize reading "run a universal computer on S alone" is answered: impossible. Materiality: the program's headline.
Prior art: the ingredients are all known (Waldmann; the transfer is folklore); the composition as a pinned, build-enforced
verdict with the computability pin made explicit appears not to have been written down.

### Stage 412: THE OPEN CORE PROBED — convertibility of non-normalizing S-terms (RTA #97) resists three bounded attacks

Context: the Stop-hook review of Stage 411 held, correctly, that the goal ("prove encodable or prove impossible") is proved
for every run-based reading and NOT for the bare equational one, which is RTA open problem #97. A literature check found no
progress since 2017 (Intrigila–Statman 2007 and the RTA list still say "open"; Statman RTA 2000 places S, order 3, just past
the order-2 boundary where his decidability results stop). Then a bounded attack, `probes/stage412_conv_probe.py`,
`stage412_models.py`, `stage412_z3_sep.py` (all pure-S, independent of the Lean):
 · ENUMERATION. Closed S-terms ≤ 9 leaves: 2,056; divergent (leftmost-outermost exceeds 4,000 steps or 600 leaves): 319. At
   ≤ 7 leaves exactly 2 (C1(b) ✓: `S S S (S S) S S`, `S (S S) S S S S`) — and THEY ARE CONVERTIBLE (joined at reduct bound 40).
 · BÖHM-TREE SIEVE. Convertibility implies equal Böhm trees (hnf = spine ≤ 2, root-active = ⊥; both reduction-invariant by
   confluence). Depth-10 approximants split the 319 divergent terms into 57+ classes; the BT-equal pairs number 11,750, of
   which bounded joinability (all reducts ≤ 40 leaves) joins 321. The 11,429 unresolved are dominated by ONE class: the 151
   ROOT-ACTIVE terms (11,325 pairs, 65 components at bound 40). Deepening the tree from 4 to 10 moved only 42 pairs: the
   hard core is exactly convertibility among root-active terms, where the Böhm tree says nothing.
 · FINITE MODELS. A magma with s·x·y·z = (x·z)·(y·z) is a model of CL(S); unequal values PROVE non-convertibility. All 294
   models of size ≤ 3 separate NOTHING among BT-equal divergent pairs; z3 finds NO separating model of size 4 or 5 for any
   of the first 12 root-active pairs (20 s each). Suggestive reading: finite models of S identify all root-active terms, as
   H identifies the unsolvables — so the method that decides normalizing pairs (normal forms) and the method that proves
   inequalities (models) both go blind on exactly the open core.
 · STANDARDIZATION REMARK (paper-level): for root-active t with head sequence t₀ → t₁ → …, every reduct of t is an
   argument-wise reduct of some tₖ, so t ~ u iff ∃ k, l with tₖ, tₗ of equal arity and pairwise-convertible arguments —
   a coinductive characterization whose arguments are themselves root-active in the observed examples. No bound on (k, l)
   is visible; this is the shape of the difficulty, not a route.
STATUS: RTA #97 remains OPEN; the goal's equational residue is unchanged. Three attempts made (bounded search, small
models, SMT models), none conclusive; per the working rules, stop and record. Materiality: it is the ONLY remaining reading
of the prize question, and it is 51 years old. Next step if ever resumed: Waldmann's head-normalization automaton (WST 1999)
plus the standardization recursion, looking for a size bound on (k, l) from the exact growth law of head sequences.

### Stage 413: RTA #97 REFRAMED — the infinite left spine is the invariant; C30 (INF-completeness) registered

Goal set via `/goal`: RTA open problem #97. Sources read: Waldmann's thesis Part II (Jena 1998), ch. 7 "top termination"
and §7.6 "infinite normal forms" (downloaded from the author's page; `scratchpad/dl/thesisII.txt`). Notes:
`docs/rta97-notes.md`. Lean: `Universality/InfSpine.lean` (5 audit pins, [propext] / [propext, Quot.sound]).
 · KNOWN (Waldmann 1998, Thm 7.3.6 + 7.5.10): CL(S) is TOP-TERMINATING — no reduction rewrites the root infinitely
   often. §7.6: hence every infinite reduction is strongly convergent, and with orthogonality + non-collapsingness
   (Kennaway–Klop–Sleep–de Vries 1995) every S-term has a UNIQUE infinitary normal form INF(t). Waldmann conjectured
   the limits are finitely describable and that "the word problem might be decidable by comparison of these
   patterns". Remark 5.3.4: the word problem is conjectured decidable, "a proof seems out of reach".
 · CLAIMED (paper-level, from top termination): a no-hnf term's head-sequence spine lengths tend to infinity, so its
   bottom arguments become PERMANENT one by one and INF(t) is an INFINITE LEFT SPINE of permanent items (each
   recursively its own INF). So the "⊥ class" of Stage 412 (151 root-active-looking terms at ≤ 9 leaves) is an
   artifact of the finite-term notion "no hnf": in CL(S) nothing is root-active in the infinitary sense.
 · THEOREM (necessity): t ~ u ⟹ INF(t) = INF(u) (a common finite reduct has the same limit). MACHINE-CHECKED kernel —
   THE PEELING LEMMA: `NoHnf E` (no reduct of E has spine ≤ 2), `Steps.app_of_noHnf` (every reduct of `E c` is `E' c'`:
   the last argument is never consumed), **`joinable_app_iff_of_noHnf`: Joinable (E c) (F d) ↔ Joinable E F ∧ Joinable
   c d** for NoHnf E, F; `exists_step_of_spine` (spine ≥ 3 ⟹ a redex), `NoHnf.not_normalizes`. Holds for all Terms.
 · **C30 (INF-COMPLETENESS), registered** = the converse: INF(t) = INF(u) ⟹ t ~ u. FALSE for orthogonal non-collapsing
   top-terminating TRSs in general (a → f a, b → f b), so it is a statement about S. A minimal counterexample would be a
   pair of no-hnf terms (hnf pairs peel to smaller pairs; normalizing pairs compare nf's). Consequence if C30 holds, with
   head normalization decidable (Waldmann WST 1999, title only — text not obtained): THE WORD PROBLEM FOR S IS DECIDABLE
   (parallel semi-decisions: joinability search vs. finite-depth INF difference). RTA #97 = C30 + W3.
   (Stage 445: C30 has a counterexample candidate — non-convertibility Python-checked (automaton certificate; Lean port
   pending), INF equality unproved; see the Stage 445 entry.)
   (Stage 446: C30 REFUTED modulo the paper link `∀ n InfAgree ⟹ INF equal`; both halves kernel-checked
   (`c30_counterexample`); the route "RTA #97 = C30 + W3" is dead modulo the same link; see the Stage 446 entry.)
 · EVIDENCE (probes `stage413_inf.py`, `stage413_par.py` on lefford, `stage413_unknowns.py`, `stage413_full.py`):
   exhaustive over closed S-terms. ≤ 9 leaves: 319 divergent, 225 INF_4 classes, 176 INF-equal pairs, ALL joined (but
   all synchronise within one head step — the trivial regime). ≤ 10: 1,803 divergent, 1,109 INF_4-equal pairs: 1,045
   joined, 0 refuted, 64 unknown at fuel 24. ≤ 11: 8,638 divergent (4,092 no-hnf), 5,696 INF_4 classes, 6,791 pairs:
   5,367 joined, 318 REFUTED (depth-4 collisions whose INF differs deeper — not counterexamples), 1,106 unknown at fuel
   24. Spine growth: no no-hnf term ≤ 11 leaves dips below spine 8 between head steps 300 and 600. Triage of the 1,170
   unknowns (INF_8, then fuel 48 / depth 10) running; the first hand-checked unknown is an INF_8 difference.
 · HONEST ASSESSMENT (asked by the user mid-stage): the evidence supports INF as THE invariant; it does NOT yet support
   C30 — small terms cannot hold two different engines (the smallest no-hnf term has 8 leaves), and the λ-calculus
   analogue (Y vs Θ: equal Böhm trees, not convertible) fails only at engine size. Needed: a proof, or a targeted
   two-engine counterexample search; exhaustive runs at 12–13 leaves are feasible on lefford.
 · NO FIXED-POINT COMBINATOR (paper-level): no S-term Y has Y f ⟶* f (…) for a variable f — f, entering as the last
   argument, never reaches the head of the whole term (heads come from first arguments, which are subterms of Y). The
   Y/Θ mechanism is therefore unavailable verbatim; whether its engine-level analogue exists is exactly C30.

#### Stage 413 addendum: the permanent-items bug, the corrected census, and the merging observation

`permanent_items` returned the TOP of the stack (engine items) instead of the bottom; caught by a pair `X S` vs `X (S S)`
that the lazy INF comparison called equal. EVERY INF figure in the Stage 413 entry above is withdrawn; corrected
(three-stage triage: lazy BFS INF comparison stopping at the first difference, head-first search, bounded BFS):
 · ≤ 9 leaves: 169 INF_4 classes, 266 INF-equal pairs, all join. ≤ 10: 916 classes, 1,781 pairs, all join (1,764 head-
   first, 17 by BFS — the head-first search is incomplete: head-normalising first duplicates a one-step internal
   difference into every level of an infinite hnf tree). ≤ 11 (lefford): 4,243 classes, 10,614 INF_4-equal pairs; 318
   proved non-convertible by the search and 18 separated by the lazy comparison — all 336 are depth-4 collisions whose
   INFs differ deeper; **the remaining 10,278 ALL JOIN** (10,190 head-first, 4 at fuel 48, 84 by BFS). Zero open pairs.
 · CONSISTENCY CHECK of the necessity theorem (`stage413_refuted_check.py`): every one of the 318 refuted pairs has a
   different INF under the lazy comparison. 318/318.
 · MERGING (`stage413_sync.py`, ≤ 10 leaves): all 689 INF-equal pairs of head-divergent terms synchronise within k, l ≤ 5
   head steps; whenever both sides step, the stacks are LITERALLY equal (349 pairs); the 134 non-literal matches differ
   in one convertible proper subterm. Head sequences of INF-equal engines merge — the statement whose proof would be C30.
 · 12-leaf exact run launched on lefford (58,786 terms, 29,330 divergent).
 · 12-LEAF EXACT RUN (lefford, 30 workers, 49 min, `stage413_full.py 12 30 exact`): 15,052 INF_4 classes; 42,868 INF_4-equal
   pairs; 8,905 refuted by the search — EVERY ONE with a different INF under the lazy comparison (the necessity theorem,
   checked on 9,223 pairs in all) — and 1,108 separated by the lazy comparison; **the remaining 32,855 ALL JOIN** (32,587
   head-first, 39 at fuel 32/depth 8, 229 by bounded BFS). Zero open. Through 12 leaves: 45,546 INF-equal pairs of
   divergent S-terms, all convertible; C30 unrefuted; still unproved, and still untested at engine-pair sizes.
 · **Correction (Stage 451, 2026-12-06).** The text above is kept as written; this note states what changed
   (`probes/stage451_audit.out` claims 1–3; `probes/stage451_join.out`; notes §44). `stage413_lazy.lazy_compare` labels
   a node with no hnf by HOW MANY permanent items it found within a fixed head-step window (120 steps, capped at 12) and
   reports "differs" when only that count differs — a timing artefact, not an INF property. (i) Exactly 12 leaves: of
   the 1,108 pairs "separated by the lazy comparison", 1,100 are non-convertible by DESC-GF certificate (Stage 450,
   re-checked) and **8 are CONVERTIBLE** (Stage 451 joiner, common reducts replayed by `stage447_sep.replay`):
   "separated" is FALSE for those 8. They are INF-equal and join, so "zero open" stands and the 12-leaf join count is
   32,863, not 32,855. (ii) ≤ 11 leaves: the 18 lazily separated and the 318 search-refuted pairs are all non-convertible
   by Stage 450 DESC-GF certificate; their "different INF" half is only SCREENED by the corrected comparison
   (`stage413_lazy.lazy_compare_shared`: 18 / 18 and 318 / 318 unaffected) — the old heuristic, not a certificate.
   (iii) The necessity-theorem consistency check on the 8,905 12-leaf refuted pairs: all non-convertible by Stage 450
   certificate; their INFs still differ under the corrected comparison (8,850 unaffected, 55 differ at a later node) —
   SCREENED. Kernel-checked theorems (the peeling lemma etc.) are unaffected.

### Stage 414: TWO INDUCTION SCHEMES FOR C30 REFUTED EMPIRICALLY; W3 CONFIRMED FROM THE PRIMARY SOURCE

 · W3 CONFIRMED: Waldmann's WST 1999 slides (downloaded from his talk page, `scratchpad/dl/wst99.txt`): "Thm. The set H
   of head normalizing S terms is regular" (81 regular tree expressions by infer-and-compute), top termination via 1,878
   expressions, and the closing line "word problem will remain open (need effective description of limits)". So the
   conditional decision procedure of Stage 413 rests on exactly one unproved statement, C30.
 · INDUCTION SCHEME 1 (descent-ready minimal representatives) FAILS at 9 leaves: 132 of 169 divergent classes have no
   minimal member whose last argument is permanent / which is an hnf (`stage414_minreps.py`).
 · INDUCTION SCHEME 2 (descent lands in smaller classes) FAILS at 10 leaves: 0 of 501 head-divergent classes have a
   member whose last-root-step parts `a c`, `b c` lie in classes with any representative ≤ 10 leaves at all
   (`stage414_descent.py`). The descent passes through classes with no small members; no class-invariant form of size
   can be the measure. Recorded in `docs/rta97-notes.md` §6 as the precise shape of the obstacle.
 · Cross-size census through 12 leaves (82,500 terms, 37,968 divergent) running on lefford.
 · CROSS-SIZE CENSUS THROUGH 12 LEAVES COMPLETE (lefford, 30 workers, 68 min): 82,500 terms, 37,968 divergent, 17,946
   INF_4 classes, 65,849 INF_4-equal pairs; 12,625 refuted (each with a different INF — 0 inconsistencies) and 1,418
   separated lazily; **51,806 ALL JOIN** (51,331 / 67 / 408 by the three stages); zero open. C30 unrefuted on every pair
   of divergent S-terms with at most 12 leaves.
 · MERGING AT 11 LEAVES (`stage413_sync.py 11`): 3,744 INF-equal head-divergent pairs, all synchronise within k, l ≤ 24;
   non-literal matches (one convertible proper subterm) now appear also at (1,1) and (0,2); none fail.
 · 13-LEAF EXACT CENSUS COMPLETE (lefford, 30 workers, 4 h 41 min; within-size pairs only): 208,012 terms, 120,058
   divergent, 58,809 INF_4 classes, 408,192 INF_4-equal pairs; 209,559 refuted (each with a different INF — 0
   inconsistencies) and 44,213 separated lazily; **154,420 ALL JOIN** (152,855 / 590 / 975 by the three stages); zero
   open. Cumulative: 206,226 INF-equal pairs join, 222,184 refuted pairs have distinct INFs, none open. C30 unrefuted
   on every pair of divergent S-terms with ≤ 12 leaves and every pair with exactly 13.
 · DIVERGENCE HEURISTIC CHECKED THROUGH 12 LEAVES (`stage414_divcheck.py 12`, lefford, 6 h 30 min): of 37,968 terms the
   3,000-step / 400-leaf heuristic calls divergent, **51 normalize** (all within 1,111 steps; normal forms of 495 to
   1,563 leaves; 3 at 10 leaves, e.g. `S S (S S) (S S S) S S S`, 6 at 11, 42 at 12); 37,917 exceed 60,000 leaves.
   Verified divergent count ≤ 12: 37,917. Census verdicts are unaffected (every join/refutation is a certificate); the
   divergent headline counts were heuristic and are now marked so.
 · 13 LEAVES, cheap caps (`stage414_divlist.py 13 36 5000 5000`, 7 min; recovers the 51 exactly): **≥ 104 more**
   misfiled normalizing terms at exactly 13 leaves, normal forms 401–3,124 leaves (largest `S S S (S S (S S) (S S S)
   S S S)`); every misfiled run grows monotonically to its normal form. 13-leaf divergent count ≤ 119,954 (lower bound
   on misfiles — caps miss normal forms > 5,000 leaves). Rule: never cap below 5,000 leaves in an S census.
 · **Correction (Stage 451, 2026-12-06)** (`probes/stage451_audit.out` claims 4–6; text above kept). Cross-size ≤ 12:
   "1,418 separated lazily" (notes §3: "14,043 … with provably different INFs") is FALSE for 17 pairs (11 / 12 leaves):
   they are CONVERTIBLE (Stage 451 joiner, replayed common reducts; their lazy "difference" was the item-count artefact,
   see the Stage 413 correction). All 14,043 rows are now settled: 14,026 non-convertible by DESC-GF certificate
   (Stage 450, re-checked there; 13,965 at round 1 + 61 at round 2) and 17 convertible. So 51,823 pairs ≤ 12 leaves
   (not 51,806) are known INF-equal, being convertible; the other 14,026 differ in INF only by the screened comparison: "C30 unrefuted on every pair of divergent S-terms with at most 12
   leaves" stands, with 17 more supporting pairs. The "refuted ⟹ INF differs" check holds under the corrected
   comparison (SCREENED, heuristic). **13 leaves exact: UNVERIFIED (rests on `lazy_compare`).** No pair list is
   committed (regenerating = the 4 h 41 min lefford census); the 154,420 joins are certificates and stand, but the
   44,213 lazy separations, the INF half of the 209,559 refuted pairs (hence the cumulative "222,184 … distinct INFs")
   and so "zero open" at 13 rest on the flawed comparison (at 12 leaves the artefact touched about 1.2 %). Scheme 2
   ("0 of 501"): re-run with the corrected comparison as the membership test, 0 / 501 again (SCREENED; both comparisons
   are heuristic there). Scheme 1 does not call the comparison.

### Stage 415: QUESTION 31 OF "DANCE OF THE STARLINGS" ANSWERED (BÖHM TREES CANNOT DECIDE S-CONVERTIBILITY); C30 IS ITS REFINEMENT

 · Found the primary survey: Barendregt–Endrullis–Klop–Waldmann, *Dance of the Starlings* (Springer 2017, DOI
   10.1007/978-3-319-68732-2_5). Its Q30 = RTA #97; Q10 = W3; Q31 asks whether non-convertible S-terms with equal Böhm
   trees exist and, if not, whether convertibility reduces to Böhm-tree equality.
 · ANSWER: they exist, at 9 leaves. For the 8-leaf no-hnf term `X = S (S S S) S (S S S)` (smallest size; 15 such terms;
   all 7-leaf divergent terms have hnfs), `X S` and `X (S S)` both have Böhm tree ⊥ (in CL and in λ) and are
   non-convertible by the machine-checked peeling lemma (`S ≁ S S`). Only `NoHnf X` is cited (Waldmann). Clocked Böhm
   trees do not help (⊥ carries no clock). The fine-enough invariant is the ⊥-free INF (Berarducci tree, total for
   S-terms by SN∞), and the refined Question 31 is C30. `probes/stage415_q31.py`; docs/rta97-notes.md §8.
 · RTA #97 itself remains open; this locates the project's frame inside the authors' own list of questions.

### Stage 416: THE RECURRENCE MECHANISM FOR A C30 COUNTEREXAMPLE PINNED DOWN; WALDMANN'S NO-SPIRAL THEOREM CLOSES THE LOOP ROUTE

 · The λ-calculus way to break "equal infinite normal form ⟹ convertible" (`Y f` vs `Θ f`) is RECURRENCE of the
   descent: an engine `E_k` of the infinite left spine convertible with a later engine `E_j`. Since
   `E_k ⟶* E_j c_j ⋯ c_{k+1}`, recurrence forces `E_j` to be SELF-PREFIXING (`E_j ~ E_j c_j ⋯ c_{k+1}`); for a no-hnf
   `X`, `X ~ X a⃗` holds iff `X ⟶* X' a⃗'` with `X'` a reduct of `X`; and that makes `X` a REDUCT-SPIRAL (a reduct of
   `X` contains a term convertible with `X` as a proper subterm). Self-prefixing also forces a purely periodic
   permanent stream, and under C30 the converse holds. Kernel `Universality/SelfPrefix.lean` (`Steps.apps_of_noHnf`,
   `selfPrefix_iff`, `engine_recurrence`, `selfEmbed_of_selfPrefix`; no `sorry`, no K-freeness, no top termination).
 · Consequence: a periodic permanent stream together with "no reduct-spiral" would be a COUNTEREXAMPLE to C30; a
   periodic-stream term that fails to self-prefix is one outright. Two direct hunts, both empty: no reduct-spiral for
   any S-term ≤ 13 leaves among reducts ≤ |t|+16 (11,784,779 reducts) nor ≤ 12 leaves among reducts ≤ |t|+24
   (9,097,314); no lazy-periodic permanent stream among the 4,092 (corrected Stage 451; earlier text said 4,984,
   counting the ≤ 10 row twice) no-hnf terms ≤ 11 leaves (136 (corrected Stage 451; earlier text said 160, counting
   the ≤ 10 row twice) coarse-candidate terms, all separated, the deepest at lazy node 2,043; streams are
   quasi-periodic with drifting sizes — the spiral-with-growth shape, not a cycle).
   `probes/stage416_selfembed.py`, `stage416_hc.py` (hash-consed terms), `stage416_verify.py`; notes §9.
 · LITERATURE CORRECTION: *Dance of the Starlings* Theorem 14 (Waldmann 2000) proves there is NO spiralling S-term
   (`t ⟶⁺ C[t]`), by right-spine labels and a recursive path order. That closes the Stage 36–39 question "is
   self-embedding impossible in pure S?" (`HalfShape` residue empty by the literature). Conjecture 17 of the survey is
   the open-term version only. Reduct-spirals are strictly more general and the labelled argument does not reach
   them (the operator chain `X ⟶* X' ⟶* X'' ⟶* ⋯` is itself an infinite reduction, so its labels are unbounded).
 · RTA #97 and C30 remain open. Registered: **C31 (no reduct-spiral in S)** — no S-term reduces to a term containing a
   term convertible with itself as a proper subterm. C31 ⟹ the descent of C30 counterexamples never recurs.
   (Evidence added Stage 443, H8, scratch: no convertible spine-prefix spiral within 400 head steps for all 4,092
   head-divergent terms ≤ 11 leaves and 3,183 sampled at 12; 222,980,814 pairs screened, 0 survive depth 6, 0 joins.)
 · **Correction (Stage 451, 2026-12-06)** (`probes/stage451_audit.out` claim 8; the two figures above are marked
   inline, the rest kept). "4,984 no-hnf terms" and "160 coarse candidates" double-counted the ≤ 10 row (the notes §9
   table is cumulative): the figures are 4,092 terms and 136 coarse-candidate terms (203 candidates `(s, p)`), reproduced
   by the Stage 451 recomputation. "All separated" rested on the lazy comparison. Re-checked: the corrected comparison
   reproduces every separation (187 candidates unaffected, 12 differ at a later node, 4 were artefact verdicts at the
   first pair and differ at a later pair; the 3 period-3 terms separate at the deep stage) — SCREENED, still heuristic.
   Certificates (Stage 451 joiner + DESC-GF, rounds 1–2): 155 of the 203 candidates have a certificate-separated pair
   and 111 of the 136 terms have every candidate period certified; 37 candidates undecided or timed out at round 2, 11
   skipped (an item > 1,200 leaves). No candidate became a join (no periodic stream found). The H8 evidence above does
   not depend on the comparison (its filters never discard on an item count; audit claim 23).
 · **Theorem A (Stage 416, paper-level modulo BEKW Theorem 14): no S-term has infinitary normal form `n^ω`** — no
   head-divergent S-term has a permanent stream whose items all normalize to one normal form `n`. Proof (notes §10):
   an `r = 0` engine would make `a₂ n ⟶* n` (`fixedPoint_not_normalizing`, machine-checked); with `r ≥ 1` the bottom
   items grow and are bounded by `|n|`, so eventually `r = 1` with a fixed bottom `b`; then the operator chain
   `G_{k+1} = p_k` (first hnf-argument of `G_k`) is bounded because a head step producing `S u v` fired `S S y u`
   (`HeadSteps.hnf_shape`, machine-checked), so `|p_k| < |q_k| ≤ |n| − |b|` unless `G_k` is literally the hnf; a
   bounded chain repeats, and a repeated engine is a literal spiral `E_k ⟶⁺ E_k c_j ⋯ c_{k+1}`, contradicting
   Waldmann. First unconditional exclusion of a candidate limit tree; the periodic case `p ≥ 2` stays open (`r = 0`
   steps are not excluded there).

### Stage 417: THEOREM B — THE PERMANENT ITEMS OF EVERY HEAD-DIVERGENT S-TERM ARE UNBOUNDED; THE SAWTOOTH STREAM

 · Theorem A's open case (periodic streams, `p ≥ 2`) was blocked by `r = 0` rounds — the engine's bottom item is
   permanent at once. They need no exclusion: an `r = 0` round strictly shrinks the engine (`E_{k+1} = G_k`), and an
   `r ≥ 1` round gives `E_{k+1} = p β` with `|p| + 2 ≤ max(|c_{k+1}|, |G_k|)` and `β ⊂ c_{k+1}`. So bounded items force
   bounded engines, a bounded engine sequence repeats, and `E_k = E_j` is a literal spiral `E_k ⟶⁺ E_k c_j ⋯ c_{k+1}`,
   impossible by BEKW Theorem 14. **Theorem B (paper-level modulo Theorem 14): no head-divergent S-term has a permanent
   stream of bounded size.** Kernel `Universality/ItemGrowth.lean`: `RootChain` (one descent round), `RootChain.subterm`,
   `RootChain.shape` (the invariant: `|p| + 2 ≤ |b'|`, or the operators were literal hnfs all the way down and the chain
   shrinks from `G = S p₀ q₀`), `RootChain.operator_bound`; footprint `[propext, Quot.sound]`, pinned in `Audit.lean`;
   nothing needs K-freeness, top termination or confluence. Notes §11.
 · Corollaries: no S-term has an infinitary normal form whose spine items are all finite and bounded — Theorem A and
   its periodic extension for every period, with no fixed-point argument; the engines of every no-hnf term are
   unbounded; a C30 counterexample with a periodic INF stream must realise the same tree with items of unbounded size.
 · Observed: `stage417_growth.py` — 3,894 of the 4,092 no-hnf terms ≤ 11 leaves have a larger maximum item in the
   second half of their first 400 head steps than in the first; 190 of the other 198 turn around by 1,600 steps; the
   last 8 are SAWTOOTH streams (`stage417_decreasing.py`): item sizes fall linearly (`190, 187, 184, …`, or in period-4
   blocks `546, 448, 322, 164 | 536, 440, 316, 162 | …`) then refill to a higher peak, each countdown one item longer
   than the last (new maxima at items 785, 825, 866, 908, …), all eight still head-divergent with every item in place
   at 8,000 steps. Every countdown refills larger — the pure-S echo of C29's self-metering law.
 · RTA #97, C30 and C31 remain open; Theorem B constrains limit trees and counterexample shape, not the descent through
   pairwise non-convertible pairs.

### Stage 418: THEOREM B'S INDUCTIVE HEART MACHINE-CHECKED (`IsStream.engine_bound`); THE SAWTOOTH IS A NUMERAL COUNTDOWN

 · `Universality/ItemGrowth.lean` now carries the sequence statement: `Round` (one full round between consecutive
   permanent items, zero or more root steps), `IsStream` (rounds strung together), `Round.bottom_subterm`,
   `Round.operator_bound` (`|G'| + 1 ≤ max(|c|, |G|)`), and **`IsStream.engine_bound`: items ≤ N leaves ⟹ every engine
   ≤ max(N, |G₀|) + N leaves**. Footprint `[propext, Quot.sound]`, pinned in `Audit.lean`. Theorem B's paper residue is
   now exactly: the descent is an `IsStream` with infinitely many items (top termination), `E_k ⟶* E_j c_j ⋯ c_{k+1}`,
   pigeonhole on bounded terms, and BEKW Theorem 14. Notes §12.
 · Sawtooth anatomy (`stage417_sawtooth.py`): the slow streams are numeral countdowns. Items are towers
   `T_n = S (S S) (S (S S) (⋯ u))` (or `S S (S S (⋯))`) applied to each other; each item strips one layer (`−3` or `−2`
   leaves), each refill adds layers (peak `+9`, `+34`, `+16` per cycle) and lengthens the next countdown (`37, 38, …, 50`;
   `77, 81, …, 101`; `75, 78, …, 90`). Item size grows as the square root of the item index — the pure-S refill loop that
   C29 forbids in {S,C} numeral states, forced larger each cycle by Theorem B. Items are not normal forms; their
   normalization is beyond the 400-leaf cap (open).
 · Running: the 12-leaf lazy-periodic verification on lefford (`stage416_verify.py 12 24 300 1000`, under poolguard);
   the coarse census there had 501 candidates among 16,822 no-hnf terms.

### Stage 419: THEOREM B MODULO WALDMANN IS MACHINE-CHECKED END TO END (`IsStream.items_unbounded`)

 · `Universality/ItemGrowth.lean` now proves, from `IsStream G b c`, `KFree (G 0 (b 0))` and the hypothesis
   `h14 : ∀ t, KFree t → ¬ ArgSpiral t` (BEKW Theorem 14 in its argument-context form `t ⟶* t a⃗`), that the items `c k`
   have no size bound. Ingredients, all machine-checked: `HeadStep.step`/`HeadSteps.steps` (head steps are steps),
   `RootChain.headSteps`/`Round.headSteps` (a round is a head reduction `G b ⟶h* G' b' c`), `IsStream.headSteps`
   (`E_j ⟶h* E_{j+n} c_{j+n} ⋯ c_{j+1}`), `IsStream.argSpiral_of_eq` (equal engines ⟹ argument-spiral),
   `IsStream.engine_bound` (Stage 418), `smallTerms` completeness (Stage 6) and `not_injective_into_list` (the C5
   pigeonhole). Footprint `[propext, Quot.sound]`, pinned in `Audit.lean`. Paper residue of Theorem B: Theorem 14
   itself, and that every no-hnf term's descent is an `IsStream` (notes §5, top termination). Notes §13.
 · Sawtooth items are divergent: with caps 200,000 steps / 20,000 leaves none of the sampled items of
   `S S S (S (S S)) (S (S S)) S` (27 … 247 leaves) normalizes (`stage418_sawtooth_nf.py`). Whether an all-finite-item
   stream can grow as slowly as a sawtooth is open.

### Stage 420: THEOREM C — ENGINE RECURRENCE MAKES THE STREAM PERIODIC UP TO CONVERTIBILITY (machine-checked)

 · `IsStream.periodic_of_recurrence` (`Universality/ItemGrowth.lean`, `[propext, Quot.sound]`, pinned in `Audit.lean`):
   for a permanent stream with head-divergent engines, `E_0 ~ E_m` implies `E_{nm} ~ E_{(n+1)m}` for all `n` and
   `c_i ~ c_{i+m}` for all `i ≥ 1`. Proof: `E_j ⟶h* E_{j+m} c_{j+m} ⋯ c_{j+1}`, the two head reducts are joinable, and
   BLOCK PEELING (`joinable_apps_of_noHnf`, the Stage 413 peel iterated over a block) splits the joinability into
   operators and items (`IsStream.block_shift`). No C30, no K-freeness, no top termination. Notes §14.
 · Consequence with Theorem B: a recurrent descent has a non-normalizing item in every period (else the stream would
   be bounded by the normal forms). The Y/Θ mechanism now needs a convertibility-periodic stream of unbounded,
   partly non-normalizing items; one provably non-convertible pair `c_i ≁ c_{i+p}` refutes a candidate recurrence.
 · Engineering: first production catch of `poolguard` — a 9.7 GB single-task runaway in the 12-leaf lazy-periodic
   verification on lefford stopped loudly in fifteen minutes (`stage416_verify_12_capped.out`); `stage416_hc` now has a
   per-task node budget and the verifier reports over-budget terms as unverified. Two new 12-leaf lazy-periodic
   survivors surfaced before the cap (`S (S S S) S (S S (S S (S S) S))`, `S (S S S) S (S S (S S S S S))`, period 3 from
   item 55); the full 12-leaf run and the deep examination are in progress.

### Stage 421: A RECURRENT DESCENT HAS A NON-NORMALIZING ITEM IN EVERY PERIOD (machine-checked modulo Theorem 14)

 · `IsStream.recurrence_needs_divergent_item` (`[propext, Quot.sound]`, pinned): K-free stream, head-divergent engines,
   Theorem 14 as hypothesis, `E_0 ~ E_m` with `m ≥ 1`, and normal forms for `c 1 … c m` ⟹ `False`. Theorem C joins every
   item with its first-period phase (`IsStream.joinable_first_period`), confluence sends it to that phase's normal form
   (`Joinable.steps_nf`), K-freeness bounds its size (`IsStream.kfree_item`, `leafCount_le_of_steps`), and Theorem B
   forbids the bound. Normal forms enter as data, so no choice principle. Notes §15.
 · The Y/Θ route to a C30 counterexample now needs, all at once: a convertibility-periodic stream (C), unbounded items
   (B), a non-normalizing item in every period (this), and a self-prefixing engine that is a reduct-spiral (§9).
 · Addendum: `IsStream.not_literally_periodic` (pinned) — no K-free stream has `c (k+p) = c k` for all `k ≥ 1`, `p ≥ 1`;
   the items would be bounded by the first period. The Stage 416 observation "no stream is literally periodic" is now a theorem modulo Theorem 14.

### Stage 422: THE 12-LEAF LAZY-PERIODIC ROW — 29 SURVIVORS, 25 REFUTED AS RECURRENCES BY THEOREM C, 4 OPEN (PERIOD 4)

 · lefford, 24 guarded workers, 2,795 s: 16,822 no-hnf terms ≤ 12 leaves; 680 coarse candidates; 29 lazy-periodic at
   budget 1,000; 40 over the per-task node budget (unverified, one family with fragment `S (S (S S)) S`). Batch deep
   examination (`stage422_deep.py`, budget 10,000, 8 pairs each, 41 s): 25 SEPARATED (first differences at nodes
   1,289 … 8,504) — by Theorem C no engine recurrence of the flagged period for any of them; 4 OPEN, all period 4,
   all `S (S (S X)) (S (S S)) (S S)`, the 12-leaf cousins of the 11-leaf period-3 family; 100,000-node comparison in
   progress. Notes §16.
 · Engineering: `stage416_hc.NODE_BUDGET` is overridable (`HC_NODE_BUDGET`); the single-process candidate script's final
   BFS self-prefix join reached 12 GB locally and was stopped — Theorem C makes it redundant once items separate.
 · **Correction (Stage 451, 2026-12-06)** (`probes/stage451_audit.out` claims 9–12; text above kept). The 25 SEPARATED
   verdicts are lazy-comparison verdicts. Re-checked: the corrected comparison gives the same first-difference nodes for
   25 / 25 (none rests on the item-count artefact; SCREENED); 14 of the 25 are now certificate-separated (DESC-GF via the
   Stage 451 dovetail: 1 at round 1, 13 at round 2), 11 stay undecided at round 2 (SCREENED only). The 4 open period-4
   terms are superseded by the kernel-checked `rows12_16_no_recurrence`. Stage 423: the 40 over-budget terms are fully
   certified (normal-form inequality, sound by confluence; period 1 by certificate); "the 12-leaf row is closed" is
   SCREENED (the verify stage's 1,075 candidates: 1,061 separated by the corrected screen, 20 of them only at a later
   pair; 14 open = the 4 kernel-checked terms; verify-stage certificates not run). Rows 13–16: see the Stage 429
   (closure) correction.

### Stage 423: EVERY SIZE JUMP SEPARATES — THE PERIOD-4 FAMILY IS A SPIRAL WITH GROWTH; ALL 40 OVER-BUDGET TERMS REFUTED

 · The four open 12-leaf period-4 terms agree inside size blocks through 100,000 lazy nodes but separate across every
   size jump: first jump at node 24,496 (or 42), second jump at 272,902 (`stage423_pairs.py`, lefford). By Theorem C no
   engine recurrence `E_j ~ E_{j+4}` starts before the second jump; the `×11` growth of separation depth per jump is the
   spiral-with-growth signature seen at 11 leaves (node 2,043), one scale up. Bounded joins at `+16` find nothing.
 · The 40 over-budget terms are exponentially growing mixed streams (sizes doubling every 4 items); Theorem C plus
   normal-form inequality refutes periods 2–8, and adjacent-item separation at node ≤ 3 refutes period 1, for all 40.
   The 12-leaf row is therefore closed: no engine recurrence survives among the 16,822 no-hnf terms ≤ 12 leaves at the
   examined starts and periods.
 · The wrapper family `S (S^k X) (S (S S)) (S S)` (92 terms, k ≤ 4, |X| ≤ 5): 46 lazy-periodic at budget 2,000, periods 3
   and 4 for every k (the §16 "period k+2" guess is wrong — the tail sets the period); one period-1 candidate
   `S (S (S (S (S S) (S S)))) (S (S S)) (S S)` from item 5, under examination. Notes §17.
 · Addendum: the wrapper family's period-1 candidate separates at nodes 51–1,899; refuted.

### Stage 424: THE CENSUS CERTIFICATES MACHINE-CHECKED (`IsStream.no_recurrence_of_not_joinable`, `…_of_nf_ne`)

 · Theorem C from an arbitrary engine (`IsStream.shift`, `IsStream.item_periodic_from`) and its two contrapositives,
   pinned `[propext, Quot.sound]`: a non-joinable later pair at distance `p`, or two normalizing later items with
   different normal forms, refutes `E_j ~ E_{j+p}`. The second needs no heuristic; the first inherits the necessity
   theorem and the hnf cap from the lazy comparison. Notes §18. The 13-leaf verification is running on lefford.

### Stage 425: THE 13-LEAF ROW — 117 SURVIVORS, 151 OVER BUDGET, FIVE DEEP STREAMS WITH THE 12-LEAF JUMP DEPTHS

 · Census ≤ 13 leaves (lefford, 28 guarded workers, 3 h 10 min): 65,794 no-hnf; 7,781 literal repeats; 2,730
   coarse-periodic; 117 lazy-periodic survivors at budget 1,000; 151 over the 20M-node scratch budget.
 · Deep examination at budget 10,000: 102 separate inside their blocks; the 15 open terms are five streams by item
   sizes — three are the 12-leaf period-4 streams under extra wrappers (trailing `S`, tail `(S S) (S (S S) (S S))`,
   one more `S`), separating at the 12-leaf depths to the digit (24,003/24,496 and 272,775/272,902); one is the §17
   period-1 candidate as period 3 (24,363 and 273,155); one is new, a period-3 countdown with `−12` drift and `+66`
   refills, separating at 63,297 across its first jump and agreeing to 400,000 across its second (4M run pending).
 · All 151 over-budget terms refuted for periods 1–8: normal-form inequality (10 fully, 141 partly), early-pair lazy
   separation at depth ≤ 10 for the rest (`stage425_budget.py`), period 1 independently for all 151.
 · The 13-leaf row is closed at the examined starts and periods, modulo the one pending pair. Separation depth is a
   property of the stream, not the term: no new slow streams appeared, only the old ones re-wrapped. Notes §19.
 · Addendum: the new period-3 stream separates across its second jump at node 741,223 (×11.7 from its first jump,
   as the §17 law predicts). The 13-leaf row is closed with no pending pair.

### Stage 426: THE DESCENT MACHINE-CHECKED RELATIVE TO AN HNF ORACLE (`exists_stream`, Theorems B and C for terms)

 · `Universality/Descent.lean`: an `HnfOracle` (a `Term → Option Term` with its specification) and top termination
   (`TopTerm`, Waldmann 1998, explicit hypothesis) make §5's descent a construction: `rootIter_good` (the oracle's
   root steps form a chain of good engines), `descendRound_round` (one round is a `Round`), `descent_isStream`.
 · **`exists_stream`**: every K-free head-divergent term is `E_0` of a permanent stream with all engines
   head-divergent; **`items_unbounded_of_noHnf`** (Theorem B for terms, modulo Theorem 14); **`item_periodic_of_noHnf`**
   (Theorem C for terms). All `[propext, Quot.sound]`; no choice — the oracle is a parameter, sequences are built
   by recursion, the stop index by a `WellFounded.fix` least-witness search (`findLeast`). Notes §20.
 · Open as before: C30, C31, RTA #97. The 14-leaf census is running on lefford.

### Stage 427: THE 14-LEAF ROW — 522 SURVIVORS, 575 OVER BUDGET, TEN STREAMS, A PERIOD-5 STREAM AGREEING TO 4M NODES

 · Census ≤ 14 leaves (lefford, 13 h 30 min): 251,409 no-hnf; 36,274 literal repeats; 10,736 coarse-periodic; 522
   lazy-periodic survivors at budget 1,000; 575 over budget. Deep examination: 458 separate at budget 10,000; the 64
   open terms are ten item-size streams, 58 of them the five 12/13-leaf streams re-wrapped (same separation nodes to
   the digit), three new shallow period-3 streams, and one new period-5 stream.
 · 127 of 128 first/second-jump pairs separate (`stage425_pairs_14.out`, `stage425_pairs2_14.out`); the prelude pair
   of a shifted copy of the 53-stream needs 1,757,784 nodes. All 575 over-budget terms refuted for periods 1–8.
 · OPEN: `S (S (S S) (S S)) (S S S) (S (S S) (S S))`, period 5 from item 26, blocks growing ×1.3 per period; its pair
   `(26, 31)` agrees to 4,000,000 lazy nodes — the deepest agreement so far. Further pairs and a normal-form check
   running. Notes §21.
 · Addendum: the period-5 stream's lead refill pairs separate at nodes 1,729 and 18,351 (`(25,30)`, `(45,50)`); by Theorem C
   no engine recurrence `E_j ~ E_{j+5}` with `j < 45`. THE 14-LEAF ROW IS CLOSED. Lesson: compare lead items across refills.
 · Addendum 2: the companion pair `(26,31)` separates too, at node 13,552,813 (5,684 s, 40M budget;
   `stage427_p5_deep.out`) — 7,800× deeper than its lead pair. No pair of the period-5 stream agrees.

### Stage 428: THE 15-LEAF ROW — 2,099 SURVIVORS, 2,158 OVER BUDGET, 224 OPEN SAWTOOTHS, PERIOD-2 AND PERIOD-8 NEWCOMERS, ROW CLOSED

 · Census ≤ 15 leaves (lefford, 58 h 18 min): 950,245 no-hnf; 160,211 literal repeats; 41,661 coarse-periodic; 2,099
   lazy-periodic survivors at budget 1,000; 2,158 over budget (≈ 4× the 14-leaf row in every column).
 · Over budget: all 2,158 refuted for periods 1–8 (378 by fastfamily, 1,780 by the budget closer; period 1 for all).
 · Deep examination: 1,875 separate at budget 10,000; 224 open — 173 period 4, 46 period 3, 3 period 5, one period 2
   (`S (S (S S) (S S)) (S S) (S S (S (S S) (S S)))`, block-length-2 countdown, separates at node 43,361) and one period 8
   (`S (S (S S)) S (S (S S) (S S)) (S (S S) (S S))`, block-length-8 countdown, separates at nodes 34,522 and 144). The
   third period-5 term is the 14-leaf period-5 stream re-wrapped (same profile, separates at node 18,351).
 · The §21 "smallest item" lead-pair rule FAILS at 15 leaves: 192 of 224 terms agree on every lead pair to 400k nodes.
   The fastest-separating block position is stream-specific (smallest for period 5, first for period 4). Comparing
   every position of the first two jump blocks closes all 192 (1,953 pairs; fastest pair per term ≤ 67,238 nodes).
   `stage425_jumps.py` now emits every position.
 · Fifteen distinct separation depths for 224 terms (117 at 24,496; 50 at 24,003; 20 at 24,363; …): at most fifteen
   streams, two new. THE 15-LEAF ROW IS CLOSED (no engine recurrence at any examined start and period). Notes §22.
   C30, C31 open. Next affordable step: a 16-leaf census (≈ 10 days).

### Stage 429/430: THE 16-LEAF CENSUS LANDS (LAST ROW); THE SAWTOOTH COUNT IS INVISIBLE TO THE 12-ITEM LAZY WINDOW

 · Census ≤ 16 leaves (lefford, 983,082 s, resumable after the 2026-11-08 kill): 3,574,352 no-hnf; 685,534 literal
   repeats; 158,455 coarse-periodic; 8,295 lazy-periodic survivors at budget 1,000; 7,994 over budget (≈ 3.8× row 15).
   Deep examination and fast-family chain running (Stage 429 pipeline). DECISION: this is the last row census.
 · Stage 430: a countdown item of `S S S (S (S S)) (S (S S)) S` is `S (S S) (T_34 c) (S (S S) (T_k u) (T_35 v)) S`
   (`T_n x = S (S S) (T_{n-1} x)`), `k` falling one per item, the fixed towers rising one per refill. The count is the
   NUMBER OF PERMANENT ITEMS of a tower-headed sub-descent: a 12-item lazy window cannot see it (all countdown pairs
   agree to 4M nodes), a 40-item window separates them at ≈ 2,900 nodes, depth 4, hnf-2-args vs no-hnf. The rows'
   separation depths (§§17–22) are window properties, not stream properties; the verdicts stand.
 · Coverage gap: a separated pair `(i, i+p)` refutes `E_j ~ E_{j+p}` only for `j < i`; recurrences starting inside a
   late countdown are untested by any census. The 14-leaf period-5 companion `(26,31)` agrees to 4M at window 40 too
   (2-leaf layers, counts 1–4): not a window artefact, unexplained.
 · NEXT: Theorem S (machine-checked sawtooth non-periodicity for every start and period), design in
   `docs/superpowers/specs/2026-12-01-sawtooth-theorem-design.md`; needs a head-normalisation lemma (first concrete
   `NoHnf` proof in the repo). Notes §23. C30, C31 open.

### Stage 431: THEOREM S — THE 11-LEAF SAWTOOTH STREAM IS NON-PERIODIC UP TO CONVERTIBILITY FROM EVERY START; ITS ENGINES NEVER RECUR (MACHINE-CHECKED)

 · **Theorem S** (`sawtooth_nonperiodic`, `Universality/Sawtooth.lean`): for the permanent stream `c` of
   `T₀ = S S S (S (S S)) (S (S S)) S` and every `j₀`, `p ≥ 1`, some `i ≥ j₀` has `¬ Joinable (c i) (c (i+p))`.
   Corollary `sawtooth_no_recurrence`: `¬ Joinable (E j) (E (j+p))` for all `j`, `p ≥ 1` (via `saw_recurrence_periodic`,
   Theorem C for the explicit stream). `[propext, Quot.sound]`, pinned in `Audit.lean`; no hypotheses (no Theorem 14,
   no oracle, no `TopTerm`). Canonicity (`items_canonical`, `saw_items_canonical`): every head-divergent decomposition
   of a reduct of `T₀` has the same items up to convertibility, so the theorem is about `T₀`, oracle descent included (on paper).
 · Engine: with `w = S (S (S S)) (S (S S))`, `T_n` the `S (S S)`-tower over `w`: `A(k,b) = S (S S) T_k T_{b+1} y`,
   `R(b) = w T_{b+1} y`; `R(b) ⟶h A(b+1,b+1)`, `A(k+1,b) ⟶h³ A(k,b) · item`, `A(0,b) ⟶h³ R(b) · item'`, `T₀ ⟶h²⁷ A(1,1)`
   over six prefix items (`decide`). Cycle `b` has `b+1` items. Every engine lemma is generic in the trailing argument `y`; the stream, reading and theorem fix `y = S`.
 · Head normalisation (`Universality/HeadNorm.lean`, `headSteps_of_hnf`): a K-free term with an hnf reaches one by head
   steps — the repo's first route to a concrete `NoHnf` proof (`NoHnf.of_headInvariant`, `NoHnf.of_headSteps_to`). The
   planned commutation lemma was FALSE (counterexample `S (S S S S) S S` kept in the file); proved by Takahashi's
   parallel-reduction route (`ParI`). Engines head-divergent by a six-shape invariant (`SawShape`).
 · The counter reading (`sawItem_not_joinable`, any `j ≠ j'`): the stream of an item replays the engine from its own
   counter with trailing argument `y₁ = S (S S) Z_j`; at index `b+4+j'` the larger counter still shows a replay item
   whose index-`(b+2)` item is `y₁` (hnf, two arguments), the smaller one the next cycle's first item, whose
   index-`(b+2)` item is head-divergent. Two peels (`joinable_apps_of_noHnf`) and `not_joinable_of_noHnf_hnf2`. Kind
   invariants: `hnf2_of_joinable`, `NoHnf.of_joinable`. Path found first by `probes/stage431_reading.out` (b = 6…30).
 · Paper (notes §24): the number of leading nodes of one kind along a fixed direction of the INF tree is a conversion
   invariant; the sawtooth reads its counter as the phase of a replay, at depth two — visible only while `b+4+j'` lies inside the window.
   The §23 coverage gap is closed for `T₀`.
 · Open: the 2-leaf-layer sawtooths (the 14-leaf period-5 companion `(26,31)` agrees to 4M at window 40; the window-100
   pass timed out at 20,000 s); C31 and C30 open in general — for `T₀` the recurrence route is closed. Notes §24.

### Stage 429 (closure): THE 16-LEAF ROW IS CLOSED — THE LAST ROW

 · Over budget: all 7,994 refuted for periods 1–8 (`stage422_fastfamily_16.out` 1,820; `stage425_budget_16.out`
   6,174; `stage423_period1_16.out` all 7,994 by an adjacent pair).
 · Survivors: 7,501 of 8,295 separate at budget 10,000; 794 open sawtooths (periods 4/3/5/8/2: 611/165/11/4/3), jumps
   in every one (`stage422_deep_16.out`, `stage425_jumps_16.out`). All-positions comparison of the first two jump
   blocks, 5,948 pairs at 400,000 nodes (`stage425_pairs_16.out`): 1,779 separate, 4,169 agree; 793 terms close
   (fastest pair median 24,496, max 273,155), the separating position stream-specific as in Stage 428 (period 4: the
   third item in 592 of 611; period 3: smallest 85 / second 79). 28 distinct depths; 15 seen in rows 13–15 (774 terms),
   13 new (19 terms, mostly `w (S S) (·)` and `S w (·) (S S)` with `w` the 11-leaf sawtooth core of Stage 431).
 · The hold-out `S (S (S (S S))) (S (S S)) (S S) (S (S (S (S S))) S)` (s=33, p=3): three pairs agree to 400,000 at
   window 12. Window 40 at 400,000: still agree. Default window at 4,000,000: `(42, 45)` separates at node **609,297**
   (`stage425_pairs16w12_4m.out`) — a depth effect, not a window effect (2-leaf-layer towers of height 4–8, the
   14-leaf period-5 companion's family).
 · By Theorem C every lazy-periodic candidate at 16 leaves is refuted: **the 16-leaf row is closed with no engine
   recurrence**; the recurrence route is exhausted through 16 leaves. Notes §25. C30, C31 open; no row census follows (decision of Stage 430).
 · **Correction (Stage 451, 2026-12-06)** (`probes/stage451_audit.out` claims 13–16; text above kept). Rows 13–16
   (Stages 425, 427, 428, 429): the open terms, the hold-out and the companion are KERNEL-checked
   (`rows12_16_no_recurrence`, `holdout_no_recurrence`, `companion_no_recurrence`); the 7,501 deep separations are
   SCREENED (7,501 / 7,501 unaffected by the artefact, still heuristic; a 1-in-375 sample of 21 pairs at DESC-GF round 1:
   3 certified, 18 undecided); the over-budget pairs are certified (21,905 of 21,909: period 1 7,994 / 7,994, budget closer 13,911 / 13,915;
   4 SCREENED); the
   verify-stage rejections (158,455 candidates ≤ 16) are UNVERIFIED (not recorded; redoing them means redoing the
   census). "The recurrence route is exhausted through 16 leaves" therefore rests in part on unverified lazy verdicts.

### Stage 433: THEOREM S′ — THE 2-LEAF-LAYER SAWTOOTHS NEVER RECUR; THE 16-LEAF HOLD-OUT AND THE 14-LEAF COMPANION CLOSED (MACHINE-CHECKED, GENERIC IN y)

 · **Theorem S′** (`Universality/Sawtooth2.lean`, `[propext, Quot.sound]`, pinned in `Audit.lean`): for every trailing
   argument `y` with the round property `Layer2Round y l q` (`y Z W ⟶h* Z · l Z W` for all `Z`, `W`, `q ≥ 3` items, a
   `W`-slot and an engine slot) and the reading property `Layer2Slots y l q` (slot 0 of a block never joins slot `d`,
   `1 ≤ d ≤ q−1`, of another), from every start and for every period `p ≥ 1`: the engine never recurs
   (`saw2_no_recurrence`), the blocks are non-periodic (`saw2_blocks_nonperiodic`), the items are not eventually
   periodic (`saw2_nonperiodic`, the constructive `¬ ∀` form; `∃`-witness at distance `q·p`, `saw2_nonperiodic_mul`);
   canonicity `saw2T_items_canonical`. The programme's first NON-RECURRENCE theorem generic in the trailing argument `y` (Theorem S was about one term, `T₀`).
 · Engine: `F(j, b, y) = T'_j c (T'_{b+1} c) y` with `c = S (S S) (S S)`, `T'_n` the `S S`-tower;
   `F(j+1, b, y) ⟶h⁴ y F(j, b, y) (T'_b c y F(j, b, y))`, reset `F(0, b, y) ⟶h F(b+2, b+1, y)`. Head divergence by a
   head cycle (`NoHnf.of_headCycle`).
 · The reading: the counter is the phase of the reset — two states of one cycle differ in tower height `b` vs `b+1`
   (`saw2_same_cycle`), which descends `b` `W`-storeys (`saw2_wreading`) to `W(0, ·)` exposing 2 items against `q`, a
   shift by `q − 2` that `Layer2Slots` refutes (`saw2_shift`). The descent is the ×11-per-level law of the lazy BFS
   (W-reading depths 15, 415, 4,874, 54,609 hold-out; 27, 171, 1,729, 18,351 companion).
 · Instances: the 16-leaf hold-out (`holdY = S (S (S (S S))) S`, q = 3; `holdout_*`) and the 14-leaf period-5
   companion (`compY = S S S c`, q = 5; `companion_*`), each `Layer2Slots` one peel plus an hnf-arity mismatch.
 · Coverage: the 181 fixed-`y` terms (line count; 794 distinct terms in all — see Stage 434) of the Stage 432 classification (29 distinct `y`, all with the round property)
   would follow from the generic theorem once each `y` exhibits an `sH` slot (`Layer2Round.hslot`, `g_length`), its `Layer2Slots` peel is proved (it may fail for some `y`) and its own prefix lemma (`T ⟶h* apps (saw2E y s₀) pre`) is proved, EXCEPT the `q = 2` class `y = S S (S S c)` (4 terms; shift 0) (4 lines; 3 distinct terms — see Stage 434). Not
   covered: the 919 nested terms (line count; no nested class exists — see Stage 434) and the period-8 outlier. C30, C31 open in general. Notes §26.

### Stage 434: SYMBOLIC CERTIFICATES — THEOREM S′ FOR 791 OF THE 794 OPEN SAWTOOTHS OF ROWS 12–16 (MACHINE-CHECKED BY COMPUTATION); STAGE 432 CORRECTED

 · **Statement** (`Universality/Certificates.lean`, `Sawtooth2Y.lean`, `Sawtooth2Terms.lean`, `[propext, Quot.sound]`,
   pinned in `Audit.lean`): every certified open sawtooth of rows 12–16 is a `Saw2Term` (term, `y`, `Layer2Round`,
   `Layer2Slots`, start `s₀`, prefix `pre`, `T ⟶h* apps (saw2E y s₀) pre` by `decide`), and
   `rows12_16_no_recurrence` (`∀ t ∈ allTerms`, the engine stream never recurs); per term also `Saw2Term.nonperiodic`,
   `Saw2Term.nonperiodic_mul`, `Saw2Term.items_canonical`. Covered exactly: the generic Theorem S′ + 39 `y`-instances +
   791 term instances (`allTerms_length = 791`).
 · Method: symbolic terms with holes and the substitution lemma (`sHeadStepsN_sound`: a symbolic head step is a head step
   of every instance); a six-rule mismatch certificate checker (`arity | hnfVsDiv | hnfArg | peel | unfoldL | unfoldR`)
   with soundness `checkCert_sound` for the atom valuation `σc` (`Z`, `Z'` head-divergent K-free engines, `W`-atoms
   `saw2W (b−k) y Z`, `b, b' ≥ 1`); `Layer2Round.ofSym` and `Layer2Slots.ofCerts` with every hypothesis a `decide`.
   Theorem S′'s hypotheses weakened (statements unchanged): `Layer2Round.hslot` a head reduction (17 of the 39 `y` use,
   as emitted, a slot needing `rH` > 0 head steps; 14 have no syntactically Z-headed slot at all, 10 of the 11 MIXED-only `y`), `Layer2Slots.mismatch` with a slot `s` chosen per `d` (`y20` needs `s = 1` at `d = 3`).
 · Counts: 40 distinct `y`, 39 certified (`q ∈ {3, 4, 5, 8}`), 108 certificates of depth ≤ 7; 791 of the 794 distinct
   terms (4 / 11 / 49 / 159 / 568 by leaf count), every prefix verified; build 1.39 s (`Sawtooth2Y`) + 19.5 s (terms).
 · **ERRATUM (Stages 432–433):** "1,101 open sawtooths of rows 12–16" counted LINES of `stage432_classify.out`
   (`stage422_deep_n.out` lists all open terms of ≤ n leaves, so a `k`-leaf term repeats `17 − k` times): 794 distinct
   terms. The 181 / 919 / 1 split is a line count; the "nested" class does not exist (fixed-`y` instances whose engine
   emitted slot needs `rH` = 4–5 head steps, missed by the classifier's dominant-key rule); the period-8 "outlier" is `t0074`,
   an instance of the `q = 8` `y` `S S (S c) c`.
 · Open: the `q = 2` family (`y = S S (S S c)`, 3 distinct terms; `Layer2Round.q3` fails, shift 0); whether the
   certificates also cover 3-leaf-layer engines (not attempted); C30, C31 in general — nothing claimed beyond 16 leaves.
   Notes §27.
 · Next-stage queue (recorded 2026-12-03, both persisted; SUPERSEDED by Stage 435 — (B) done, queue replaced there): (A) PRIMARY — the general question: does every sawtooth
   engine, at any size, admit a slot-mismatch certificate, so that one theorem about the symbolic engine replaces the
   census (brainstorm first; first question: which property of `y` makes `checkSlots` succeed); (B) FALLBACK if (A)
   stalls — the `q = 2` family's own reading (3 terms; W-reading separates at `b = 0, 1`, ×23 per level; a `d = 1`
   certificate exists, rejected only by the `q < 3` guard). Notes §27 "Next stages".
 · Reconnaissance for (A), 2026-12-03 (scratch `y`-census ≤ 12 leaves; LAB_NOTEBOOK): of the 33,101 `y` with the round
   property and both slots, 26,584 are certified, 5,938 have `q = 2`, 579 fail — 563 by a symbolically divergent slot
   (`X Z` diverging without exposing `Z`), 12 by `Z` vs `Z' a⃗` (self-prefixing), 4 by identical closed slots; all
   2,648 failing slot pairs separate concretely. No recurrence candidate; two rules missing (divergent-stream
   comparison, non-self-prefixing). Caveat: `lazy_compare`'s item-count key is horizon-dependent — a count difference
   is not a separation.

### Stage 435: THEOREM S″ — THEOREM S′ FOR q ≥ 2 WITH A SINGLE BASE-CASE HYPOTHESIS; ALL 794 OPEN SAWTOOTHS OF ROWS 12–16 MACHINE-CHECKED NON-RECURRENT

 · **Statement** (`Universality/Sawtooth2.lean`, `Universality/Certificates.lean`, regenerated `Sawtooth2Y.lean`,
   `Sawtooth2Terms.lean`; `[propext, Quot.sound]`, pinned in `Audit.lean`): every statement of Theorem S′ (Stage 433)
   and of the per-term instances (Stage 434) holds under weaker hypotheses — `Layer2Round` with `q2 : 2 ≤ q` (was
   `q3 : 3 ≤ q`) and `Layer2Slots` reduced to the single field `wbase` (`W(0, y, F(j, b, y))` never joins
   `W(1, y, F(j', b', y))`, `b, b' ≥ 1`), the base case of `saw2_wreading` and the ONLY place the old slot mismatch
   (and `q ≥ 3`) was used. `rows12_16_no_recurrence` now covers `allTerms_length = 794`: every open sawtooth of rows
   12–16, the three `q = 2` terms (`t0070`, `t0410`, `t0559`) included.
 · Two certified routes to `wbase`: `Layer2Slots.ofShiftCert` (`q ≥ 3`; one slot certificate at distance `q − 2`
   through `Layer2Slots.ofShift` and the one-distance `saw2_shift`) and `Layer2Slots.ofWCert` (any `q`; one certificate
   on `(wbaseLeft ysym, var 3)`, the `saw2W_zero` reduct against the W-atom, `wbaseLeft_subst`); the old structure is
   `Layer2Mismatch` (`Layer2Slots.ofMismatch`; hand instances `holdSlots`/`compSlots` via `holdMismatch`/`compMismatch`).
   `checkSlots`, `checkSlots_spec`, `Layer2Slots.ofCerts` removed; the checker is unchanged. Stage 434's per-`d`
   certificate lists were overkill: only `d = q − 2` was ever used.
 · Numbers: 40 / 40 `y` (39 shift, 1 direct = `y09 = S S (S S c)`, `q = 2`, depth 5,
   `.unfoldR [.peel 1 (.peel 1 (.peel 0 (.peel 0 .hnfVsDiv)))]`); 794 / 794 terms (4 / 11 / 49 / 160 / 570), hold-out
   `t0259`, companion `t0018`. `y`-census ≤ 12 leaves (`probes/stage435_wbase.py census 12`): of the 33,101 `y` with
   the round property, both slots and `q ≥ 2`, 26,985 certified by the shift, 5,315 directly (32,300, 97.6 %), 801
   uncertified (178 with `q ≥ 3`, 623 with `q = 2`); the other classes equal the reconnaissance census exactly.
 · The `q = 2` scratch note "same-cycle engines do not separate within 300,000 nodes" was a breadth-first budget (the
   separation lies `b` tower storeys plus one reset deep), not a recurrence signal.
 · The 801 uncovered `y` (scratch rules research, depth 7; all rules-research numbers below — 51, 183 = 18 + 165, 567, 644 of 750, 174 / 178, 622 / 623, the 1 `y` of sound rule (i), ×23 per storey — are "(scratch research of 2026-12-03, not reproducible from the repo)"): 174 / 178 and 622 / 623 meet a symbolically divergent
   subterm on every needed pair, 4 identical closed slots, 1 a `W`-unfolding regress; `Z` vs `Z' a⃗` never alone.
   Rule (i) (finite prefix of divergent streams) is UNSOUND as named (needs `NoHnf` of the head part; with today's
   witnesses it certifies 1 `y`, with a free `NoHnf` 644 of 750); rule (ii) (refute `Z` vs `Z' a⃗`) is UNSOUND
   (`saw2F_round`), its strengthened theorem circular as a rule; sound substitutes R2 (two rounds, swapped `d = 2`
   certificate: 51) and a layered `ShiftAt` (183) leave 567 (98.3 % covered). Notes §28.
 · Open: the 567–801 uncovered `y` (none in rows 12–16); 3-leaf-layer engines (not attempted); C30, C31 in general —
   nothing claimed beyond 16 leaves.
 · Next-stage queue (2026-12-03, replaces Stage 434's): (B) DONE. (A1) R2 + layered `ShiftAt` — sound, small;
   (A2) a survey of the divergent sub-engines (how many parametric families) and a parametric `NoHnf` theory for them —
   the real content, and the level-of-abstraction question. The general C30/C31 remain open. Notes §28 "Next stages".
   (SUPERSEDED by Stage 436: (A1) done; the queue is (A2) only.)

### Stage 436: `ShiftAt` — THE SHIFT THEORY AND THE ENGINE-SHIFT CERTIFICATE RULE; y-CENSUS ≤ 12 LEAVES 97.6 % → 98.3 %

 · **Statement** (`Universality/Sawtooth2.lean`, `Universality/Certificates.lean`, new `Universality/Sawtooth2Layers.lean`;
   `[propext, Quot.sound]`, 13 pins in the Stage 436 block of `Audit.lean`): `ShiftAt y d` (no engine of cycle index
   ≥ 1 joins another under exactly `d` extra items) is closed under `d + q` (`shiftAt_add_q`) and, for `0 < d < q`,
   under `q − d` (`shiftAt_symm` = R2, one round); one engine slot pair at distance `d` gives it
   (`shiftAt_of_mismatch`, engine-only `hmis`); `ShiftAt y (q − 2)` is the W-reading's base case
   (`Layer2Slots.ofShiftAt`, `3 ≤ q`; `saw2_shift`, `ofShift` restated through it, signatures unchanged).
 · The checker's seventh rule `engShift` (two engine-headed spines whose argument counts differ, mod `q`, by a proved
   distance in `D`; never residue `0`), with `D` and `q` threaded through `checkCert`; `checkCert_sound` is the
   `D = []` case (all earlier certificates unchanged); `checkCert_sound_eng_gen` / `checkCert_sound_eng` under the
   engine valuation. Layered certificates (`checkLayers`, `closeD`; acyclic: `D` grows left to right) prove
   `ShiftAt y (q − 2)` (`checkLayers_sound`, `Layer2Slots.ofLayers`, `q ≥ 3`); the `q = 2` route `checkLayersW` runs
   the layers and then the direct W-base pair under the final `D` (`checkLayersW_sound`, `Layer2Slots.ofWLayers`, any
   `q`; plan amendment Task 3b — the design had omitted it). Instances by `decide`: `yL00S` (`q = 6`, closure only),
   `yL01S`, `yL02S` (`q = 4`, `engShift`), `yL03S` (`q = 2`, layer `d = 1` then an `engShift` W-base certificate).
 · Numbers (`probes/stage436_shiftat.py census 12`, appended to `stage436_shiftat.out`): of the 33,101 round-property
   `y` ≤ 12 leaves, `ok:shift` 26,985, `ok:direct` 5,315, `ok:layers` 69, `ok:wlayers` 165 — 32,534 covered (98.3 %),
   567 uncertified (was 801); the other classes unchanged (12 / 13,449 / 28,353 / 7,582 / 3). By `q` (scratch rerun):
   `layers` all `q ≥ 3` (38 without `engShift`, 31 with), `wlayers` all `q = 2`; uncovered 109 (`q ≥ 3`) + 458
   (`q = 2`). The design's 234 and 567 hold exactly; its 51 / 18 split of the `q ≥ 3` gain is search-dependent.
 · Scope: no term of rows 12–16 changes status (all 40 census `y` were already covered); a theory and census coverage,
   nothing more. Open: the 567 uncovered `y` (divergent sub-engines); 3-leaf-layer engines; RTA #97, C30, C31.
 · Next-stage queue (2026-12-03, replaces Stage 435's): **(A2) only** — a survey of the divergent sub-engines and a
   parametric head-divergence (`NoHnf`) theory for them. The general C30/C31 remain open. Notes §29.
   (SUPERSEDED by Stage 437: (A2) done by template certificates; the queue is (A3) "towers of towers".)

### Stage 437: HEAD-CYCLE TEMPLATE CERTIFICATES — A GENERIC DECIDABLE `NoHnf` RULE; y-CENSUS ≤ 12 LEAVES 98.3 % → 99.29 % BY THE PYTHON TWIN (FOUR y KERNEL-CHECKED)

 · **Statement** (new `Universality/Templates.lean`, `Universality/Certificates.lean`, new generated
   `Universality/Sawtooth2Templates.lean`; `[propext, Quot.sound]`, 10 pins in the Stage 437 block of `Audit.lean`):
   templates (`Template`: S-headed core over shape and tower holes, `tows` table of `(hole, f, b)`; `Coherent`: every
   tower hole is `f^κ b` with `κ ≥ 2`; `IsInstance`: a coherent substitution of the core applied to any trailing
   arguments); `checkTemplates Ts N` (symbolic head steps, a one-layer split `κ = 2` / `κ' + 1` of a tower hole at the
   head, a strict all-matches prefix matcher after ≥ 1 step — every hole, tower holes included, bound once per match —
   fuel `N`, ≤ 255 splits per template); `checkTemplates_sound`: every K-free instance of a checked set has no hnf, via
   `NoHnf.of_headCycle` (`match_sound`, `inst_split` by `cases κ`, `runT_sound`; no induction on a tower parameter).
 · The certificate language gains `SKind.ediv` (`eKind t w`: `n₀` symbolic entry steps, then the `m`-argument prefix
   is an instance of `Ts[i]`, `TemplateWitness = Ts N n₀ i m` carried in the certificate; `eKind_sound`) and the rules
   `ehnfVsDiv` / `epeel` (`hnfVsDiv` / `peel` with that `NoHnf` source; `cert_ehnfVsDiv_sound`, `cert_epeel_sound`);
   the unfold rules' kind guard is per rule (only the W-atom side), so every existing rule accepts a superset;
   `checkCert_sound`, `_eng`, `_eng_gen` keep their statements. Instances by `decide`: `yT00S`, `yT01S`, `yT02S`
   (`q = 2`, direct `ofWCert`; 3, 4, 3 witnesses, each `|Ts| = 2`) and `yT03S` (`q = 2`, direct; 4 witnesses, the
   re-measurement's heaviest: `|Ts|` 4, `N` 46, `n₀` 105; ≈ 2.9 s elaboration + kernel, no option change) — a
   `decide`-feasibility spot-check.
 · The spike's matcher (scratch) was unsound for nested towers (a hole in another tower's layer could bind to different
   heights per layer); the strict matcher is the authority and cost nothing: in a 25-`y` sample (60 witnesses, 305
   tower holes) no tower is nested.
 · Numbers — **Python-twin results, re-checked by the twin only** (`check_cert` / `check_templates`); the kernel has
   checked exactly the four `yT00S`–`yT03S`, and `decide` feasibility for the witnesses with `n₀` up to 247 or `N` up
   to 62 is untested beyond the `yT03` spot-check (`|Ts| × N` 184, the maximum; `n₀` 105).
   Re-measurement of the 567 (`probes/stage437_rerun567.jsonl`, strict twin, no engine/atom shortcuts):
   332 certified by the twin (`q = 2` 290 of 458, `q ≥ 3` 42 of 109; via direct 278, shift 37, wlayers 12, layers 5; by leaves
   10 / 11 / 12: 10 / 64 / 258), identical per `y` to the spike; the aligned twin (after the Lean alignment) reproduced
   it with identical routes and witnesses (scratch). Witness use: `|Ts|` 2–4, `N` 8–62 (median 24), `n₀` median 40.
   `census 12` (appended to `stage437_templates.out`): `ok:shift` 26,985, `ok:direct` 5,315, `ok:layers` 69, `ok:wlayers` 165, `ok:templates` 332 (n = 10 / 11 / 12:
   10 / 64 / 258) — 32,866 covered (99.29 %), 235 uncertified (1 / 24 / 210); the other classes unchanged
   (12 / 13,449 / 28,353 / 7,582 / 3). 1,048 s, 242 MB.
 · Scope: no term of rows 12–16 changes status; census coverage and a generic rule, nothing more.
   Open: the 235 uncovered `y` (168 `q = 2`, 67 `q ≥ 3`): the non-settling third of the survey's sub-engines
   (635 of 2,011: towers of towers), linked-height rejects (parameter constraints); 3-leaf-layer engines; RTA #97, C30, C31.
 · Next-stage queue (2026-12-03, replaces Stage 436's): **(A3) "towers of towers"** — templates whose layers are
   template-parametric, the research frontier. Fallbacks: parameter constraints between towers; a per-witness
   `checkTemplates` lemma for scale. The general C30/C31 remain open. Notes §30.
   (SUPERSEDED by Stage 438: (A3) reconnoitred — "towers of towers" refuted as stated; rank 1, linked heights, done;
   the queue is rank 2 (shift theory, q = 2 direct route) and rank 3 (duplicating-context towers). Notes §31.)

### Stage 438: OFFSET-SHARED TOWER HOLES — LINKED HEIGHTS IN THE STAGE 437 LANGUAGE, NO LEAN CHANGE; y-CENSUS ≤ 12 LEAVES 99.29 % → 99.32 % BY THE PYTHON TWIN (11 y KERNEL-CHECKED)

 · **Statement** (new generated `Universality/Sawtooth2Shared.lean`; `[propext, Quot.sound]`, 11 pins in the Stage 438
   block of `Audit.lean`; no change to `Templates.lean`, `Certificates.lean`, `Coherent`, the matcher or the split):
   `yS00S`–`yS10S`, `Layer2Slots` by `decide` for the 11 class-E `y` of the 235 left by Stage 437 (`i437` 20, 22, 86,
   92: `q = 4`, `ofShiftCert`; 109, 203, 235, 237, 266, 267, 268: `q = 2`, `ofWCert`). A tower of height `κ + c` over
   `(f, b)` is the pattern `f^c t` with `(t, f, b) ∈ tows`; a repeated hole binds once, so `Coherent` already forces the
   link and `checkTemplates_sound` / `eKind_sound` cover the new witnesses unchanged. Heaviest witness `yS02w0`
   (`|Ts|` 3, `N` 78, `n₀` 79; its `N − 1` mutant rejected by `decide`); the file builds in 17 s, 2.09 GB peak.
 · Python twin: extractor mode `share` (offset classes of varying tower heights → one hole per class and (layer,
   base), explicit `f^c` layers), tried after the old modes; `minimise` fix (the final match after a split at step `N`
   is refused by the fuel test — `N` was one too small; twin-only defect, Lean is the arbiter); template cap
   `MAX_TEMPLATES` 80 → 120.
 · Numbers — **twin only** except the 11 `ySxxS`: the 26 linked-height rejects all get a witness (`e_kind`,
   `validate_concrete` 0 failures) with a repeated hole in a closed share candidate (23 accepted through `share`;
   rej192/196/197 keep their old `pos` witness). Re-run of the 235 (`probes/stage438_rerun235.jsonl`): 11 certified,
   224 fail; witness uses 34, `|Ts|` 2–3, `N` 8–78, `n₀` 0–90. **Sharing certifies 7** (203, 235 share only; 109, 237,
   266, 267, 268 share + one `pos` witness); **the cap raise certifies 4** (20, 22, 86, 92: 84-core windows, all
   witnesses from the old `pos` mode) — the reconnaissance's "all 11 by offset sharing" was partly a cap artefact.
   `census 12` (appended to `stage438_share.out`): `ok:templates` 343 (n = 10 / 11 / 12:
   11 / 64 / 268) — 32,877 covered (99.32 %), 224 uncertified (0 / 24 / 200); the other classes unchanged
   (26,985 / 5,315 / 69 / 165; 12 / 13,449 / 28,353 / 7,582 / 3). 1,214 s, 262 MB.
 · Scope: no term of rows 12–16 changes status; census coverage and 11 instances, nothing more.
   Open: the 224 uncovered `y`: W + N 23 (Z- vs Z′-headed engine pairs, `q = 2` direct route, `D = []`), X + M 201
   (duplicating context towers, two height parameters with an order constraint `k ≤ b`); RTA #97, C30, C31.
 · Next-stage queue (2026-12-03, replaces Stage 437's): **rank 2** — shift theory for the `q = 2` direct route
   (≤ 23 `y`); **rank 3** — duplicating-context towers with parameter-shared heights and an order link (≤ 201 `y`;
   718 / 735 sub-engines settle under the abstraction, 0 closed by the prototypes; semantics in
   `docs/rta97-a3-recon-2026-12-03.md` §5; do not start before a prototype closes one non-regular sub-engine). The
   general C30/C31 remain open. Notes §31.
   (SUPERSEDED by Stage 439: rank 2 re-diagnosed — not shift theory but the height-generic W-atom of the direct
   route — and done by the closed W-base route; the queue is rank 3 only, ≤ 183 `y`. Notes §32.)

### Stage 439: THE CLOSED W-BASE ROUTE — THE "SHIFT-THEORY GAP" WAS A HEIGHT-GENERIC W-ATOM; y-CENSUS ≤ 12 LEAVES 99.32 % → 99.45 % BY THE PYTHON TWIN (4 y KERNEL-CHECKED)

 · **Statement** (`Universality/Certificates.lean`: `wbaseRight1 ysym := S S c ysym (var 1)`, `wbaseRight1_subst`,
   `Layer2Slots.ofWCertClosed`, `Layer2Slots.ofWCertClosedD`; new generated `Universality/Sawtooth2Closed.lean`;
   `[propext, Quot.sound]`, 7 pins in the Stage 439 block of `Audit.lean`; no change to `checkCert`, `Cert`, `wAlts`,
   `sKind` or any `checkCert_sound*`): the direct W-base pair stated as closed terms, `(wbaseLeft ysym, wbaseRight1
   ysym)` instead of `(wbaseLeft ysym, var 3)`. Under `σc y b b' Z Z'` the closed right side is syntactically
   `saw2W 1 y Z'` for every `b, b'`, so `checkCert_sound` at heights 1, 1 and the `saw2W_zero` step close `wbase`
   exactly as in `ofWCert`; the search no longer meets the succ alternative of a height-generic W-atom.
   `yC00S`–`yC03S`: `Layer2Slots` by `decide` for `i437` 202 (`q = 2`, no witness), 204 (`q = 2`), 35 and 103
   (`q = 5`; 103 carries the heaviest witness of the 41, `|Ts|` 3, `N` 31, `n₀` 96); `yC00`'s leaf mutant
   (`hnfVsDiv` → `arity`) rejected by `decide`; the file builds in 2.4 s, 852 MB.
 · ERRATUM to Stage 438's rank 2: the 23 class-W + N `y` were not a shift-theory gap. Their failing nodes are Z/Z′
   engine-spine pairs of residue 0 mod `q` (1,407 of 1,472; reconnaissance, scratch), which no sound fact refutes —
   `ShiftAt y 0` fails by reflexivity, `ShiftAt y q` is refuted by `saw2F_round`, and `wbase` includes `Z = Z'`, so no
   "different atoms" rule is sound. They are debris of the succ alternative of `var 5 = W(B' − 1, y, Z')`, a
   statement `ofWCert` never needs (`docs/rta97-b2-recon-2026-12-03.md` §2; notes §32).
 · Numbers — **twin only** except the four `yCxxS`: the 224 re-run (`probes/stage439_rerun224.jsonl`): 41 certified,
   183 fail, all 41 via `closed`, `i437` set exactly the reconnaissance's; by `q` 2 / 4 / 5: 27 / 3 / 11 (`q = 3`: 0
   of 46); by class W + N 23 of 23, M 14, X 4; 6 of the 41 need no template witness; 63 witness uses, `|Ts|` 2–3,
   `N` 14–31, `n₀` 3–96. `census 12` (appended to `stage439_closed.out`): `ok:templates` 384 (n = 10 / 11 / 12: 11 / 66 / 307) — 32,918 covered (99.45 %), 183 uncertified (0 / 22 / 161); the other classes unchanged (26,985 / 5,315 / 69 / 165; 12 / 13,449 / 28,353 / 7,582 / 3). 1,753 s, 428 MB.
 · Scope: no term of rows 12–16 changes status; census coverage and 4 instances, nothing more.
   Open: the 183 uncovered `y` (`q = 2` 134, `q = 3` 46, `q = 4` 2, `q = 5` 1; class X 140, M 43 — every one meets
   a non-regular sub-engine: duplicating context towers, two height parameters with an order constraint `k ≤ b`);
   RTA #97, C30, C31.
 · Next-stage queue (2026-12-04, replaces Stage 438's): **rank 3** — duplicating-context towers with parameter-shared
   heights and an order link (≤ 183 `y`; semantics in `docs/rta97-a3-recon-2026-12-03.md` §5; do not start before a
   prototype closes one non-regular sub-engine). Fallbacks: a per-witness `checkTemplates` lemma; `decide` at `n₀`
   247; a layered-closed checker (`ofWCertClosedD` exists, unmeasured). The general C30/C31 remain open. Notes §32.
   (SUPERSEDED by Stage 440: rank 3 done in the plain context-tower language with a rotation canonicalisation in the
   extractor — no valuation, simultaneous split or order link; 15 `y` left. Notes §33.)

### Stage 440: CONTEXT TOWERS — DUPLICATING-CONTEXT LAYERS, ROTATION NOT AN ORDER LINK; y-CENSUS ≤ 12 LEAVES 99.45 % → 99.95 % BY THE PYTHON TWIN (4 y KERNEL-CHECKED)

 · **Statement** (new `Universality/TemplatesCtx.lean`; `Universality/Certificates.lean`: `TemplateWitnessC`,
   `EWitness := plain | ctx` with a coercion from `TemplateWitness`, `eKind` by cases; new generated
   `Universality/Sawtooth2Ctx.lean`; `[propext, Quot.sound]`, Stage 440 pins in `Audit.lean`; no change to
   `Templates.lean`): `checkTemplatesC_sound` — a finite set of context-tower templates (tower entries `(h, C, b)` with
   a context `C` in which the reserved hole `box = 1000` occurs any number of times; one independent height per hole;
   the Stage 437 single-hole split through `plugC`; a matcher binding `□` per layer and refusing `□` in every binding)
   closed under symbolic head reduction gives `NoHnf` (by `NoHnf.of_headCycle`; `subst_plug`, `match_soundC`,
   `inst_splitC`). Stage 437's language embeds by `toCtx (h, f, b) := (h, app f □, b)` (countdown accepted at 17,
   rejected at 16, by `decide`). `eKind_sound`, `cert_ehnfVsDiv_sound`, `cert_epeel_sound` keep their statements.
   `yX00S`–`yX03S`: `Layer2Slots` by `decide`, every witness a context witness (`yX00` = `y[13]`, `q = 5`, shift, four
   witnesses; `yX01`, `yX02` `q = 2`, direct; fix wave: `yX03` = row `i` 0 of the 183 re-run, `q = 3`, shift, one
   6-template witness); mutant (`yX00w0` minus template 1) rejected, its positive control (intact `yX00w0`) accepted;
   the file 3.6 s, 0.83 GB without `yX03`, 5.9 s, 1.63 GB with it.
   The Stage 437–439 instance files compile unchanged except one ascription (`Sawtooth2Shared.lean`'s mutant
   `({ yS02w0 with N := 77 } : TemplateWitness)`).
 · ERRATUM to Stages 438–439's rank 3: the (A3) rank-3 design (parameter valuations in `Coherent`, a simultaneous
   split, an order link `k ≤ b`) is superseded. The failing branch on sub-engine #8 contains `k ≤ b` instances, so it
   was not the spurious `k > b` branch; the extractor had chosen *rotated* contexts (`C₅₃ = S∘D`, `C₅₂ = D∘S`), which a
   syntactic matcher cannot identify. A rotation canonicalisation in the extractor (`C^j[F[b']] = F[(G∘F)^j[b']]`)
   lets the plain language close 690 of 735 non-regular sub-engines (0 without it; `docs/rta97-c3-spike-2026-12-04.md`
   §A–§B, scratch).
 · Numbers — **twin only** except the four `yXxxS`: the 183 re-run (`probes/stage440_rerun183.jsonl`): 168 certified,
   15 fail, exactly the spike's set; by route closed 83 / direct 46 / shift 39; by leaves and `q` 11/q2 17 of 19, 11/q3
   3 of 3, 12/q2 112 of 115, 12/q3 33 of 43, 12/q4 2 of 2, 12/q5 1 of 1; 262 witness uses, 219 context (minimised:
   `|Ts|` 2–7, tree nodes 251–6,197, `N` 8–76, `n₀` 0–244). `census 12` (appended to `stage440_ctx.out`):
   `ok:templates` 552 (n = 10 / 11 / 12: 11 / 86 / 455) — 33,086 covered (99.95 %), 15 uncertified (0 / 2 / 13); the
   other classes unchanged (26,985 / 5,315 / 69 / 165; 12 / 13,449 / 28,353 / 7,582 / 3). 2,046 s, 478 MB. Kernel
   budget (standalone `decide`): 3 / 6 / 7 templates (925 / 946 / 6,197 nodes, `N` 16 / 44 / 76) → 0.80 / 3.51 / 19.5 s,
   0.54 / 1.24 / 4.69 GB; the heaviest `y` (row `i` 80, emitted first as a different `yX03`) built at 8.72 GB alone and was dropped (6 GB
   rule).
 · Scope: no term of rows 12–16 changes status; census coverage, a generic rule and 4 instances, nothing more.
   Open: the 15 uncovered `y` (12 `big`: tree-exponential skeletons, a wall for tree-shaped `STerm`; 2 over 120
   templates; 1 not closing); RTA #97, C30, C31.
 · Next-stage queue (2026-12-04, replaces Stage 439's): DAG-shaped symbolic terms (or a bound on tree size) for the 12
   `big`; a reading of the 3 others; per-witness-once `decide` (`eKind_of_checked`, proposed; does not exist yet,
   over a separately decided `checkTemplatesC` fact) to admit instances of the heaviest `y`'s size. The general C30/C31 remain open. Notes §33.
   (SUPERSEDED by Stage 441: the 15 are closed by engine unfolding in the certificate language — no DAG-shaped terms,
   no larger cap, no sub-engine reading needed; the queue is Stage 441's. Notes §34.)

### Stage 441: ENGINE UNFOLDING — THE CERTIFICATE CHECKER OVER AN EXTENSIBLE ADMISSIBLE VALUATION; y-CENSUS ≤ 12 LEAVES 99.95 % → 100 % BY THE PYTHON TWIN (15 y KERNEL-CHECKED)

 · **Statement** (`Universality/Certificates.lean`, new section "Engine unfolding"; new generated
   `Universality/Sawtooth2Unfold.lean`; `[propext, Quot.sound]`, Stage 441 pins in `Audit.lean`; no change to
   `checkCert`'s existing cases, `σc`, `wAlts`, `checkCert_sound*`, `Templates*.lean`): `checkCertE_sound` — a
   certificate checked by `checkCertE` under a table `tab` of atom kinds (`AKind := eng | w e pos`: an engine
   `saw2F j b y`, `b ≥ 1`, or a W-term `saw2W m y Z_e`, `m ≥ 1` when `pos`) refutes joinability for **every**
   valuation `σ` admissible for `tab` (`Adm`: all values `NoHnf` and `KFree`, tabled values of their kind). New rules:
   `unfoldEL`/`unfoldER` (an engine atom unfolds by `saw2F_round_any` into a fresh `.eng` atom and a fresh `.w _ true`
   atom, appended); `unfoldL`/`unfoldR` read W-atoms from the table (`wAltsE`: zero tower when `pos = false`, successor
   round with a fresh `.w e false` atom); `engShift` requires both heads tabled `.eng`. Proof (≈ 670 lines): strong
   induction on the certificate size with table and valuation quantified inside; `Adm.push` extends the valuation at
   fresh indices, `subst_eq_of_agree` keeps the old sides' values. `Layer2Slots.ofCertE` / `ofCertED`: a certificate
   for the closed W-base pair under `[.eng, .eng]` at fuel `fuelE = 12` gives `Layer2Slots y (lOf lsym) q`
   (`adm_wbase`: `Adm` at the real `wbase` valuation). The two new `Cert` constructors are additive (`checkCert`
   returns `false` on them); every committed Stage 434–440 instance file compiles unchanged.
   `yU00S`–`yU14S`: `Layer2Slots` by `decide` for the 15 `y` no earlier route reached (four conversion classes;
   `q = 3` depth 10, three engine unfolds and both W alternatives; `q = 2` depth 3–4), every certificate
   witness-free; file 1.9 s, 504 MB; a leaf mutant and a fuel mutant rejected. Smoke: `i 5095` by
   `peel 1 (unfoldEL (unfoldEL (peel 0 hnfVsDiv)))`, `decide` 641 ms + kernel 961 ms.
 · **Reconnaissance verdict recorded** ((D4) `docs/rta97-d4-recon-2026-12-04.md`, (E5)
   `docs/rta97-e5-spike-2026-12-04.md`; Python-only scratch, committed verbatim): engine-stream types (`typeSep`,
   engine atoms unfolded by the round) separate 32,903 of 33,101 `y` at depth ≤ 4 (99.40 %), including all 15, with
   0 wrong separations in 95,000+ adversarial checks; the recommended form is a certificate with an engine-unfolding
   rule, not a kernel computation of type streams — this stage. A uniform *criterion* is in hand; a uniform
   *argument* (`∀ y, Layer2Round → Layer2Slots`) is not: the separation of the residual (dominated by `q = 2`,
   Z-vs-Z' residue 0) lives inside closed divergent sub-engines (the zoo).
 · Numbers — **twin only** except the 15 `yUxxS`: the 15 re-run (`probes/stage441_rerun15.jsonl`): 15 ok, all via
   route `closedE` (run once, after both earlier passes fail, so no earlier certificate moves), 0 template witnesses,
   `FUEL_E` 12; search 0.00–0.25 s per `y`. `census 12`: **33,101 of 33,101 (100 %)**, 0 uncertified;
   `ok:templates` 11 / 88 / 468 (n = 10 / 11 / 12); other classes identical to Stage 440; 2,074 s, 409 MB.
   `census-e 12` (no template witness — the uniform criterion's own coverage): 32,913 (99.43 %), residual 188
   (0 / 3 / 185); 489 s, 300 MB. The census-e residual is the SAME SET as the (E5) `typeSep`
   template-route residual (checked in scratch: all 188 `typeSep`-residual `y` are witness-free uncertified; equal
   cardinality).
 · Scope: **proved** by `decide` in the repo: `Layer2Slots` for 38 `y` (23 from Stages 437–440, 15 here);
   **certified** by the twin: all 33,101 round-property `y` ≤ 12 leaves. No uniform theorem; no term of rows 12–16
   changes status. Open: RTA #97, C30, C31 (unchanged — a uniform `Layer2Slots` would close only the recurrence
   route for one engine family).
 · Next-stage queue (2026-12-04, replaces Stage 440's): `Layer2Slots.of_conv` (conversion invariance in `y`) and a
   census by conversion class; `EWitness.pre` (per-set `decide` declarations) to admit the heaviest context instances
   and the 188 template-only `y` at scale; the 13-leaf census on lefford (69,138 round-property `y`). The general
   C30/C31 remain open. Notes §34.

### Stage 442: TWINS — THE FIRST MACHINE-CHECKED CONTENT ABOUT PAIRS OF DISTINCT TERMS ON THE C30 SIDE; C32 (TWIN RIGIDITY / EXPOSURE LEMMA) REGISTERED

 · Sources: the (F6) strategic reconnaissance and the (G7) twin-search spike (`docs/rta97-f6-recon-2026-12-04.md`,
   `docs/rta97-g7-spike-2026-12-04.md`, committed verbatim; scripts under `probes/prototypes/stage442/`). Every figure
   below that is not a named theorem is **Python-only scratch** (G7 or F6 measurements, or the Stage 442 probe), not
   kernel-checked.
 · **Twins.** Distinct S normal forms `y₁ ≠ y₂` with `y₁ v ⟶* N ⟵* y₂ v` for an inert atom `v`; reduction is stable
   under substitution, so `y₁ a ~ y₂ a` for every closed `a`, and `C[y₁]`, `C[y₂]` can differ only through
   **unapplied** occurrences. Through 12 leaves there is exactly one pair among the `S a b` normal forms whose `y v` normalises (Stage 451: may undercount; rests on `lazy_compare`; notes §44 (5)) (F6/G7, scratch); the non-normalising candidates were all separated at ≤ 9 lazy nodes, with 255 terms undetermined at the node cap (11 of them at 12 leaves) (F6, G7 §A;
   the committed probe re-measures to ≤ 11 leaves, covers only `y v` that normalise within 3,000 steps / 20,000 leaves and
   silently drops the rest — measured drops 5 / 19 / 85 / 323 at exactly 10 / 11 / 12 / 13 leaves; `twin_census` now
   returns the count): **P1** `y₁ = S (S (S S) S) (S S S)` (8 leaves),
   `y₂ = S (S S (S S S)) (S (S S S) S)` (11 leaves). Twins are the only *known* source of C30-relevant pairs; nothing
   says they are the only route to a C30 counterexample.
 · **THEOREMS** (`Universality/Twins.lean`; Stage 442 pins in `Audit.lean`; no `sorry`, `native_decide`,
   `Classical`): `twin₁_app`, `twin₂_app` — `app twinᵢ a ⟶* twinN a` for every `a` (10 and 14 explicit S
   contractions, generic in `a`; `twinN a = a W (a W (S a W))`, `W = a (S a) (S a (S a))`); **`twin_app_joinable`**
   (depends on no axioms); `twin₁_nf`, `twin₂_nf` (by `stepOnce_none_normal rfl`), `twin_ne_term` (`decide`),
   **`twin_ne : ¬ Joinable twin₁ twin₂`** (`[propext, Quot.sound]`; distinct normal forms cannot join); the
   certificate theorem **`twin_fill_joinable`** (`[propext]`): for a hole context `C : Ctx` with `AppliedHoles C`
   (every hole is the function of an application), `Joinable (fill C twin₁) (fill C twin₂)` — branch (a) of C32 below,
   for **syntactic** applied-hole contexts only (C32's "Y-certified" is wider: it lets a head reduct split; that
   generalisation is not proved). Also proved, **not pinned in Audit**: the analogues `twinP{2,3,4}_app_joinable`,
   `twinP{2,3,4}_ne` for the three other primitive pairs P2–P4 (literals as in G7 §A). Correction to G7 §A: the common
   normal form is `v A B` for P1, P2 and `v A B C` for P3 **and** P4 (G7 names only P4).
 · Probe `probes/stage442_twins.py` (+ `test_stage442_twins.py`, 9 tests; the census covers only `y v` that normalise within the caps and drops the rest, 5 / 24 dropped cumulative at ≤ 10 / ≤ 11 leaves): recomputes `twinN` and checks it against the
   Lean literal; twin census over `S a b` normal forms: ≤ 10 leaves none, ≤ 11 exactly {P1} (tests), ≤ 13 the five
   pairs P1, P2, P4, `S S P1`, `S P1 S` (scratch run, matches G7 §A); applied-hole contexts join, unapplied ones
   separate (twin-only evidence for `twin_fill_joinable` and the E0 exposure).
 · Registered: **C32 (twin rigidity / exposure lemma)** — a CONJECTURE, not proved. Statement (G7 §C):
   *Setup.* `y₁ ≠ y₂` S normal forms with `y₁ v ⟶* N ⟵* y₂ v`. Work in `S ∪ {Y}` with the derived rule `Y x → N[x]`
   (a faithful model of both twins, since `N` is `v`-headed), and let `C[Y]` be any term with `NoHnf (C[y₁])`. A
   **peel path** π is a finite sequence of moves, each from a `NoHnf` node `E c₁ ⋯ c_k` to a permanent item `cᵢ` (the
   step `joinable_app_iff_of_noHnf` licenses) or from a node with hnf `S a₁ ⋯ a_m` to some `aᵢ`. `C[Y]` is
   **Y-certified** if some head reduct is `P a₁ ⋯ aₙ` with no unapplied `Y` in `P` and every `aᵢ` Y-certified (a normal
   form is certified when it has no unapplied `Y`). *Statement.* Exactly one of:
   (a) `C[Y]` is Y-certified, and then `C[y₁] ~ C[y₂]`;
   (b) some peel path π makes `C[Y]|π` normalise to an `{S, Y}` normal form with `Y` as a direct spine argument —
   `Y` itself (E0), `S Y ⋯` (E1) or `S a Y` (E2) — and then `C[y₁]|π`, `C[y₂]|π` have distinct normal forms, so
   `¬ C[y₁] ~ C[y₂]` and the INFs differ at depth `|π|`.
   *General form* (no twins): a residual of an inert subterm that is never applied cannot stay in the operator
   (non-permanent) part of a head-divergent term forever; it reaches a permanent item as E0, E1 or E2. The excluded
   third case — held in the engine forever while every emitted copy is eventually applied — is exactly the F6
   counterexample shape.
   (Stage 444: C32 is SPLIT. **C32-L1** — the "held in the engine forever" exclusion at level 1, for any K-free inert
   `y`: absorbed, or a permanent item carries the residual (E0 or an unapplied occurrence; the shape clause "as E0, E1
   or E2" is not part of it) — is a THEOREM modulo `HnfOracle` + `TopTerm`, `exposure_level1`. It is about the occurrence as a whole: all copies
   applied, or at least one copy reaches an item; other copies may remain in the operator. **C32-deep** — the level
   recursion ends — stays OPEN. See the Stage 444 entry.)
   (Stage 445: C32-deep RESTATED as "certified, or some peel branch exposes at a normal form"; the GENERAL (non-twin)
   form is refuted (paper, hand invariants; scratch-checked) by h8 #6321 and retired; the twin form stays live, under
   direct threat from K11 candidate 1. See the Stage 445 entry.)
   (Stage 446: C32 (twin form) REFUTED modulo the paper INF link by candidate 1 — (a) fails at kernel level, (b) fails
   modulo the link. See the Stage 446 entry.)
   *What it gives:* C30 for every pair of the form `C[y₁]` vs `C[y₂]`; it kills the twin route to a C30
   counterexample. *What it does not give:* C30 in general — pairs differing by non-twin subterms are untouched.
 · EVIDENCE for C32 (all **G7 scratch, Python-only**, `[M]` in G7 §A–§C; nothing kernel-checked):
   - Twin census to 14 leaves (41,834 `S a b` normal forms): **9 twin classes**, all pairs, all proved by a common
     `v`-headed normal form — primitive P1 (≤ 12), P2 and P4 (13), P3 (14), plus the derived `S S P1`, `S P1 S` (13)
     and `S (S S) P1`, `S P1 (S S)`, `S (S P1) S` (14). No non-normalising twins (Stage 451: may undercount; rests on `lazy_compare`; notes §44 (5)) (120 candidate pairs, all differing
     within ≤ 9 lazy nodes); 255 terms undetermined at the node cap. Arity-2 twins not censused beyond F6's ≤ 11.
   - **1,580 engine contexts** (395 per pair × P1–P4: `saw2F`, `saw2W`, the 3-leaf family, the 15 eight-leaf no-hnf
     terms in 14 contexts each; `j, b ≤ 3`): 1,195 exposed and all verified on the real twins (1,189 by the search,
     6 by the law), 132 Y-certified, 240 twin-free, 12 with an hnf, 1 undetermined (P4 `F(1,0,S S Y)`, search timeout).
   - **21,518 small contexts** over `{S, □}` (P1: all 19,937 with ≤ 7 leaves; P2–P4: 527 each with ≤ 5): 11,611
     exposed (11,599 verified on real terms; 12 `Y (…)`-headed ones whose real item does not normalise within the caps
     stay symbolic), the rest hnf/nf, twin-free or Y-certified, 68 undetermined at the 1.5 M node cap.
   - In all: **12,806 exposures, 12,794 verified on real terms**; 68 + 1 undetermined; **no pair agrees deeply and
     fails to join**.
   - Exposure shapes (G7 taxonomy): **E0 5,171** (646 engines + 4,525 contexts), **E1 6,775** (212 + 6,563), **E2 855**
     (332 + 523), + 5 engine exposures not classified by the taxonomy run. No other shape; every exposure starts at a permanent item.
   - **The sawtooth depth law** (j ≤ 3, b ≤ 4, and j = 0, b ≤ 6 for P1; all four pairs; every case verified on the
     real terms): `F(j,b,y₁)` and `F(j,b,y₂)` are INF-separated at depth exactly `b + 3 + [j = 0]` (P1, P3) or
     `b + 4 + [j = 0]` (P2, P4), at the normal form `S (S S y) (S (S S y))` (the `W(0) = c y Z` reset). Finite for
     each `b`, unbounded across the family.
   - **Caveat (breadth-first lazy comparison):** `stage416_hc.lazy_compare` costs ≈ 12^depth, so "agrees to N lazy
     nodes" means agreement to depth ≈ log₁₂ N (≈ 4.6 at 10⁵). `F(0,3,y₁)` vs `F(0,3,y₂)` "agrees to 10⁵ nodes" and
     `conv` fails, yet it is separated at depth 7. Node counts are not evidence of deep agreement (also F6's "agree to
     600 nodes" cases, depth ≈ 2.6). The exposure DFS gives exact shallowest depths only up to 4; deeper ones (cap 14)
     are upper bounds; contexts cover ≤ 7 leaves (P1) and ≤ 5 (P2–P4) only.
 · WHAT A PROOF NEEDS (G7 §C): (1) residual / marked-occurrence tracking — `Term` has no variables; `Bracket.lean`'s
   `TermV` has `subst` but no reduction-under-substitution lemma (≈ 1–2 weeks of infrastructure); (2) an idea for the
   "held forever" exclusion — none exists. The only structural handle is the one-step observation: in a root step
   `S x w z ⋯ ⟶ x z (w z) ⋯` only the `z` occurrence is copied, bare (future E0) and as `w z` (future E1/E2), so a copy
   unapplied forever in the operator must be the `z` of infinitely many root steps; it does not show that some copy
   settles unapplied. Theorem B and `RootChain.subterm` do not decide applied vs unapplied.
 · Scope: **proved** — the twin facts for P1 (and P2–P4, unpinned) and branch (a) of C32 for syntactic applied-hole
   contexts; **conjectured** — C32 itself (the dichotomy, branch (b), the general exposure lemma). RTA #97, C30, C31
   and C32 open. Next-stage queue (2026-12-04, replaces Stage 441's): the INF-screened deep reduct-spiral search for
   C31 (F6 rank 2); optionally Stage 443 `saw2F_twin_sep` (a separation of a family whose INF-agreement depth grows
   without bound, G7 scratch law; proof plan G7 §C); the exposure lemma's infrastructure (residual tracking); the
   Stage 441 engineering queue (`Layer2Slots.of_conv`, `EWitness.pre`, 13 leaves) explicitly deprioritised (≈ 0
   toward RTA #97, F6 §D). Notes §35.

### Stage 443: TWIN SEPARATION — THE FIRST MACHINE-CHECKED SEPARATION OF A FAMILY WHOSE INF-AGREEMENT DEPTH GROWS WITHOUT BOUND (G7 SCRATCH LAW `b + 3 + [j = 0]`, MEASURED TO `b ≤ 6`); C31 EVIDENCE FROM THE (H8) SEARCH

 · Sources: the (G7) spike §B–§C (the sawtooth exposure law and the Lean plan), the (H8) C31 search
   (`docs/rta97-h8-spike-2026-12-04.md`, committed verbatim; scripts under `probes/prototypes/stage443/`), the probe
   `probes/stage443_twinsep.py` (+ `stage443_chain.out`). Every figure below that is not a named theorem is
   **Python-only scratch** (H8, G7, or the Stage 443 probe), not kernel-checked.
 · **THEOREMS** (`Universality/TwinSep.lean`; Stage 443 pins in `Audit.lean`, all `[propext, Quot.sound]`; no
   `sorry`, `native_decide`, `Classical`):
   - **`saw2F_twin_sep (j b : Nat) : ¬ Joinable (saw2F j b twin₁) (saw2F j b twin₂)`** for ALL `j`, `b`: the
     2-leaf-layer sawtooth engines on the P1 twins are never convertible, although `twinᵢ a` join for every `a`;
   - **`saw2W_twin_sep`**: for `NoHnf`, `KFree` `Z₁`, `Z₂`, `∀ m, ¬ Joinable (saw2W m twin₁ Z₁) (saw2W m twin₂ Z₂)`
     (the countdown, induction on `m` with the engines fixed; the proof's only induction);
   - **`expose_not_joinable`**: for `KFree` `Z₁`, `Z₂`, `¬ Joinable (twin₁ (S S twin₁) Z₁) (twin₂ (S S twin₂) Z₂)`.
   Also: `twinR₁`, `twinR₂` (`Layer2Round twinᵢ (lOf twinLᵢ) 3` by `decide` via `Layer2Round.ofSym`), `twin_round_peel`,
   `expo_not_joinable`. ≈ 160 lines, 1.6 s including every `decide`; the ruled fallback (`b ≤ 3`) was not needed.
 · METHOD (the peel chain; derived and checked on real terms by the probe for `j ≤ 3`, `b ≤ 6`): reset (`j = 0`:
   `F(0, b) → F(b+2, b+1)`) → round (`saw2F_round`; `q = 3`, W-slot `sW = 2` for both twins, `ry` 5 / 3) → peel slot 2
   → countdown of `b' = b + [j = 0]` W-rounds, each peeling slot 2 → `saw2W_zero` → peel slot 0 → the W-base item
   `twinᵢ (S S twinᵢ) Zᵢ`, head-divergent by a Stage 437 **template witness** (`eKind_sound`, generic in `Z`; n₀ = 54 /
   34 symbolic head steps, 22 / 13 items) → aligned index 7 (5 from the end; positions 16 / 7) → the exposure item
   normalises to `S (S S twinᵢ) (S (S S twinᵢ))`: distinct normal forms. Peel + expose steps = **`b + 3 + [j = 0]`**
   (= G7's INF separation depth; full entry count `2b + 6 + 3[j = 0]`; both pinned by the probe's tests).
 · CORRECTION to the Stage 443 design: it assumed `y (S S y) Z` exposes the normal form by head reduction. Wrong: the
   item is head-divergent with no closed-form round; the exposure is five items from the bottom of its stream, after
   54 / 34 symbolic head steps, and needs the template machinery.
 · MEANING: the kernel theorem is non-convertibility of every member (all `j`, `b`), by a finite peel chain of length
   `b + 3 + [j = 0]`. Separately, the INF agreement depth of the family, `b + 3 + [j = 0]` (G7, scratch, measured to
   `b ≤ 6`; unboundedness is an extrapolation), makes this the first machine-checked separation of a family whose INF-agreement depth grows without bound (G7 scratch law `b + 3 + [j = 0]`, measured to `b ≤ 6`). It
   is a **C30 instance family** (non-convertible pairs whose INFs agree to arbitrary depth (scratch); for them C30 amounts to their INFs differing, which the peel chain shows informally — the kernel statement is non-convertibility only), not C30 (one pair family, fixed twins, one engine family), and **not C32**: it realises
   branch (b) of C32 for this family only (the twin is exposed at a finite depth, as E2 `S S □`; the INF half is again scratch/informal); it bounds nothing in
   general. C32 is UNCHANGED (statement and status); the family is its first kernel-checked data point.
 · **C31 EVIDENCE (H8; scratch, Python-only, twin-independent).** All 4,092 head-divergent S-terms ≤ 11 leaves and
   3,183 (every 4th) of the 12,730 at 12 leaves; 400 head steps each; 2.92 M head reducts; **222,980,814 (u, t) pairs**
   (u a proper subterm of a head reduct) screened by INF-type filters that discard only on hnf-vs-divergent, hnf-arity
   mismatch or distinct literal normal forms (sound by confluence, standardisation and block permanence, provided
   "divergent" — tested to 600 head steps — is right; a rare wrong discard is possible in principle; 0 wrong discards
   on ≈ 130k convertible test pairs and planted controls). Survivors ≤ 11 / 12-sample: 232,562 / 309,315 after depth 3,
   31,338 / 6 after depth 4, 18,790 / 0 after depth 5, **0 / 0 after depth 6**; joins 0; literal hits (u equal to an
   earlier reduct, Theorem 14's case) 0. Near misses: depth 5 only from the two 11-leaf terms
   `S (S (S S (S S))) (S (S S)) (S S)` and `S (S (S S S S)) (S (S S)) (S S)`, spine prefixes of a reduct (the
   self-prefixing shape), all separated at depth 6. NEWLY COVERED: for these terms no reduct reached within 400 head
   steps has a spine prefix **convertible** with t, with **no size bound** on u (reducts reach 1.5·10¹¹ leaves) — the
   Stage 416 census tested literal membership among reducts ≤ |t| + 16 / + 24 leaves. Not covered: item interiors
   (only literal subterms of head reducts inside arguments), > 12 leaves, 3/4 of 12 leaves, head depth > 400. The join
   stage is weak (30/30 planted head reducts, 4/28 internal) and was never exercised. 13 leaves on lefford [E]: ≈ 50k
   terms, 8–9 CPU-h, 20–30 min on 32 workers, needs a `poolguard.Pool` wrapper; peak 287 MB per process. C31 OPEN.
 · Probe `probes/stage443_twinsep.py` (+ `test_stage443_twinsep.py`, 10 tests, 98 MB): the chain on real terms (every
   head reduction, peel index and final normal form checked), the Lean literals emitted (round data, the exposure's
   `eKind` engine / items / item).
 · Scope: **proved** — `saw2F_twin_sep`, `saw2W_twin_sep`, `expose_not_joinable` for P1; **conjectured** — C30, C31,
   C32 (unchanged). RTA #97, C30, C31 and C32 open. Next-stage queue (2026-12-04, replaces Stage 442's): C32's needs
   (residual tracking; an idea for the "held forever" exclusion — the twin family's finite chains are the data point);
   the `round:Whead` / `slots:noH` engine families; the H8 13-leaf run on lefford; the remaining 3/4 of the 12-leaf terms locally (≈ 1.5 h); deprioritised as before
   (`Layer2Slots.of_conv`, `EWitness.pre`, the 13-leaf `y`-census). Notes §36.

### Stage 444: THE LEVEL-1 EXPOSURE THEOREM — C32 SPLIT INTO C32-L1 (A THEOREM, MODULO `HnfOracle` AND `TopTerm`) AND C32-DEEP (OPEN; THE PROBE FINDS NO LEVEL-TO-LEVEL HANDLE)

 · Sources: the (I9) reconnaissance (`docs/rta97-i9-recon-2026-12-04.md`, committed verbatim; scripts under
   `probes/prototypes/stage444/`), `Universality/Exposure.lean`, the probe `probes/stage444_deep.py` (+
   `stage444_deep.out`). Every figure below that is not a named theorem is **Python-only scratch** (I9 or the Stage 444
   probe), not kernel-checked.
 · **Marked terms** (`Universality/Exposure.lean`). The residuals of an occurrence of a K-free `y` are the holes of a
   `Ctx` `C` (`Twins.lean`), the real term is `fill C y`. `mHeadStep?` mirrors `HeadStep` exactly (`mHeadStep?_sound`,
   `mHeadStep?_complete`, `MHeadSteps.lift`; a hole reaching the head is unmarked — replaced by `y`, applied, no longer
   tracked). `UA C`: some hole is the ARGUMENT of an application (`UA_iff`); `Carries D := D.isHole || UA D` (the
   residual itself, E0, or a term containing an unapplied one); `UA_absorbing`: no marked step creates an unapplied
   residual from none.
 · **THEOREM C32-L1** (kernel-checked; Stage 444 pins in `Audit.lean`; no `sorry`, `native_decide`, `Classical`):
   ```
   theorem exposure_level1 (O : HnfOracle) (htop : TopTerm) {y : Term} (hy : KFree y) {C : Ctx}
       (hK : KFree (fill C y)) (hE : NoHnf (fill C y)) :
       ∃ G b c, IsStream G b c ∧ eng G b 0 = fill C y ∧ (∀ k, NoHnf (eng G b k)) ∧
         (Absorbed y C ∨ Exposed y C G b c)
   ```
   with **`Absorbed y C`** `:= ∃ C', MHeadSteps y C C' ∧ UA C' = false` (some marked head reduct has no unapplied
   residual; then no later one has) and **`Exposed y C G b c`** `:= ∃ k Em Dm Rm, MHeadSteps y C (Ctx.apps (.app Em Dm)
   Rm) ∧ fill Em y = eng G b (k + 1) ∧ fill Dm y = c (k + 1) ∧ Rm.map (fill · y) = blk c 0 k ∧ Carries Dm = true` (some
   marked head reduct lines up literally with the stream's reduct `E_{k+1} · c_{k+1} · c_k ⋯ c_1`, and the marked
   permanent item `c_{k+1}` carries the residual: it is the bare hole (E0) or `UA` holds for it).
   *Hypotheses.* `HnfOracle` and `TopTerm` (Waldmann's top termination: every round ends) enter exactly as in Theorem B /
   `exists_stream`, and only to BUILD the stream: `exposure_level1` = `exists_stream` + the core lemma
   **`IsStream.exposure`** (`KFree y`, `IsStream G b c`, `eng G b 0 = fill C y` ⊢ `Absorbed y C ∨ Exposed y C G b c`),
   which holds along ANY permanent stream from `fill C y` and needs neither the oracle nor `TopTerm` (rounds are finite
   by definition). Degenerate case: `C = hole` with `NoHnf y` is `Absorbed` with zero steps (`UA hole = false`);
   impossible for a normal-form `y`, the twins included. Corollary **`exposure_twin`** (`y := twin₁`).
   *Pins:* `exposure_level1`, `exposure_twin`, `IsStream.exposure`, `UA_absorbing`, `MHeadSteps.hnf_shape`,
   `MRootChain.outcome` at `[propext, Quot.sound]`; `MRootChain.rsub`, `UA_rsub` at `[propext]`.
 · PROOF (I9 §C, realised): fact (a) is the dichotomy of `HeadSteps.hnf_shape` on marked terms (`MHeadSteps.hnf_shape`:
   a non-literal approach to a root redex `S p q` has `q = g p`, so a residual carried by `p` is carried by `q`, hence by
   the bottom `q b`); Lemma R (`MRootChain.rsub`: the bottom is a right-spine subterm of the round's last bottom, so a
   carrying bottom reaches the round's permanent item, `UA_rsub`); the measure. CHANGE from the I9 sketch: the measure
   is **`fnSize`** (leaves of the operator's function part), which never increases along a round from a non-carrying
   bottom (`MRootChain.outcome`) and drops STRICTLY once per round when the next engine is peeled off — not `|p|` per
   root step. The sketch's gap (rounds with zero root steps, and round boundaries, where the engine changes and `|p|` is
   not comparable) is closed by this change; the rounds come from the stream, not from root-step recurrence.
 · MEANING. C32-L1 is the "held in the engine forever" exclusion — the general form's sentence of C32 (Stage 442) at
   level 1, for ANY K-free inert `y` — now a theorem modulo `HnfOracle` and `TopTerm`. It is about the occurrence as a
   whole (all copies applied, or at least one copy carried by an item; other copies may remain in the operator). It is NOT C32 (the twin form;
   branch (b) needs a normal form exposing the twin) and NOT C30. It says nothing about the shape of the carrying item
   at a normal form ("as E0, E1 or E2" in the general form is not part of C32-L1): the exposed item may be head-divergent
   and hold the residual again, or apply it.
 · **C32-DEEP (OPEN)** — the remainder. Applying C32-L1 to the exposed item (if head-divergent) or peeling its hnf into
   its carrying arguments gives a recursion over levels; C32-deep is the claim that this recursion ends: along some
   peel path the residual is absorbed or reaches a normal-form node as E0/E1/E2. Nothing bounds the number of levels.
   (Superseded by Stage 445: "absorbed along some path" is vacuous; C32-deep is restated as certified-or-exposed.)
 · EVIDENCE for C32-L1 (I9, scratch; the general twin-free form: a pure-S normal-form occurrence `y` marked inert, unmarked
   at the head; ≤ 12 positions per term; the h8, rnd, a3 sets below): 68,601 (term, position) runs, **0
   held** within 3,000 head steps, max holding time 25 head steps (14 for the 735 sub-engines); `|p|` decreased in
   3,271 / 3,271 carrying transitions; facts (a)/(b) on ≈ 11.7 M root steps, 0 failures.
 · THE C32-DEEP PROBE (Stage 444, scratch; the canonical path = the first carrying permanent item per level; 3,000 head
   steps per run, ≤ 10 levels, ≤ 20 settle runs; "divergent" = no hnf within 3,000 head steps). 68,601 runs (level 1
   reproduces I9 exactly). Outcomes **hnf-exposure / absorbed / budget**: h8 (4,092 terms ≤ 11 leaves) 15,130 / 17,987
   / 4,799; rnd (2,000 random 12–14 leaves) 8,965 / 10,347 / 2,722; a3 (735 sub-engines) 3,290 / 4,066 / 1,295.
   "hnf-exposure" (the probe's key `nf`) = the CARRYING argument path of the item settles to a node with the residual
   as a direct argument (E0/E1/E2), the OTHER arguments not normalised: an upper bound on literal normal-form exposure
   along the canonical path (and the canonical path is one of many, so it is no bound for other peel paths).
   hnf-exposures at every level 1–10; 7,605 runs hit the 10-level cap (a 40-level re-run of 300 of them left 65
   undecided; decided ones end at levels 11–40); no level node repeats (exact hash-consed identity). Candidate
   level-to-level measures over 153,103 transitions — NONE monotone: shape rank increases 5,824 times, item leaves
   57,187, residual copies 52,791, shallowest-residual depth 36,440, node size 80,942. VERDICT (scratch): C32-deep has
   no level-to-level handle among the tested measures; long paths oscillate quasi-periodically while growing, so a
   proof would need a whole-recursion invariant.
 · Scope: **proved** — C32-L1 (`exposure_level1`, modulo `HnfOracle` + `TopTerm`; `IsStream.exposure` unconditional
   along a given stream), its twin instance and the marked-term infrastructure; **conjectured** — C32-deep, C32 (twin
   form), C30, C31. RTA #97, C30, C31, C32 and C32-deep open. Next-stage queue (2026-12-04, replaces Stage 443's):
   C32-deep's needs (a whole-recursion invariant; the twin family's uniform chain, Stage 443, as a template; the
   "repeating pattern while growing" of long canonical paths as the next thing to characterise); the `round:Whead` /
   `slots:noH` engine families; the H8 13-leaf run on lefford; deprioritised as before (`Layer2Slots.of_conv`,
   `EWitness.pre`, the 13-leaf `y`-census). Notes §37.

### Stage 445: LATENT RESIDUALS ARE CERTIFIED (`latent_certified`, NO ORACLE); C32-DEEP RESTATED (CERTIFIED OR EXPOSED), ITS GENERAL FORM REFUTED BY h8 #6321; C30 HAS A COUNTEREXAMPLE CANDIDATE (NON-CONVERTIBILITY PYTHON-CHECKED, INF EQUALITY UNPROVED)

 · Sources: the (J10) reconnaissance, the (K11) reconnaissance and the (V12) independent verification
   (`docs/rta97-j10-recon-2026-12-04.md`, `docs/rta97-k11-recon-2026-12-04.md`, `docs/rta97-v12-verify-2026-12-04.md`,
   committed verbatim; scripts under `probes/prototypes/stage445/`, `k11/`, `v12/`, README there),
   `Universality/Latent.lean`, the probe `probes/stage445_latent.py` (+ `stage445_latent.out`). Labels: **proved** =
   a named Lean theorem; **Python-checked** = a finite certificate verified by a Python checker (not Lean); **[H]** =
   hand derivation (paper, checked against data, not machine-checked); **[M]** = Python-only scratch measurement.
 · **THEOREMS** (`Universality/Latent.lean`; Stage 445 pins in `Audit.lean`; no `sorry`, `native_decide`,
   `Classical`; no `HnfOracle`, no `TopTerm`):
   - `CStep` — an S-contraction `S a b c ⟶ a c (b c)` anywhere in a marked term (`Ctx`), with both congruences;
     `CSteps` its reflexive-transitive closure. The redex head is the constant `S`, so a hole is never inspected.
   - **`CSteps.fill`** (no axioms): `CSteps C D → fill C t ⟶* fill D t` for EVERY `t` (no K-freeness).
   - `Certified C := ∃ C', CSteps C C' ∧ AppliedHoles C'`; **`twin_certified_joinable`** (`[propext]`):
     `Certified C → Joinable (fill C twin₁) (fill C twin₂)` (lift both reductions, then `twin_fill_joinable`).
   - `Latent C` (`LatentAt 0 C`; Boolean `latent`, `latent_iff`): every hole is applied, or is the 1st or 2nd argument
     of an S-spine with ≥ 3 arguments. **`latent_certified`** (`[propext, Quot.sound]`): `Latent C → Certified C`,
     by structural recursion on the spine, innermost first (certify the arguments, then fire the head redex once; the
     copied 3rd argument is already applied-hole); no finite-developments theorem. Corollary **`twin_latent_joinable`**
     (`[propext, Quot.sound]`).
   *Why no oracle:* certification is any-position reduction of the marked term, lifted by `CSteps.fill`, and joining
   is `twin_fill_joinable`; no stream, no head normalisation, no top termination is involved.
 · **C32-DEEP RESTATED** (the twin form; replaces Stage 444's wording). For a marked context `C` with
   `NoHnf (fill C twin₁)`, one of: **(a)** `C` is certified (`Certified C`; then the fillings join,
   `twin_certified_joinable`), or **(b)** some peel branch exposes the residual at a normal form (E0/E1/E2; then the
   fillings have distinct normal forms at a finite peel depth, are not convertible, and their INFs differ). The branches are exclusive; that one of them holds is the conjecture.
   - DROPPED: Stage 444's "along some peel path absorbed or exposed" — one absorbed branch says nothing about the
     others, so for the twin form it is vacuous (J10 §B).
   - The canonical recursion can be INFINITE and the context still certified: h8 #1472 `S (S S (S S)) S (S S S)`, y = S
     at `LLRRR` — an exact two-counter template [H transitions; M hash-consed identity to 40 levels], latent from
     level 2 [M].
   - **The GENERAL (non-twin) form** (any K-free inert `y`: certified or exposed) is **REFUTED (paper, hand invariants;
     scratch-checked)** by h8 #6321 `S (S S S) (S S) (S (S S)) S`, y = S (S S) at `LR` (K11 §1): (b) fails on EVERY
     peel branch by Invariant I [H] (0 violations over 500 walks × 40 levels; no exposure in 3,000 walks to depth 60 or
     a 6,000-node BFS [M]); (a) fails — the Y-inert normal form `Y G M_0 S` has unapplied copies and applied copies
     stay applied [H], 0 of the first 30 canonical nodes certified [M]. Not a theorem. The general form is RETIRED;
     **C32 (twin form) is the live statement.** (C32-L1, Stage 444, is unaffected.)
 · **K11 CANDIDATE 1 and C30.** The twin census over S-contexts ≤ 11 leaves (125,476 contexts, 36,066 head-divergent
   with twin₁ [M]) leaves 6 contexts, one family, neither certified nor exposed by search [M]. Candidate 1:
   `C = S S S (S (S (S □))) (S (S S))` (hole at `LRRRR`),
   `t₁ = C[twin₁] = S S S (S (S (S (S (S (S S) S) (S S S))))) (S (S S))`,
   `t₂ = C[twin₂] = S S S (S (S (S (S (S S (S S S)) (S (S S S) S))))) (S (S S))`.
   - **Non-convertibility: Python-checked** (V12 §2): a nondeterministic tree automaton over {S, @} (83 states, 372
     transitions, one leaf rule) with `t₁ ↦ q₁`, `t₂ ↦ q₂`; closure under S-steps at ANY position (613 configurations,
     0 incompatible; the S rule is left-linear, so each L(q) is closed under reduction); `L(q₁) ∩ L(q₂) = ∅` (99
     common-term state pairs, `(q₁, q₂)` not among them). Hence no common reduct; by confluence, `t₁ ≁ t₂`. Checker
     `v12/check.py` (independent of the generator), re-run by the controller with identical output; controls: random
     transition deletions detected, convertible pairs not separated. **Lean port pending** (Stage 446).
   - **INF(t₁) = INF(t₂): UNPROVED.** Measured equal to item level 7 (width 4) and binary depth 8, no twin head or bare
     twin [M V12 §3, empirical permanence criterion]; K11 Invariant J [H, head steps only, transient states not written
     out] says no peel branch exposes the twin; the copies "sink one level per level" [M].
   - **C30 status:** **C30 has a counterexample candidate: non-convertibility Python-checked (automaton certificate; Lean
     port pending), INF equality unproved.** If INF equality is proved (with `NoHnf` of both terms, currently measured only), C30 is false, and the route "RTA #97 = C30 + W3"
     (Stage 413) dies. RTA #97 itself remains OPEN.
     (Stage 446: both halves are now kernel-checked, `c30_counterexample`; C30 is REFUTED modulo the paper link
     `∀ n InfAgree ⟹ INF equal`. See the Stage 446 entry.)
   - **C32 (twin form) on candidate 1.** (a) fails: by `twin_certified_joinable`, `Certified C → Joinable t₁ t₂`, so
     the Python-checked non-joinability gives `¬ Certified C` — a theorem modulo the Python certificate only. (b), non-
     exposure, is the INF-equality side: it holds by Invariant J [H] and would also follow from INF equality (an
     exposure gives distinct INFs, C32 (b)'s own consequence). So candidate 1 refutes C32 (twin form) once
     non-exposure is proved; until then C32 is live and under direct threat.
 · THE LATENT PROBE (Stage 445, [M]; mirrors `latent` and `Certified`; the 1,815 runs J10 left undecided at 40 levels,
   672 terms; precedence latent > certified > exposed > hard): **latent 764 runs (435 terms) / certified by search 382
   (226) / exposed 389 (128) / hard 280 (144)**; 55 terms with every run hard (49 of J10's 66 hard terms; the other 17
   have a decided run). Latent = J10's 764 / 435 exactly; no J10 verdict contradicted. Caveats: a verdict at level
   `l > 1` concerns the level-`l` node (the link to the root through the peel is assumed); "certified" is a bounded
   search (400 contractions + a 400-state any-position BFS at levels 1–2); "exposed" is hnf-exposure (Stage 444 sense,
   an upper bound). K11 §4: 8 of J10's 66 are decided at levels 41–43; 9 follow two-tower templates of #6321's type.
 · Scope: **proved** — `CSteps.fill`, `twin_certified_joinable`, `latent_certified`, `twin_latent_joinable`;
   **Python-checked** — non-convertibility of candidate 1; **paper / [H]** — the #6321 refutation of the general form
   of C32-deep, Invariant J; **conjectured / unproved** — INF(t₁) = INF(t₂), C32 (twin form), C32-deep (twin form),
   C30, C31 (C30 and C32: superseded by Stage 446 — refuted modulo the paper INF link). RTA #97 open. Next-stage
   queue (2026-12-04, replaces Stage 444's): **Stage 446** — the Lean port of the
   automaton certificate (`¬ Joinable t₁ t₂` by `decide` over a checked closure) and a finite-observation INF-equality
   theorem (`∀ n, InfAgree n t₁ t₂`; design in progress); then the hard residue (55 all-hard terms; #6321's sibling
   family) and the `round:Whead` / `slots:noH` engine families; the H8 13-leaf run on lefford; deprioritised as before.
   Notes §38.

### Stage 446: C30 REFUTED MODULO THE PAPER LINK `∀ n, InfAgree n ⟹ INF EQUAL` — BOTH HALVES OF THE CANDIDATE-1 COUNTEREXAMPLE KERNEL-CHECKED (`c30_counterexample`); THE ROUTE "RTA #97 = C30 + W3" IS DEAD (MODULO THE SAME LINK); C32 (TWIN FORM) REFUTED LIKEWISE

 · Sources: the V12 certificate (`docs/rta97-v12-verify-2026-12-04.md`, `probes/prototypes/stage445/v12/aut_K4.txt`),
   the W13 proof design (`docs/rta97-w13-design-2026-12-04.md`, scripts under `probes/prototypes/stage446/`, README
   there), the design `docs/superpowers/specs/2026-12-04-c30cex-design.md`, `Universality/TreeAut.lean`,
   `Universality/InfAgree.lean`, `Universality/TwinInf.lean`, the generator `probes/stage446_autgen.py`. Labels:
   **kernel-checked** = a named Lean theorem (Stage 446 pins in `Audit.lean`; no `sorry`, `native_decide`,
   `Classical`; `decide` only on closed finite data); **paper** = an argument on paper, not formalised;
   **[M]** = Python-only scratch measurement.
 · **THE THEOREM (kernel-checked, `[propext, Quot.sound]`).** With `C₀ = S S S (S (S (S □))) (S (S S))`,
   `t₁ = C₀[twin₁] = S S S (S (S (S (S (S (S S) S) (S S S))))) (S (S S))`,
   `t₂ = C₀[twin₂] = S S S (S (S (S (S (S S (S S S)) (S (S S S) S))))) (S (S S))`:
   **`c30_counterexample : ¬ Joinable t₁ t₂ ∧ ∀ n, InfAgree n t₁ t₂`**.
   - `twin_ctx_not_joinable : ¬ Joinable t₁ t₂` — the V12 tree-automaton certificate ported to Lean
     (`TreeAut.autK4`: 83 states, 372 transitions, 613 S-configurations, 99 reach pairs), over the generic sound
     format `TreeAut.not_joinable_of_cert` (closure under S-steps at any position `Acc.step`; `Acc.pair_mem_reach`);
     the checks run by `decide` (kernel evaluation). By confluence, `t₁` and `t₂` are NOT CONVERTIBLE. This half
     claims nothing about INF.
   - `twin_ctx_infAgree : ∀ n, InfAgree n t₁ t₂` — `InfAgree` (`InfAgree.lean`) is finite-depth INF agreement:
     depth 0 trivial; depth `n+1`: joinable, or both reduce to `S`, to `S a`/`S b`, to `S a b`/`S c d`, or to `E c`/`F d`
     with `NoHnf E` and `NoHnf F`, the components agreeing at depth `n`. Proof (`TwinInf.lean`): `C₀` reaches the
     context `Droot` in five marked S-steps (`root_chain`), `Droot` is `Good` in the W13 grammar (`Gr`, one inductive
     indexed by `Kind`; `root_good`), and `good_infAgree : ∀ n D, Good D → InfAgree n (fill D twin₁) (fill D twin₂)`
     by induction on `n` with the case read off the derivation (`good_peel`: applied-hole, hnf `S a` / `S a b`, or a
     split `E c` with `Good` parts); `NoHnf` of every split head by `NoHnf.of_headCycle` on the invariant `Inv`
     (Q-spine states and the Y-states `twin u r⃗`; `inv_next`, `noHnf_of_inv`).
 · **THE PAPER LINK** (not formalised; the project has no INF in Lean): `∀ n, InfAgree n t u ⟹ INF(t) = INF(u)`, by
   induction on `n` (InfAgree `n` ⟹ INFs agree at tree depth `< n`), using Waldmann's top-termination of CL(S) (Thesis
   Thm 7.3.6 + 7.5.10: every infinite reduction strongly converges) and the uniqueness of infinitary normal forms for
   orthogonal non-collapsing systems (Kennaway–Klop–Sleep–de Vries 1995); the split case uses `Steps.app_of_noHnf`
   (kernel). W13 §d; `InfAgree.lean` module docstring.
 · **C30 status: REFUTED modulo the paper link `∀ n InfAgree ⟹ INF equal`; both halves kernel-checked
   (`c30_counterexample`).** Modulo that link, `INF(t₁) = INF(t₂)` and `t₁ ≁ t₂`.
 · **The route "RTA #97 = C30 + W3" (Stage 413) is dead** (modulo the same link). In finite terms, with no link: the
   procedure "joinability search ∥ finite-depth InfAgree difference" does not halt on `(t₁, t₂)` — no common reduct
   exists (`twin_ctx_not_joinable`) and no depth `n` has `¬ InfAgree n t₁ t₂` (`twin_ctx_infAgree`).
 · **C32 (twin form; Stage 445 wording) on candidate 1.** The hypothesis `NoHnf t₁` follows from named lemmas
   (`twin_ctx_noHnf`, kernel-checked: `noHnf_yf` on `fill Droot twin`, `root_chain`, `NoHnf.of_joinable`).
   - **(a) fails, kernel-level, no link:** `twin_certified_joinable : Certified C → Joinable (fill C twin₁) (fill C
     twin₂)` and `twin_ctx_not_joinable` give `¬ Certified C₀` (`twin_ctx_not_certified`, kernel-checked, `[propext, Quot.sound]`).
   - **(b) fails modulo the same INF link:** an exposure on some peel branch would give distinct normal forms at a
     finite peel depth, hence distinct INFs (C32 (b)'s own consequence), against `INF(t₁) = INF(t₂)`.
   - So **C32 (twin form) is refuted modulo that link** — the same link as C30's, not a second one. C32-deep (twin
     form) is the same dichotomy and falls with it; C32-L1 (Stage 444) is unaffected. A finite-terms refutation of
     (b) (exposure ⟹ `¬ InfAgree n` for some `n`) would need InfAgree's transitivity and shape-clash lemmas (W13 §d,
     paper sketch); not attempted.
 · **What RTA #97 needs now** (conjectural; RTA #97 — decidability of S-convertibility — remains OPEN): a decision
   procedure NOT through INF equality. What remains of the programme: Waldmann's W3 (decidable head normalisation)
   and the repo's head-normalisation theory (`HeadNorm.lean`) stay useful as tools; C31 (no reduct-spiral) stays
   open as a statement about S, but its role as a lemma toward C30 lapses. Open question (not registered): whether a
   refined invariant decides convertibility — INF plus residual / latent-copy data (here the twin copies sink one
   level per level and are invisible at every finite INF depth [M, V12 §3]), or the automaton method itself (does
   "joinability search ∥ search for a separating tree-automaton certificate" halt on every non-convertible pair?).
   (Stage 447: that open question is now registered as **C33 / C33′** (regular separability) — if C33′ holds,
   convertibility in CL(S) is decidable by exactly that parallel search, not through INF equality. Conjectures, not
   theorems; see the Stage 447 entry.)
 · Design-vs-code (recorded): W13 §b planned `NoHnf.of_headSteps_to` for the Y-headed split heads (9Y, 8Q0); the code
   instead puts the Y-states `twin u r⃗` (`YA u`) into the cycle invariant `Inv`, so `NoHnf.of_headCycle` alone covers
   every split head (T-headed heads reach the Q-spine through 4T before splitting).
 · Scope: **kernel-checked** — `TreeAut.not_joinable_of_cert`, `TreeAut.autK4_check`, `twin_ctx_not_joinable`,
   `InfAgree.back` / `mono` / `of_joinable` / `split`, `TwinInf.good_peel`, `TwinInf.noHnf_of_inv`,
   `TwinInf.good_infAgree`, `twin_ctx_infAgree`, `c30_counterexample` (all pinned); **paper** — the link `∀ n
   InfAgree ⟹ INF equal` and the consequences drawn from it (C30, C32 (b), the dead route); **[M]** — the W13 scripts
   (100,000 reachable peel nodes, 10,000 random `Good` terms, head cycles on 1,634 split heads × 2 twins, 0 failures).
   RTA #97 and C31 open; C30 and C32 (twin form) refuted modulo the paper link. Next-stage queue (2026-12-04,
   replaces Stage 445's): decide whether to formalise the link (an INF / Böhm-like tree in Lean, or a finite
   shape-clash lemma for C32 (b)); probe the automaton method on the hard residue (55 all-hard terms) and on random
   non-convertible pairs as a candidate decision route; the `round:Whead` / `slots:noH` engine families and the H8
   13-leaf run deprioritised. Notes §39.

### Stage 447: REGULAR SEPARABILITY — C33 AND C33′ REGISTERED (IF C33′ HOLDS, CONVERTIBILITY IN CL(S) IS DECIDABLE); THE GENERIC SEPARATOR AS A TESTED PROBE; 0 FAILURES AFTER THE LADDER ON EVERY KNOWN NON-CONVERTIBLE PAIR, 0 FALSE SEPARATIONS ON 575 CONTROLS (SCRATCH)

 · Sources: the L14 reconnaissance (`docs/rta97-l14-recon-2026-12-04.md`) and the M15 adversarial pass
   (`docs/rta97-m15-adversary-2026-12-05.md`), committed verbatim with their scripts under
   `probes/prototypes/stage447/{l14,m15}/` (README there); the design `docs/superpowers/specs/2026-12-05-separate-design.md`;
   the probe `probes/stage447_sep.py` (+ `probes/test_stage447_sep.py`, 11 tests) and its census
   `probes/stage447_sep.out`. **No new Lean in this stage.** Labels: **kernel-checked** = a named Lean theorem (here
   only the existing `TreeAut.not_joinable_of_cert`, Stage 446); **paper** = argued in L14 / M15, not formalised;
   **[M]** = Python-only scratch, every certificate re-checked by the probe's independent Python checker (not by Lean).
 · **Regularly separable.** S-terms `t`, `u` are *regularly separable* if some automaton in the `TreeAut.lean` format
   separates them: an `Aut` (one leaf state `sv`, transitions `(a, b, r)`, a claimed pair list `reach`) with `closedS`,
   `reachClosed`, `t ↦ q₁`, `u ↦ q₂` and `(q₁, q₂) ∉ reach` — exactly the hypotheses of the kernel-checked
   `not_joinable_of_cert`, so a separable pair is not joinable and, by confluence, not convertible. Equivalently
   (paper, L14 §C.1, Myhill–Nerode preorder automaton): there are disjoint, reduction-closed, regular `L₁ ∋ t`,
   `L₂ ∋ u`.
 · **C33 (regular separability), registered — a CONJECTURE.** Every non-convertible pair of S-terms is regularly
   separable.
 · **C33′ (regular separability of reducts), registered — a CONJECTURE.** For every non-convertible pair `t`, `u` there
   are reducts `t ⟶* t′`, `u ⟶* u′` with `t′`, `u′` regularly separable. Weaker than C33 (take `t′ = t`, `u′ = u`) and
   enough: a separation of reducts refutes joinability of `t′`, `u′`, hence (confluence) `t ≁ u`.
 · **Consequence (paper, L14 §A / §C.1): if C33′ holds, convertibility in CL(S) is decidable.** Run in parallel
   (i) a search for a common reduct of `t` and `u` and (ii) an enumeration of reduction sequences `t ⟶* t′`,
   `u ⟶* u′` and candidate automata, each candidate checked against the finite conditions `closedS`, `reachClosed`,
   acceptance and `(q₁, q₂) ∉ reach` — the conditions proved sound in Lean (`not_joinable_of_cert`). If `t ~ u`, (i)
   halts (Church–Rosser); if `t ≁ u`, C33′ makes (ii) halt; each answer is sound. The procedure is not through INF
   equality (the Stage 446 requirement). It is McKinsey's / Mal'cev's algorithm for residually finite finitely
   presented algebras with "finite quotient" read as "reduction-closed finite-index congruence" (M15 §1).
 · **Any proof needs S-specific structure (paper).** In CL(S, K) convertibility is undecidable (Church / Curry;
   standard), and both searches are r.e. there too, so the CL(S, K) analogue of C33′ is false; left-linearity alone
   (Genet's completeness theorem, FSCD 2018, Thm 32 [cited-memory]) does not give it. Candidates: non-erasure / size monotonicity,
   top-termination, no ground loops.
 · **M15's paper facts** (proved in `docs/rta97-m15-adversary-2026-12-05.md`; not formalised):
   - *Residual-finiteness form* (Prop. 1): `(t, u)` is separable iff some finite-index congruence `≡` keeps the
     `(⟶ ∪ ≡)`-closures of `t` and `u` disjoint. Corollary: if the class `[t]` is regular, `t` is separable from every
     `u ≁ t`.
   - *Normalising members are always separable* (§3a): an S-step changes the leaf count by `|z| − 1 ≥ 0` — pure-S
     reduction never shrinks a term — so every member of a normal form's class reduces to it and is no larger: normal-form
     classes are finite, hence regular. C33 is entirely about pairs of non-WN terms.
   - *The {S, C} obstruction does not transfer* (§3a): `sc_wn_not_regular` (Stage 406) rests on the equality tester
     `scEq`, which normalises to one fixed normal form exactly on equal numerals; `C x y z → x z y` deletes a leaf, and
     pure S cannot.
   - *Pumping template* (Thm 2): a reduct family whose numerals collide modulo every period refutes C33 (a version
     with a never-dying generator refutes C33′). Given copy independence (§3b), the coset regime for inert numerals
     moved by uniform engines (§3c, proved for an abstract model) and the finiteness of normalising twin families
     (§3d), a heuristic (not a necessary condition — Thm 2 is a sufficient criterion for non-separability, and (§3c) is
     proved only for an abstract model): **a counterexample of the pumping-template kind would be a pair of non-WN
     terms whose divergent engine repeatedly compares two growing numerals** and branches on a non-coset relation (order, equality, ratio) — strictly more than the {S, C} tester,
     which compares fixed numerals once. Nothing like it is known in pure S.
 · **EVIDENCE [M]** (`probes/stage447_sep.out`; the C33′ ladder: the pair, then 4 / 8 / 16 leftmost-outermost steps on
   each side, then head-normal-form lifting (M15 §4.2); every SEP re-checked by `check()`, which shares no code with
   the completion and checks exactly `closedS`, `reachClosed`, acceptance and `(q₁, q₂) ∉ reach`):

   | set | pairs | separated | how / size |
   |---|---|---|---|
   | candidate 1 (Stage 446) | 1 | 1 | G0, 32 states / 99 transitions (`autK4`: 83 / 372) |
   | Stage 413 refuted, ≤ 11 leaves | 318 | 318 | 284 direct, 34 after 4 steps; 20–554 states (median 40) |
   | Stage 443 sawtooth twin pairs P1–P4 (+ 5 large) | 80 + 5 | 85 | all G0, 26–35 (34–42) states |
   | twin contexts, an unapplied hole | 110 | 107 | all G0, 12–36 states; the 3 others are convertible (#79, #81 by BFS, #83 by `twin_fill_joinable`) |
   | controls (convertible) | 388 + 150 + 37 | **0** | no false separation |
   | `F(j, b)`, `j₀ ∈ {0, 1}`, gaps 1–8, `b ≤ 4` | 80 | 79 | 25 direct, 39 after reducts, 15 by hnf lifting; 39–337 states |

   - **The resistant family** `F(j, b) = T_j c (T_{b+1} c) S` (`T_n x = (S S)ⁿ x`, `c = S (S S) (S S)`; M15 §4.2):
     every direct separator fails on the same-b pairs with `j, j′ ≥ 1`. M15's descent (Prop. 3, paper:
     `F(j, b) ⟶⁴ Φ_b(F(j−1, b))` with `Φ_b(X) = S X (T_b c S X)` an hnf, so `F(j+k, b) ~ F(j, b) ⟺ F(k, b) ~ F(0, b)`)
     and the ladder separate every gap ≤ 8 at `b ≤ 4`: 79 of 80 pairs direct-or-ladder (gaps 6–8 are NEW — M15 left
     them open); the 80th, `F(7, 4)` vs `F(1, 4)`, reduces by Prop. 3 to `F(6, 4)` vs `F(0, 4)`, which is separated
     (hnf lifting, 101 states). So `F(j, b) ≁ F(j′, b)` for `1 ≤ |j − j′| ≤ 8`, `b ≤ 4` — **Python-checked certificates
     for the base pairs [M] + Prop. 3 [paper]; not kernel-checked.** Gaps ≥ 9 are untested; a `k`-uniform
     certificate for `(F(k, b), F(0, b))` is not known.
   - Controls: 383 of the 388 (term, reduct) / (reduct, reduct) controls joined by the census BFS, the other 5 under a
     larger BFS budget (re-checked); all 150 Stage 413 joined pairs joined; 26 of the 37 applied-hole twin contexts
     joined by BFS, the other 11 convertible by the twin lemmas (`twin_fill_joinable` for P1; the unpinned
     `twinP{2,3,4}_app_joinable` for P2–P4).
   - Wall-time caps make the level reached (not soundness) machine-dependent: L14 had 273 + 45 on the refuted set.
 · **Probe** `probes/stage447_sep.py`: G0–G4 position-naming completion (L14 `gsep.py`) then the value ladder
   K1–K3Wall (L14 `sep.py`), with every cap in one `Budget`; `ladder` (direct / reducts / hnf lifting with a
   universal state, every certificate recording its reduction sequences as redex paths); `check`, the independent
   checker; CLI `census` / `gen-fjb` / `summary`. Tests (`probes/test_stage447_sep.py`, 11): candidate 1 separates
   (32 / 99) and its certificate passes `stage446_autgen`'s checks; four convertible controls never separate; mutations
   (a closedS-breaking deletion, `(q₁, q₂)` added to `reach`, `(sv, sv)` removed, a bad recorded step) are rejected; a
   Stage 413 refuted pair separates only after 4 recorded steps; hnf lifting on `F(2, 1)` vs `F(1, 1)`; shape
   separation. Census inputs committed (`probes/prototypes/stage447/l14/*.txt`, `fjb.txt` from `gen-fjb`), raw
   records `probes/prototypes/stage447/census/*.jsonl`; peak 151 MB, about 2.5 h on the laptop.
 · **What a proof would need** (conjectural; L14 §C.3, M15 §3 / §5): regular hulls — (H1) an INF-hull lemma (a regular
   reduction-closed language around `t`, or a reduct, on which INF to depth `n` is constant: a regular `NoHnf`
   invariant) and (H2) a persistent-occurrence lemma (origin tracking modulo a finite quotient preserves the
   difference; the automaton form of `Latent` / `Certified`); (S1) a pure-S loop law, the analogue of C29 (loop maps on
   inert or engine-held numerals are copy pumps, self-metered maps or rotations), with (S2) a reduction of divergent
   pairs to that regime. The cheapest decisive experiment the other way: a lockstep two-counter engine search (a
   pure-S engine incrementing two inert numerals together would make a class non-regular — refuting RC, "every class
   is regular", which is stronger than C33 and not registered — and a comparator on top would threaten C33).
   (Stage 448: RC is now registered as **C34** and **REFUTED, kernel-checked** (`SClass.c34_refuted`) — without any
   lockstep engine; the search itself found none ≤ 12 leaves [M]. C33 / C33′ are untouched; see the Stage 448 entry.)
 · Scope: **kernel-checked** — nothing new (the certificate format and `not_joinable_of_cert` are Stage 446's);
   **paper** — the equivalence with disjoint closed regular languages, the decidability consequence, M15's Prop. 1,
   size monotonicity, the transfer failure of the {S, C} tester, the pumping template, the counterexample shape,
   Prop. 3; **[M]** — the census and the `F(j, b)` certificates. C33 and C33′ are CONJECTURES; RTA #97 remains OPEN;
   C31 open. Next-stage queue (2026-12-05, replaces Stage 446's): the separator census on lefford at 12 leaves
   (8,905 + 1,418 refuted pairs, the 12,625 cross-size pairs) and on G7's 19,937 P1 contexts; persist the `F(j, b)`
   gap 6–8 certificates; a pure-S loop law (S1); a lockstep two-counter engine search; Lean: re-emit candidate 1's
   certificate from the 32-state G0 automaton (cut `TreeAut.lean`'s 9.6 s / 2.30 GB `decide`). Notes §40.

### Stage 448: C34 (EVERY CONVERTIBILITY CLASS IS REGULAR) REGISTERED AND REFUTED — THE CLASS OF `F(0,0)` IS NOT A REGULAR TREE LANGUAGE (KERNEL-CHECKED, `c34_refuted`); C33 / C33′ UNTOUCHED; C35 (INF RATIONALITY) REGISTERED

 · Sources: the N16 reconnaissance (`docs/rta97-n16-recon-2026-12-05.md`; §1.1 Theorem R, §2 the lockstep search, §3
   the separator), its scripts under `probes/prototypes/stage448/` (README there), the design
   `docs/superpowers/specs/2026-12-05-c34-design.md`, and the new module `Universality/SClass.lean`. Labels:
   **kernel-checked** = a named Lean theorem pinned in `Audit.lean`; **paper** = argued, not formalised; **[M]** =
   Python-only scratch (N16's scripts; separator certificates re-checked by `stage447_sep.check`, not by Lean).
 · **C34 (regular classes; "RC" in M15 / N16 and in the Stage 447 entry), registered.** Every convertibility class
   `[t]~` of CL(S) is a regular tree language. C34 ⟹ C33 (paper): a class and its complement are both
   reduction-closed, so for `t ≁ u` the class `[t]~` and its complement are disjoint, reduction-closed, regular
   languages containing `t` and `u` — exactly regular separability (Stage 447, L14 §C.1).
 · **C34 is REFUTED — kernel-checked.** `SClass.c34_refuted : ¬ ∃ A : SAut, ∀ t, KFree t → (A.accept (A.run t) = true ↔
   Joinable t F00)`, axioms `[propext, Quot.sound]`, where `F00 = F(0,0) = c (T₁ c) S`, `c = S (S S) (S S)`,
   `T_n x = (S S)ⁿ x` (13 leaves; M15's numeral reader). **Exact scope:** `SAut` is a deterministic, complete, finite
   bottom-up tree automaton (`n` states, leaf states for `S` and `K`, a binary `step`, an `accept` flag); the theorem
   says no such automaton accepts, among K-free terms, exactly the terms joinable with `F(0,0)`; `Joinable` is
   convertibility by confluence (kernel-checked `confluence`). Reading it as "`[F(0,0)]` is not a regular tree
   language" uses two standard facts that are **not formalised**: every regular tree language is recognised by a
   deterministic complete bottom-up automaton (subset construction); and restricting to K-free terms loses nothing —
   C34 is about CL(S), i.e. terms over `{S, @}`; `Term` also has `K` (and `⟶` its rule), but K-free terms reduce only
   to K-free terms, so between K-free terms `Joinable` is S-convertibility, a `{S, @}`-automaton extends to an `SAut`
   by a `K` leaf state, and the class in CL(S) is the `Term`-level class intersected with the regular set of K-free
   terms.
 · **The proof** (N16 Theorem R, as kernel-checked): the head-step identities U1 `F(j+1, b) ⟶ₕ⁴ Φ_b(F(j, b))`,
   U2 `F(0, b) ⟶ₕ⁵ Φ_{b+1}(F(b+1, b+1))`, P `T_{n+1} c S X ⟶ₕ² S X (T_n c S X)`, W `c S X ⟶ₕ⁵ X W′ (S X W′)`
   (`Φ_a X = S X (T_a c S X)`; generic in all indices and arguments); `noHnf_cSF` (`c S (F j b)` is head-divergent, by
   `NoHnf.of_headCycle` on the invariant "an F-term under ≥ 1 argument"; N16 used ≥ 2); `joinable_hnf2` (H:
   convertible `S a b`, `S a′ b′` are componentwise convertible); `bump_not_joinable` (`T_{a+p} c S X ≁ T_a c S X` for
   `p ≥ 1`, `X = F(j, b)`: peel `a` layers, then hnf vs head-divergent); `members` (for every `b`, `F(0,0)` reduces to
   a term whose innermost hnf layer is `Φ_{b+1}(F(b+1, b+1))` under left-nested layers — layer indices are
   unbounded); `bump_wrap_not_joinable` (bumping that layer leaves the class); and pumping: two numerals `T_i c`,
   `T_j c` (`i < j`) share a state (`sc_pigeonhole`), so the bumped member has the member's state but is not in the
   class. Pins: `SClass.U2` (no axioms), `noHnf_cSF`, `members` (no axioms), `bump_not_joinable`,
   `bump_wrap_not_joinable`, `c34_refuted`. No lockstep engine is needed: one counter, written into the hnf tree and
   read back by head reduction as an hnf-vs-NoHnf clash, suffices (correcting M15 §5.3 / notes §40 (6)).
 · **Consequences.**
   - C33 and C33′ are **untouched** (they ask for disjoint reduction-closed regular *supersets*; the bump pairs
     themselves separate [M], N16 §1.1: crux pairs 63–122 states, full members vs bumps 80 / 118 states). They remain
     CONJECTURES; RTA #97 remains OPEN.
   - (paper) The route "regular classes ⟹ separable" (M15 Cor. 1a) is dead: any separator must over-approximate the
     classes, and (pumping) its automata can read a counter such as the layer index only modulo a period above a
     threshold.
   - (paper) M15 Thm 2's necessary condition "two non-regular classes" is now satisfiable, so its pumping template is no
     longer excluded by class regularity; whether the F-classes realise it is conjectural (N16: their INF words differ
     at a fixed finite position, below every pumping threshold; [M] they separate).
 · **C35 (INF rationality of regular classes), registered — a CONJECTURE** (N16 §1.1). If `[t]~` is a regular tree
   language, then `INF(t)` (the infinitary normal form of `t`, Stage 413; paper-level, no INF in Lean) is a rational
   (regular) infinite tree. Consistent with C34's refutation: for `F(0,0)` the layer indices read along the left path
   of the head-normalised class members are `1² 2³ 3⁴ 4⁵ …` [M] (`c34.py`), not ultimately periodic. No converse is
   claimed.
 · **The lockstep two-counter engine search [M]** (N16 §2, `lock.py`; the Stage 447 queue item): no term ≤ 12 leaves
   (82,500 terms; ≤ 1,500 head steps, states ≤ 50,000 nodes, hnf components to depth 2; right towers and runs of equal
   spine arguments abstracted to heights) has a full-state growing head loop `E(v) ⟶⁺ E(v + d)` — single counter or
   lockstep, 0 found. Prefix "lockstep" recurrences (19 / 153 / 892 / 4,294 at ≤ 8 / 9 / 10 / 11 leaves) are sawtooth
   artefacts: the argument stack grows, so they never connect grid points of one class. N16's candidate law (no pure-S
   term head-reduces to its own skeleton with grown towers) is **not registered**.
 · **N16's sharper separator [M]** (§3, `sep3.py` / `sep3n.py`): iterative-deepening descent — head-normalise both
   sides, separate by hnf arity if it differs, else recurse into differing components (shallowest INF difference
   first), lifting a component certificate through the hnf layer (`stage447_sep.lift`) — with G0 origin-naming
   automata at the nodes and no value ladder. Every certificate passed `stage447_sep.check`. Stage 413 refuted 318 /
   318 (204 by arity alone); candidate 1 + sawtooth pairs 86 / 86; twin contexts with an unapplied hole 107 / 110 (the
   3 others convertible); `F(j, b)` gaps 1–8, `b ≤ 4`, 79 / 80 (the miss `F(2,4)` vs `F(1,4)` reduces by M15 Prop. 3 to
   the separated `F(1,4)` vs `F(0,4)`); `F(k, b)` vs `F(0, b)` for `k ∈ {9, 12, 16, 24}`, `b ∈ {0, 2, 4}` all separated
   (51–78 states, state count ≈ subterm count, descent depth ≈ `b`), `b = 8` fails within the caps (cause unknown);
   0 false separations on the 575 convertible controls (388 + 150 + 37 applied twins; N16's headline "538" omits the
   37). With Prop. 3 (paper) this gives `F(j, b) ≁ F(j′, b)` for `1 ≤ |j − j′| ≤ 24`, `b ≤ 4` — Python-checked
   certificates + paper, not kernel-checked (Stage 447 reached gap ≤ 8). The run outputs (`sep3b_*.jsonl`,
   `sep3_fjbbig.jsonl`, `sep3_fjbb8.jsonl`) and inputs are committed under `probes/prototypes/stage448/`; the
   certificates themselves were not persisted (the records keep verdicts and state counts).
 · **DESC-G0 (N16's proposed "C36") is NOT registered.** N16 states it as "for every non-convertible pair there is an
   `n` and a depth-`n` INF-prefix descent at whose nodes G0 separates" (⟹ C33′, since G0 is total and the descent a
   finite search). It is not yet precise: the descent and G0 exist only as capped scratch code (`sep3.py`, the
   wall-clock-capped `stage447_sep.separate`); the next stage must first fix them as a deterministic, cap-free
   procedure. It is queued, not a conjecture. (Stage 449: made deterministic and bound-explicit, and registered as
   **C36** — a conjecture with support on structured families and 32 non-convertible twin contexts it cannot decide;
   see the Stage 449 entry.)
 · Scope: **kernel-checked** — `SClass.c34_refuted` and its ingredients (pinned); **paper** — DFTA = regular (subset
   construction), the K-free restriction, C34 ⟹ C33, the consequences for separators and M15 Thm 2, Prop. 3;
   **conjectural** — C35, DESC-G0; **[M]** — the layer-index word, the lockstep search, the separator census and the
   `F(k, b)` gaps to 24. C34 REFUTED; C33, C33′, C35 CONJECTURES; C31 open; RTA #97 OPEN. Next-stage queue
   (2026-12-05, replaces Stage 447's): a probe stage making DESC-G0 a deterministic, cap-free procedure with persisted
   certificates (`probes/stage448_desc.py` or in `stage447_sep.py`), run on lefford over the 8,905 + 1,418 refuted
   12-leaf pairs, the 12,625 cross-size pairs, G7's 19,937 P1 contexts and `F(k, b)` for `b ≤ 10`, `k ≤ 32`; push the
   `b = 8` frontier (depth `b + 2`, more nodes); then register DESC-G0 precisely with that evidence; a pure-S loop law
   (S1); a smaller Lean certificate for candidate 1. Deprioritised: further lockstep / comparator enumeration ≤ 13
   leaves; Myhill–Nerode tests of finite class approximants (uninformative, N16 §1.2). Notes §41.

### Stage 449: C36 (DESC-G0) REGISTERED — A DETERMINISTIC, BOUND-EXPLICIT SEPARATOR WHOSE UNBOUNDED FORM WOULD GIVE C33′; WEAK SUPPORT ON STRUCTURED FAMILIES (`F(k, b)` TO `b = 10`), DIRECT PRESSURE FROM 32 NON-CONVERTIBLE TWIN CONTEXTS IT CANNOT DECIDE (SCRATCH)

 · Sources: the design `docs/superpowers/specs/2026-12-05-descg0-design.md`; N16 §3–§4
   (`docs/rta97-n16-recon-2026-12-05.md`, prototype `probes/prototypes/stage448/sep3.py`); the probe
   `probes/stage449_desc.py` (+ `probes/test_stage449_desc.py`, 23 tests); the census driver
   `probes/stage449_census.py` and its output `probes/stage449_desc.out`; inputs, frontier certificates and the open
   residue under `probes/prototypes/stage449/` (README there). **No new Lean in this stage.** Labels: **kernel-checked**
   = a named Lean theorem (here only the existing `TreeAut.not_joinable_of_cert`, Stage 446); **paper** = argued, not
   formalised; **[M]** = Python-only scratch, every certificate re-checked by `stage447_sep.check` (not by Lean).
 · **The procedure (Stage 449, `probes/stage449_desc.py`).** `desc_g0(t, u, bounds)`: iterative deepening over the
   INF-prefix depth `n = 1, 2, …, max_depth`; at depth `n`, a canonical pre-order descent from the root pair. At each
   node `(a, b)`: identical sides close the node; else head-normalise both sides (head steps only); both hnf with
   different arity → leaf **L1** (shape certificate); both hnf, same arity → G0 on the hnfs (**L3-hnf**), then the
   differing components in index order, lifted through the hnf layer (`stage447_sep.lift`); one hnf, one
   head-divergent within the bounds → G0 (**L2**), no descent; both head-divergent → G0 (**L3-div**), then N16's top
   split `E c` / `F d` at head-divergent function parts (Lean: `joinable_app_iff_of_noHnf`), function pair then
   argument pair, lifted by `lift_app` / `lift_arg`, each lift accepted only if `check` passes there. G0 is the
   Stage 447 G0 completion with the wall-clock cap removed and deterministic state / transition / configuration caps
   instead. The first separating leaf is lifted to the root and re-checked by `stage447_sep.check` on the original pair.
   Verdicts: `separated` (certificate), `convertible` (a replayed common reduct), `undecided(bounds hit)`,
   `exhausted` (never observed). No verdict depends on timing; Linux / macOS runs are byte-identical [M].
   `desc_g0_dovetail(t, u)` is the **unbounded** procedure: `desc_g0(t, u, bounds_for(B))` for `B = 1, 2, …`
   (every bound strictly increasing in `B`: depth `4B`, head steps `1500·2^B`, term size `2500·2^B`, G0 states
   `2000·2^B`, transitions `20000·2^B`, configurations `500000·2^B`, nodes `20·2^B`, split steps `4^(B+2)`), returning
   the first `separated` or `convertible` round. `desc_g0` need not be monotone in `B`; the dovetail only needs some
   round to decide.
 · **C36 (DESC-G0), registered — a CONJECTURE.** For every non-convertible pair `(t, u)` of S-terms,
   `desc_g0_dovetail(t, u)` halts with `separated`; equivalently, there is a `B` with
   `desc_g0(t, u, bounds_for(B)) = separated`. (The precise form of N16's proposed "C36": "for every non-convertible
   pair there are `n` and a depth-`n` INF-prefix descent at whose nodes G0 separates"; Stage 448 queued it as not yet
   precise; Stage 450: **SUPERSEDED by C36-GF** — not refuted; DESC-GF
   contains DESC-G0 and separates all 32 INF-different twin contexts; see the Stage 450 entry.)
 · **C36 ⟹ C33′ (paper).** A `separated` verdict carries reduction sequences `t ⟶* t′`, `u ⟶* u′` and a root
   automaton that the independent checker accepts; `check` tests exactly `closedS`, `reachClosed`, acceptance of `t′`,
   `u′` and `(q₁, q₂) ∉ reach` — the hypotheses of the kernel-checked `not_joinable_of_cert` — so `t′`, `u′` are
   regularly separable and (confluence) `t ≁ u`. The implication rests on the Python checker implementing those
   conditions faithfully; it is not formalised. With C33′'s consequence (Stage 447), C36 would make convertibility in
   CL(S) decidable: run `desc_g0_dovetail` in parallel with a common-reduct search (by confluence, convertible = joinable; the procedure's own `convertible`
   verdict is not complete: 120 of the 538 ctrl / joinedctrl controls, all convertible, stay undecided [M]). C36 is strictly a statement about one
   canonical abstraction (subterms × origin, G0) and is stronger than C33′; C33′ could hold with C36 false.
 · **SUPPORT [M]** (`probes/stage449_desc.out`; lefford, `poolguard.Pool`, ≤ 30 workers):
   - Every Stage 447 set reproduced, deterministically: candidate 1 + sawtooth pairs 86 / 86, Stage 413 refuted ≤ 11
     leaves 318 / 318, `F(j, b)` gaps 80 / 80 (N16: 79), twin contexts 107 separated; **0 false separations** on the
     controls (ctrl 388, joinedctrl 150, applied twins; every undecided control is known convertible).
   - **`F(k, b)` vs `F(0, b)`, `b ≤ 10`, `k ≤ 32`: 352 / 352 separated** by the dovetail, every leaf L3-hnf, with the
     measured law **states = max(41 + 5b, 38 + 4b + k), leaf depth = b, separating round = max(1, b − 3)** (all 352
     entries). N16's `b = 8` failure is gone (`b = 8, 9, 10` at rounds 5, 6, 7). With M15 Prop. 3 (paper):
     `F(j, b) ≁ F(j′, b)` for `1 ≤ |j − j′| ≤ 32`, `b ≤ 10` — Python-checked certificates + paper, not kernel-checked.
   - **Stage 413 refuted pairs ≤ 12 leaves** (regenerated deterministically: 12,625 'refuted' + 1,418 'inf-differs' =
     14,043): **13,675 separated** (L3-hnf 12,648, L3-div 962, L2 65; states median 38, max 235).
   - **G7's P1 twin contexts ≤ 7 leaves** (19,937): **16,798 separated**, 155 convertible; none of G7's certified-
     convertible contexts separated, none of its exposed contexts called convertible.
   - **32,155 certificates** (separated + convertible) re-checked locally, bound to their input rows: all accepted.
 · **COUNTER-EVIDENCE [M]** (`probes/prototypes/stage449/undecided_open.txt`, 772 rows): **772 pairs not known
   convertible stay undecided at every bound tried** (dovetail rounds 3–4, i.e. 4–8× the fixed bounds; no raise tried
   decided any):
   - 368 Stage 413 pairs ≤ 12 leaves (none ≤ 11 / 11 leaves; 295 'refuted', 73 'inf-differs'), non-convertible only
     **modulo Stage 413's caps** (a term without an hnf within 300 head steps is treated as head-divergent); 327 fail
     at an L2 node (one side has an hnf, the other's head normalisation explodes), 41 at nodes where both explode;
   - **32 G7 twin contexts whose INFs differ** (G7's symbolic exposure [M]; INF-differs ⇒ ≁; records in `g7_exposed32.jsonl`), hence **genuinely non-convertible** — the
     sharpest candidates against C36; all fail where both sides explode;
   - 372 other twin contexts of unknown convertibility (59 G7-budget, 313 G7 hnf-or-nf), all explode-vs-explode.

   In every one, head normalisation of at least one side outgrows the term-size bound (e.g. `S (S (S S S)) (S S) S`
   passes 10⁶ nodes after 5,379 head steps; its partner `S (S S) S S S S` has an hnf in 9 steps), and G0 fails at the
   node **without hitting any G0 cap**: the G0 completion terminates and does not separate. Undecided is not refuted:
   these are candidates at the bounds tried, not counterexamples.
 · **Correction (Stage 451, 2026-12-06)** (text above kept; notes §44). Every pair of the 772-pair residue is now
   decided. The 368 Stage 413 pairs: 351 non-convertible by DESC-GF certificate (Stage 450) and **17 CONVERTIBLE**
   (Stage 451 joiner, common reducts replayed by `stage447_sep.replay`) — their "inf-differs@7 / @8" labels were the
   lazy comparison's item-count artefact, so "non-convertible only modulo Stage 413's caps" is FALSE for those 17. The
   372 twin contexts "of unknown convertibility": 3 non-convertible by certificate (Stage 450) and **369 CONVERTIBLE**
   (Stage 451). So 386 separated + 386 convertible. The 32 INF-different contexts were genuine pressure on C36 and
   still resist DESC-G0; C36 itself is unchanged (superseded by C36-GF, not refuted).
 · **Reading (conjectural).** DESC-G0 works on concrete terms and has no answer to head-normalisation blow-up: its
   abstraction is the subterms of the concrete reducts, and on an exploding engine neither more depth nor more nodes
   helps. **C36 is weakly supported on structured families** (`F(k, b)`, sawtooths, ≤ 11-leaf refuted pairs) **and
   under direct pressure from the 32 INF-different twin contexts**, the natural test set for C36 and for any improved
   separator — e.g. one that abstracts the divergent engine rather than its concrete reducts. N16's lemma targets
   locate the gap: **H1** (L2 leaves: a regular, forward-closed over-approximation of the reducts of a head-divergent
   term excluding hnf-reaching terms — a regular `NoHnf` invariant) and **H2** (L3-div leaves: origin tracking modulo
   a finite quotient preserves a latent difference — the automaton form of `Latent` / `Certified`). The census failures
   are exactly H1-shaped (327) and H2-shaped (445).
 · Scope: **kernel-checked** — nothing new; **paper** — C36 ⟹ C33′ (given the checker), the decidability
   consequence, M15 Prop. 3; **conjectural** — C36, the reading above; **[M]** — the census, the `F(k, b)` law and
   certificates, the 772-pair residue. C36, C33, C33′, C35 CONJECTURES; C31 open; RTA #97 OPEN. Next-stage queue
   (2026-12-05, replaces Stage 448's): the 32 INF-different twin contexts as the test set — decide them by any sound
   route (a separator with an abstract engine node: H1 / H2 as automaton constructions on the engine's symbolic
   description, e.g. the Stage 437 templates), or find one that no regular certificate of a natural class separates;
   settle the head-divergence of the 368 Stage 413 pairs' exploding sides; a `k`-uniform `F(k, b)` certificate from
   the measured law; a pure-S loop law (S1); a smaller Lean certificate for candidate 1. Notes §42.

### Stage 450: C36-GF REGISTERED — DESC-GF (DESC-G0 WITH THE EXPOSURE-TRACKING SEPARATOR GF AT THE ROOT AND AT EVERY NODE) SEPARATES ALL 32 INF-DIFFERENT TWIN CONTEXTS AND 386 OF THE 772-PAIR RESIDUE; C36 SUPERSEDED (NOT REFUTED); C37 (ON TWIN CONTEXTS, GF SEPARATES IFF THE INFs DIFFER) REGISTERED (SCRATCH)

 · Sources: the design `docs/superpowers/specs/2026-12-05-gfsep-design.md`; the O17 reconnaissance
   `docs/rta97-o17-recon-2026-12-05.md` (scripts under `probes/prototypes/stage450/`); the probe
   `probes/stage450_gf.py` (+ `probes/test_stage450_gf.py`, 34 tests); the census driver `probes/stage450_census.py`
   and its output `probes/stage450_gf.out`; census inputs, round-2 certificates and the open residue under
   `probes/prototypes/stage450/` (README there). **No new Lean in this stage.** Labels as in Stage 449:
   **kernel-checked** = a named Lean theorem (here only the existing `TreeAut.not_joinable_of_cert`); **paper** =
   argued, not formalised; **[M]** = Python-only scratch, every certificate re-checked by `stage447_sep.check` (not by
   Lean); **conjectural**.
 · **GF (Stage 450, `probes/stage450_gf.py`; O17's abstraction with deterministic caps).** `GF(h, K, W)` is the
   Stage 447 origin-naming completion `G_h` in product with the value automaton `α = α_{K,E,W}` (`stage447_sep._Abs`):
   `W` a finite set of watched normal forms (`W ⊆ NF \ {S}`), `E` = all subterms of `W`,
   `α(v) = (tag(v), trunc_K(v), flags(v))` with `tag(v) = v` iff `v ∈ E`, `trunc_K` the depth-`K` truncation with each
   watched NF an atom, and `flags(v) ⊆ W` the watched NFs occurring in `v` **unapplied**. Fresh states of an unclosed
   S-configuration get the origin name of `G_h` and the α-value of their contractum's parts; separated iff
   `(q_t, q_u)` is outside the least pair set containing `(sv, sv)` closed under paired transitions — a TreeAut.lean
   `Aut` certificate. **Watch rule** (generic, no twin knowledge): the NFs at the positions where `t`, `u` differ, are
   both NFs and the difference branches, largest first, at most 8; else the 6 largest NFs of `sub(t) △ sub(u)`.
   **Ladder**: `(h, K)` in O17's order `(0,0), (0,1), (1,0), (0,2), (1,2), (2,0), (2,2), (3,0)`, then by `h + K`.
   Caps are states, transitions and S-configurations only (O17 used a 10 s clock); no verdict depends on timing.
   Facts: the completion terminates (finite names × finite image of α) [paper]; with `W = ∅`, `K = 0` it is exactly
   `G_h`, state for state and transition for transition [paper; tested for `h ≤ 2`].
 · **DESC-GF.** `desc_gf(t, u, bounds)` runs three phases and returns the first decision: (1) **GF-root** — the GF
   ladder on the ORIGINAL pair (no head normalisation, no reduct steps); (2) **G0** — exactly DESC-G0's search
   (`stage449_desc._Search`, imported unmodified, same pass loop); (3) **GF** — the same descent with leaf separator
   "G0, else the GF ladder" at every node. Every `separated` is re-checked by `check` on the original pair;
   `convertible` only via a replayed common reduct; otherwise `undecided(bounds hit)`. `desc_gf_dovetail(t, u)` runs
   `desc_gf(t, u, bounds_for(B))` for `B = 1, 2, …`, with Stage 449's `bounds_for` plus GF caps (rungs `6 + 2B`,
   states `10000·2^B`, transitions `400000·2^B`, configurations `2000000·2^B`), every bound strictly increasing in `B`.
   Certificates are Stage 449's JSON format and re-check with `stage449_desc.recheck`.
 · **C36-GF, registered — a CONJECTURE.** For every non-convertible pair `(t, u)` of S-terms,
   `desc_gf_dovetail(t, u)` halts with `separated`; equivalently, there is a `B` with
   `desc_gf(t, u, bounds_for(B)) = separated`.
 · **C36 ⟹ C36-GF (paper, by construction).** Phase 2 of `desc_gf` at `bounds_for(B)` is DESC-G0's search at the
   same bounds, so `desc_gf(t, u, b) = separated` whenever `desc_g0(t, u, b) = separated` (phase 1 can only decide
   earlier, and on a non-convertible pair no phase can return `convertible`). Hence the dovetail separates at the same
   round or an earlier one. Argument in the module header; measured on every Stage 449 set (below).
 · **C36-GF ⟹ C33′ (paper).** As for C36 (Stage 449): a `separated` verdict carries reduction sequences (empty for
   GF-root) and a root automaton accepted by `check`, which tests exactly the hypotheses of the kernel-checked
   `not_joinable_of_cert`; the link is the Python checker's faithfulness to TreeAut.lean, not formalised. With C33′'s
   consequence (Stage 447), C36-GF would make convertibility in CL(S) decidable (dovetail ∥ common-reduct search; by confluence, convertible = joinable). So
   C36 ⟹ C36-GF ⟹ C33′; C36-GF is the weaker, better-supported target.
 · **C36 (DESC-G0) SUPERSEDED by C36-GF — not refuted.** C36 remains an open conjecture, but it is no longer the
   registered target: C36-GF is implied by it and has strictly better evidence. The 32 INF-different twin contexts
   remain undecided by DESC-G0 at every bound tried (pressure on C36 itself), and are **no longer counter-evidence to
   the refined form**: all 32 are separated by C36-GF's procedure at round 1.
 · **C37, registered — a CONJECTURE.** On twin contexts `C[τ₁]` vs `C[τ₂]` (`(τ₁, τ₂)` a twin pair, Stage 442), GF on
   the original pair (the generic watch rule, some rung of the ladder, some caps) separates **iff** the INFs of
   `C[τ₁]` and `C[τ₂]` differ (G7 exposure). Evidence [M], P1 twin contexts ≤ 7 leaves only: for "⟸", all 10,891 G7-exposed contexts are
   GF-separated (O17; Stage 450 reproduces it deterministically at round 1). The 1,814 known-convertible contexts (577
   certified, 1,237 by `twin_fill_joinable`) are NOT evidence for "⟹": a sound checker can never separate them, so they
   are a soundness control only. Given soundness, "⟹" reduces to: INF-equal twin contexts are convertible — i.e. C30 /
   C32 restricted to twin contexts. The "⟸" direction would make GF complete on twin contexts; "⟹" says an INF-equal twin context is never
   GF-separated (candidate 1 shows GF does separate INF-equal non-convertible pairs in general, so "⟹" is a twin-specific
   claim). The 3 G7 hnf-or-nf contexts GF separates (`S (C[Y])`, `C` exposed) are consistent with it.
 · **Materiality / prior art.** C36-GF: material — it implies C33′ and hence decidability of convertibility in CL(S)
   (RTA #97). C37: low on its own (it does not bear on RTA #97 beyond twin contexts); it is the sharpest description of
   what GF measures. Prior art: not checked beyond the BEKW 2017 survey (RTA #97 open there).
 · **SUPPORT [M]** (`probes/stage450_gf.out`; lefford, `poolguard.Pool`, ≤ 32 workers, nothing left running):
   - **The Stage 449 residue** (all 772 rows of `prototypes/stage449/undecided_open.txt`), dovetail to round 2:

     | group (Stage 449 tag) | rows | sep. r1 | sep. r2 | undecided after r2 | status |
     |---|---|---|---|---|---|
     | refuted12 L2 hnf-vs-explode | 327 | 294 | 33 | 0 | non-conv. (now certified) |
     | refuted12 explode-vs-explode | 41 | 22 | 2 | 17 (H2) | non-conv. modulo Stage 413's heuristic |
     | ctx7 G7-exposed (the 32) | 32 | **32** | 0 | 0 | non-conv. (INFs differ) |
     | ctx7 G7-budget | 59 | 0 | 0 | 59 (H2) | unknown |
     | ctx7 G7 hnf-or-nf | 313 | 3 | 0 | 310 (H2) | unknown |
     | **total** | **772** | **351** | **35** | **386** | |

     Every separation is GF-root (GF on the original pair; round 1 = O17's 316 + 32 + 3 exactly, states median 48,
     max 128; round 2 adds 35 with larger GF caps, not more rungs). The 351 Stage 413 pairs separated are now
     non-convertible by checked certificate, not modulo Stage 413's 300-head-step heuristic. **No H1 row remains:**
     every hnf-vs-blow-up pair separates. **The 386 left are all H2** — at every failing node of the last round's
     phase-G0 search both sides' head normalisation passes `max_term`: 17 Stage 413 pairs (inf-differs@7 / @8,
     11 / 12 leaves) non-convertible only modulo Stage 413's 300-head-step heuristic, and 369 twin contexts of unknown
     convertibility (59 G7-budget, 310 hnf-or-nf). They are undecided **at rounds ≤ 2 only** (round 3 was started and
     stopped: no row finished in ~25 min).
   - **Containment, measured on every Stage 449 set:** each of Stage 449's separations is separated again at the same
     or an earlier round, 0 lost — Stage 447 sets 591 / 591, refuted12 13,675 / 13,675 (26 at round 2), ctx7
     16,798 / 16,798, `F(k, b)` 344 / 352 run and certified. The other 8 (`b = 10`, `k = 25..32`) were stopped in
     round 4 (> 3.5 h) and are **uncertified in this census**; they are contained by construction (phase G0 of round 7
     is Stage 449's round 7, which separated them). Phase GF separates `F(k, b)`, `b ≥ 5`, 1–4 rounds earlier than
     DESC-G0.
   - **New separations:** refuted12 +351, ctx7 +35 (the 32 + 3 hnf-or-nf); all 11,735 O17 separations reproduced at
     round 1 (the deterministic 4M-configuration cap loses none of O17's clock-bounded ones).
   - **0 false separations on 3,255 known-convertible controls** (ctrl 388, joinedctrl 150, 40 non-separated Stage 447
     twins, 2,124 ctx7 P1:applied, O17's 577 + 1,237 + 6 + 450 lists); 398 convertible, 2,857 undecided.
   - **32,550 certificates re-checked** on lefford in a fresh process, all accepted; the 61 round-2 separations
     committed (`prototypes/stage450/round2_certs.jsonl`) and re-checked locally, 61 / 61.
   - **Cost.** DESC-GF is much slower than DESC-G0: at every round before the deciding one, phase GF runs the ladder at
     every node. Residue round 2: median 275 s, max 10,040 s per undecided row (round 1: median 72 s); `F(k, b)`,
     `b = 9, 10`: 1–2.3 h for a single round 3 (DESC-G0: ≤ 22.6 s per pair at its round 7). Verdict containment holds;
     cost containment does not.
 · **Reading (conjectural).** GF removes the obstruction Stage 449 named for DESC-G0: on the original pair it follows
   no head reducts, so head-normalisation blow-up is irrelevant to it, and the H1 regime (hnf vs blow-up) is gone from
   the residue. C36-GF's remaining pressure is the **H2 regime** (both sides' head normalisation blows up and GF at the
   root does not separate). The **17 Stage 413 pairs are the sharpest** — non-convertible modulo a heuristic and
   resisting both G0 descent and GF at rounds ≤ 2; the 369 twin contexts are of unknown status (if convertible, they are
   not evidence either way). DESC-G0 and GF are complementary (GF weak on counter families `F(j, b)`, `F(k, b)`; G0
   descent strong there), which is why C36-GF is stated on their combination.
 · Scope: **kernel-checked** — nothing new; **paper** — C36 ⟹ C36-GF (by construction), C36-GF ⟹ C33′ (given the
   checker), GF termination and `W = ∅` ⟹ `G_h`; **conjectural** — C36-GF, C37, the reading above; **[M]** — the
   census, containment, controls, certificates, the 386-pair residue. C33, C33′, C35, C36, C36-GF, C37 CONJECTURES;
   C31 open; RTA #97 OPEN. Next-stage queue (2026-12-05, replaces Stage 449's): the 17 Stage 413 H2 pairs — settle
   head-divergence of both sides (a regular `NoHnf` invariant, e.g. Stage 437 templates) or decide them by a richer α
   (an engine / template flag); decide the 369 twin contexts' convertibility (G7 at larger budget); a cheaper dovetail
   schedule (phase GF only after phase G0 of the same round fails, or capped node-GF); period / threshold widening in α
   for counter families; C37 at 8 leaves and other twin pairs; a smaller Lean certificate for candidate 1 (GF:
   32 states, 99 transitions vs `autK4`'s 83 / 372) and one of the 32 kernel-checked. Notes §43.
 · **Correction (Stage 451, 2026-12-06)** (text above kept; `probes/stage451_join.out`; notes §44).
   (i) **RETRACTED:** "17 Stage 413 pairs … non-convertible only modulo Stage 413's 300-head-step heuristic … the
   sharpest" and "369 twin contexts of unknown convertibility / status" (the table's status column, SUPPORT and
   Reading). All 386 residue rows are **CONVERTIBLE**, each with a common reduct replayed by `stage447_sep.replay` on the
   original pair (Stage 451 joiner, 386 / 386: 17 refuted12, 59 G7-budget, 310 G7 hnf-or-nf). The 17's
   "inf-differs@7 / @8" labels were the lazy comparison's item-count artefact. DESC-GF was right not to separate them:
   the 386 are now H2 convertible controls with 0 false separations at rounds ≤ 2.
   (ii) **The control union row** "3,255 known-convertible controls; 398 convertible, 2,857 undecided" cannot be
   reproduced from Stage 450's per-row records (it mixed in O17's overlapping lists, which are not in the repo). By the
   records: 3,313 controls (ctrl 388 + joinedctrl 150 + twins 40 + ctx7 P1:applied 2,124 + ctx7 P1:unapplied
   non-residue 611), 405 convertible, 2,908 undecided, 0 separated — and all 2,908 now join (Stage 451, replayed). A
   note was added to `probes/stage450_gf.out` (3); nothing there was rewritten.
   (iii) **C36-GF's evidence, restated.** In the census sets no known non-convertible pair remains undecided and no
   pair of unknown status remains: every row is separated (checked certificate) or convertible (replayed witness),
   except the 8 `F(k, 10)` rows `k = 25..32` (non-convertible; contained on paper only, not re-run). So the H2 regime
   has **no known non-convertible undecided pair**: the "remaining pressure" named in the Reading above is gone, and
   the evidence for C36-GF is cleaner, not stronger. Testing C36-GF now needs genuinely non-convertible H2 pairs.
   (iv) C37: the 369 convertible twin contexts are, like the 1,814 known-convertible ones, a soundness control only.
 · **Update (Stage 452, 2026-12-06)** (text above kept; CONJECTURES Stage 452; notes §45). C36-GF's evidence now has a
   **kernel-certified H2 test set**: the engine-state pairs `saw2E y (saw2St s₀ n)` vs `saw2E y (saw2St s₀ (n+p))`,
   non-convertible by Theorem S′ (`saw2_no_recurrence`) at 84 kernel y, both sides NoHnf — 2,772 rows (`n ≤ 10`,
   `p ≤ 3`, `b ≤ 4`). A `(0, K)` fast lane (`stage452_fast`, contains `desc_gf_dovetail` round by round) decides the
   Q19 stress case y29 `(2,2)` vs `(1,2)` — undecided by `desc_gf_dovetail` at round 2 — **at round 1** (`K = 6`,
   checked certificate). Coverage of the census (fast lane alone, lefford budget): **1,687 of 2,772 separated**
   (checked certificates), **1,085 undecided within the budget** (all listed in `probes/stage452_kcensus.out` (U));
   0 convertible verdicts. No counterexample; C36-GF remains a CONJECTURE, stated on `desc_gf_dovetail` as above.

### Stage 451: THE STAGE 450 RESIDUE IS CONVERTIBLE — A SOUND JOINER AS DESC-GF'S CONVERTIBLE HALF; THE LAZY COMPARISON'S ITEM-COUNT ARTEFACT; AN AUDIT OF 23 CLAIMS AND CORRECTIONS TO STAGES 413–450 EVIDENCE (SCRATCH; NO LEAN)

 · Sources: the design `docs/superpowers/specs/2026-12-05-joincorr-design.md`; the P18 reconnaissance
   `docs/rta97-p18-recon-2026-12-05.md` (scripts and witnesses under `probes/prototypes/stage451/`, README there); the
   joiner `probes/stage451_join.py` (+ `probes/test_stage451_join.py`, 47 tests) and its output
   `probes/stage451_join.out`; the audit driver `probes/stage451_audit.py` (+ `probes/test_stage451_audit.py`, 5 tests),
   the corrected comparison `stage413_lazy.lazy_compare_shared`, and the audit `probes/stage451_audit.out` (records
   under `probes/prototypes/stage451/audit/`). **No Lean in this stage; no kernel-checked theorem is affected** — Lean
   never runs the Python comparison; only Python-scratch evidence changes. Labels: **kernel-checked**; **paper**;
   **[M]** = Python-only scratch (common reducts replayed by `stage447_sep.replay`, certificates re-checked by
   `stage449_desc.recheck` / `stage447_sep.check`, not by Lean).
 · **The flaw (P18 (1c); [M]).** `stage413_lazy.lazy_compare` (and its port `stage416_hc.lazy_compare`) labels a
   no-hnf node `('L', m)` with `m` the number of permanent items found within a fixed 120-head-step window, capped at
   12, and reports `differs` when only `m` differs. `m` is the phase of the head run, not an INF property: at a first
   "difference" of the 17 pairs the two sides find 12 vs 11 items at 120 steps and 26 vs 26 at 240. A `differs` of
   that kind is unsound.
   **Fix:** `lazy_compare_shared` compares two L-nodes on their common item prefix only (new function; the old one is
   kept, with a warning docstring, so committed outputs stay reproducible). It agrees on the 17 to the full 600-node
   budget and still differs on certificate-separated pairs (tested).
 · **The joiner [M]** (`stage451_join.join`; P18's lockstep joiner, ported): leftmost-outermost nf of small subterms,
   head-normalise and recurse, head-offset alignment on no-hnf nodes; then a generic applied-normal-form rule and the
   twin rule (`twin₁_app` / `twin₂_app`), with every rule step expanded into genuine S-contractions. A witness
   `(steps_t, steps_u)` is returned only after `stage447_sep.replay` turns it into one term on the ORIGINAL pair.
   Deterministic; numeric bounds `bounds_for(B)`; a new `rule_total` cap (20,000 rule steps) stops the generic rule's
   exponential growth (without it > 9 GB in 2 s on Stage 447 refuted #1) and only makes a mode give up earlier.
   `desc_gf_join_dovetail(t, u, max_round)` runs the joiner, then `desc_gf`, each round; `separated` behaviour is
   unchanged (candidate 1: same certificate, same round as `desc_gf_dovetail`).
 · **The residue is convertible [M].** All 386 rows of `prototypes/stage450/undecided_open.txt` join at round 1
   (plain 376, generic 10; 24.7 s); recheck 386 / 386 accepted; the integrated dovetail also gives 386 / 386
   `convertible` at round 1. Witnesses: median 76 steps (both sides), max 34,024; the 17 refuted12 pairs all reach one
   common 27,421-leaf term (P18's hand-built witnesses reach a smaller 1,675-leaf common term; both replay). Committed:
   `prototypes/stage451/join_resid.jsonl.gz`.
 · **Controls [M].** By Stage 450's per-row records: 3,313 known-convertible controls, 405 decided convertible and
   2,908 undecided by Stage 450 — **all 2,908 now join** (replayed); 0 undecided remain. Stage 450's union row
   (3,255 / 398 / 2,857) is wrong (see the Stage 450 correction). Soundness cross-check: **0 joins on 30,966
   certificate-separated pairs** (ctx7 16,833; twins 107; refuted12 13,965 at round 1 + 61 at round 2) — by
   Church–Rosser a consistency check of the two halves, not new evidence for either.
 · **The audit [M]** (`probes/stage451_audit.out`; 23 claims resting on the lazy comparison). Status key: KERNEL
   (superseded by a kernel-checked theorem), RECHECKED (certificates or replayed joins), SCREENED (the corrected
   comparison reproduces the verdict — still the old heuristic, NOT a certificate), UNVERIFIED (rests on
   `lazy_compare`, not re-checked), FALSE. Tally: KERNEL 1 [10]; KERNEL for non-joinability, figures SCREENED 2 [17,
   19]; RECHECKED non-convertibility, INF half SCREENED 2 [1, 2]; RECHECKED and FALSE in part 2 [3, 4]; RECHECKED in
   part, rest SCREENED 3 [8, 9, 11]; SCREENED only 2 [6, 12]; row closures KERNEL / SCREENED / UNVERIFIED 4 [13–16];
   UNVERIFIED 3 [5, 20, 21]; FALSE 1 [22]; NOT-DEPENDENT 2 [7, 23]; dependency statement 1 [18].
   - **FALSE**: Stage 449 / 450 "17 Stage 413 pairs non-convertible modulo the heuristic — the sharpest pressure"
     (claim 22); in part, through the same pairs, "1,418 separated lazily / provably different INFs" (≤ 12, 17 pairs)
     and "1,108 separated" at 12 leaves (8 pairs). No claim turned false except through these 17.
   - **UNVERIFIED (rests on `lazy_compare`)**: the 13-leaf exact census's 44,213 lazy separations and INF half (no pair
     list committed); the Stage 434 recon "all 2,648 failing slot pairs separate concretely" (scratch; superseded in
     substance by the Stage 437–441 certificate census); the F6 / G7 twin census's lazy rejections (a false `differs`
     can only HIDE twins, so "exactly one pair ≤ 12" may undercount); the verify-stage rejections of rows 13–16.
   - Screens: 0 of the 7,501 deep, 7,994 period-1 and 13,915 budget pairs is an artefact. Certificates: no candidate,
     survivor pair or over-budget pair joined; 0 certificates rejected on re-check. The certificate runs used a
     wall-clock guard (`AUDIT_CERT_SEC`), which can only LOWER the separated counts (a timed-out pair might separate
     with more time), never make a verdict unsound.
   - Double-counted figures corrected: "4,984 no-hnf terms ≤ 11" → 4,092 and "160 coarse candidates" → 136 terms
     (Stage 416 entry, STATUS).
 · **Corrections attached** (dated forward-pointer notes, old text kept): Stage 413 addendum, Stage 414, Stage 416,
   Stage 422 (with 423), Stage 429 (closure, rows 13–16), Stage 449, Stage 450; notes §3, §9, §42, §43; STATUS.
 · **Reading.** C30's small-size evidence is intact and slightly larger (51,823 known INF-equal, i.e. convertible, pairs ≤ 12;
   the other 14,026 depth-4 collisions differ in INF only by the screened comparison);
   C30 remains REFUTED modulo the paper INF link (Stage 446) — nothing here bears on that. C36-GF: no known
   non-convertible pair in the census sets is undecided (except the 8 `F(k, 10)` rows contained on paper); the H2
   regime has no known non-convertible undecided pair, so C36-GF has lost its sharpest apparent pressure without
   gaining support for its "separates every non-convertible pair" direction. C31's lazy-periodic evidence ≤ 11: 111 of the 136
   coarse-candidate terms now have every candidate period certificate-separated, the rest screened.
 · Scope: **kernel-checked** — nothing new, nothing changed; **paper** — Church–Rosser consistency of the two halves;
   **[M]** — the joiner, its witnesses, the control re-run, the audit's screens and certificates. C33, C33′, C35, C36,
   C36-GF, C37 CONJECTURES; C31 open; RTA #97 OPEN. Next-stage queue (2026-12-06, replaces Stage 450's): find
   **genuinely non-convertible H2 pairs** (e.g. the corrected-comparison `differs` sets at 13 leaves, G7 at a larger
   budget) as the test set for C36-GF, and if DESC-GF fails there try an INF-item watch / peeling-descent separator; a
   cheaper DESC-GF schedule; certify the screened row-closure separations where cheap; regenerate the 13-leaf census
   with the corrected comparison; a smaller Lean certificate for candidate 1. Notes §44.
 · **Update (Stage 452, 2026-12-06)** (text above kept). "The H2 regime has no known non-convertible undecided pair"
   held for the census sets named above; it no longer describes C36-GF's evidence. Stage 452 (Q19) supplies
   kernel-certified non-convertible H2 pairs — the engine-state family (Theorem S′) — and 1,085 of its 2,772 rows are
   undecided within the Stage 452 census budget (fast lane alone; budget stops, not counter-evidence). See the
   Stage 452 entry.

### Stage 452: ENGINE-STATE PAIRS AS C36-GF'S KERNEL-CERTIFIED H2 TEST SET; A (0, K) FAST LANE FOR DESC-GF DECIDES THE Q19 STRESS CASE AT ROUND 1; THE K CENSUS (1,687 OF 2,772 DECIDED, NO K LAW REGISTERED); `lift_arg` WITH A GF FUNCTION PART; `F 0 0 S S ≁ F 0 0 S (S S)` IN LEAN

 · Sources: the design `docs/superpowers/specs/2026-12-06-kfast-design.md`; the Q19 reconnaissance
   `docs/rta97-q19-recon-2026-12-06.md` (scripts, sets and records under `probes/prototypes/stage452/`, README there);
   the set generators `probes/stage452_sets.py`; the fast lane `probes/stage452_fast.py` (+ `probes/test_stage452_fast.py`,
   44 tests) and `probes/stage452_fast.out`; the census driver `probes/stage452_kcensus.py` (+
   `probes/test_stage452_kcensus.py`, 15 tests) and `probes/stage452_kcensus.out`; the lift driver
   `probes/stage452_lift.py` (+ `probes/test_stage452_lift.py`, 81 tests) and `probes/stage452_lift.out`; the Lean
   corollary `SClass.F00_SS_not_joinable` (`CombinatorCalculusPlayground/Universality/SClass.lean`, Audit pin).
   Labels: **kernel-checked** = a named Lean theorem; **[kernel]** = one kernel theorem applied to the exact pair;
   **[kernel+comp]** = kernel lemmas composed on paper (each lemma in Lean, the two- or three-line composition not
   formalised); **paper**; **[M]** = Python-only scratch (every `separated` a certificate re-checked by
   `stage447_sep.check` on the original pair, every `convertible` a common reduct replayed by `stage447_sep.replay`;
   not by Lean); **conjectural**.
 · **The test set (Q19; [kernel]).** Stage 451 left C36-GF without a known non-convertible H2 pair. Q19 built them
   from kernel theorems, independently of DESC-GF. The **engine-state family** is `saw2E y (saw2St s₀ n)` vs
   `saw2E y (saw2St s₀ (n+p))`, `p ≥ 1` — two states of one sawtooth stream — non-convertible by Theorem S′
   (`Sawtooth2.saw2_no_recurrence hR hS`, generic in `s₀, n, p`) at the kernel `Layer2Round` / `Layer2Slots` instances
   of `y`; both sides NoHnf (`saw2F_noHnf`), so every row is H2 [kernel]. `stage452_sets.kernel_ys()` finds **84
   kernel y** in the Lean sources (Sawtooth2Y 40, Unfold 15, Shared 11, Closed 4, Layers 4, Templates 4, Ctx 4,
   `holdY`, `compY`); Q19 had used 7. Committed sets: `engine.txt` (1,260 rows, `n = 0..4`, `p = 1..3`,
   `s₀ = (1,1)`) and `engine_ext.txt` (1,512 rows, `n = 5..10`): **2,772 rows, every state `b ≤ 4`, all labelled
   `saw2_no_recurrence(yR,yS) [kernel]`.** The 1,262 Q19 argument-difference rows are the regression set
   (`regress.txt`): 85 [kernel] (A-expose 64, C-saw2F 20, D-cand1 1) and 1,177 [kernel+comp]. Every lemma a label
   names is checked (by a test) to exist in the Lean sources.
 · **The fast lane [M]** (`stage452_fast.desc_gf_fast_dovetail`, `desc_gf_join_fast_dovetail`). Q19 found the
   engine-state pairs resist DESC-GF at rounds 1–2 (0 / 12 y29 rows at round 1; y29 `(2,2)` vs `(1,2)` undecided at
   round 2) yet separate by a pure-truncation GF-root rung `(0, K)`, `K = 4–6` — a rung `stage450_gf.ladder()` reaches
   only as rung 27, at round ≥ 11. So the obstruction was the **schedule**. Round `B` now first runs GF on the
   original pair at `(0, 0), …, (0, K(B))`, `K(B) = 4 + 2B`, with the generic watch rule and caps states
   `20,000·2^(B−1)`, transitions `200,000·2^(B−1)`, configurations `500,000·2^(B−1)` (all strictly increasing in `B`),
   then exactly `stage450_gf.desc_gf(t, u, bounds_for(B))`. A rung that finished without separating is not re-run; a
   capped one is. `desc_gf_dovetail` and `desc_gf_join_dovetail` are unchanged. **Containment:** round `B` of the
   fast dovetail separates whenever round `B` of `desc_gf_dovetail` does. **Deviation (documented):** the join
   variant runs the Stage 451 joiner *before* the fast pass (as `desc_gf_join_dovetail` does), not after it as the
   spec said; this costs time (~4 s per y29 row at round 1) and changes no verdict — a replayed join is convertible,
   and by Church–Rosser no checked certificate can separate it.
 · **The stress case decided [M].** y29 `(2,2)` vs `(1,2)` (43 / 41 leaves) is **separated at round 1** by the fast
   lane (phase `GF-fast`, `K = 6`, 11,494 states, 35.8 s), certificate re-checked. All 15 y29 rows: 15 / 15 at round 1
   (`K` = 4 on 4, 5 on 9, 6 on 2; the same `K` as Q19's scan on every row), 0 joined. Regression: **1,262 / 1,262 at
   round 1** (`K` = 0 on 959, 2 on 255, 3 on 48; Q19's 29 round-2 rows are now round 1), 0 joined. Controls: 35
   Stage 451 convertible pairs through the fast dovetail without the joiner, round 1: **0 separated**, 23 convertible
   (replayed), 12 undecided.
 · **The K census [M]** (`probes/stage452_kcensus.out`; lefford, `poolguard.Pool`, ≤ 32 workers, Python 3.11, runs
   pilot, A, 1–5, nothing left running). The fast lane ALONE (`fast_pass` for `B = 1..R`, `R = 4` or 5, per-row guards
   150–2,400 s), not the full fast dovetail (budget). **1,687 of 2,772 rows separated**, every certificate checked;
   **1,085 NOT decided within the budget**, all listed in the .out (U) with their budget stop: not-run 867 (timed out
   at an earlier guard, mostly 150 s, and not reached by the retry run), timeout 177, `undecided(fast_K, fast_caps)`
   at `R = 4` 28, memory 13. By max `b`: 59 / 84 at `b = 1`, 509 / 672 at 2, 594 / 1,008 at 3, 525 / 1,008 at 4.
   12 y have no separated row (`holdY`, y00, y02, y14, y17, y19, y22, yL00, yS06, yU12, yX01, yX02). Every row is
   non-convertible by Theorem S′, so an undecided row is a budget stop, never a candidate join.
   - First separating `K`: 3..10; states 132 to 79,677. Fast round × `K`: B1 — K3 10, K4 708, K5 471, K6 225;
     B2 — K4 10, K5 3, K6 44, K7 115, K8 50; B3 — K4 8, K5 9, K6 10, K7 2, K8 4, K9 14, K10 4.
   - **`min_open` caveat:** the recorded `K` is the first separating `K` in the lane's scan order; it is the LEAST
     separating `K` only when no smaller rung stayed capped in every round. 21 separated rows (yS02, yT03) have a
     smaller `K` not excluded (`K*` in the .out).
   - **Dovetail round:** exactly 1 for 1,414 rows, exactly 2 for 127, exactly 3 for 20; only an **upper bound** for
     126 (≤ 2: 95; ≤ 3: 31), where `desc_gf` at the earlier rounds was not run or not finished within its 60 s guard
     (a local `desc` pass covered 194 of the 273 rows with fast round ≥ 2; `desc_gf` separated first on 0 of them).
 · **No K law registered.** No law fits every separated row. The best partial law (coordinates: earlier state
   `(j₁, b₁)`, later `(j₂, b₂)`, `p` steps apart) is **same tooth (`b₁ = b₂ = b`): `K = b + 5 − p`; next tooth
   (`b₂ = b₁ + 1`): `K = 4`**. It fits **1,241 of 1,687** separated rows (same tooth 508 / 571, next tooth 733 /
   1,116); 7 of those (yS02) fit only through `min_open` (law `K` 4 capped, recorded 5). **33 of the 72 measured y**
   have every separated row exactly on the law; 11 y have all 33 rows separated and on it (y06, y16, yU00–yU07,
   yX03). The exceptions are y-dependent and come in classes: +1 on next-tooth pairs (11 y: yC01, yC02, yL01, yL02,
   yS05, yS07, yT03, yU08, yU09, yU11, yU14); +1 on 7 next-tooth pairs with `b₁ ≥ 2` (8 y) or with `b₁ ≤ 2` (6 y,
   including y29); +1 on same-tooth pairs with `j₂ > 0`, plus `0.3~4.4` (y01, y05, y12); +1 / +2 almost everywhere (y15, y18;
   yC00); −1 on next-tooth pairs (y20); +1 on `0.3~4.4` only (y07, y24); individual signatures (y09, y30, y37, y39). No feature
   checked (leaves, `q`) separates the classes, and the deviations are not a per-y constant offset. Undecided rows
   are not fitted. So "the first separating `K` is bounded along a stream" is **not** registered and remains a
   question (see Reading).
 · **`lift_arg` with a GF function part [M]** (`stage452_fast.lift_arg_gf`, `desc_gf_lift`, option `lift='gf'`;
   the default `lift='g0'` is byte-identical to the old path on a 33-row reference committed before the change).
   Where the level-0 G0 automaton of the function part has an `S x y` form (Q19's H1 hole on every F-engine head), the
   function part is taken from the GF completion `(0, K)`, the first `K ≤ fn_K` without one. **29 / 29 Q19 round-2
   rows are separated by the descent at round 1** (`desc_gf_lift` at `bounds_for(1)`, no fast pass; phase `G0L`;
   every GF lift chose `(0, 3)`; certificates in the new `stage452-desc-lift/1` format, re-checked). On the census:
   **0 of the 28** rows undecided by the fast lane at `R = 4` is newly decided (25 run at round 1, all
   `undecided(max_depth, max_term, gf_rungs)`; 3 stopped by the guard, no record). `lift='gf'` is supported for rounds
   1–4 only (the re-check caps are finite). **Observation:** on all 25 recorded rows no argument lift was reached; the
   round-1 top split gives `E c` vs `F d` with `E ≠ F` and `c ≠ d` on 28 / 28 rows, none of `E, F, c, d` with an hnf
   within the round-1 caps (not a head-divergence proof). **Hypothesis (NOT tested):** the round-1 node separators
   separate neither sub-pair, so there is nothing to lift; if so the limit for engine-state pairs is the node
   separators' truncation depth, not `lift_arg`'s function part. A test would be the descent with `(0, K)` rungs as
   node separators.
 · **Lean (kernel-checked).** `SClass.F00_SS_not_joinable : ¬ Joinable (F 0 0 S S) (F 0 0 S (S S))` (15 / 16 leaves) from
   `noHnf_F_apps`, `joinable_app_iff_of_noHnf` and the new helper `SClass.normalForm_SS` (`S S` is normal); axioms
   `[propext, Quot.sound]`, pinned in Audit.lean. It is the "native NF" peel shape (regression row 282, labelled
   [kernel+comp]) as a single kernel theorem; the row's label in `regress.txt` is unchanged.
 · **Reading.**
   - **C36-GF stays a CONJECTURE; no counterexample.** It now has a kernel-certified H2 test set, which Stage 451 said
     it lacked. On it nothing contradicts C36-GF: every decided row is separated by a checked certificate, and the
     1,085 undecided rows are budget stops of the fast lane alone, not evidence against it.
   - C36-GF as registered names `desc_gf_dovetail`. The fast dovetail contains it round by round, so C36-GF implies
     the same statement for the fast dovetail; the converse is not claimed. A fast-lane separation shows a `(0, K)`
     GF-root certificate EXISTS for the pair, but whether `desc_gf_dovetail` itself reaches it
     depends on its ladder order and caps (rung `(0, 6)` at round ≥ 11), which was not run.
   - The engine family is a question about **uniformity**: if the first separating `K` grows along a stream (the
     partial law has `K = b + 5 − p` on same-tooth pairs), each pair still separates but at an unbounded round, like
     Stage 449's `F(k, b)` law. A `K`-uniform certificate would need an abstraction that counts towers (period /
     threshold), which truncation cannot do.
 · Scope: **kernel-checked** — `SClass.F00_SS_not_joinable`, `SClass.normalForm_SS` (and the existing Theorem S′
   behind every engine row); **paper** — the [kernel+comp] compositions, fast-dovetail containment, the joiner-first
   deviation's harmlessness; **conjectural** — C36-GF, the partial K law (not registered), the engine-pair
   hypothesis; **[M]** — the fast lane, the census, the lift measurements. C30 REFUTED modulo the paper INF link
   (Stage 446; unchanged). C33, C33′, C35, C36, C36-GF, C37 CONJECTURES; C31 open; RTA #97 OPEN. Next-stage queue
   (2026-12-06, replaces Stage 451's): finish the census's 1,085 undecided rows (larger guards, round ≥ 5 caps for the
   cap-limited y00 class); test the hypothesis above (the descent with `(0, K)` node separators); a period / threshold
   abstraction in α for towers, aiming at a `K`-uniform certificate along a stream; run `desc_gf_dovetail` itself on a
   few engine rows to see where its ladder reaches `(0, K)`; the Stage 451 leftovers (certify the screened row-closure
   separations where cheap; the 13-leaf census with the corrected comparison; a smaller Lean certificate for candidate
   1). Notes §45.

### Stage 453: A FINITE-INDEX BOUND ON UNIFORM TREEAUT CERTIFICATES (KERNEL-CHECKED); THE PERIOD RUNG (TOWER HEIGHTS MOD m); THE PERIOD CENSUS (1,463 OF 2,772 ENGINE ROWS DECIDED, 40 y FULLY, 33 DISTINCT y NOT AT ALL); R20 OBSERVATION NOT REGISTERED

 · Sources: the design `docs/superpowers/specs/2026-12-06-period-rung-design.md`; the R20 reconnaissance
   `docs/rta97-r20-recon-2026-12-06.md` (scratch under `probes/prototypes/stage453/`, README there);
   `CombinatorCalculusPlayground/Universality/FiniteIndex.lean` (Audit pins); the rung `probes/stage453_period.py`
   (+ `probes/test_stage453_period.py`, 38 tests run, 45 opt-in); the census `probes/stage453_census.py` (+
   `probes/test_stage453_census.py`, 38 tests) and `probes/stage453_census.out`. Labels: **[kernel]** = kernel-checked
   Lean; **[checked]** = every `separated` is a certificate accepted by `stage447_sep.check` on the exact pair (Python,
   not Lean); **[measured]** = script observation; **[paper]**; **[conjecture]**.
 · **Finite index [kernel].** `TreeAut.finite_index`: for `A.check = true` and a list `L` of terms that is pairwise
   `Sep A`, `L.length ≤ 2 ^ A.targets.length`. Prop-valued signatures, constructive pigeonhole (`U A t q` is not
   decidable, so there is no Bool bit-vector proof); bound `2^|targets|` with `targets` as a list (it may contain
   duplicates); axioms `[propext, Quot.sound]`, no `Classical`; Audit-pinned (with `not_sep_of_sig_eq`). That `Sep` is
   the condition `check` tests is [paper]. **Consequence [kernel + paper]:** the engine family of any kernel y is
   infinite and pairwise non-convertible (Theorem S′), so no single checked automaton, and no finite set of them,
   separates it pairwise; a complete scheme needs automata of unbounded size along the stream. Uniformity and cost
   only; existence of a separator per pair (C36-GF, C33′) is not touched.
 · **The period rung [checked]** (`period_separate`, `period_fast`). `TAbs(K, θ, m)` keeps the height of `(S S)^h x`
   mod `m` above a threshold `θ = 1` and truncates at depth `K`; per pair it is crossed with GF's tags and origin naming
   and completed; `separated` only after `stage447_sep.check` accepts (else `rejected`). Ladder `K ∈ {4,5,6}` ×
   `m ∈ {2,3,4,5}`; caps 60,000 / 1,500,000 / 15,000,000; no clock in any verdict. **Period certificates are TreeAut
   certificates, not DESC-GF ones**: they bear on C33 / C33′, not on C36-GF's statement (unchanged) or on
   `desc_gf_dovetail`'s ladder.
 · **The census [checked / measured]** (lefford; 2,772 engine rows; 84 y labels = 82 distinct y, `compY` ≡ y04, `holdY`
   ≡ y19). **1,463 rows separated (certificates checked; full ladder 1,025, per-K jobs 438), 1,309 NOT decided (all
   timeouts: budget stops, not merges), 0 row-level merges.** Rungs: (4,2) 913, (4,3) 109, (5,2) 306, (5,3) 36,
   (6,2) 94, (6,3) 5; 341 – 27,335 automaton states. **40 y fully separated**; `K_y` is the least uniform `K` only
   where `open = 0` (25 y at 4), otherwise an upper bound (12 at ≤ 5, 3 at ≤ 6: y15, y18, yU11); 438 separated rows
   have a smaller `K` not excluded. Consistent with R20's base `K` (4 / 5 / 6) where R20 had one. **35 labels (33
   distinct y) have no separated row**, all budget stops. Residue checks: residue-distinct pairs merged at a rung 441
   (record, rung) (main pass 424: sharp 162, below base `K` 262; 0 at `K ≥ K_y`); 94 separated rows are residue-equal
   (observation: per-pair rungs are finer than a shared value-only automaton). Versus Stage 452's fast lane (1,687):
   both 1,197, **273 newly decided**, **490 decided by 452 only** (budget stops: 485 timeout, 5 cap + timeout), 812
   by neither. Hard pass (400k / 12M / 120M caps, `K = 4..8`, 49 rows): 14 separated; **y00, y14, y17: nothing
   separated at any `K` 4–8 (timeouts and state caps); no obstruction claimed.**
 · **R20 observation — NOT a numbered conjecture, not registered (controller ruling).** Question: for each y, is there
   a `K_y` and, for each `m`, a value-only automaton `A_{y,m}`, independent of `n`, separating exactly the stream pairs
   that differ mod `m`? Evidence: R20 on 24 y (shared automaton; scratch), and the census's 40 fully separated y
   (per-pair rung). The census tested the per-pair rung, not the shared automaton, and 33 distinct y have no separated
   row, so no "all decided y" statement is available. `finite_index` only forces a fixed automaton to leave
   some pairs of an infinite family unseparated; that they are exactly the residue-equal pairs is R20's measurement
   (y06, m = 2, 3), not a theorem.
 · **Reading.** C36-GF stays a CONJECTURE with no counterexample (statement unchanged). The uniform-`K` question left
   by Stage 452 now has: a kernel proof that no single checked automaton serves a y (any uniform scheme needs unboundedly many automata) [kernel]
   (that indexing by `m` suffices is R20's reading, not proved); a period rung that
   gives `K ≤ 6` on 40 y; and 33 distinct y undecided within the budget (cost / over-merging, not an obstruction).
   C30 REFUTED modulo the paper INF link (Stage 446; unchanged); C33, C33′, C35, C36, C36-GF, C37 CONJECTURES; C31
   open; RTA #97 OPEN.
 · Scope: **kernel-checked** — `TreeAut.finite_index`, `sep_witness`, `not_sep_of_sig_eq`, `pigeon`; **paper** — `Sep`
   ≡ the `check` condition, the family's pairwise non-convertibility composed with Theorem S′; **[checked]** — every
   period separation; **[measured]** — coverage, residue classification, comparisons; **conjectural** — the R20
   observation (an open question), C36-GF. Next-stage queue: decide the 33 y (larger guards for rung (4,2); y00 / y14 /
   y17 at larger caps); the shared value-only automaton across all y before any R20 law; a Lean certificate for one
   period automaton on one pair. Notes §46.


### Stage 454: FAST COMPLETION (SEMANTICS-PRESERVING); THE TWO-LANE CENSUS (192 MORE ENGINE ROWS SEPARATED, 2,152 OF 2,772 IN THE UNION, 57 y FULLY, 10 DISTINCT y BY NEITHER LANE UNDER THESE BUDGETS); NO NEW CONJECTURE

 · Sources: the design `docs/superpowers/specs/2026-12-06-fast-completion-design.md`; the R21 recon
   `docs/rta97-r21-recon-2026-12-06.md` (scratch under `probes/prototypes/stage454/`, README there); `probes/stage447_sep.py`,
   `probes/stage453_period.py`, `probes/test_stage454_fast.py` (38 tests), `probes/stage454_census.py` and
   `probes/stage454_census.out`. Labels as in Stage 453; **[review]** = the stage review's evidence, not a repo test.
 · **Speed fixes [checked].** Indexed predecessor map in `_Completion.run` (configurations in `run_ref`'s order, so the same
   automaton), bitset `common_pairs` with early exit for the `merged` test, indexed closedS / reachClosed in `check`
   (cheap `(sv, sv)` rejection first). `run_ref`, `common_pairs_ref`, `check_ref` kept; differential tests: same automaton
   and reach on 252 non-capped (+ 10 capped) automata, `check = check_ref` on 185 committed accepted certificates, eight
   tamper kinds rejected by both. The review's 99k random adversarial certificates (0 disagreements) are [review]
   evidence. y00 (4,2) completion 62.2 s → 2.1 s; yT02 check 34.2 s → 2.2 s [measured].
 · **The census [checked / measured]** (lefford): of the 812 rows open after Stages 452 and 453, **192 newly separated
   (lane A, the (0, K) fast lane, 9; lane B, the period rung, 183; every certificate checked)**; union **2,152 of 2,772
   separated, 620 open**; **57 y fully separated**; **10 distinct y (11 labels) separated by neither lane under these
   budgets and caps**: y00 y02 y14 y17 y19 ≡ holdY y22 yL00 yU12 yX01 yX02. The dense / explosion pass separated 0 of 566
   rows (544 caps, 22 timeouts). An m = 3 pass on the 54 residue-equal (mod 2) sparse / medium rows separated 38.
 · **No new conjecture (controller ruling).** "Neither lane" is a statement about budgets and caps, not an impossibility
   claim. R21's over-merging reading of the y00 / y14 witnesses (an abstract term, not a bounded reduct) is [measured] /
   [conjecture], not proved. C36-GF still a conjecture with no counterexample; C30 REFUTED modulo the paper INF link
   (unchanged); C33, C33′, C35, C36, C36-GF, C37 conjectures; C31 open; RTA #97 OPEN.
 · Next-stage queue: a y-aware abstraction (exact tags for the y's own subterms, TAbs elsewhere) for the 10 neither-lane
   y (under these budgets/caps); raise caps (not guards) for the dense rows. Notes §47.
