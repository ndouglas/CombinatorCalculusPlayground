# The pure-S verdict: no universal computer runs on S alone

**Stage 411, 2026-10-30.** Lean module: `CombinatorCalculusPlayground/Universality/PureSVerdict.lean`;
audit pins in `Audit.lean`. Status of every claim below: either *machine-checked* (Lean 4, zero
dependencies, footprint `[propext, Quot.sound]` or less, build-enforced) or *external* (a published
theorem, cited, not re-proved here). The two are never mixed in one sentence without saying which is which.

## 0. The question, and the three things it can mean

The question set for this stage was: *prove that a universal computer can be encoded using only the
S combinator calculus, or prove that it is impossible.* "Encoded" has to be pinned before either half
can be a theorem, and the program's taxonomy (`Universality/Defs.lean`, Goal 2) pins it as follows.

A **rewriting system** `A` is a carrier with a one-step relation (`RS`). Pure S is the system
`RS.PureS`: carriers are the K-free terms, steps are `S x y z → x z (y z)` anywhere in the term.
A **simulation** of `A` inside `B` is a structure `Simulation A B` with

| field | meaning |
|---|---|
| `enc : A → B` | one fixed, uniform encoder |
| `dec : B → Option A`, `dec (enc a) = some a` | answers can be read back; `enc` is injective |
| `fwd : a → a'  ⟹  enc a ⟶* enc a'` | the host can follow every source step (in any number of steps) |
| `bwd : enc a ⟶* enc a'  ⟹  a →* a'` | the host is not richer than the source between encoded states |

The three **observation modes** are reachability, normalization and convertibility:

- `UniversalReach R B := Nonempty (Simulation R B)`;
- `UniversalNorm R B := ∃ S : Simulation R B, ∀ a, R.Normalizes a ↔ B.Normalizes (S.enc a)`;
- `UniversalConv R B := ∃ S : Simulation R B, ∀ a a', R.Conv a a' ↔ B.Conv (S.enc a) (S.enc a')`.

A **universal computer** is a reference system `R` whose halting problem is undecidable. The program's
reference class is the 2-tag systems over a finite alphabet, `RS.Tag ⟨Fin n, 2, rule⟩` — universal by
Minsky (1961) and Cocke–Minsky (1964), external.

**What "computable encoder" means here.** The repository has no computability theory, so
computability cannot be a hypothesis inside a Lean statement. It is pinned a different way, and the
pin is build-enforced: every definition in this file has axiom footprint `[propext, Quot.sound]` or
less. A closed Lean term of type `Decidable P` built without `Classical.choice` (and without `sorry`
or `native_decide`) is a program — `Decidable.decide` of it is a `Bool` the kernel evaluates. So
whenever this file produces a `Decidable` from a hypothesised `Simulation`, the conclusion is: *any
`Simulation` whose own footprint is free of `Classical.choice` yields an algorithm.* The negative
control `bareEncNorm_trivial` (Stage 3) is pinned in the audit as depending on `Classical.choice`:
the oracle encoder that trivialises the unpinned definition is exactly the non-computable one. That is
the entire content of the word "computable" below, and it is the only metatheoretic step in this file.

## 1. Theorem A — reachability universality is impossible

> **Theorem A.** Let `R` be any rewriting system. Every `Simulation R RS.PureS` yields a decision
> procedure for `R`'s reachability relation. In particular, for every finite-alphabet 2-tag system
> `T`, every `Simulation (RS.Tag T) RS.PureS` yields a decision procedure for `T`'s halting problem.
> Consequently no computable simulation of a universal computer into pure S exists, and
> `UniversalReach R RS.PureS`, `UniversalNorm R RS.PureS`, `UniversalConv R RS.PureS` are all false
> for every `R` with undecidable halting.

*Proof.* Three machine-checked pieces and one external one.

1. **Pure-S reachability is decidable** — Goal 3, `stepsDecidable` (`Decidability.lean`, Stage 2 +
   Slices 1–5): for K-free `t`, `Decidable (t ⟶* u)`. The engine is Stage 2's monotonicity (an S-step
   never loses a leaf: `leafCount_le_of_step`), so every path from `t` to `u` lives among the finitely
   many K-free terms with at most `leafCount u` leaves (`enum_complete`), and a saturation with an
   explicit deficit measure (`boundedClosure_isSome`) always returns a verdict. Lifted to the `RS`
   carrier as `RS.PureS.stepsDecidable`.
2. **Reachability transports backward along a simulation** — `Simulation.steps_iff` (Stage 116):
   `fwd` gives `a →* a' ⟹ enc a ⟶* enc a'`, `bwd` gives the converse, so
   `Simulation.transferDecidable` turns a host decider into a source decider. Composed:
   `Simulation.decideSourceReach (S : Simulation A RS.PureS) : ∀ a a', Decidable (A.Steps a a')`.
3. **Tag halting is a finite disjunction of reachability questions** — `RS.Tag.normalForm_iff`: a word
   is a tag normal form iff it is empty or shorter than the deletion number; `RS.Tag.normalizes_iff`:
   a word halts iff it reaches one of the finitely many words of length below the deletion number over
   the (finite, enumerated) alphabet; `RS.Tag.decideNormalizes` turns a reachability decider into a
   halting decider. Composed: `tagHaltingDecider` and its `Fin n` form `finTagHaltingDecider`.
4. **External.** The halting problem of 2-tag systems over finite alphabets is undecidable: Minsky,
   *Recursive unsolvability of Post's problem of "Tag"*, Ann. Math. 74 (1961) 437–455, improved to
   deletion number 2 by Cocke–Minsky, *Universality of tag systems with P = 2*, J. ACM 11 (1964) 15–20.
   So the decider of step 3 cannot exist for a universal `T`; hence no `Classical.choice`-free
   `Simulation (RS.Tag T) RS.PureS` exists, and by Church's thesis no computable one at all.

The three cells fall together because `UniversalNorm` and `UniversalConv` each *contain* a
`Simulation` (`UniversalNorm.toReach`, `UniversalConv.toReach`): the pinned definitions put the
reachability obstruction underneath both of the others. ∎

**What is new relative to the ledger.** Steps 1–2 existed since Stages 2 and 116; Stage 116 drew the
consequence for the `{S,C}` thread ("decidability would close the negative half") but the pure-S cell
stayed registered *open (prize-adjacent)* in `CONJECTURES.md`, and the README said the question was
"not resolved here". Stage 411 composes the pieces, adds the tag-halting step, and pins the result.
The honest size of the step is small; the honest size of the consequence is the program's headline.

## 2. Theorem B — normalization universality is impossible, even for bare encoders

> **Theorem B.** Let `enc : R.Carrier → RS.PureS.Carrier` be any function (no decoder, no `fwd`,
> no `bwd`) with `R.Normalizes a ↔ RS.PureS.Normalizes (enc a)` for all `a`. Then `R`'s
> normalization is decidable relative to pure-S normalization (`normTransfer`). Since pure-S
> normalization *is* decidable (Waldmann), no computable such `enc` exists for a universal `R`.

*Proof.* `normTransfer` is `decidable_of_iff` applied to the hypothesis; machine-checked, with the
pure-S decider taken as an explicit argument `hW : ∀ t, Decidable (RS.PureS.Normalizes t)`. The
argument is supplied externally: Waldmann, *Normalization of S-terms is decidable*, RTA 1998, LNCS
1379, 138–150, and *The Combinator S*, Inf. Comput. 159 (2000) 2–21 — the normalizing ground S-terms
form a rational (regular) tree language, hence membership is decidable. (Restated as Prop. 7.1 of
Endrullis–de Vrijer–Waldmann, LMCS 2010, and as Theorem 9 of *Dance of the Starlings*, 2017.) The
program's own conservation theorem `conservation` (C5, machine-checked) adds that for pure S weak and
strong normalization coincide, so "halting" is unambiguous. ∎

Theorem B is the design spec's background fact ("encode halting as normalization is dead for S") made
precise: it kills every encoding, pinned or not, as long as it is computable. It is also independent
of Theorem A — it needs Waldmann and not Goal 3.

## 3. Theorem C — convertibility: closed in the pinned class, open for bare encoders

In the pinned class, `UniversalConv R RS.PureS` is false by Theorem A (it contains a simulation). What
Theorem A does *not* touch is the bare equational reading: a computable `enc` with
`R.Conv a a' ↔ RS.PureS.Conv (enc a) (enc a')` and nothing else.

> **Proposition C.** (i) `convTransfer`: any such `enc` decides `R`'s convertibility relative to the
> pure-S word problem (machine-checked, the pure-S decider an explicit hypothesis). (ii) Hence a
> bare equational encoding of a universal computer into pure S exists **if and only if** the word
> problem for ground S-terms is undecidable. (iii) That word problem is RTA open problem #97
> (Barendregt, 1975), still listed open; Stage 4's `conv_iff_joinable` / `joinable_iff_nf_eq` plus
> Waldmann reduce it to the convertibility of two *non-normalizing* S-terms.

*Proof.* (i) is `decidable_of_iff`. (ii) "⟹" is (i) with `R` universal. "⟸": an undecidable word
problem is, by definition of undecidability of a relation, a relation to which halting many-one
reduces — that reduction is the bare encoder (pair the two S-terms it produces into one carrier
element of a two-term source system, or read `R`'s halting as convertibility with a fixed term). (iii)
is the literature. ∎

So the equational reading is not a loophole this program can close or open: it *is* a fifty-year-old
open problem, and nothing less. What can be said sharply is that even a positive answer would not be
"a universal computer encoded in S" in the sense of a machine that runs and halts — it would be an
undecidable equational theory, with the computer visible only through an oracle for `=_S`, never through
running the term (Theorems A and B).

## 3b. The open core, probed (Stage 412)

A bounded attack on Proposition C(iii) was made and is recorded in `probes/stage412_*.py` and the Stage 412 ledger entry.
Among the 319 divergent closed S-terms with at most 9 leaves, Böhm-tree equality (a necessary condition for convertibility)
leaves 11,750 candidate pairs; bounded joinability search settles 321 of them positively, and no finite model of the
S identity of size up to 5 separates any of the rest. The unresolved pairs are almost all between *root-active* terms
(151 terms, 11,325 pairs), where the Böhm tree is ⊥ and finite models appear to collapse. The two divergent 7-leaf terms are
convertible. Nothing here changes the status of RTA #97; it records where the difficulty sits (convertibility among
root-active terms) and that the two standard tools — normal forms and finite models — are both blind exactly there.

## 4. A remark on the one-way class, and where the question now lives

The README's Stage-16 sentence — *if S alone is universal, its encoding must be non-injective or must
fail to preserve reduction paths* — was true of SK as a source (pure S is acyclic, SK is not). For
general universal sources it is the wrong place to look, and it is worth recording why (paper-level,
not machine-checked):

*An injective, path-preserving, computable encoding of a universal source into pure S exists and is
worthless.* Augment a universal 2-tag system with a step counter so that it is acyclic. Pick one
infinite pure-S reduction `T₀ → T₁ → T₂ → …` (C1(a), `c1a`, gives a term with no normal form; by
`no_pure_S_cycle` its reducts along any infinite path are pairwise distinct). Choose a computable
injection `f` from counter-augmented words to ℕ with `f(step w) > f(w)` (grade by `|w| + L·n` with
`L` larger than the longest rule, then rank within a grade). Then `enc w := T_{f(w)}` is injective
and carries every source step to a host path, i.e. it is a `PathEncoding`. It encodes nothing: the host
never looks at `w`. This is the `PathEncoding`-level twin of `bareEncNorm_trivial`, and it shows that
every negative result stated over `PathEncoding` (C4 and the two refutations) is a statement about
*cycles*, while every positive notion must demand `bwd`. Stage 7 proved `bwd` load-bearing; Stage 411
shows it is the *only* thing standing between pure S and a trivial "universality", and that with it the
answer is no.

Where the question now lives, in one sentence: **a universal computer cannot be run on S alone under
any computable encoding that lets its halting be observed by running (normalization) or by reaching
(reachability); the only observation left is equality in the theory of S, and whether that theory is
decidable is RTA #97, open since 1975.**

## 5. Checked versus cited

| ingredient | status | where |
|---|---|---|
| pure-S reachability decidable | machine-checked | `stepsDecidable`, `RS.PureS.stepsDecidable` |
| reachability transports backward along a simulation | machine-checked | `Simulation.steps_iff`, `transferDecidable`, `decideSourceReach` |
| tag halting = finite disjunction of reachabilities | machine-checked | `RS.Tag.normalForm_iff`, `normalizes_iff`, `decideNormalizes`, `tagHaltingDecider` |
| Norm and Conv cells contain the Reach cell | machine-checked | `UniversalNorm.toReach`, `UniversalConv.toReach` |
| Norm/Conv transfers with the host decider as hypothesis | machine-checked | `normTransfer`, `convTransfer` |
| the oracle encoder is non-computable | machine-checked (footprint pin) | `bareEncNorm_trivial` depends on `Classical.choice` |
| footprint-free Lean term ⟹ algorithm | metatheoretic (Lean's constructive core) | — |
| 2-tag halting undecidable | external | Minsky 1961; Cocke–Minsky 1964 |
| pure-S normalization decidable (regular) | external | Waldmann RTA 1998; I&C 2000 |
| word problem for S open | external | RTA open problem #97 (Barendregt 1975) |
| WN = SN for pure S | machine-checked | `conservation` (C5) |
| pure S acyclic; a non-normalizing S-term exists | machine-checked | `no_pure_S_cycle`, `c1a` |

## 6. References

- H. Barendregt, open problems, in *λ-Calculus and Computer Science Theory*, LNCS 37, 1975; as RTA
  List of Open Problems #97, <https://www.cs.tau.ac.il/~nachum/rtaloop/problems/97.html>.
- H. Barendregt, J. Endrullis, J. W. Klop, J. Waldmann, "Dance of the Starlings", in *Raymond Smullyan
  on Self Reference*, Springer 2017, 67–111.
- J. Cocke, M. Minsky, "Universality of tag systems with P = 2", J. ACM 11 (1964) 15–20.
- J. Endrullis, R. de Vrijer, J. Waldmann, "Local termination: theory and practice", LMCS 6(3:20), 2010.
- M. Minsky, "Recursive unsolvability of Post's problem of 'Tag' and other topics in theory of Turing
  machines", Ann. Math. 74 (1961) 437–455.
- J. Waldmann, "Normalization of S-terms is decidable", RTA 1998, LNCS 1379, 138–150.
- J. Waldmann, "The Combinator S", Inf. Comput. 159 (2000) 2–21.
