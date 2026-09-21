# The Normalization Fork — design

Stage 378 split the program's problem. Exact storm-to-storm reachability has two walls: two
counters cannot be driven independently under a forced schedule (C22), and the junk a growing
counter sheds cannot be laundered into a fixed target (C24). Weak normalization — does a term
reach any normal form — has only the first wall, because every junk block the arcs found is
itself a normal form. This document specifies the reduction that fork B attempts and the
gadgets it is built from.

## Target theorem

**Weak normalization is undecidable for {S,C}.** Concretely: a computable encoding `enc` from
the configurations of a known undecidable halting problem into `SCTerm` such that

    M halts on x   ⟺   enc(M, x) reaches a normal form.

The forced leftmost march is normalizing, so the right-hand side is equivalently "the forced
march from `enc(M, x)` terminates" — a single deterministic machine's halting. Junk that the
run sheds must be inert (a normal form in argument position) but need not be removed.

## Why this fork and not exact reachability

| wall | exact reachability | weak normalization |
|---|---|---|
| independence of two counters (C22) | applies | applies |
| laundering the run's junk (C24) | applies | does **not** apply |
| machinery available | clean counters, no launder | growing counters with junk (mill, Stage 240); the four control primitives (164–176); pop-and-dispatch (`scWord_step_false/true`); push (`sc_tower_inc`); write (`sc_reg_write`) |

## Machine model

A **two-stack queue machine** simulating a 2-tag system. A tag system's word is a queue: read
and delete at the front, append a production at the back. Two stacks simulate a queue: pop from
the front stack; push productions onto the back stack; when the front stack is empty, reverse
the back stack onto the front. Halting: the word becomes shorter than two symbols, or a halting
symbol is read. 2-tag halting is undecidable (Cocke–Minsky 1964).

Stacks are the program's words: `scWord E w`, a σ₁-cell is `C C · rest` and a σ₂-cell is
`C (C C · rest)` over an inert end marker `E`. Pop is a fire at the head; push is a cell prepended
to an inert word held as an argument.

## Gadget inventory

| gadget | status | pinned name / stage |
|---|---|---|
| POP + DISPATCH: word at head with two arms fires the arm its first symbol selects, passing the other arm and the rest | pinned | `scWord_step_false`, `scWord_step_true` (Stage 14x) |
| PERSISTENT TRAVERSAL with identical arms, zero junk | pinned | `scRun_step` (arms `D D`) |
| PUSH σ₁ onto an inert word: `C (C C) C · w ⟶² C C w` | pinned, uniform in `w` | `sc_tower_inc` (Stage 361) |
| PUSH σ₂ onto an inert word: `S f C (C C w) → f (C C w) (C (C C w))` — the σ₂-cell appears as an argument, with a junk copy | one fire; not yet pinned in this form | `sc_dup_mint` is the same fire with `f = C C` |
| WRITE a register around a source | pinned | `sc_reg_write` (Stage 167) |
| ZERO TEST on a word (empty vs one-cell head shape) | pinned | `sc_ztest_zero`, `sc_ztest_nonzero` (Stage 172) |
| COUNTER that grows forever with junk | pinned | `sc_mill_eternal` (Stage 240) |
| BIT DECIDES ETERNITY: one register selects halt or eternal orbit | pinned | `sc_fate` (Stage 182) — the one-bit case of the target theorem |
| PERSISTENT DISPATCHING ARMS: two different arms that act, re-mint both, relaunch on the rest, junk allowed | **partly pinned** (Stage 383): the arm calculus — rotate (`sc_arm_rotate`), refill (`sc_arm_refill`); the countdown family `A k` is a finite automaton; `(A2,A2)` cycles on σ₂ reads (`sc_reader_cycle`); σ₁ reads drain it (`sc_reader_drains`). Missing: a re-wrapper. | `sc_arm_rotate`, `sc_arm_refill`, `sc_reader_cycle`, `sc_reader_cycles`, `sc_reader_drains` |
| BLIND-ARM LEMMA: a σ₂-cell is one fire that swaps the arms; equal arms forget | pinned | `scWord_true_swap`, `scWord_blind`, `scWord_blind_future` (Stage 381) |
| TRANSCRIBER: a traversal that records the word's tail into a parked pair, mixed encoding | found (Stage 381), unpinned | `C (S S S) C` as both arms |
| RE-WRAPPER: a σ₁ read answered by a copy that re-wraps an arm | **negative** (Stage 384): none among 8,880 pairs over {P, K, D, …}; no strongly connected arm automaton among 133,464 seeds. Reason pinned: THE RELAUNCH LAW | `sc_relaunch_law`, `sc_relaunch_law_true`, `SCRelaunchSource(2)` |
| COUNTER MOD k+1 IN THE ARMS: `(A k, A k)` survives σ₂ reads for every k | pinned | `sc_reader_down`, `sc_reader_cycle_k` (Stage 384) |
| REVERSAL STEP, front word (format `W B J⃗`): pop an own-rest cell and push `C a ·` onto the back word, stale copy behind as dead junk | **pinned** (Stage 387) | `scReadPush`, `sc_read_push`, `sc_read_push_junk` |
| READ-BACK of the pushed word: read a pushed cell `C a B'` and stay in a readable format | **negative** (Stage 387): the flip `sc_pushed_read_flips`; no F2 reader ≤ 8 leaves; ordering argument in the ledger | — |
| INSERTING LAYER in the mill format: insert an item in front of the third word | pinned, junk is a running copy | `scInsCell`, `sc_insert_layer` |
| REVERSAL STEP (earlier framing): pop from the front, push the cell onto the back stack `V` in the third slot | **constrained** (Stage 385): the new-argument law makes the pushed cell `g x` from `S f (C C) V` with the twin in front (`sc_twin_first`); relaunch with the cell in slot 3 needs `S (C (C word Y X)) (C C) V`, i.e. the word copied into an argument first (≥ 5 S-fires, junk copies). 0 persistent pushers ≤ 5 leaves. | `sc_new_argument_law`, `sc_twin_first` |
| REVERSAL LOOP: pop each cell of one stack and push it onto the other, persisting across the whole stack | **open** | needs the reversal step plus persistence: program-in-the-data (the mill's pattern) |
| PRODUCTION APPEND: on symbol σ, push the production word P(σ) onto the back stack | **open** | push gadgets iterated; the productions are fixed finite words, so this is a fixed finite sequence of pushes per symbol |
| HALT: on the halting symbol or a short word, reach a normal form | partly | the fate machine's halting half; the dispatch arm for the halting symbol must be a normalizing term |

## Composition plan

0. **Arms-as-control is closed (Stage 384).** The relaunch law shows a new arm pair is never
   built by a relaunch: both arms were already arguments, or one copies the other. Control must
   live in the word(s): a pushed cell is a stored bit, and pushes are pinned and free.
0b. **Program in the data (Stage 385).** Persistent differing arms would have to contain each
   other's material; the mill instead keeps its program at the core of the numeral it copies.
   Candidate: self-carrying cells whose payload is an instruction and its twin.
1. **Dispatching arms (Stage 379).** Find or design arm pairs `(β₁, β₂)` such that for either
   symbol `c`, `scWord E (c :: w) β₁ β₂ ⟶* scWord E w β₁ β₂ · junk` and the junk left depends on
   the symbol. A symbol-dependent residue is already a write into junk-as-storage (Stage 179).
2. **Arms that push.** Extend the arms so that the σ-arm's residue is a cell pushed onto a second
   inert word carried as an argument: `scWord E (c :: w) β₁ β₂ V ⟶* scWord E w β₁ β₂ V'` with
   `V' = cell_c · V`. This is the reversal step.
3. **Reversal loop.** Iterate 2 to the empty front stack: `scWord E w β₁ β₂ V ⟶* E β₁ β₂ (rev w · V)`.
   Then the end marker `E`, now at the head with arguments, must hand control to the back stack —
   `E` is the dispatcher (the base's dispatch, `sc_zero_dispatch`, is the template).
4. **Production step.** The tag step: pop two symbols (two dispatches), push `P(σ)` cell by cell
   onto the back stack (a fixed sequence of pushes), relaunch.
5. **Halting.** The halting symbol's arm is a term that normalizes with everything it holds.
6. **The reduction.** `enc(M, x)` = initial word as the front stack, empty back stack, arms for
   the tag system's productions. Prove `halts ⟺ normalizes` — the forward direction by the
   gadget theorems, the backward direction by showing every non-halting run is eternal
   (the forced march never stops), which is where C22 in this encoding may bite.

## What could stop it

- **The arms cannot be made to persist while differing.** `D D` persists because both arms are
  the same self-copier. Two different arms must each re-mint the other; the copy budget says
  the pair's S-fires must copy exactly as many S's as they fire per step.
- **The end-marker handoff.** Reversal ends with `E` at the head; `E` must launch the back stack's
  traversal. This is a dispatch on a fixed term and looks like the base's dispatch, but the
  back stack has grown and `E`'s arguments are the arms plus the stack.
- **Lockstep.** The two stacks are two words; if every mechanism that moves cells from one to
  the other ties their lengths together, the machine has one degree of freedom. This is C22 in
  this encoding, and it is the one wall the fork keeps.

## Success criteria

- Stage-level: each gadget row above turns from open to pinned, with a Lean theorem uniform
  in the word contents and in the junk.
- Fork-level: `sc_tag_halts_iff_normalizes` for a fixed universal 2-tag system, giving
  undecidability of weak normalization for {S,C} relative to the halting problem.
