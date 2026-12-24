# Status, by spec goal

The stage-by-stage record lives in `CONJECTURES.md` (the ledger) and
`LAB_NOTEBOOK.md` (the working notebook). Both are chronological and now run to
several thousand lines, which means neither answers the question "what is
actually settled?" This file does, organised by the four goals of
`docs/superpowers/specs/2026-07-23-s-combinator-research-program-design.md`.

Everything below is machine-checked in Lean 4 with **no dependencies** (no
Mathlib, no Batteries), **no `sorry`**, **no `native_decide`**, and **no
`Classical.choice`**. Axiom footprint is `[propext, Quot.sound]` or less
throughout — `Quot.sound` rides core tactic machinery (`omega`/`simp`), a trail
inherited since Stage 0. As of Stage 76 this claim is **build-enforced**:
`Audit.lean` pins the headline theorems' exact footprints with `#guard_msgs`,
so any drift fails the build.

At time of writing (Stage 226 review): 36 modules, ~1,265 theorems, 437
build-enforced `#guard`s plus 265 `#guard_msgs`-pinned axiom footprints,
~26,200 lines of Lean, zero warnings, 508 commits. The run stands at 108
consecutive autonomous stages (119–226). The week since Stage 208: the
seven walls (five as [propext]-clean theorems — dichotomy, provenance,
speed limit, cargo, suffix); the pass-through word (optimal read);
front death and THE OUROBOROS (grow feeds burn in one 24-leaf term);
the pulse-template method and all three medium metabolisms certified
(periods 7, 12, 16); C8-final closed as a taxonomy of pinned survival
strategies. Open: bounded intermediates (floor ladder 12→44→69→86) and
C10 regrowth (calibrated hard from both sides; the ouroboros grows but
does not count). Since the Stage 170 review the
program delivered: the persistence campaign's full resolution (the
persistent reader, the parking orbit, the fate machine and its universal
certificates); the floor ladder to n=14 (excess 12 → 44 → 69 → 86); the
frame ISA — READ, CALL, COMPILE, FETCH, BRANCH, EXPRESS, WRITE — with
the parity law C9 PROVED for all inputs; the reproduction stack (gene,
dynasty, tape: machines beget machines, words read one symbol per
generation); the counting chain (bounded odometers, axiom-free); and
two calibrated frontier questions — bounded intermediates and C10, the
regrowth question. Since the Stage 130 review the run
continued autonomously through Stage 159 (41 consecutive stages), delivering:
the FRONTIER EQUIVALENCE at all four ladder rungs (decidable ⟺ computably
bounded intermediates, generic engine + kits) with pinned floors and the
forced-march toolkit; the GLIDER (deterministic, normal-form-free, its whole
trajectory certified) and the COUNTER (an eight-leaf machine with fixed
member registers and a √step-height tower — spine-level data, probe-read);
and the FOLD CAMPAIGN: cell synthesis in one fire, the queue cell (C7
registered and refuted inside two stages), the biodegradable architecture
(zero-residue FIFO traversal — machinery built from the self-consuming
combinator), the fuel law and fuel blindness, the generation cycle (a tag
generation IS a `{S,C}` cycle), the attractor, the growth step, the
cell-armed pop (the arm is the program), and the Q-family's complete pinned
dynamics. The campaign's residue is ONE design problem, now named: THE
NONDESTRUCTIVE-READ PROBLEM (C8's kernel) — tag hosting lacks a marker that
survives its own firing; register hosting lacks a test that spares its
operand; both are "read without consuming" against non-erasure's grain.
Every mechanism beneath that problem is a pinned, axiom-free theorem.
Stages 161–164 then took the kernel apart: one-bit machines are generic
(66 pairs at n=8, 986 at n=9 — a single embedded `C ↔ C C` flips counter
↔ glider, but only at build time); the LOCKSTEP LAW (149/149 two-tower
machines at n ≤ 9 share one clock — copies are born equal); and finally
THE REGISTER DEMO (`sc_read_bitC`/`sc_read_bitB`, axiom-free, pinned):
`reg reg S (C C)` with `reg = S bit` — the bit alone selects between two
distinct normal forms, each still CONTAINING its application-ready
register. The nondestructive read EXISTS: read, diverge, survive. And Stage 165
pinned THE LATCH (`scLatch_run_C`/`_B` + the mode pulses, axiom-free):
an eight-leaf machine that STASHES a register copy (fire one), CONSULTS
the working copy (fire ten), and diverges into bit-dependent perpetual
five-beat pulses that carry the stashed register forever — the
Stage-163 paper design found executing in the wild, verified
fire-by-fire. `{S,C}`'s first pinned control primitive: a set-once
latch with a reusable source bit. Stages 166–167 then finished the
primitive set: the CONSULTATION LOOP (`S C C (S S C) scDup` consults its
register TWELVE times in 52 forced fires, register alive throughout —
kernel-certified via march-replay and the structural consultation
detector) and the WRITE (`sc_reg_write`, axiom-free: registers are
minted, not mutated — one S-fire with prefab `S S`). ALL FOUR CONTROL
PRIMITIVES of the nondestructive-read problem now exist as pinned or
build-enforced mechanisms: read, latch, looped read, write. C8's
remaining content is COMPOSITION alone — and Stages 168–171 built its
chassis: word-length registers already implement dec/test/inc (pop =
`scRun_step`, zero-test = marker promotion, inc = the growth step), and
TWO CLOCKS EXIST BY DESIGN (`sc_two_clocks`/`sc_independent_registers`,
axiom-free, pinned: member-held configurations reduce independently —
the lockstep law binds single-spine marches, not architectures, since
reachability quantifies over all schedules). Stage 172 then pinned THE
COUPLED ZERO-TEST (`sc_ztest_zero`/`sc_ztest_nonzero`, axiom-free):
registers as inert words, the branch read off the word's own head shape
— empty-marker versus cell — nondestructively, registers intact in both
distinct outcomes. The composition ledger is COMPLETE AS PARTS: dec
(`scRun_step`), test (the zero-test), inc (the growth step), four
control primitives, independent clocks, the branch. Stage 173 then pinned
TEST-AND-DECREMENT itself (`sc_testdec`, axiom-free): sixteen fires from
the nonzero register to a state carrying the DECREMENTED, RE-GUARDED
register, with marker provenance certified (`S S` dye, machinery-free by
`#guard` — three genuine machines out of 48 naive hits under the
provenance null). The Minsky HALF-STEP is a theorem — and Stage 174
proved IT CYCLES (`sc_testdec_twice`, axiom-free: the same machine takes
the two-cell register through the `#guard`ed intermediate to the doubly-
decremented register, twenty-six fires, marker provenance intact; the
Lean assembled programmatically from the trace). Stage 175 closed the seam
survey: the cycle machine is a BOUNDED COUNTER-READER (registers 0/1/2
reach unique, distinct normal forms — value-dependent halts, closures
complete), and the composition's sole remainder is THE PERSISTENCE
PROBLEM (C8-final): a machine that outlives its own step. The quine, the
constructor gap, and loop persistence were one wall met from three
sides — and Stage 176 breached it for read-only state: THE PERSISTENT
READER (`scReader_period`/`_step`/`_unbounded`, axiom-free, pinned). The
front `S P (C P) (C r)` reproduces itself VERBATIM every seven fires,
emitting one accounted junk block, with its register consulting twice
per period (#guarded: forced march, consultation count, presence); the
period lifts to every generation by congruence. A machine that outlives
its own step, unboundedly, while interacting with its state — found
inside the Stage-166 consultation loop by periodicity analysis. Stages 177–178 gave
the writer its final form: persistence is PARAMETRIC
(`sc_pulse_parametric` — five fires, any cargo, pinned), the reader's
state is its own engine (the consultation fires mint the next front),
and machines write FORWARD-ONLY — junk re-enters the fire zone only by
burning down to it. The writing reader is therefore a GROW/BURN
ALTERNATOR: Stage 116's boustrophedon, once an obstacle description,
returns as the blueprint — grow-phase emits computed junk (the reader's
mechanics), burn-phase re-reads it (the biodegradable machinery), the
carry rides parametric persistence. Every phase-mechanism is pinned; the
alternator is the last composition — and Stage 179 located its final
spec: THE JUNK IS STORAGE. The reader's junk blocks are C-headed
register complexes (pure-C junk is probe-dead: duplication-driven
persistence necessarily copies its engine into its junk) — the reader
appends one stored register per period, a write-only log; the burn
phase is the read head; a FUEL TOWER is the missing trigger that ends
the grow phase and burns the front into its own storage. Reader (176) +
fuel (137) + burn (148): three pinned phenomena, one splice. And Stage
180 solved persistence at the OTHER extreme: THE PARKING ORBIT
(`scOrb`, 21 leaves) is a forced period-5 limit cycle — inescapable,
kernel-checked — whose cargo slot is pure congruence, so any state
rides it verbatim forever at constant size (`sc_park_forever`), and a
9-leaf reader head parks an `S S bit` register on it in sixteen fires
with exactly one consultation, storing THE BIT IN THE PHASE
(`scPark_entry_C/CC`: phase 0 vs phase 4, equal wall-clock). Stage 182
closed the gap between the two persistence solutions with THE FATE
MACHINE (`scFate bit`, 12 leaves): bit `C` drops onto a period-7
bounded cycle that CONSULTS its register once per lap forever (the
duplicating fire re-mints the consumed register copy — regeneration,
pinned; runs of every length via `scFate_runs`), while bit `C C` sends
the SAME machine to a kernel-checked normal form in 36 fires
(`sc_fate`): the register's content decides whether the machine's
future is finite. Stage 183 made the halt half UNIVERSAL via the new
RANKED-CLOSURE certificate (`scRanked_bound` + the emitted 231-state
height-graded space): no schedule exceeds 36 fires — sharp, the
leftmost path reaches it — and every dead end is `scFateNf`
(`sc_fate_universal`), the program's first pinned
termination-of-all-paths result. Stage 184 made termination COMPOSE:
the pair chassis is inert, so member walls ADD (`scPair_bounded`) and
the two-register pair has four pinned futures (`sc_four_fates`: one C
bit = immortal; two CC bits = double normal form behind a sharp 72-fire
wall) — 53,361 virtual states handled by four lemmas, no product
space. Stage 185 pinned the campaign's outer boundary, axiom-free:
BITS ARE SOURCES (`sc_bits_are_sources` — every fire yields a double
application, so nothing ever reduces TO an atom or to `C C`): register
contents are inputs forever, outputs never, and fate in {S,C} is
decided strictly by initial conditions. The constructive complement,
`sc_relay_fates`/`sc_relay_wall`: the assembler `S S C M` houses any
machine with its shadow in one fire, and the housed halt dies behind a
compositional 73-fire wall. Stage 186 sealed the architecture question:
THE CHASSIS ISOLATES (`sc_pair_reachable_iff` — pair reachability is
exactly the product of member reachabilities, an iff; the housed shadow
drifts free, `sc_shadow_drifts`). Composition of certificates: yes.
Communication: never through the holder — only through fires, where the
cell-synthesis line lives — and Stage 188 pinned that channel in use:
METABOLIC ASSEMBLY (`sc_metabolic_assembly`, axiom-free): three dead
cells burn, the freed `S S` minter executes on the freed cargo, and
seven fires produce `S B (S S B)` — the chassis housing the cargo
beside its own minted register. The first producer→consumer handoff. And Stage 189 closed the loop:
scFate is verbatim a POP PRODUCT (head cell `S (S scDup)`, arm cell
`S S b`, cargo cell `C C`), so THE FATE MACHINE ASSEMBLES ITSELF from
three dead cells in six fires (`sc_fate_assembly`, axiom-free), with
the full dead-cells-to-fate pipeline schedule-universal via a second
ranked certificate (237 states, wall 42 = 6 + 36,
`sc_fate_assembly_universal`) and nested housing via
`sc_assembly_line`. Construction chooses fate; computation never does. Stage 190 widened
the switch to a spectrum: THE FRAME TRICHOTOMY (`sc_frame_trichotomy`
— `scFrame r = S (S scDup) r (C C)`, with `scFate b = scFrame (S S b)`
by `rfl`): register `C` halts behind a forced 11-fire universal wall,
`C S` rides a period-8 orbit forever inside nine terms, `S S S` grows
without bound on a period-7 front with exact size law 15 + 5n. HALT,
ORBIT, EXPLODE — one 8-leaf head, futures selected by register shape
(census: 1,168 / 336 / 1,661 over all registers ≤ 6 leaves). And Stage
191 delivered the program's first HOSTED PREDICATE (`sc_parity_hosted`):
the unary numeral `C^k S` in the frame HALTS for even k (11 + 2k fires)
and ORBITS FOREVER for odd k (period 7 + k) — parity decided by
eternity, pinned for k = 0..7, probe-verified to k = 10, and Stage 192
PROVED the all-k law (`sc_frame_parity_law`, conjecture C9 closed in
one stage): the prelude is register-universal (nine fires to the
triple `M M M`, axiom-free), `C` is flip (one constructor per strip),
and the two parametric closes give — for EVERY k — a normal form in
11 + 4j fires when k = 2j, and the N-tower orbit `Φ = M N₁ N₂` of
period 2j + 8 when k = 2j + 1. An infinite input family whose parity
is decided by eternity: the program's first complete hosting theorem.
Stage 193 added the second instruction: THE WRAPPER ISA
(`sc_frame_handoff`, axiom-free) — thirteen fires take the frame on
`W r` to `r X X`: two C's mean CALL, and the register becomes the
program (executing `S` halts, `sc_frame_shield`; executing the
duplicator orbits forever, `sc_wrapper_isa`). Registers are data AND
code — read by strips, called by handoff. Stage 194 completed the
triad: THE OMEGA INSTRUCTION (`sc_frame_omega`, axiom-free) — the
wrapper word `W·C·W` takes the frame to naked self-application `r r r`
in thirty fires, every register; at the duplicator the output is
verbatim the generation-loop seed (`sc_omega_to_loop`: frame → ω → loop
→ eternity, all axiom-free). READ, CALL, COMPILE — and Stage 195
added FETCH (`sc_addressed_fetch`, zero new fires — pure composition):
for register `C^m · p` the frame dispatches by address parity — even
puts the payload in control, odd parks it and runs dead material. The
numeral is an instruction pointer — and Stage 197 delivered SEQUENCING:
THE GENE (`scGene t`, 14 leaves — frame head in one cell, the child's
register in the other). `sc_reproduction`: twenty-nine fires take the
addressed parent to the assembled child `FH t t`, the gene choosing the
child's register; at `t = W` the child is verbatim `scFrame scW`
(`sc_machines_beget`) — MACHINES BEGET MACHINES, riders as stack. And
Stage 198 delivered ITERATION: verbatim quines are impossible (single-
slot genes force register = cargo) but the three-cell gene `scGene2`
gives THE LINEAGE LAW (`sc_lineage`, 21 fires, parametric — parent of
`scGene2 q` begets parent of `q`) and THE DYNASTY (`sc_dynasty`: every
generation-n ancestor reduces to a term carrying the founder in head
position). Machines beget machines to any depth — and Stage 199 added the fork:
THE BRANCH (`sc_branch_even/odd`, zero new fires): payload `C^k y z`
gives control to `y` or `z` by the numeral's parity, and
`sc_conditional_dynasty` splices it into reproduction — the machine
tree forks on a numeral. ISA: READ, CALL, COMPILE, FETCH,
EXPRESS/ASSEMBLE, BRANCH. And Stage 200 BUILT THE TAPE (`sc_tape_run`,
induction over every word and payload): a word over {even, odd} encoded
as nested branch-genes — linear size — is read ONE SYMBOL PER GENERATION
(22 fires each): even symbols beget the next machine (the gene fires
anywhere, `sc_gene_anywhere`, axiom-free), odd symbols park the head
(`sc_tape_stop`), and all-even words deliver the founder machine after
the whole tape is consumed. Stored program, instruction pointer,
fetch-decode-execute, reproduction, halting — all pinned. And Stage 201 found WRITE-BACK: THE SUCCESSOR
(`sc_successor`, axiom-free) — `S_red` with middle argument `C` is the
calculus's only C-chain extender, minting the incremented numeral
beside any continuation (the routed variant delivers it in operator
position, ready to branch). The tape reads, the successor writes, the
gene copies, the branch decides: tag hosting's parts list is complete.
Stage 204 closed the frame's instruction algebra (all thirty
wrapper-words ≤ 4 mapped; two new pinned instructions — the cheap omega
`C·W`, self-application in 17 fires, and the successor call `W·C·W·C`:
`r (C r) (C r)`, the register executed on its own increment).
Stage 202 mapped the integration wall and registered it: C10, THE
ODOMETER QUESTION — self-application (omega) plus the successor does
NOT yield a self-incrementing counter (154k bodies, zero), consistent
with the calculus's conservation laws; hosting so far pre-builds its
recursion (dynasty depth, tape symbols), and whether {S,C} admits any
live self-modifying counter is now the program's sharpest open
question — and Stage 205 calibrated it as hard from BOTH sides:
~245k configurations across five architectures (including the
successor-call route) find no odometer, while the S-farm observation
(S-stock is duplicable, as the persistent reader demonstrates) blocks
every counting-invariant refutation. C10 sits at equilibrium beside
bounded intermediates as the program's twin frontier questions — and
Stage 206 gave it final form: THE COUNTING CHAIN (`sc_bounded_odometer`,
axiom-free) delivers `C^(k+n) S` to any continuation in 2n fires at
three leaves per increment, so counting is FREE in {S,C}; C10 is
exactly the regrowth question — can a machine refuel its own prefab
stock? Stage 209 fixed the search language: odometers are CONTEXT
FAMILIES (the reader's front holds five register copies), and the
corrected family sweep finds zero through seven-leaf contexts (3,337,323
families through eight leaves — the completed sweep — all zero) — while the reader's
consultation does mint `C²r` each period, its unwrapping is
load-bearing for front restoration. Stage 211 opened the invariant
program with THE SPINE DICHOTOMY (`sc_spine_dichotomy`, [propext]):
every step is a MUTATION (one argument steps in place) or a CALL (the
first argument becomes the program) — reduction is a call-stack
discipline whose return stack is the leftmost branch, all five walls
share one explanation, and C10 becomes: can a machine place an
incremented copy of its own address into its own return stack? Stage
212 iterated the dichotomy (`sc_head_provenance`, [propext]): over any
reduction the head either survives or is supplied by a first argument
of a reachable state — no third source of control exists. Provenance
is pinned; C10 is now an address-flow question on supply chains — and
Stage 213 added WALL SIX, the first quantitative one: NUMERALS ARE
SOURCES at every depth (`sc_numerals_are_sources`, no step ever
produces one) and the NUMERAL SPEED LIMIT (`sc_numeral_speed_limit`)
caps address advance at one depth per fire. Any odometer is
fire-paced; C10's endgame is a lap-budget accounting: fires per period
versus mints plus prefab regrowth (analyzed: neither depth-counting
nor atom-counting closes it — a positional invariant is required).
Stage 214 added the dichotomy's positional corollary, THE CARGO LAW
(`sc_cargo_law`, [propext]): the rightmost spine argument survives
every fire — displaced only by a BOTTOM CALL at arity exactly three.
FIFO is the geometry of the spine, and the tag step's architecture is
now forced: burn down, bottom-call the production, rebuild. Stage 215
unified the mint family as THE STAMP (`sc_stamp`/`sc_cell_mint`,
axiom-free): the S-fire's g-seat stamps the x-seat with any prefab —
`C` mints successors, `C C` mints cells. The identity-tag rotation is
three-quarters pinned (read half: the Stage 148 traversal; write half:
the cell mint); what remains is THE WALK that folds stamped cells back
into a word chain — and Stage 216 recorded its resistance: no
parametric walker within nine-leaf heads (a nine-leaf phantom was
caught by the placeholder discipline), and the visible convergence that
THE WALK AND C10'S REGROWTH ARE THE SAME SPECIES OF PROBLEM: progress
through material interleaved with preservation of machinery — the
interleaving the six walls constrain. Stage 217 made it seven: THE
SUFFIX LAW (`sc_suffix_law`, [propext]) — argument suffixes beyond the
call frame survive every step; products never overtake surviving
material. The tag step is forced onto the scBWord chassis and its
remaining freedom is one dimension: the arm supply — which Stage 218
CLOSED with the PASS-THROUGH CELL (`sc_passthrough`, axiom-free):
`C M W · A ⟶ M A W`, the arm conserved, one fire per symbol
(`sc_cword_run` — optimal, versus the old chassis's seven fires and an
arm consumed per symbol), symbols emerging in rotation order. The
identity tag machine lacks exactly one mechanism: the loop closure —
and Stage 219 recorded its resistance (six-leaf repackers are
symbol-dependent phantoms; parametric repacking needs a GROWING
prefab, which fixed shapes cannot supply). Loop closure, the walk, and
C10's regrowth are one problem in three costumes: output-paced
machinery growth — solved in this calculus only by the reader's
growing front. The recorded suspicion: the tag machine is a
reader-variant, not a cycle. Stage 220 certified the suspicion's
foundation: THE BURN (`sc_junk_ignition`/`sc_junk_is_cell`, axiom-free)
— the reader's junk blocks are live pass-through cells that ignite on
each other, re-exposing and CONSULTING their stored registers in four
fires; probe-traced, the stream metabolizes (second-order cells,
reader-like growth). Grow and burn are two behaviors of one junk
medium, and the alternator, the tag loop closure, and C10's regrowth
all now live there: the program's central object is the medium. Stage 221 took its pulse:
the burn is a PERIOD-12 GROWTH WAVE (+67 leaves per period, no verbatim
front — periodic drift, a fourth recurrence kind beyond the toolkit's
verbatim/cyclic/graded three), and pinning it wants C9-style trace
templates. At the 103-stage mark the run stands: seven walls (five as
theorems), the ISA complete, hosting three-quarters built, the floor
ladder at four rungs, C9 proved, C10 hard-open, one medium under it
all. Stage 222 PINNED THE PULSE (`sc_pulse_law`/`sc_burn_wave`): the
burn is the verbatim-periodic family `S · PRE · BLOCK^m · SUF` in
disguise (mid-spine insertion — where the cargo law puts growth), each
phase twelve fires from the next, every phase reachable from three
junk blocks. Periodic drift is now the toolkit's fourth certified
recurrence technology, both alternator phases are pinned processes,
and C8-final reduces to their splice — which Stage 223 delivered in
COEXISTENCE FORM (`sc_alternator_coexist`: writer and burner eternal in
one term, every joint phase reachable) and reduced, for the feeding
form, to a single named mechanism: FRONT DEATH (in-place ignition
impossible; the immortal reader never yields; the mortal candidate is
a third wave). One mechanism between the program and the full
alternator — and Stage 224 pinned it: THE OUROBOROS (`sc_ouroboros`,
eleven fires, axiom-free) — the reader frame over `ρ = S (S S)` writes
its junk block at fire one, the register's consultations route the
block into operator position, and the written storage takes the head
at fire ten and unloads at eleven. Grow FEEDS burn in one 24-leaf
term; the C8 campaign's mechanism ledger is complete, and the lesson
is that grow and burn are one metabolism seen at different moments —
made exact by Stage 225: THE OUROBOROS WAVE (`sc_ouro_eternal`) — the
self-eating front is the pinned period-16 family `C·PRE·BLOCK^m·SUF`,
so it eats and GROWS, forever. The medium's three observed behaviors
(reader wave 7/verbatim, burn pulse 12/drift, ouroboros wave 16/drift)
are all certified processes; the persistence campaign closes as a
taxonomy in which every survival strategy is a theorem. Stage 227's
bestiary (3,238 reader-frame registers: 451 halt / 2,153 grow / 162
cycle) added the medium's most structural fact: COPIES MULTIPLY, DEPTH
NEVER GROWS — no trajectory deepens its numerals, the speed limit's
budget is never spent, and in the one machine family that sustains
eternal computation the counter never ticks. C10's refutation
hypothesis strengthens — and Stage 228 CERTIFIED the stepping stone:
`sc_pulse_numeral_free`/`sc_ouroWave_numeral_free` ([propext]) — both
eternal waves run at numeral depth ZERO at every phase, forever; the
speed limit's budget is never spent. The no-deepening invariant holds
on every pinned eternal machine; C10 is balanced between an
invariant proof over all recurrences and a carrier no probe has found.
Stage 229's axiom-free capstone completed the calibration: THE CARRIER
THEOREM (`sc_orbit_carries_depth`) — the parity orbit at index k holds
numeral depth exactly k, eternally; so carrying is free at every level,
the waves carry zero, numerals cannot power eternity (flips have no
engine), and deepening has never been observed anywhere. The medium
chapter closes with the program's two frontiers — bounded
intermediates and the deepening question — each one sentence long.
Stage 230 made the second frontier a Lean proposition (`scDeepening`:
one term, every depth), with the swapped quantifier form proved
(`sc_depth_breadth` — breadth is free via the counting chain) and the
strong form priced (`sc_depth_cost` — n fires minimum): C10 is exactly
a quantifier swap the calculus has never performed. Stage 231 found
the medium's tape: junk streams READ IN ORDER (27/231 register pairs
order-sensitive; pinned at the atoms — one order dies in nineteen
fires, `sc_order_halts`, the other ignites an eternal wave). The
medium is a tape written by machines and read by its own combustion. Behind the
alternator stand tag/Minsky hosting,
undecidability, and the frontier equivalence's negative resolution. Since the Stage 114 review, one autonomous run
(Stages 119–129) delivered two threads: the DECIDABILITY KIT for `{S,C}`
(confluence and unique normal forms transported from the SK Takahashi
template; normal forms characterized; bounded reachability DECIDABLE with a
verified successor function; exact C-fragment conservation; the two-sided
speed limit) and the MEMBER CALCULUS made machine-checked theory
(`SCMembers.lean`: the member-action characterization, count monotonicity and
the squeeze, the crossing configuration, the last-variable invariant, the
funnel, stuckness-is-forever) — culminating in **`scv_no_pair`** (Stage 129):
ARRIVAL-ORDER PAIRING IS IMPOSSIBLE IN `{S,C}`, closing a conjecture open
since Stage 103 and turning its census bound into a theorem at every machine
size. That is the program's first standing conjecture closed from the hosting
thread's negative side, and it hardens the interrogation wall: `{S,C}` hosts
data, branching, and self-regenerating traversal, but no machine can
reorder-and-apply its arguments selector-style. Earlier milestones (Stage 114
review and before): the acyclicity ladder complete with the h-/w-cycle
classification, the hosting stack through `tailInSC` and the one-tag-step
(axiom-free throughout).

---

## Goal 1 — a self-contained formalization deep enough to state the prize question precisely

**Status: DONE.**

| Result | Theorem | Where |
|---|---|---|
| SK reduction is confluent, with unique normal forms | `confluence`, `nf_unique` | `Confluence.lean` |
| `normalize` certified on both ends | `normalize_sound`, `normalize_normal` | `Census/Eval.lean` |
| K-freeness closed under reduction; no erasure | `KFree.of_step`, `leafCount_le_of_steps` | `SFragment.lean` |
| K-free normal forms are exactly the spine-≤2 shapes | `SNF_iff` | `SFragment.lean` |
| {S,K} combinatory completeness | `combinatory_completeness` | `Bracket.lean` |
| ...restated in the same language as the refutations | `combinatory_completeness_RS` | `Universality/Calibration.lean` |
| Abstract rewriting systems, with SK / pure S / tag instances | `RS`, `RS.SK`, `RS.PureS`, `RS.Tag` | `RS.lean` |

The prize question is stated precisely as a property of a pinned encoding class
over abstract rewriting systems — see Goal 2.

---

## Goal 2 — a machine-checked taxonomy of universality definitions

**Status: DONE — taxonomy built, calibrated in both directions, and the open
item CLOSED (Stages 75–79): a genuine tag system is hosted by a machine-checked
`Simulation`, generalised to EVERY finite-alphabet 2-tag system. See "the open
item" below for the route. And the PURE-S ROW IS CLOSED (Stage 411,
`Universality/PureSVerdict.lean`, `docs/pure-s-verdict.md`): `Simulation.decideSourceReach`
makes any `Simulation` into pure S an executable decider for its source's
reachability, `finTagHaltingDecider` makes one for a tag system's halting, so no
computable `Simulation` of a universal reference into pure S exists; `UniversalNorm.toReach`
/ `UniversalConv.toReach` take the other two cells down with it; `normTransfer`
refutes bare normalization encoders given Waldmann 2000; `convTransfer` ties bare
convertibility encoders to the word problem for S (RTA #97, open).**

Three observation modes, all quantifying over a pinned encoding class:
`UniversalReach` / `UniversalNorm` / `UniversalConv` (`Universality/Defs.lean`).

**The encoding classes, and why there are two.** Negative claims strengthen as
the class grows; positive claims strengthen as it shrinks. So refutations are
stated for the weaker `PathEncoding` (injective + path-preserving, nothing else)
and certifications for the stronger `Simulation` (adds a decoder and backward
reflection). `Simulation.toPathEncoding` gives the inclusion;
`pathEncoding_strictly_weaker` proves it is proper, so the direction is
substantive rather than bookkeeping.

| Result | Theorem |
|---|---|
| One refutation mechanism for all acyclic hosts | `PathEncoding.refute_of_acyclic` |
| ...from a strictly-growing measure | `RS.Acyclic.of_strict_measure` |
| pure S cannot host SK | `no_pathEncoding_SK_pureS` |
| first-order ι cannot host SK | `no_pathEncoding_SK_iota` |
| **no one-combinator one-rule system of any arity can (C4)** | `no_pathEncoding_SK_poly` |
| `bwd` from a stuttering abstraction (adequacy) | `RS.bwd_of_abstraction`, `Simulation.ofAbstraction` |
| a `Simulation` whose source is known-universal | `universalReach_extend` |
| **a `Simulation` of a genuine multi-step machine INSIDE SK** | `countdownInSK` |
| **a `Simulation` of a genuine TAG SYSTEM inside SK — the open item, closed** | `tagABInSK`, `universalReach_tagAB_SK` |
| **...generalised: EVERY finite-alphabet 2-tag system is hosted** | `tagTInSK`, `finTagInSK`, `universalReach_finTag` |
| **any Simulation into pure S decides its source's reachability (Stage 411)** | `RS.PureS.stepsDecidable`, `Simulation.decideSourceReach` |
| **...and a tag system's halting — so pure S hosts no universal computer** | `RS.Tag.normalizes_iff`, `tagHaltingDecider`, `finTagHaltingDecider` |
| Norm and Conv cells contain the Reach cell | `UniversalNorm.toReach`, `UniversalConv.toReach` |
| Norm / Conv transfers with the host decider as explicit hypothesis (Waldmann; RTA #97) | `normTransfer`, `convTransfer` |

**Negative controls** — what the definitions would collapse to if loosened:
`bareEncNorm_trivial` (an oracle encoder witnesses unpinned normalization-based
universality for *any* source) and `universalReach_self` / `universalNorm_self` /
`universalConv_self` (all three modes are trivially true on the diagonal, so a
ledger cell carries information only when reference ≠ host).

**Adequacy — the blocker, now cleared (Stages 45–48).** `bwd` was the risky
piece from Stage 8. Stage 10 found the failure (duplicated arguments drift),
Stage 13 refuted the first two fixes (constrain the encoding: impossible, since
transient duplicates are unavoidable; abstract up to joinability: too coarse,
`joinable_abs_not_functional`), Stage 45 found the third — read a term's
**K-normal form**, so doomed subterms and any drift inside them are invisible —
Stage 46 made that denote (`knf_unique`, `IsKNF.of_kstep`), and Stages 47–48
proved the S-step half via a commutation square (`sk_square`, `itower_sStep`).
The result is `countdownInSK`, a `Simulation` into `RS.SK` with a genuinely
multi-step encoding rather than an inclusion.

Stages 49–58 then produced a **second, independent** adequacy proof for the
same machine (`countdownInSK'`), via the *trajectory relation* rather than
K-normal forms, sharing nothing with the first but the encoding. Getting there
lifted four inherited pure-S restrictions from Goal 3's decidability layer
(`enumAt`, `smallTerms`, `deficit`, `boundedClosure_isSome`) and produced
`reachableWithin_correct` — **bounded-region reachability is decidable for full
SK** — plus `RS.bwd_of_abstraction_path`, which lets an abstraction advance by a
source *path* rather than a single step.

Its limit, stated plainly: the countdown is **not** universal, so this
discharges the *mechanism* criterion (a) was blocked on, not criterion (a).

**The tag-step driver — spec piece (v) — now exists and its forward half is
proved (Stages 59–64).** `STEPc` computes one step of a genuine two-symbol
m = 2 tag system (`a ↦ [b]`, `b ↦ [a,b]`) literally on fold-encoded words
(`STEPc_mkWord`), and `tagAB_fwd` gives `fwd` end to end: every source step is
simulated by actual SK reduction on the encoded word, via Stage 61's
fixpoint-free driver.

**Stage 65: the decoder is done (`decTag_encTag`), and the tag system
PATH-ENCODES into SK, machine-checked (`tagABPathEncoding`)** — the weaker
certificate class, but the one every refutation here is stated over, now
inhabited by a genuine dispatch machine. For the full `Simulation`, `bwd`
remains — and Stage 65 proved it is **false for the current encoding**
(`tagAB_bwd_false`): the tag step is partial, the compiled step function is
total, so the host keeps computing where the source has halted
(`encTag [b] ⟶* encTag [a,b]` with `[b]` a tag normal form). The driver needs
a length guard (Stage 66 design item). Both of the countdown's adequacy
templates are also provably inapplicable, for reasons that survive the guard:
the trajectory relation assumes a loop-free source and `tagAB` has a fixed
point (`onSegment_habs_fails_of_selfLoop`); the K-normal-form abstraction
demands intermediates that K-normalise to encodings, and the driver's first
self-application step already violates that (`tagDriver_knf_hstep_fails`).
A third abstraction, plus a characterisation of the guarded driver's
reachable set, is the remaining research obligation.

**Stage 66: the guarded driver is built and proved** (`STEPg`, 936 leaves):
stuck words are literally fixed (`STEPg_stuck`), `fwd` re-proved with the
Stage 64 lemmas untouched (`tagABg_fwd`), decoder and `PathEncoding`
retargeted (`tagABgPathEncoding`), and Stage 65's falsifier repaired
(`encTagG_stuck_returns`). `bwd` is now open rather than false; the
reachable-set characterisation is the whole of the remaining distance.

**Stages 67–68: the rigidity audit and the clean rebuild.** Shipped code was
NOT normal (Stage 11's `normalForm_bracket` does not cover `bracketOpt` over
bodies embedding applied constants); the audit accounted for every live
position and the rebuild (`TAILZn`/`TAILn`/`HASTWOn`/`STEPgn`, 870 leaves —
smaller than before) removed all non-word redexes, build-enforced. The final
encoding is `encTagN` / `tagABnPathEncoding`. Code drift now equals data
drift: ONE species, the reducts of `mkWord w`. That word-drift family, the
machine phases composed over it, and the third abstraction are what remain
for `bwd`.

**Stage 69: the word-drift family is DONE, by behaviour rather than
enumeration.** Every word reaches a canonical normal form
(`wordNF`/`mkWord_to_wordNF`), and every drifted copy still reaches it
(`mkWord_drift_complete` — confluence joins, normality pins), so drift can
always be completed and never conflates words (`mkWord_drift_functional`).
What remains for `bwd`: injectivity of `wordNF` (syntactic), and the phase
layer — where the checkpoints are not normal, so completion must come from
the driver's structure instead of `nf_unique`.

**Stages 70–73: the identity layer is done and the route is forced.**
Injectivity (`encWord_drift_pins`, Stage 70); drift-input step-correctness
with literal outputs — the fold restores literalness (`STEPgn_drift`,
`encTagN_drift_fwd`, Stage 71); the corrected frame — completion cannot see
order, so `bwd` needs a per-step tracking relation (Stage 72); and the
landscape closed by two more machine-checked refutations (Stage 73):
segment relations are inherently second proofs (`segRel_habs_iff`), and the
driver's region is UNBOUNDED (`driver_region_unbounded` — the shell
pre-unfolds future cycles, `selfRep_nests`), killing bounded-region
decidability. Four mechanisms refuted in total; the one remaining route is
a per-step tracking abstraction over the interior factorization: an
inductive family of shell contexts (closed under nesting) over data holes
(handled by the Stage 69–71 suite).

**Stage 74: the interior factorization EXISTS** (`DriverShell.lean`): a
12-kind inductive family, generic in the step function, proved closed under
reduction (`Sh.closed`), with `driver_interior_invariant` instantiating it
for the tag driver — every reduct of `encTagN w` is shell machinery over
data holes. The data layer is abstract behind two Step-closed predicates;
instantiating it, then reading the tracking abstraction off the factored
shape, is what remains for `bwd`.

**Calibration criteria, from the spec.** (b) discharged in Stage 3. (c)
discharged by the definitions ledger plus the `PathEncoding` scoping. (a) — see
Stage 16 in the ledger — is **unsatisfiable as written**, because its
"including one-combinator bases" clause is refuted in first-order scope by C4;
in its satisfiable restatement (certify at least one known-universal system via
a `Simulation` inhabitant) it is **discharged**.

---

## RTA #97 — the word problem for S (Stages 413–)

**Status: OPEN, reframed.** `docs/rta97-notes.md`. Waldmann (1998) proved CL(S) top-terminating, so every S-term
has a unique infinitary normal form `INF`; for a head-divergent term it is an infinite left spine of permanent
arguments (its head-sequence spine length tends to infinity — the "root-active" class of Stage 412 was an artifact of
the finite notion). `t ~ u ⟹ INF t = INF u` is immediate; its finite kernel, the peeling lemma
`joinable_app_iff_of_noHnf` (`Universality/InfSpine.lean`), is machine-checked. The open content was **C30:
`INF t = INF u ⟹ t ~ u`** (refuted modulo a paper INF link in Stage 446, notes §39); with decidable head normalization (Waldmann WST 1999) it yields a decision procedure.
Evidence (exhaustive, corrected after a stack-orientation bug; "divergent" is the 3,000-step / 400-leaf heuristic,
which misfiles 51 normalizing terms among 37,968 through 12 leaves): every INF-equal pair of divergent S-terms with ≤ 11
leaves is joinable (51,806 pairs over all terms through 12 leaves and 154,420 pairs at exactly 13 leaves; zero
open), the 222,184 search-refuted pairs all have distinct INFs (checked pair by pair) (corrected Stage 451: 17 pairs
≤ 12 that the lazy INF comparison had called separated are convertible, so 51,823 known INF-equal (convertible) pairs ≤ 12 — the other 14,026 differ in INF only by the screened comparison;
the comparison's "differs" was unsound — an item-count timing artefact — so the INF checks are only screened, and at
13 leaves the lazy separations, the INF half of the refuted pairs and "zero open" are unverified; notes §44), and INF-equal head-divergent terms ≤ 10 leaves literally merge within
five head steps. The evidence is consistent with C30 but does not establish it: small terms cannot hold two
different engines, and a Y/Θ-type failure would need engine-sized pairs. A proof needs a measure that the INF
descent decreases; none is known here. Stage 415: this is the refinement of Question 31 of Barendregt–Endrullis–
Klop–Waldmann's *Dance of the Starlings* (2017); their Böhm-tree version has a negative answer at 9 leaves
(`X S` vs `X (S S)` for the 8-leaf no-hnf `X = S (S S S) S (S S S)`), so Böhm trees cannot decide S-convertibility. Stage 416: the λ-style recurrence mechanism for a counterexample (engine `E_k ~ E_j`) is machine-checked to force
a self-prefixing engine `X ~ X a⃗`, hence a periodic permanent stream and a reduct-spiral (`Universality/SelfPrefix.lean`);
neither occurs at the sizes searched (no reduct-spiral ≤ 13 leaves at bound +16 or ≤ 12 at +24; no lazy-periodic stream
among the 4,092 (corrected Stage 451; earlier text said 4,984, counting the ≤ 10 row twice) no-hnf terms ≤ 11
leaves; 136 coarse-candidate terms, earlier given as 160 by the same double count). Waldmann's no-spiral theorem (*Dance of the Starlings* Thm 14) closes the
literal case `t ⟶⁺ C[t]`; the convertibility-level version is C31. Theorem A (paper-level modulo Waldmann): no S-term has infinitary normal form `n^ω`. Stage 417: **Theorem B** (paper-level modulo Waldmann; kernel `Universality/ItemGrowth.lean`, `RootChain.operator_bound`): the permanent items of every head-divergent S-term are unbounded in size — so no S-term has an infinitary normal form with bounded finite spine items, periodic or not; the slowest-growing streams at 11 leaves are sawtooth countdowns that refill higher each cycle. Stage 418: the inductive heart "bounded items ⟹ bounded engines" is machine-checked as `IsStream.engine_bound`; the sawtooth items are numeral towers stripped one layer per item (square-root growth). Stage 419: Theorem B is machine-checked end to end modulo Theorem 14 (`IsStream.items_unbounded`, with Waldmann's no-spiral theorem as an explicit hypothesis); the sawtooth towers are themselves divergent. Stage 420: **Theorem C** (machine-checked, `IsStream.periodic_of_recurrence`): an engine recurrence `E_0 ~ E_m` makes the whole stream periodic up to convertibility (`c_i ~ c_{i+m}`), so the Y/Θ mechanism needs a convertibility-periodic stream with a non-normalizing item in every period (Stage 421: the latter is machine-checked too, `IsStream.recurrence_needs_divergent_item`). Stage 422: at 12 leaves, 29 lazy-periodic survivors; 25 refuted as recurrences by Theorem C (items separate by node 8,504); 4 period-4 terms separate across every size jump (nodes 24,496 and 272,902), the 40 over-budget terms fall to normal-form inequality and adjacent separation: the 12-leaf row closes with no engine recurrence (Stage 423). Stage 425: the 13-leaf row (65,794 no-hnf terms; 117 lazy-periodic survivors, 151 over budget) closes the same way — the 15 deep survivors are five streams, three of them the 12-leaf streams re-wrapped with identical separation depths, and all 151 over-budget terms fail Theorem C; the one new period-3 stream separates across its second jump at node 741,223, as the ×11 law predicts. Stage 426: the descent itself is machine-checked relative to an hnf oracle and top termination (`Universality/Descent.lean`, `exists_stream`): every K-free head-divergent term is the engine of a permanent stream with head-divergent engines, so Theorems B and C (`items_unbounded_of_noHnf`, `item_periodic_of_noHnf`) hold for terms, not only for streams given as data; no choice axiom. Stage 427: the 14-leaf row (251,409 no-hnf; 522 survivors, 575 over budget) closes the same way except for one new period-5 stream, `S (S (S S) (S S)) (S S S) (S (S S) (S S))`, whose companion pairs agree to 4M lazy nodes but whose lead refill pairs separate at nodes 1,729 and 18,351: the 14-leaf row is closed with no engine recurrence. Stage 428: the 15-leaf row (950,245 no-hnf; 2,099 survivors, 2,158 over budget; 224 open sawtooths including new period-2 and period-8 countdowns) closes the same way once every block position is compared (the fastest-separating position is stream-specific; fastest pair per term ≤ 67,238 nodes): no engine recurrence through 15 leaves; C30 and C31 open. Stage 429/430: the 16-leaf census (983,082 s; 3,574,352 no-hnf, 8,295 survivors, 7,994 over budget) is the LAST row — its pipeline runs on lefford — because Stage 430 showed the sawtooth count (a tower's height) is the number of permanent items of a sub-descent, invisible to the 12-item lazy window every row used (countdown pairs agree to 4M nodes; a 40-item window separates them at ≈ 2,900 nodes), and because no census can refute a recurrence starting inside a late countdown. Next: Theorem S, a machine-checked non-periodicity theorem for the 11-leaf sawtooth at every start and period (design `docs/superpowers/specs/2026-12-01-sawtooth-theorem-design.md`). Stage 431: **Theorem S** is machine-checked (`sawtooth_nonperiodic`, corollary `sawtooth_no_recurrence`, `Universality/Sawtooth.lean`, `[propext, Quot.sound]`, no hypotheses): the stream of the 11-leaf sawtooth is non-periodic up to convertibility from every start and for every period, and its engines never recur — through the repo's first concrete head-divergence proofs, by head normalisation (`headSteps_of_hnf`, Takahashi's parallel-reduction route, `Universality/HeadNorm.lean`); the separating observation is a counter read off the infinitary normal form at depth two, the phase of the engine replay inside each item (`sawItem_not_joinable`), and by canonicity (`saw_items_canonical`) it holds for every head-divergent decomposition of the term (notes §24). C30 and C31 remain open in general; the 2-leaf-layer sawtooths (the 14-leaf period-5 companion) are the next case. Stage 429 (closure, 2026-12-02): the 16-leaf row is CLOSED with no engine recurrence — all 7,994 over-budget terms refuted for periods 1–8, 7,501 of 8,295 survivors separate at 10,000, and all 794 open sawtooths have a separating pair (5,948 pairs at 400,000 nodes; fastest pair median 24,496, max 273,155; one hold-out, a 2-leaf-layer sawtooth, separates only at node 609,297 with budget 4,000,000, under either window). The row programme ends here (notes §25); the recurrence route is exhausted through 16 leaves. Stage 433: **Theorem S′** is machine-checked (`saw2_no_recurrence`, `saw2_nonperiodic`, `Universality/Sawtooth2.lean`, `[propext, Quot.sound]`), generic in the trailing argument `y` of the 2-leaf-layer engine `F(j, b, y) = T'_j c (T'_{b+1} c) y` under two hypotheses on `y` (a round property and a slot mismatch): the engine never recurs and the stream is not eventually periodic, from every start and for every period; the counter is read as the phase of the reset, a tower mismatch `b` vs `b+1` that descends `b` `W`-storeys to a shift of the item stream by `q − 2` (the ×11 law of the lazy BFS, explained). Both terms that resisted the censuses — the 16-leaf hold-out and the 14-leaf period-5 companion — are instances (notes §26); each other fixed-`y` sawtooth of the Stage 432 classification WOULD follow from the generic theorem once its `sH` slot (`Layer2Round.hslot`), its `Layer2Slots` peel (which may fail for some `y`) and its own prefix lemma (`T ⟶h* apps (saw2E y s₀) pre`) are proved, except the `q = 2` class (4 terms) (4 lines; 3 distinct terms — see Stage 434); the 919 nested terms (line count; no nested class exists — see Stage 434), the period-8 outlier, C30 and C31 remain open. Stage 434: **symbolic certificates** — a six-rule mismatch-certificate checker over symbolic terms with holes, proved sound (`checkCert_sound`, `Universality/Certificates.lean`, `[propext, Quot.sound]`), discharges `Layer2Round` and `Layer2Slots` by `decide` for 39 of the 40 distinct trailing arguments (`Universality/Sawtooth2Y.lean`), and 791 of the 794 distinct open sawtooths of rows 12–16 are machine-checked instances of Theorem S′ with verified prefixes (`rows12_16_no_recurrence`, `Universality/Sawtooth2Terms.lean`; notes §27). ERRATUM: the 1,101 of Stages 432–433 counted lines (the `stage422_deep_n.out` files are cumulative), there is no "nested" class (fixed-`y` instances the classifier missed) and the period-8 outlier is an ordinary `q = 8` instance; open: the `q = 2` family (3 terms), 3-leaf-layer engines (not attempted), C30 and C31 in general. Next-stage queue (2026-12-03): (A) primary — the general question, whether every sawtooth engine at any size admits a slot-mismatch certificate (one theorem about the symbolic engine replacing the census; brainstorm first); (B) fallback — the `q = 2` family's own reading (notes §27 "Next stages"). Stage 435: **Theorem S″** — Theorem S′ holds for `q ≥ 2` under the single base-case hypothesis `Layer2Slots.wbase` (the only place the old slot mismatch and `q ≥ 3` were used), certified either by one slot certificate at distance `q − 2` (`Layer2Slots.ofShiftCert`) or directly (`Layer2Slots.ofWCert`, the `q = 2` family's reading, depth 5), so all 794 distinct open sawtooths of rows 12–16 are machine-checked non-recurrent (`rows12_16_no_recurrence`, `allTerms_length = 794`; notes §28); through 12 leaves 32,300 of the 33,101 round-property `y` are covered (97.6 %), the 801 others meet symbolically divergent sub-engines, the naive rules (i)/(ii) are unsound, and the queue is (A1) R2 + a layered shift (sound, to 98.3 %), (A2) a survey and `NoHnf` theory of the divergent sub-engines; C30 and C31 remain open. Stage 436: **`ShiftAt`** — the engine shift property `ShiftAt y d` is closed under `d + q` and `q − d` (R2) and gives the W-reading's base case at `d = q − 2`; the certificate checker gains the rule `engShift` (engine spines whose argument-count gap has a proved residue mod `q`) and layered certificates (`Layer2Slots.ofLayers` for `q ≥ 3`, `Layer2Slots.ofWLayers` for any `q`), all `[propext, Quot.sound]` (notes §29), lifting the `y`-census through 12 leaves to 32,534 of 33,101 (98.3 %; +69 layered, +165 `q = 2`), with no change to rows 12–16; the 567 left meet divergent sub-engines, and the queue is (A2) only; C30 and C31 remain open. Stage 437: **head-cycle template certificates** — a generic, decidable `NoHnf` rule: a finite set of templates (S-headed cores with shape holes and tower holes `f^κ b`, `κ ≥ 2`) closed under symbolic head reduction, checked with one `cases κ` per tower at the head and a strict matcher (every hole bound once; the scratch spike's loose matcher was unsound for nested towers), proved sound by `NoHnf.of_headCycle` (`checkTemplates_sound`, `Universality/Templates.lean`); wired into the certificate language as the kind `ediv` with the rules `ehnfVsDiv` / `epeel` and a per-rule unfold guard (`Universality/Certificates.lean`), four `q = 2` trailing arguments checked by `decide` (`Universality/Sawtooth2Templates.lean`; `yT03S` carries the heaviest witness of the re-measurement, |Ts| 4, N 46, n₀ 105, as a `decide`-feasibility spot-check), all `[propext, Quot.sound]` (notes §30); by the Python twin (re-checked by the twin only, not by Lean) 332 of the 567 `y` are certified (identical to the spike), lifting the `y`-census through 12 leaves to 32,866 of 33,101 (99.29 %; +332 template-witnessed) — of the 332 only the four emitted `y` are kernel-checked, and `decide` feasibility for witnesses with n₀ up to 247 or N up to 62 is untested — with no change to rows 12–16; the 235 left meet non-settling sub-engines ("towers of towers") or linked tower heights, and the queue is (A3) "towers of towers"; C30 and C31 remain open. Stage 438: **offset-shared tower holes** — linked tower heights (towers over one (layer, base) at heights `κ + c` for a shared `κ`) are the pattern `f^c t` with one repeated hole `t`, which the Stage 437 language and its soundness proof already cover (no Lean theory change); the Python extractor gains a `share` mode, the twin's minimiser an `N` fix, the template cap 80 → 120; the 11 class-E `y` of the 235 are kernel-checked by `decide` (`yS00S`–`yS10S`, `Universality/Sawtooth2Shared.lean`, `[propext, Quot.sound]`; heaviest witness `|Ts|` 3, `N` 78, `n₀` 79; notes §31) — sharing certifies 7 of them, the cap raise the 4 `q = 4` ones — and by the Python twin only the `y`-census through 12 leaves reaches 32,877 of 33,101 (99.32 %; 224 left), with no change to rows 12–16; the (A3) reconnaissance (`docs/rta97-a3-recon-2026-12-03.md`) refutes "towers of towers" as stated, and the queue is rank 2 (shift theory for Z- vs Z′-headed engine pairs on the `q = 2` direct route, ≤ 23 `y`) and rank 3 (duplicating-context towers with parameter-shared heights and an order link, ≤ 201 `y`, 0 closed by the prototypes); C30 and C31 remain open. Stage 439: **the closed W-base route** — Stage 438's rank 2 was misdiagnosed: the 23 class-W + N `y` fail not for want of a shift fact (their failing Z/Z′ engine pairs have residue 0 mod `q`, which no sound `ShiftAt` fact or atom rule can refute) but because the direct route states its pair with a height-generic W-atom, whose succ alternative `ofWCert` never needs; stating `W(1, y, Z')` as the closed term `wbaseRight1 ysym := S S c ysym (var 1)` (`wbaseRight1_subst`, `Layer2Slots.ofWCertClosed`, `ofWCertClosedD`, `Universality/Certificates.lean`; no checker change) closes it, four `y` are kernel-checked by `decide` (`yC00S`–`yC03S`, `Universality/Sawtooth2Closed.lean`, incl. a no-witness `y` and two `q = 5` `y`), all `[propext, Quot.sound]` (notes §32); by the Python twin only the 224 re-run certifies 41 (all 23 of class W + N, 14 of M, 4 of X; `q` 2 / 4 / 5: 27 / 3 / 11) and the `y`-census through 12 leaves reaches 32,918 of 33,101 (99.45 %; 183 left: `q = 2` 134, `q = 3` 46, `q = 4` 2, `q = 5` 1, every one with a non-regular sub-engine), with no change to rows 12–16; the queue is rank 3 only (duplicating-context towers, ≤ 183 `y`; do not start before a prototype closes one non-regular sub-engine); C30 and C31 remain open. Stage 440: **context towers** — the (A3) rank-3 design (parameter valuations, simultaneous split, order link `k ≤ b`) was superseded by the (C3) spike's finding that the obstruction was rotated contexts chosen by the extractor, not an order link; the Stage 437 template language with the layer `app f □` generalised to a duplicating context `C` (any number of `□`, one independent height per hole, the same single-hole split, `□` bound per layer and never in a binding) is proved sound (`checkTemplatesC_sound`, `Universality/TemplatesCtx.lean`), carried into the certificate language by `EWitness := plain | ctx` (`eKind_sound` by cases; the earlier instance files unchanged but for one ascribed mutant), and four `y` with context witnesses are kernel-checked by `decide` (`yX00S`–`yX03S`, `Universality/Sawtooth2Ctx.lean`), all `[propext, Quot.sound]` (notes §33); by the Python twin only, with a rotation canonicalisation in the extractor, the 183 re-run certifies 168 and the `y`-census through 12 leaves reaches 33,086 of 33,101 (99.95 %; 15 left: 12 tree-exponential skeletons, a wall for tree-shaped `STerm`, and 3 others), with no change to rows 12–16; the heaviest instance (`decide` 19.5 s, 4.69 GB standalone) was not committed for build memory (8.72 GB), and the queue is DAG-shaped symbolic terms and per-witness-once `decide`; C30 and C31 remain open. Stage 441: **engine unfolding** — the (D4)/(E5) verdict (engine-stream types separate 99.40 % of the `y` and all 15 open ones; build them as a certificate rule, not as kernel type streams) is realised as `checkCertE`, the certificate checker over an extensible admissible valuation: atoms are read through a growing table of kinds (engine `saw2F j b y`, `b ≥ 1`, or W-term over an engine atom), the new rules `unfoldEL`/`unfoldER` unfold an engine by the round (`saw2F_round_any`, fresh atoms appended), W-atoms unfold by `saw2W_succ`/`saw2W_zero` with every alternative refuted, and `checkCertE_sound` (≈ 670 lines; strong induction on certificate size with table and valuation inside) gives `Layer2Slots.ofCertE`/`ofCertED` for the closed W-base pair under `[.eng, .eng]`, all `[propext, Quot.sound]`, the earlier instance files unchanged (notes §34); the 15 `y` no earlier route reached are kernel-checked by `decide` with witness-free certificates (`yU00S`–`yU14S`, `Universality/Sawtooth2Unfold.lean`; `q = 3` depth 10, `q = 2` depth 3–4), so 38 `y` are kernel-checked since Stage 437; by the Python twin only the `y`-census through 12 leaves reaches 33,101 of 33,101 (100 %) and certificates without any template witness cover 32,913 (99.43 %; 188 left, reachable only through template witnesses for closed divergent sub-engines), with no change to rows 12–16; there is no uniform theorem (the residual's separation lives in the sub-engine zoo), and the queue is `Layer2Slots.of_conv` with a census by conversion class, `EWitness.pre`, and 13 leaves on lefford; C30 and C31 remain open. Stage 442: **twins** — the first machine-checked content about pairs of distinct terms on the C30 side (twins): distinct S normal forms that behave identically once applied (`y₁ a ~ y₂ a` for every `a`), the only known source of C30-relevant pairs; through 12 leaves exactly one pair exists among the `S a b` normal forms whose `y v` normalises (Stage 451: may undercount; rests on `lazy_compare`; notes §44 (5)) (F6/G7, scratch; the non-normalising candidates were all separated at ≤ 9 lazy nodes, with 255 terms undetermined at the node cap, 11 of them at 12 leaves): P1 = `S (S (S S) S) (S S S)` / `S (S S (S S S)) (S (S S S) S)`. P1 is in Lean (`Universality/Twins.lean`): `twin_app_joinable` (both reduce to `twinN a` by explicit derivations generic in `a`; no axioms), `twin_ne` (the bare twins are not convertible; `[propext, Quot.sound]`) and the certificate theorem `twin_fill_joinable` (`[propext]`: a context whose holes are all applied gives convertible fillings — branch (a) of C32 for syntactic applied-hole contexts only), with the P2–P4 analogues proved but unpinned; **C32 (twin rigidity / exposure lemma)** is registered as a conjecture (an unapplied twin in a head-divergent context is exposed at a finite INF depth as E0/E1/E2, else the context is Y-certified; it would kill the twin route to a C30 counterexample, and is not C30) on Python-only scratch evidence from the (G7) spike: 9 twin classes ≤ 14 leaves, 1,580 engine and 21,518 small contexts, 12,806 exposures (12,794 verified on real terms), no deeply agreeing non-joining pair, 68 + 1 undetermined, and a sawtooth exposure-depth law `b + 3 + [j = 0]` (P1, P3; `b + 4 + [j = 0]` for P2, P4) unbounded across the family (notes §35, with the open content of RTA #97 restated in one page); the queue is the INF-screened deep reduct-spiral search for C31, optionally Stage 443 `saw2F_twin_sep`, and the exposure lemma's residual-tracking infrastructure, with the Stage 441 engineering queue explicitly deprioritised; RTA #97, C30, C31 and C32 remain open. Stage 443: **twin separation** — `saw2F_twin_sep` (`Universality/TwinSep.lean`, `[propext, Quot.sound]`): for ALL `j`, `b` the 2-leaf-layer sawtooth engines `F(j, b, twin₁)` and `F(j, b, twin₂)` on the P1 twins are not convertible, by a finite peel chain (reset when `j = 0`, one round, a W-countdown of `b + [j = 0]` peels proved by induction (`saw2W_twin_sep`), the W-base, and an exposure (`expose_not_joinable`) through a Stage 437 template witness for the head-divergent item `twinᵢ (S S twinᵢ) Z` — not the direct head reduction the design assumed — to the distinct normal forms `S (S S twinᵢ) (S (S S twinᵢ))`) of `b + 3 + [j = 0]` peels, the family's INF agreement depth (G7, scratch), unbounded: the first machine-checked separation of a family whose INF-agreement depth grows without bound (G7 scratch law `b + 3 + [j = 0]`, measured to `b ≤ 6`; the kernel theorem is non-convertibility only), a C30 instance family — non-convertible pairs whose INFs agree to arbitrary depth (scratch) — (not C30; for this family only it realises branch (b) of C32, which is unchanged) (notes §36); the (H8) search adds C31 evidence (Python-only scratch): 222,980,814 (subterm, reduct) pairs from all 4,092 head-divergent terms ≤ 11 leaves and 3,183 sampled at 12, 400 head steps each, screened by sound INF-type filters (modulo the 600-step divergence test), 0 survive depth 6, 0 joins, so no reduct within 400 head steps has a spine prefix convertible with its term, with no size bound (the old census: literal, size-bounded); the queue is C32's needs (residual tracking, the "held forever" idea), the `round:Whead` / `slots:noH` engine families and the H8 13-leaf run on lefford; RTA #97, C30, C31 and C32 remain open. Stage 444: **the level-1 exposure theorem** — C32 is split. **C32-L1** is a theorem modulo `HnfOracle` and `TopTerm` (`exposure_level1`, `Universality/Exposure.lean`, `[propext, Quot.sound]`): residuals of an occurrence of a K-free `y` are the holes of a marked term `C : Ctx`, the marked head step mirrors the real one exactly (unmarking a residual that reaches the head), and for `fill C y` K-free and head-divergent there is a permanent stream from `fill C y` along which the run is **Absorbed** (some marked head reduct has no hole in argument position) or **Exposed** (some marked head reduct lines up with the stream's reduct `E_{k+1} c_{k+1} ⋯ c_1` and the item `c_{k+1}` carries the residual: the bare hole, E0, or an unapplied occurrence); the core lemma `IsStream.exposure` holds along ANY stream from `fill C y` without the oracle or `TopTerm`, which only build the stream (as for Theorem B); the proof is the I9 sketch (fact (a) = `HeadSteps.hnf_shape`'s dichotomy, Lemma R `MRootChain.rsub`) with the measure changed from `|p|` per root step to `fnSize` dropping once per round, which closes the sketch's gap at zero-root-step rounds and round boundaries; corollary `exposure_twin` (notes §37). This is the "held in the engine forever" exclusion of C32's general form at level 1 — not C32 (twin form) and not C30. **C32-deep** (the level recursion ends) stays open: the Stage 444 probe (Python-only scratch; 68,601 runs on the canonical path) finds hnf-exposure (an upper bound on literal normal-form exposure) / absorbed / budget 15,130 / 17,987 / 4,799 (h8), 8,965 / 10,347 / 2,722 (rnd), 3,290 / 4,066 / 1,295 (a3), hnf-exposures at every level 1–10, 7,605 runs at the 10-level cap, no repeated node, and no monotone level-to-level measure among five candidates over 153,103 transitions, so C32-deep has no level-to-level handle among the five tested measures (scratch) and would need a whole-recursion invariant; the queue is C32-deep's needs (a whole-recursion invariant, the Stage 443 chain as a template, the growing repeating pattern of long paths), the `round:Whead` / `slots:noH` engine families and the H8 13-leaf run on lefford; RTA #97, C30, C31, C32 and C32-deep remain open. Stage 445: **latent residuals are certified** — `latent_certified` (`Universality/Latent.lean`, `[propext, Quot.sound]`, no oracle, no `TopTerm`): marked S-steps at any position (`CStep`; holes are never inspected, so `CSteps.fill` holds for every filling, no axioms) reduce every *latent* context (each hole applied, or the 1st/2nd argument of an S-spine with ≥ 3 arguments) to one whose holes are all applied, and `Certified` contexts join the twins (`twin_certified_joinable`, `[propext]`; corollary `twin_latent_joinable`). **C32-deep is restated** (twin form): (a) the context is certified, or (b) some peel branch exposes the residual at a normal form; Stage 444's "absorbed along some path" was vacuous (J10), and the canonical recursion can be infinite yet certified (h8 #1472). The **general (non-twin) form is refuted (paper, hand invariants; scratch-checked)** by h8 #6321 `S (S S S) (S S) (S (S S)) S`, y = S (S S) at `LR` (K11: neither certified nor exposed on any branch), and retired; C32 (twin form) is the live statement. The latent probe (Python-only scratch) splits the 1,815 runs J10 left undecided at 40 levels into latent 764 / certified by search 382 / exposed 389 / hard 280 (55 all-hard terms). The K11 twin census ≤ 11 leaves found **candidate 1**, `C = S S S (S (S (S □))) (S (S S))`, and V12 (independent) proved `C[twin₁]` and `C[twin₂]` **not convertible** by a tree-automaton certificate (83 states, 372 transitions; closure under S-steps at any position, 613 configurations, 0 incompatible; disjoint languages), **Python-checked** (Lean port done in Stage 446, below); their INFs agree to item level 7 (measured) but INF equality is **unproved**. So, as of Stage 445, **C30 had a counterexample candidate** (superseded by Stage 446 below); by `twin_certified_joinable` candidate 1 is not certified (modulo the certificate), so it refutes C32 (twin form) once non-exposure (the INF-equality side; hand Invariant J) is proved; if INF equality is proved (with `NoHnf` of both terms, currently measured only), C30 is false and the route "RTA #97 = C30 + W3" dies (notes §38). The queue is Stage 446 (the Lean port of the automaton certificate, `¬ Joinable` by `decide`, and a finite-observation INF-equality theorem `∀ n, InfAgree n t₁ t₂`), then the hard residue and the `round:Whead` / `slots:noH` engine families; RTA #97 and C31 remain open (C30 and C32: see Stage 446). Stage 446: **C30 is REFUTED modulo the paper link `∀ n InfAgree ⟹ INF equal`; both halves kernel-checked** — `c30_counterexample : ¬ Joinable t₁ t₂ ∧ ∀ n, InfAgree n t₁ t₂` (`[propext, Quot.sound]`) for candidate 1 (`t_i = C₀[twin_i]`, `C₀ = S S S (S (S (S □))) (S (S S))`): non-joinability by the V12 tree-automaton certificate ported to Lean over a generic sound format (`TreeAut.not_joinable_of_cert`, `twin_ctx_not_joinable`, checked by `decide`; by confluence not convertible), and agreement at every finite INF depth (`InfAgree`, Joinable base and a both-sided `NoHnf` split; `twin_ctx_infAgree` via the W13 grammar `Gr`/`Good`, the peel `good_peel` and `NoHnf` of every split head by `NoHnf.of_headCycle` on an invariant that includes the Y-states — the code deviates from W13 §b, which planned `NoHnf.of_headSteps_to`); the link to INF equality is paper-level (Waldmann's top-termination + KKSV uniqueness; no INF in Lean). So the route "RTA #97 = C30 + W3" is dead modulo the same link; in finite terms, with no link, "joinability search ∥ finite-depth InfAgree difference" does not halt on `(t₁, t₂)`. C32 (twin form) is refuted modulo the same link ((a) fails at kernel level: `¬ Certified C₀` by `twin_certified_joinable`; (b) would give distinct INFs). RTA #97 remains OPEN and now needs a decision procedure not through INF equality; the queue is the link's formalisation (or a finite shape-clash lemma for C32 (b)), the automaton method as a candidate decision route, and a refined invariant (INF plus residual / latent-copy data); C31 open (notes §39). Stage 447: **regular separability** — C33 (every non-convertible pair of S-terms is separated by an automaton in the `TreeAut.lean` format: `closedS`, `reachClosed`, disjoint accepting states; the hypotheses of the kernel-checked `not_joinable_of_cert`) and C33′ (some reducts are; weaker and enough) are registered as CONJECTURES; if C33′ holds, convertibility in CL(S) is decidable (paper: common-reduct search ∥ enumeration of reduct pairs and certificates checked by those conditions — not through INF equality), and since CL(S, K) is undecidable a proof needs S-specific structure; M15's paper facts: separability is a residual-finiteness property, pairs with a normalising member are always separable (pure-S reduction never shrinks terms), the {S, C} equality-tester obstruction does not transfer, and (heuristically, for counterexamples of the pumping-template kind) one would need a divergent engine comparing two growing numerals; the generic separator is a committed, tested probe with an independent checker (`probes/stage447_sep.py`, 11 tests), and its census (Python-checked scratch) separates all 318 Stage 413 refuted pairs (284 direct, 34 after 4 steps), the 85 sawtooth twin pairs, 107 of 110 twin contexts (the other 3 convertible) and candidate 1 (32 states), and none of 575 convertible controls; the resistant family `F(j, b)` is separated for every gap ≤ 8 at `b ≤ 4` (79 of 80 by the ladder, the 80th by M15's descent; Python-checked certificates + paper Prop. 3); the queue is the census at 12 leaves and on G7's twin contexts (lefford), the `F(j, b)` certificates persisted, a pure-S loop law, a lockstep two-counter engine search, and a smaller Lean certificate for candidate 1; RTA #97 and C31 open (notes §40). Stage 448: **C34 refuted** — C34 (every convertibility class of CL(S) is a regular tree language; it would imply C33) is registered and refuted, kernel-checked: `SClass.c34_refuted` (`Universality/SClass.lean`, `[propext, Quot.sound]`) says no deterministic complete finite bottom-up automaton accepts, among K-free terms, exactly the terms joinable with `F(0,0) = c (T₁ c) S` (`c = S (S S) (S S)`), by N16's Theorem R: `F(0,0)` reduces to members with an hnf layer `S X (T_a c S X)` of every index `a` (`members`), and bumping that numeral leaves the class (`bump_wrap_not_joinable`: `T_p c S X` has an hnf, `c S X` none, `noHnf_cSF`), while a pigeonhole on the numerals' states makes the bump indistinguishable — no lockstep engine needed (the lockstep search found none ≤ 12 leaves, scratch); reading this as "`[F(0,0)]` is not regular" uses the standard subset construction and the K-free restriction (paper, not formalised); C33 / C33′ are untouched (any separator must over-approximate the classes and read counters only modulo a period above a threshold), C35 (a regular class has a rational INF) is registered as a conjecture, and N16's sharper separator (shallowest hnf difference first, then G0; Python-checked scratch) separates every census set as the Stage 447 ladder did and `F(k, b)` vs `F(0, b)` to `k = 24` at `b ≤ 4`; the queue is a probe stage making that separator a deterministic procedure (DESC-G0, to be registered once precise) at scale on lefford; RTA #97 and C31 open (notes §41). Stage 449: **DESC-G0, C36 registered** — N16's separator is a deterministic, bound-explicit procedure (`probes/stage449_desc.py`, 23 tests: iterative INF-prefix descent with G0 at every node, top splits at head-divergent function parts, every certificate re-checked by the independent checker; verdicts `separated` / `convertible` / `undecided(bounds)`, never timing-dependent) with an unbounded dovetailed form, and **C36** (for every non-convertible pair the dovetailed procedure halts with `separated`; ⟹ C33′, paper, given the checker) is registered as a conjecture on a lefford census (Python-checked scratch, 32,155 certificates re-checked, 0 false separations): `F(k, b)` vs `F(0, b)` separated for all `b ≤ 10`, `k ≤ 32` (states `max(41 + 5b, 38 + 4b + k)`, leaf depth `b`, round `max(1, b − 3)`; N16's `b = 8` wall was the caps), 13,675 of 14,043 Stage 413 refuted pairs ≤ 12 leaves and 16,798 G7 P1 twin contexts separated — but 772 pairs not known convertible stay undecided at every bound tried (368 Stage 413 pairs non-convertible only modulo its divergence heuristic, 32 G7 twin contexts with different INFs — genuinely non-convertible — and 372 of unknown status; corrected Stage 451: the 368 are 351 non-convertible by certificate and 17 convertible, the 372 are 3 non-convertible and 369 convertible), every one with a head normalisation that outgrows the term bound and G0 failing there with no G0 cap hit: C36 is weakly supported on structured families and under direct pressure from those 32 contexts, which are the test set for a separator that abstracts the divergent engine (N16's H1 / H2); C33, C33′, C35, C36 conjectures; RTA #97 and C31 open (notes §42). Stage 450: **GF and DESC-GF, C36-GF registered, C36 superseded** — O17's exposure-tracking separator GF (the Stage 447 origin-naming completion in product with exact tags on watched normal forms and flags for which of them occur unapplied; generic watch rule; deterministic caps, no clock) is a tested probe (`probes/stage450_gf.py`, 34 tests), and DESC-GF (GF on the original pair, then exactly DESC-G0's search, then the descent with GF at every node) contains DESC-G0 by construction; **C36-GF** (for every non-convertible pair the dovetailed DESC-GF halts with `separated`; C36 ⟹ C36-GF ⟹ C33′, paper) is registered, and C36 is recorded as superseded, not refuted. On a lefford census (Python-checked scratch, 32,550 certificates re-checked, 0 false separations on 3,255 controls (3,313 by Stage 450's per-row records; corrected Stage 451), every Stage 449 separation kept (8 `F(k,10)` rows on paper only)) DESC-GF separates 386 of Stage 449's 772-pair residue — all 32 INF-different twin contexts, every hnf-vs-blow-up pair, 24 of 41 Stage 413 explode-vs-explode pairs and 3 contexts previously of unknown status, now non-convertible by certificate — on the original pair; the 386 left (rounds ≤ 2 only; DESC-GF is much slower than DESC-G0) are all explode-vs-explode (H2): 17 Stage 413 pairs and 369 twin contexts, which Stage 450 described as "non-convertible only modulo its heuristic, the sharpest pressure" and "of unknown status" — **retracted in Stage 451: all 386 are convertible**. **C37** (on twin contexts, GF separates iff the INFs differ; "⟸" supported by all 10,891 G7-exposed contexts; given soundness "⟹" reduces to C30 / C32 on twin contexts) is registered as a conjecture; C33, C33′, C35, C36, C36-GF, C37 conjectures; RTA #97 and C31 open (notes §43). Stage 451: **the Stage 450 residue is convertible; corrections to Stages 413–450 evidence** — a sound joiner (`probes/stage451_join.py`, 47 tests; P18's lockstep joiner: hnf recursion, head-offset alignment, a generic applied-normal-form rule and the twin rule, every witness replayed by `stage447_sep.replay` on the original pair) is DESC-GF's convertible half (`desc_gf_join_dovetail`; separated behaviour unchanged): all 386 residue rows join at round 1 (Python-checked scratch), as do all 2,908 known-convertible controls Stage 450 left undecided, and it joins none of 30,966 certificate-separated pairs. The 17 Stage 413 pairs had been labelled non-convertible by a flaw in `stage413_lazy.lazy_compare` (a no-hnf node labelled by how many permanent items were found within a fixed 120-step window, capped at 12: a timing artefact, not an INF property); the corrected `lazy_compare_shared` compares common item prefixes only. An audit of 23 claims resting on the lazy comparison (`probes/stage451_audit.out`): 1 false outright (the Stage 449/450 "sharpest pressure"), 2 false in part through the same 17 pairs ("1,418 separated" ≤ 12, "1,108 separated" at 12), none false otherwise; several screened (corrected comparison, still heuristic) or certified; the 13-leaf census's lazy separations, the rows 13–16 verify stage, the Stage 434 recon and the F6 / G7 twin census unverified; "4,984 no-hnf terms" / "160 coarse candidates" corrected to 4,092 / 136. No kernel-checked theorem is affected; no Lean in this stage. In the census sets no known non-convertible pair is undecided (except the 8 `F(k, 10)` rows contained on paper), so the H2 regime has no known non-convertible undecided pair: C36-GF's evidence is cleaner, not stronger, and testing it needs genuinely non-convertible H2 pairs. C30 refuted modulo the paper INF link (unchanged); C33, C33′, C35, C36, C36-GF, C37 conjectures; RTA #97 and C31 open (notes §44). Stage 452: **engine-state pairs as C36-GF's test set; a (0, K) fast lane; the K census** — the H2 regime now has kernel-certified non-convertible pairs (so Stage 451's "no known non-convertible undecided H2 pair" no longer describes C36-GF's evidence; dated note in CONJECTURES): two states of one sawtooth stream, `saw2E y (saw2St s₀ n)` vs `saw2E y (saw2St s₀ (n+p))`, non-convertible by Theorem S′ at 84 kernel y (2,772 rows, `n ≤ 10`, `b ≤ 4`), plus Q19's 1,262 argument-difference rows (85 [kernel], 1,177 [kernel+comp]). A `(0, K)` fast lane (`probes/stage452_fast.py`; pure-truncation GF-root rungs `K ≤ 4 + 2B` before DESC-GF in round `B`; contains `desc_gf_dovetail` round by round) separates the Q19 stress case y29 `(2,2)` vs `(1,2)`, undecided by DESC-GF at round 2, at round 1 (`K = 6`), and all 1,262 regression rows at round 1 (Python-checked scratch). The K census (lefford, fast lane alone): 1,687 of 2,772 engine rows separated, 1,085 undecided within the budget (all listed), first separating `K` 3..10, dovetail rounds upper bounds for 126 rows; no K law fits every row, so none is registered (best partial law: same tooth `K = b + 5 − p`, next tooth `K = 4`; 1,241 of 1,687 rows, 33 of 72 measured y exactly). `lift_arg` with a GF function part decides Q19's 29 round-2 rows at round 1 by the descent and none of the 25 fast-lane-undecided census rows it was run on. Lean: `SClass.F00_SS_not_joinable` (`F 0 0 S S ≁ F 0 0 S (S S)`, axioms `[propext, Quot.sound]`). C36-GF still a conjecture with no counterexample; C30 refuted modulo the paper INF link (unchanged); C33, C33′, C35, C36, C36-GF, C37 conjectures; RTA #97 and C31 open (notes §45). Stage 453: **a finite-index bound on uniform certificates; the period rung; the period census** — `TreeAut.finite_index` (kernel-checked; axioms `[propext, Quot.sound]`; Prop-valued signatures, constructive pigeonhole, bound `2^|targets|`): no single checked automaton pairwise separates an infinite pairwise non-convertible family, so no single automaton per y serves the engine family (uniformity and cost only; C36-GF untouched). The period rung (`probes/stage453_period.py`: tower heights mod `m` above `θ = 1`, truncation at `K ∈ {4,5,6}`, `m ∈ {2,3,4,5}`, every `separated` re-checked by `stage447_sep.check`; TreeAut certificates, not DESC-GF ones, so they bear on C33 / C33′) was run on lefford over the 2,772 engine rows: 1,463 separated (checked), 1,309 undecided (all timeouts, budget stops), 40 y fully separated (`K_y` = 4 exact for 25, ≤ 5 for 12, ≤ 6 for 3), 273 rows newly decided against Stage 452 and 490 decided only by Stage 452; 33 distinct y (35 labels; 84 labels = 82 distinct y) have no separated row, y00 / y14 / y17 nothing at `K` 4–8, no obstruction claimed. The R20 observation (a y-constant `K_y` with automata indexed by `m`) is an open question, not registered: the census tested per-pair rungs, not R20's shared automaton. C36-GF still a conjecture with no counterexample; C30 refuted modulo the paper INF link (unchanged); C33, C33′, C35, C36, C36-GF, C37 conjectures; RTA #97 and C31 open (notes §46). Stage 454: **fast completion and the two-lane census** — `stage447_sep` indexed completion (same automaton and order as the kept `run_ref`), bitset reach with early exit, indexed `check` (`check_ref` kept; `test_stage454_fast.py`: 252 non-capped automata identical, `check = check_ref` on 185 committed certificates, eight tamper kinds rejected by both; the review's 99k random certificates are review evidence); y00 (4,2) completion 62.2 s to 2.1 s. The two-lane census (the (0, K) fast lane and the period rung, every `separated` re-checked) of the 812 rows open after Stages 452 / 453: 192 more rows separated (lane A 9, lane B 183), union 2,152 of 2,772 (620 open), 57 y fully separated, and 10 distinct y (11 labels) separated by neither lane under these budgets and caps (a budget statement, not an impossibility claim; the dense / explosion pass stopped at caps, 544 of 566). No new conjecture; R21's over-merging reading of the y00 / y14 witnesses is measured, not proved. Next: a y-aware abstraction for the 10 y; larger caps for the dense rows. C36-GF still a conjecture with no counterexample; C30 refuted modulo the paper INF link (unchanged); C33, C33′, C35, C36, C36-GF, C37 conjectures; RTA #97 and C31 open (notes §47). Stage 455 (docs only, R22): a y-aware abstraction (exact y-subterm tags) separates no row of the 10 neither-lane y (187 lefford jobs; y06 control 17/17 checked); R21's "mutated y" is y14's normal form and y02 → y00 (y00 ≡ y02); next: tower-residue summary / root-origin naming on y00 (4,2). Stage 456 (docs only, R23): tower-residue summaries and spine-position naming do not separate y00 (16 configurations; y06 control checked); the engine embedding t →³ C_k[u], u →³ C_k[v] [replayed] explains the root-origin hub (notes §49). Stage 457 (docs only, R24): y00 merges because its C_k slot states are fed by pairs of identical fully-truncated hub states (y06: none), traced to y00's own reduction step [replayed]; a hub-splitting tag leaves y00 undecided (reach > 1,200 s) (notes §50). Stage 458 (R25): an exact opt-in antichain reach closure (33 tests; reach = ⋃ X × X over maximal run-sets) decides y00 (4,2) under the hub tag as MERGED (mod 2: hit at 61 s, 307-leaf witness; mod 3 also merged; y06 control checked), because mirror hubs feed the slot pair, and turns the plain-TAbs y00 (4,2) census timeout into a finished merge of the abstraction (5.3 s; the pair stays non-convertible by Theorem S′); next: name completion-created states by a class of the redex state they feed (R26) (notes §51). Stage 459 (docs only, R26): top-down naming of completion states (fed-state class, value chains, fix-depth counter) also leaves y00 merged at (4,2); the naming line is closed (notes §52). Stage 460 (docs only, R27): the stream phase φ = items − q·(round index) mod M is a regular head-stream invariant; PhiAbs (TAbs + phase atoms) SEPARATES y00 [checked] — all 33 y00 and 33 y06 engine rows by one uniform automaton per y at M = 4; the naming line is superseded; y00 is no longer a C33/C33′ counterexample candidate; preliminary uniform census 15 of 47 kernel y fully separated (notes §53). Stage 461: the stream-phase rung as a tested probe (`stage461_phase.py`) and its lefford census (`stage461_census.py`): 1,367 rows separated [checked], 164 new — the engine-row union grows from 2,152 to 2,316 of 2,772; y00 and y02 fully separated; 9 y still have no separated row; y13 merges only in the uniform automaton (stream heads under S) (notes §54). Stage 462 (R28): the y13 uniform merge was a truncation collision of y's own value; the yatom variant names y exactly; y13, yU09, y20, yC03, yU01, yU05 separate with one automaton each; y26 and yS02 go to 33/33 uniformly; union 2,327 of 2,772 (+11: y26 10, yS02 1); the 445 open rows resist both variants at the budgets tried (notes §55). Stage 463: the PHASE THEOREM is kernel-checked generic in y (`Universality/Phase.lean`), under Layer2Round, Layer2Slots and ShiftAll (in the repo instantiated for the hold-out only): convertible engine spines of one stream E(s_n)·as ~ E(s_n')·as' satisfy |as| + q·n' = |as'| + q·n for arbitrary items, and for n ≤ n' conversion is phase plus item-wise conversion; R29 found ShiftAll for all 84 kernel y (scratch Lean) and arithmetic-progression item laws on 3,996 of 4,092 head-divergent terms ≤ 11 leaves (notes §56). Stage 464: the Phase Theorem is instantiated in the kernel for ALL 84 kernel y (`Universality/PhaseAll.lean`, generated from committed certificate data; `layerE_sound` added) (notes §57). Stage 465: the first kernel theorem of UNIFORM regular separability — one fixed tree automaton (282 states) separates every yX03 engine pair (s_n, s_{n+p}) with 4 ∤ p, infinitely many pairs (`UniformSep.lean`; evidence for C33′, not a proof) (notes §58). Stage 466: abstract Phase Theorems in the kernel (`EngineStream.lean`: engine streams with distinctness + alignment; item streams whose item word is aperiodic under a joinability invariant, e.g. hnf arity, give the phase law AND non-recurrence; a marker lemma); first stream beyond Layer2 (`TowerStream.lean`, `S (S (S (S S))) (S S) S (S S)`: rounds of 3h+2 items, quadratic phase law, engines never recur) (notes §59). Stage 467: cross-stream tail equivalence in the kernel (`CrossStream.lean`: convertible engine spines of two streams have joinable items under the phase-difference shift; outside-in, the shift is 0); R31: of the 8.37 M pairs of head-divergent terms ≤ 11 leaves, 95.77 % are decided (22.88 % by replayed joins / checked certificates, the rest by in-window kind-word mismatches); the undecided 4.23 % are all head-normalisation budget cases (notes §60). Stage 468: the BEKW 2017 Fig. 14 head-normalisation automaton (35 states) is kernel-checked as a model of S (`HnfAut.lean`): its state is a conversion invariant on K-free terms and state ∞ certifies head divergence; all 4,092 head-divergent terms ≤ 11 leaves are certified; BEKW Question 10 (the converse) remains a conjecture, with 0 counterexamples among the 13.4 M terms ≤ 16 leaves (notes §61). Stage 469: with the BEKW automaton, R31's census is made exact — every one of the 8,370,186 pairs of head-divergent S-terms ≤ 11 leaves is decided (7,243 joined by replayed reductions, 8,362,943 separated by the kernel schema `HnfSep.not_joinable_of_outer_st` applied to Python-computed and independently re-derived hypotheses; 9 instances fully kernel-checked); not yet one kernel theorem (notes §62). Stage 470 (R33): the whole word problem is decided on every pair of S-terms ≤ 13 leaves (≤ 11: 281,165,041 pairs, 47,081 joined, rest separated; ≤ 13: 42.2 G pairs, 0 undecided) by a BEKW-state signature along hnf arguments and outer spines plus replayed joins; independently re-verified, not one kernel theorem; the C30 pair is signature-equal at every configuration tried, so the method alone is not expected to be complete (notes §63). Stage 471 (R34): extended to ≤ 14 leaves — all 533,969,664,166 pairs decided (3,595,559 joined, 0 undecided); the first leftovers of the base pipeline were missed joins, and separation first needed hnf depth 10 and outer nesting 6 (notes §64). Stage 472 (R35): on ~200 k twin-context pairs around the C30 pair (≤ 22 leaves) and a random signature-equal sample, every pair tried is decided; the 10 C30-type (signature-equal, non-joinable) pairs are each separated by a small tree automaton [checked in Python], and one 30-state automaton separates each whole tower family for all k ≥ 2 (notes §65). Stage 473: the C30 counterexample becomes one member of a kernel-checked infinite family — `c30_family_not_joinable` (∀ k ≥ 2, one 30-state automaton; tower run sets constant from height 3 by induction), with P2/P4 variants (notes §66). Stage 474 (R36): C33′ (every non-convertible pair separated by a finite S-model) is supported on the ≤ 11-leaf slice — all 2,570 hard pairs tried separated, residue 1.31 % sampled [checked in Python] — but with ~one certificate per residue pair, not a small model (notes §67). Stage 475 (R37): learned level-2 BEKW models — 297 finite S-algebras (329–2,204 states) separate 94.6 % of that residue [checked in Python], two of them 82 %; three components still open at ~3.2 k states (notes §68). Stage 476: `SAlg.lean` — any finite S-algebra table passing a chunked kernel check is a conversion invariant; the learned 329-state model was kernel-checked in scratch (56 min) and separates an R36 residue pair (notes §69). Stage 477 (R38): a C port of the R37 learner (446× faster) closes the hnf side of the C33′ residue on the ≤ 11-leaf slice — 39 S-algebras plus pair certificates, residue 32,244 → 22,237, all head-divergent [checked in Python]; C38 (two head-divergent components have no finite S-algebra model) registered as a conjecture (notes §70). Stage 478 (R39): an incremental S-equation check (≈ 38× faster) does not close `i3` / `a1.i3` (still growing past 18.6 k / 30.5 k states; residue unchanged at 22,237); no pumping family for C38 — the S-tower information is buried ≈ k/2 items deep (Fibonacci unrolling), lifting contexts are the open blocker — and C39 (bounded burial, finite index) registered as a competing conjecture; a pair-certificate pilot certifies 472 / 480 HD residue pairs, all stored and re-checked (notes §71). Stage 479 (R40): 32,242 / 32,244 R37-residue pairs get stored, re-checked finite separators (4,883 S-algebra values, 3,508 hnf + 23,851 HD pair certificates; no certificate reuse, 1.11 pairs per job; R36 block layer not re-checked) [checked in Python]; 2 head-divergent survivors differ at outer item depth 4 (notes §72). Stage 480 (R41): item lifting — every R33 signature conflict path yields a finite TreeAut separator (BEKW + a few fresh states per path level); both survivors separated (43 / 45 states), all 32,244 `left37` pairs too [checked in Python; lemma paper, reviewed]; C33′ reduces to signature-equal or Q10-partial pairs (notes §73). Stage 481: `ItemLift.lean` — the item-lifting lemma in the kernel (any `Good` base certificate, any outer-item path: closedS and reachClosed kept, lifted targets separated; BEKW instance `not_joinable_of_bekw_lift`; hnf-argument levels not generic) and both R40 survivors not joinable [kernel], by Stage 480's 43- / 45-state certificates (`survivor₁_not_joinable`, `survivor₂_not_joinable`) and again through the generic lemma (notes §74). Stage 482 (R42): Sig_M (signature + leaf tests in BEKW ⊎₀ N, item + prefix lifts [paper, reviewed]); a 166-state M\* separates every previously known signature-equal pair, but the frontier is large — 845 signature-equal non-convertible pairs around the C30 skeleton, all separated by GF0.0 or an NP lift [checked in Python] — and no fixed M stabilises; C40 (Sig_GF0 decides conversion) and C41 (no fixed finite M) registered as conjectures (notes §75). Stage 483 (R43): the 12-leaf census is complete (50 frontier pairs, all Sig_GF0-separated), whole slices ≤ 15 leaves have no frontier and the ≤ 16 run finds one non-C30 16 / 17-leaf pair that needs outer nesting 7 [measured, nothing kernel]; ≈ 3.74 G partial-term pairs are unprocessed, and C40 survives as a conjecture (notes §76). Stage 484 (R44): a lazy pairwise signature search removes the memory blow-up, the (P Q)^n family first separates at b = 2n + 1 (n <= 8, measured), Sig_GF0 on head reducts separates every pair tested including (t, u), and the <= 16 partial-term hole is closed (3,920,215,903 pairs, 0 residue) [nothing kernel] (notes §77). Stage 485: the whole (P Q)^n family is not joinable for every n (and across depths n, m) by ONE 22-state automaton and a layer invariant proved by induction on n (`PQFamily.pq_family_not_joinable`) [kernel], although its first signature separation is at nesting b = 2n + 1 (R44, measured for n ≤ 8); R43's 16 / 17-leaf nesting-7 pair (t, u) is kernel-checked non-joinable through its reductions to the n = 3 member (`PQFamily.tu_not_joinable`) (notes §78). R45 (Stage 486, docs): the C40′ pipeline (lazy signature + joins + Sig_GF0h) decides every pair of every test set with 0 budget, and the full ≤ 17-leaf slice (1.099 × 10¹⁵ pairs with a 17-leaf side) is decided with no deep-equal non-convertible pair (separations mostly hash-inferred or transferred; nothing [kernel]) (notes §79). Stage 487 (spike + Lean): pair family expressions with an exact run-set abstraction (`C0Family.mem_coll`) give four uniform kernel families — G = S^a (S^n (S^k z) (S^j S) S^m) (61 states; TowerFamily is its slice), and prefix / argument / `S X`-head variants P, T, H — covering 36 of R43's 50 census frontier pairs and the C30 pair (`C0Family.famG_not_joinable`, `censusG/P/T/H_not_joinable`) [kernel]; 14 census pairs (NP-lift and mixed-wrapper shapes) remain covered only by R43's per-pair Sig_GF0 certificates [checked in Python] (notes §80). Stage 488 (spike + Lean): stars over sets of layer words (`C0Family2.WExp`, `wmem_coll`) give three more uniform families O / D / W (outer words over {S □, S S □, S □ S}, trailing (S S), S S layers on the head, mixed wrapper words), the NP lift becomes a semantic kernel lemma (`NPLift.np_lift`: rigid, non-joinable prefixes stay non-joinable under any equally long argument lists; rigidity from any automaton state outside Pre, `rigid_of_acc`), the five NP shapes are not joinable uniformly over every tower S^k z, k ≥ 1 (`NPLift.np_family_not_joinable`), and all 50 of R43's census frontier pairs are kernel-checked non-joinable (`NPLift.census50_not_joinable`) [kernel] (notes §81). R46 (Stage 489, docs, nothing [kernel]): all 97 known deep-equal pairs are single-hole twin substitutions (P1 69, P2 14, P4 14); certifiability of the context (the hole reaches an all-applied state) is consistent with joinability on 352,716 + 5,836 + 40,000 contexts (0 contradictions, 158,127 independent joined rows); C42-C44 (context transfer with and without the twin rule, twin source) registered as conjectures (notes §82). Stage 490 (kernel, `Universality/Certify.lean`): R₀-certified contexts join any filler pair that joins under every application, and Y-certified contexts any pair with `τᵢ a ⟶* N[a]`; a reduct with no S redex, no applied hole and some hole separates any two distinct normal `S a b` fillers, so on contexts with such an R_Y-normal form joinable ⟺ Y-certified ⟺ the normal form is hole-free (C42; C43 when R₀ steps reach it), with kernel-checked census samples of both strata (notes §83). Stage 491 (docs, R47): certifiability Cert_{R₀} is learned stably as a 39-state tree automaton H, and every H-rejected one-hole context is proved non-certifiable [paper + finite checks in Python], so all budget rows of the censuses are non-certifiable; the accept side is conjecture C45 (no `n` row accepted in ≥ 1.3 M tests, all 9,292 tower-grid budget cells certifiable), and no cross-joins exist among non-certified contexts ≤ 11 leaves (notes §84). Stage 492: certified ⇒ H accepts is now [kernel] (`CertAut.lean`, for marked terms with any number of holes, through a 40-state multi-hole S-algebra quotient of H), so H-rejection is a kernel proof of non-certifiability, e.g. for the contexts of all 97 known deep-equal pairs (notes §85). Stage 493 (R48): C45 is PROVED [paper + finite checks in Python, adversarially reviewed] — H accepts a one-hole context iff it is certifiable, so certifiability is exactly the regular language of the 39-state automaton H, and for P1–P4 twin substitutions only C43's hard direction remains (notes §86). Stage 494: C45 is now [kernel] — `Certified C ↔ Hacc C = true` for marked contexts with any number of holes, so certifiability is decidable (`C45.lean`: R48's 929 obligations checked by `decide`, the split via an inert constant and confluence) (notes §87). Stage 495 (docs, R49): bottom-up persistent addresses (Lemmas B/F/N) expose all 220,951 H-rejected twin contexts (0 on 177,698 joined rows), uniform per-class automata certify 95/97 deep-equal pairs, and C46 (persistent exposure, per class) is registered, nothing [kernel] (notes §88). Stage 496: R49's persistence calculus is [kernel] (`SpineBottom.lean`: anchored spine nodes keep height and value under reduction (Lemma B), addresses through regions, hnf arguments and BEKW-34 prefixes are persistent (Lemmas F, N), and a twin exposed at one address of both fillings separates any two distinct normal K-free fillers), re-deriving the C30 pair, all 97 deep-equal pairs and a 200-row stratified census sample by exposure; C46 stays a conjecture (notes §89). Stage 497 (docs, R50): the twin rule preserves CertAut's M exactly, so Certified ⇔ YCertified ⇔ H-accepted for P1-P4 (C42 ≡ C43; Theorem A), live terms expose the hole (Lemma L, 378 obligations), and C43 holds on the regular class L(H) ∪ P (Theorem C) [paper + finite checks, reviewed]; C46 is not proved: it reduces on one-hole contexts to the single gap C47 (dead-context and state-10-head exposure), with 0 counterexamples among 1.8 M exhaustive rows (notes §90). Stage 498 (Lean, kernel): Theorem A, Lemma L and Theorem C are kernel-checked (`Universality/C43P*.lean`: the twin rule preserves M, so YCertified ⇔ Certified ⇔ Hacc for P1-P4; Lemma L from 378 `decide`-checked obligations; a decidable stratum `inPM` with `joinable_iff_Hacc_on`: on contexts H accepts or in P, any number of holes, the twin fillings join iff H accepts), so C43 holds on L(H) ∪ P in the kernel; none of the 97 deep-equal contexts lies in P, and C47 stays open (notes §91). Stage 499 (docs, R51): the stratum P*A (Spine lemma, generalized Transfer, Lemma N on the function side, Lemma A for spine-holed applications; paper + checked, reviewed, nothing new in the kernel) covers 71.7 % of the H-rejected one-hole P1 contexts ≤ 12 leaves (66.3 % at 13; R50's P: 41.0 % / 35.6 %) and 44 of the 97 deep-equal contexts (all by Lemma A, including the C30 context), so C43 holds on L(H) ∪ P*A modulo those paper lemmas; the residual is state-10 pure heads and repeated application of exposed hnf terms, no counterexample, and C48 (34-atom visibility) is registered as a conjecture (notes §92). Stage 500 (Lean, kernel): P*A is kernel-checked (`Universality/SpineHole*.lean`: exposure with SpineBottom addresses per filler class, bridged from C43P's `sx`; the Spine lemma; generalized Transfer; Lemma N on the function side; Lemma A by a fuelled case table; a decidable `inPStarA` with `joinable_iff_Hacc_on'`), so C43 holds on L(H) ∪ P ∪ P*A in the kernel, the 44 deep-equal contexts in P*A and the C30 pair follow from Theorem P*A alone, P ⊆ P*A is a theorem, and the Python twin reproduces R51's counts exactly; C47 stays open (notes §93). Stage 501 (docs, R52): the C48 census reaches 16 leaves (209 M one-atom contexts, all visible, still open), C49 (bare-atom visibility, per σ) and C50 (no mute no-hnf S-term, true for all pure S-terms ≤ 14 leaves) are registered, R2s (= `SpineHole.XE.s1`) is a new stratum rule that makes the P1 ≤ 12 residual 68,624 unconditional (R2 adds nothing), and an over-budget lefford launch is recorded (notes §94). Stage 502 (docs, R53): the decidability architecture is synthesised (implication chain, conjecture ledger, minimal open set: C44, C49 for P1-P4, MH, EQ, Q10 if needed, or AC alone), AC (address completeness), EQ (twins share BEKW state and right-spine height) and MH (multi-hole) are registered as C51, C52 and C53, and a census can only yield C44 / AC candidates, never refutations (notes §95). Stage 504 (docs, R55): Theorem H [paper, reviewed] shows S cannot hold an inert atom in the head (no hold, all occurrences, no TopTerm; the unapplied case is C32-L1 in the kernel), W = S (S S S) S (S (S S)) never anchors [paper, reviewed], and the descent statement is registered as C54 with (D) => C48 argued while C49 is not reduced (an applied Y at the head is a dead end; notes §96). Stage 503 (docs, R54): the C44 / AC candidate search finds no deep-equal non-convertible pair with both sides ≤ 18 leaves (the full 18-leaf slice, modulo the sample-replayed B18 hash joins), the positive control rediscovers C₀[P1], and T(X), U(y), V(z) are parametric twin families with EQ, so there are infinitely many primitive twin pairs and C47 should be restated per σ / per family (notes §97). Stage 505 (Lean): the three twin families are kernel-checked (`Universality/TwinFamilies.lean`: generic twin laws in parameter and argument, joinability under application and in applied-hole contexts, and non-convertibility of the bare twins for every normal parameter; T(S), T(S S), U(S), V(S) are P1, P2, P4, P3), so infinitely many twin pairs (one per normal parameter, pairwise distinct) are proved in the kernel, and the generic certified ⇒ joinable, H-accepted ⇒ joinable and Lemma 9 results hold for every family member; C47 is restated per family / per σ as a note, and whether finitely many families cover all primitive twin pairs is open (notes §98). Stage 506 (docs, R56): two uniform schemas, Θ(X, Y) and the k-indexed Ω_k(X, Y), contain T, U, V and cover every primitive twin pair ≤ 17 leaves with EQ, and C55 (twin-schema coverage for irreducible pairs) is registered; the 1,815 C32-deep runs with an inert atom are all visible (not a stress test), bounded parameter depth holds per E but not uniformly on the evidence (Ξ_k), and an H-accepted context with an infinite gap-1 descent refutes the C49 analogue of the anchored-region invariant (notes §99). Stage 507 (Lean): both schemas are kernel-checked (`Universality/TwinSchemas.lean`: R56's core lemma with an induction on the S-wrap depth k gives Ω_k for every k; Θ and Ω_k join under every application for all parameters and are twin pairs (distinct, normal, non-convertible) for normal parameters, and are injective in their parameters; T, U, V and R56's pairs A and B are instances), and C55 is unchanged: coverage, not membership, is the conjecture (notes §100). Stage 508 (docs, R57): **C55 is refuted** by an irreducible 14 / 18-leaf twin pair κ = K(S) outside Θ and every Ω_k (checked in Python by two independent reducers and review-confirmed; kernel pending), a member of an infinite family K(V); the C49 descent may prune H-accepted nodes (Lemma P, paper sketch) but is not well-founded (Proposition R′), R56's surfacing bound "≤ 8" is withdrawn, and bounded item-distance (C56) is registered (notes §101). Stage 509 (Lean): **the refutation of C55 is kernel-checked** (`Universality/TwinKappa.lean`: the Θ̂ law with its side identity, Θ and K(V) as instances; K(V) joins under every application and is not convertible, for normal V, and κ = K(S) by `rfl`; a common normal form after one free atom only for κ and the infinite subfamily V = Sw (j + 2); no side of K(V) is a side of any Θ / Ω_k member, for every V; K(V) irreducible with free atoms for every V; `not_C55` and `C55_infinitely_many_counterexamples` against a transcription of C55, with R56's own twin and reducibility definitions, that R56's statement implies) (notes §102). Stage 510 (docs, R58): the architecture after C55 — the twin layer of the route is pair-generic, the st half of EQ holds for every arity-1 twin pair and twin-rule irrelevance (C42 ≡ C43) for every irreducible arity-1 free-atom twin pair (paper, review-confirmed); C49's R₀ form is **false at 13 of the 22 states** arity-1 twins can occupy (two explicit 8-leaf contexts, exhaustive on finite R₀ graphs), so σ-confinement is registered as C57, reduced on the bad states by a review sketch to two residuals (σ = 10 mixed-height towers; irreducible `S c S` twins) (notes §103). Stage 511 (Lean): **the generic twin layer is kernel-checked** (`Universality/TwinEQ.lean`: st-EQ for every twin pair `C43P.TwinPair.st_eq`; C43 on L(H) ∪ P ∪ P*A for every twin pair with only rh-EQ left; a free-atom twin pair is a `TwinPair`; twin-rule irrelevance C42 ≡ C43 for every free-atom twin pair whose sides are not both `S S _`, in particular every irreducible one in R56's sense (`FreeTwin.c42_eq_c43_of_R56irreducible`), with Θ, every Ω_k and K(V) as instances) and R53's address lift with `decidable_of_AC` (`Universality/AddressAC.lean`: under AC (in its disjunctive form `ACd`, classically equivalent), convertibility of pure S-terms is decidable by a Classical-free algorithm; AC itself stays conjecture C51); the kernel `not_C49` for K / K₂ is deferred (notes §104). Stage 512 (docs, R59): **C57 on the 13 bad states reduces to two residuals** (C58: mixed-height towers ≥ 5 of opposite parity at σ = 10; C59: `S c S` twins at σ = 31), with targeted searches negative within caps (`S c S`, c ≤ 18 leaves; towers m ≤ 10, b ≤ 16); rh-EQ cannot simply be dropped (C49 without y-ended `node` tokens is false), but C49 in final-hit form + rh-SUF (C60) ⇒ C47 on paper, a trade that strengthens C49 (evidence N ≤ 10) and is not yet in the kernel, whose P*A lemmas still assume rh-EQ; C49 (R₀) holds at N = 10 on all nine good states (notes §105). Stage 513 (Lean): **R59's Lemmas T / U / H, §1.4(a) and Lemma S are kernel-checked** (the C57-bad case split and §1.4(b)–(d) stay [paper]) (`Universality/TwinBad.lean`: the tower st-chain table facts by `decide`, Lemmas T, U (every height) and H (towers and `S S S`, R56-reducible through `S a □`), and `tower_mixed_ge5`: a twin pair of towers of different heights has both heights ≥ 5, at every state; `Universality/TwinFinalHit.lean`: final-hit exposure XE-FH, Lemma S under rh-SUF, and P*A is XE-FH, so C43 on L(H) ∪ P ∪ P*A holds for every twin pair under rh-SUF (C60) instead of rh-EQ, subsuming the rh-EQ form); C49-FH, C58, C59 and C60 stay open (notes §106). Stage 514 (docs, R60): **C58 and C60 are proved on paper** (reviewed once; C58 by a height descent using rigid substitution, non-erasure and leaf counts, so σ = 10 carries no irreducible twin; C60 for NfTwin1 pairs by the twin invariant ω, the first non-`S A B` right-spine node), C59 simplifies to "every `S c S` twin is R56-reducible" and its targeted searches (κ-type families with instance checks; c = 19) are negative within caps, C49-FH is registered as C61 with a paper sketch of the link to XE-FH, and `RhSuf` stays a kernel hypothesis until Lemma Ω is ported (notes §107). Stage 515 (kernel): **Lemma Ω, ω-EQ, C60 and Lemma U′ are kernel theorems** (`TwinOmega.lean`), so every R56 twin pair (NfTwin1) satisfies `RhSuf` (`rhSuf_of_nfTwin1`) and TwinFinalHit's shape-free P*A non-joinability holds for such pairs with no rh hypothesis; **Lemma D and C58 are kernel theorems** in the NfTwin1 form (`TwinTowers.lean`, table-free, no conservation theorem), while C57-bad's case split (σ = 10), C59 and C61 stay paper / open (notes §108). Stage 516 (docs, R61): **C59 splits into a trivial class A and a residual class B** (Lemma A; on the c ≤ 19 census 2,114 pairs are class A and 26 class B, all reducible by an activated c-internal arity-1 twin), so C59 ⇔ every class-B `S c S` twin is R56-reducible, constrained by Lemmas W, NBS, NBS⁺ and R and registered in general form as C62 (conditional twins at activation patterns; 0 irreducible at h ≤ 15 within caps); **Lemma C** proves on paper that tokens commute with filling in the soundness direction for every `ClsFH0` filler with no shape condition (correcting R60 §4, so `IsSab` is not needed) and Lemma F flattens interleaved routes, and all 167,472 N ≤ 10 term-state pairs have flat `XEFH0` certificates; all reviewed once (notes §109). Stage 517 (kernel): the flat route checker is machine-checked — `replay_sound`, the one-Y reading and **Lemma C** (`tokG_fill` / `extractG_fill`, every `ClsFH0` filler, no shape) give **`certOK_sound : certOK σ t ps β = true → XEFH0 σ t`**, consumed by R56 (NfTwin1) twin pairs without any rh or shape hypothesis (`not_joinable_of_certOK_nfTwin1`; general twin pairs need rh-SUF); **32,679 one-Y pairs (N ≤ 10, good states) have `decide`-checked certificates whose newness (a one-hole context, H-rejected, not in P*A) is itself checked by the kernel** — per listed pair; that these are *all* H-rejected one-Y pairs outside P*A at N ≤ 10 rests on the Python enumeration of the population and a Lean `#eval` census of P*A membership, not on a kernel theorem, plus the 315 hv2fix-only N = 8 / 9 pairs as P*A regression data; κ is separated by a certified H-rejected context that is not an instance of the P, Spine or P*A theorems (`kappa_not_joinable_kCtx`) — per-term C61 evidence turned into kernel facts, C61's universal content untouched (notes §110). Stage 518 (docs, R62): C59 is restated by a descent down the S-spines of c — Lemma K (filled inert contexts normalise by bottom-up spine evaluation) and Theorem D (an `S c S` twin is R56-reducible iff its descent has no S1 leaf and every S2 leaf has decomposable children; essentially the cover criterion) — with **C63** (every descent leaf a twin leaf; ⇒ C59) and **C62′** registered; the c = 20 census (lefford, 18.3 % capped) brings the totals to 5,772 pairs and 82 class-B pairs, all reducible, and every descent run (the 2,140 pairs ≤ 19 and the 56 class-B pairs at 20) ends in twin leaves, but the both-children-differ form of S2 has never been exercised (0 / 195 two-hole nodes); the heterogeneous Lemma C^H / P^H close R57's Lemma P multi-hole step on paper, while Lemma P itself stays conditional on a newly named **σ-persistence** lemma; applied-hole elimination reduces the 184 head-hole two-hole contexts to one-hole C61 instances only for twins of arity ≤ m_j, and 992 of the 1,472 derived instances are uncertified open C61 cases; reviewed once (notes §111). Stage 519 (kernel): the heterogeneous route is machine-checked (`TwinRouteH.lean`, terms over several inert constants with a state map σ and filler map τ) — **Lemma C^H** (`tokH_fill` / `extractH_fill`), **`certOKH_sound`** (a certificate gives exposure at its final constant `c j`, whose filler alone the final hit reads), **Lemma S^H** (the fillers of the other constants may differ arbitrarily inside their classes) and **Lemma P^H** with its route form α⁺_τ, with a two-constant certificate at the heterogeneous map (23, 13) separating fillings that differ at both constants; and **σ-persistence is proved** (`extractH_persist`, `extractG_persist`: routes of the σ-reading persist along S-reduction with constants inert), so R57's Lemma P is no longer conditional on it as R62 states the condition, and its multi-hole step is a kernel theorem in `Ctx` form (`not_joinable_multi`), while the assembly of its steps, consequence (a) and the descent-reading identification remain a paper sketch and R62's 182 head-hole placements are exact relative to the Python normal-form reading; C61^H, the head-hole contexts and applied-hole elimination stay open / paper (notes §112). Stage 520 (docs, R63): two-hole descent nodes are analysed — **Lemma 2H** (a two-hole node with twin children is itself a twin), so on the root's p-chain (in every observed descent, the root alone) a two-hole node at a non-twin node needs a nested non-twin p-child, while off-chain two-hole nodes stay open — and **C64** (S2-shaped conditional twins at 𝒫-patterns are free twins) is registered with C63 ⇐ C64 ∧ no S1 ∧ no self-nested S2; a targeted two-hole search on lefford finds no non-product common-Q both-differ pair at the root pattern and 167 S2-shaped coincidences, all free twins, plus 149 new class-B pairs at 21–24 leaves, all reducible; on the MH side, applied-hole elimination is stated precisely (Lemma E, paper), at certified maps no elimination is needed (Lemma 2E = `not_joinable_of_certOKH`, kernel), R62's 992 uncertified derived D's are all certified (a search-order artefact, withdrawn as open), and a widened run settles 23,996 of 24,288 head-hole instances with 292 open by time-out; **C65** (no arity-≥ 2-strict twin at a good state) is registered; the reviewer kernel-checked 436 + 5,044 + 834 certificates; the H side is not examined; reviewed once (notes §113). Stage 521 (kernel): applied-hole elimination is machine-checked — **Lemma E** (`TwinElim.lemmaE` / `lemmaE_occ`: if every occurrence of the applied hole in an S-reduct has at least k arguments and the fillers satisfy the closed twin law at arity k — derivable from the free-atom `TwinAt k` by `twinLaw_of_twinAt` — the fillings are convertible for any filling of the other holes), its side rule and the elimination iff, and **Lemma 2E at two holes** (`lemma2E_0/1`); the `S a` half of C65 is a theorem (`d0_not_good`: d(0, s) is never a good state); R63's **834** C-level head-hole certificates are kernel-checked per certificate by a tracked emitter from a committed fixture, with 1,656 negative controls, 184 Lemma E rows and a kernel certificate-row pairing (the placement list and the certified-map sets stay a Python verdict, and so does their coverage by the 834); the MH head-hole claim at certified maps is therefore kernel per certificate, resting also on the census fillers' side conditions (Python) and on C65 for arity-≥ 2 pairs; a Python check finds all 55 `S a b` arity-2-strict pairs ≤ 18 leaves at state 13 (evidence only; C65 stays a conjecture); the uncertified maps (292 open instances) and the H side are unchanged; reviewed once (notes §114). Stage 522 (docs, R64): a filler-aware reading (the search reads through the inserted twin side's own reductions; every hit is an ordinary one-Y certificate, so soundness is the existing kernel chain) certifies all 292 of R63's open head-hole instances on both sides (584 D-certificates on 100 distinct D's, `decide +kernel`, untracked), so R63's 24,288-instance population is settled; a widened population (45 arity-1 census pairs incl. the state-29 pair × 184 placements × all nine good head-hole states) is settled too, 74,520 / 74,520 (57,960 non-vacuous; 14,652 D-certificates kernel-checked; of the 59,868 Lemma 2E instances, 39,924 lie at certified maps outside the Stage 521 pins and rest on a Python verdict plus the reviewer's 1,704 kernel-checked C-level certificates); the Θ(X, S) family is settled for every normal X at σ_i ∈ {23, 24, 25} except, at one hard placement, three terms and an infinite family (`S S`)³ w over arbitrary normal w (level 3 not run), with a larger gap at that placement for the other good σ_i; Observation A (a finite match, not a proved criterion) ties R62's certified maps to a state-34-prefix predicate on all 184 placements; C64 stays a conjecture — Proposition R gives the only known failure mechanism (a router pair), the router census finds S the only router ≤ 12 leaves apart from 138 capped candidates, registered as **C66**, and the C64 search is a capped negative (no coincidence beyond the arity-1 free twins, which coincide by construction; the submitted "528 positive instances" withdrawn as evidence); reviewed once (notes §115). Stage 523 (kernel): the MH head-hole glue is a theorem — `mh_headhole_sep` (a D-level one-Y certificate on C[y_i := y, y_j := τ_d], with Lemma E on both sides and Church–Rosser, separates the two-differing-hole instance C[x, τ] vs C[x′, τ′]; substitution commutes with filling and separation passes from a reduct to C, closing R64's two non-kernel glue steps) and `theta_family_sep` (a two-constant certificate with X as an inert constant separates the Θ(X, S) instances for every filler of X's class); R64's certificates are pinned per certificate in the tracked library (147 + 147 for R63's 292, 7,326 widened, 1,704 C-level outside {23, 24, 25}², 14,430 Θ-family at σ_i ∈ {23, 24, 25} off the hard placement, with negative controls; 12.5 MB generated Lean), so R63's and the widened MH populations are kernel per certificate, resting on the Python placement / map-set verdicts, the coverage of instances by certificates, the census pairs' twin laws (except Θ(X, S), κ) and the census fillers' side conditions; the family's coverage of every normal X is still a Python table fact, and the hard placement (none of its certificates pinned) and the other six σ_i are unchanged; reviewed once (notes §116). Stage 524 (docs, R65): **Theorem N** (paper, reviewed once; its finite part an exact closure checked in Python) — an H-rejected one-Y term with a B-core-free stable reduct is final-hit exposed — and, from the reviewer's exact one-Y closure, every H-rejected one-Y term already in the stable class is; the submitted C67 (every stable reduct of a one-Y term is B-core-free) was **refuted** in review (`S S S (S y) (S S S S)`, a 5-step stable reduct with a B-core at all nine states) and replaced by the existential **C67′**; with **C68** (terms with no stable reduct expose through a stable right-spine node), C61 ⇐ C67′ ∧ C68 is a sound but existential case split; persistence of token routes was already a kernel theorem (Stage 519); by Gross–Knuth cofinality C61(t) ⇔ some complete-development iterate of t has a route, a per-term semi-decision procedure (paper), and the reviewer's census finds such a route for every H-rejected one-Y pair with N ≤ 13 (9,029,583 pairs; 383,166 explicit certificates checked), so the submitted N = 12 frontier was a search artefact; at the hard placement Lemma Per is a candidate mechanism for R64's level recurrence and the open set shrinks on a Python basis; reviewed once (notes §117). Stage 525 (kernel): the **Gross–Knuth form of C61 is a kernel theorem** (`TwinGK.c61_gk_iff`: at a state σ < 35, a term has a flat certificate iff some complete-development iterate of it carries a token route; with Gross–Knuth cofinality `cofinal`, monotonicity of the development `dev_mono`, replay completeness, and route persistence with the same token list `routeOK_persist`), with a decidable checker `gkCertOK` (sound: final-hit exposure); pinned per certificate in the kernel: R65's 99 N = 12 frontier pairs, the C67 counterexample (the kernel part of its B-core reduct: `C67.bcore`, the B-core's lack of routes by an exact negative check `noRoute_sound`; membership of the reduct in the stable class stays Python), and every H-rejected one-Y term with at most 9 leaves (5,204 terms, 46,836 pairs), with the enumeration's completeness and coverage also in the kernel, so **C61 holds for N ≤ 9 as a closed kernel theorem** (`TwinGKCerts.c61_le9`: a flat certificate at all nine good states; `gk_le9` its final-hit-exposure consequence); N = 10–13 stay Python (reviewer's census); reviewed once, 0 critical / 0 major (notes §118). Stage 526 (docs, R66): the Gross–Knuth census of C61 to N = 14 (every H-rejected one-Y term iterated by complete developments until a token route appears): terms whose y is never inside a redex are exposed at once, all the depth sits in terms that duplicate y, and the round is bounded by the normalisation and stabilisation rounds but by nothing finite in the term; the abstract value is monotone along reduction and eventually constant, compositional except where a node becomes a redex, and not a congruence there (paper lemmas, reviewed once); **C69** (new: every stable reduct of an H-rejected one-Y term has a route; with C68 it gives C61) has no failure among millions of stable reducts; three N = 14 terms have no route on any computed round (to rounds 96 / 93 / 85 in review, a capped negative), registered as **C70** (t₁ = `S S S (S y) (S (S (S S)) (S (S S)) (S S))` is never exposed; open, a candidate refutation of C61), so C61 is **in doubt**; C70 implies ¬C61 ∧ ¬(C68 ∧ C69) — it refutes C68 only if t₁ also never reaches the stable class (unproved), and a C61 failure gives no joinable pair; in review the pure argument P₁ is proved a "conveyor" with exactly one redex at every step that is never anchored, so a route would have to reach a copy of `S (S y) P′` through the one remaining token channel, which is open; at the hard placement the Θ₂ side holds for the inert constant at every state and for every X by a paper transfer, and R65's open set is certified on a Python basis; reviewed once, 0 critical / 2 major (notes §119). Stage 527 (docs, R67): **C70 is proved** (on paper, reviewed once; checked in Python, exact, independently reproduced by the reviewer; not yet in the kernel): a 49-state nondeterministic tree automaton accepts t₁ = `S S S (S y) (S (S (S S)) (S (S S)) (S S))`, its language is closed under S-reduction, and no term in it carries a token route at any good state, so no reduct of t₁ has a route and **C61 is refuted** (same status; t₁ and two other 14-leaf terms, the only failures with N ≤ 14); t₁ never reaches the stable class, so **C68 is refuted** too, modulo Lemma N1 (C69 and C67′ unaffected); a C61 failure gives no joinable pair and RTA #97 is unaffected; on every family run each H-rejected term is either exposed or certified by such an automaton (259,881 instances, 0 undecided), and the failures form an infinite family built on P₁'s conveyor; route T's twin instance at t₁ and t₂ is still separated for all four kernel twin pairs, by Lemma E elimination plus a heterogeneous final-hit certificate (20 small certified members, t₃ first, resist the scheme); **C71** (new: route or regular certificate for every H-rejected term, plus a separate separation of the certified class) replaces C61 in the minimal open set; reviewed once, 0 critical / 0 major (notes §120). Stage 528 (kernel): **C70 and the refutation of C61 are now kernel theorems**: a tree-automaton invariant framework (runs, closure under S-steps, compositional reading values with the step "a route forces the R flag") checks the 49-state certificate of t₁ at all nine good states (`c70`, `c61_false`), and the certificates of t₂ and t₃ (450 / 706 states) as well; route T's twin instance at t₁ and t₂ is separated for all four kernel twin pairs in the kernel, by Lemma E elimination plus a route on a Gross–Knuth iterate; C68 stays refuted modulo N1 (its Stab product is Python); a C61 failure yields no joinable twin instance (t₁, t₂ are separated by other means in the kernel) and RTA #97 is unaffected; t₃'s separation and C71 stay open; reviewed once, 0 critical / 0 major (notes §121). Stage 529 (docs, R68): **deferred elimination** — Lemma E applied at a later reduct of the labelled term — separates t₃'s twin instance for all four kernel twin pairs (checked in the kernel in the reviewer's scratch Lean, not yet in the library) and nine more resisting conveyor members (checked in Python by the reviewer); the other ten, with the hole one level deeper, are out of reach of every elimination plus heterogeneous final-hit certificate, iterated or not, by a tree-automaton obstruction with a rule for replacing an applied y by either twin side (on paper, reviewed once; five of the forty automata independently checked); no joinable pair found; every H-rejected one-Y term with N ≤ 15 is either exposed or certified (C71(a) checked through N = 15), seven terms at N = 16 stay undecided, and the known C61 failures with N ≤ 16 are 131 (81 primitive) plus those seven; **C71(b) is refuted as stated**; **C72** (new: blocked contexts give non-joinable twin fillings, per twin pair) and **C71(b′)** (every certified context is eliminable or blocked; the unsorted part of the certified class stays open) replace it in the minimal open set; RTA #97 open; reviewed once, 0 blocking / 1 major (notes §122). Stage 530 (kernel): **deferred elimination is a library theorem** and its forty separations — t₃ and nine more conveyor members, each against all four kernel twin pairs — are kernel theorems, with negative controls showing the deferral is needed; **the obstruction is a kernel theorem** for the scheme with one eliminated constant and one twin side (a closed tree automaton accepting the member, with the rule for replacing an applied y by the twin side and no route value at the root, rules out every labelling, elimination round, route round and route), and five of the forty blocked (member, pair) instances are checked in the kernel, with a mutation control and a positive control; mixed sides, iterated elimination and the other 35 blocked instances stay on paper or in Python; C72 and C71(b′) open; no joinable pair; RTA #97 open (notes §123). Stage 531 (docs, R69): a synthesis restates the route after the refutation of C61 and recomputes the conjecture ledger; a **pair-product certificate** — lift each side's common reduct into a tree automaton closed under S-steps and under the rule for replacing an applied y by a twin side, and check that the two runs cannot meet at the root — proves twin fillings non-joinable without routes, good states or rh-SUF, for normal, distinct, non-nested twin sides (on paper, reviewed once; the reviewer could not break it); it holds on **all 40 blocked (member, pair) instances** and on the 28 instances of the seven undecided N = 16 terms (checked in Python by three implementations), so **C72 holds on the 40 known blocked instances modulo the certificate's soundness**; the H-accepted controls cannot test that soundness (they accept a pure term at the root); **C73** (new: every H-rejected one-hole context has such a certificate for every non-nested twin pair) and its multi-hole form C73^H are registered, with nested twin pairs an open item (NN, NN^H); the sufficient set becomes {C44′, C73, NN, C73^H, NN^H, Q10}; C51 is false modulo the certificate and Proposition T (three unwritten gaps, plus a point the reviewer raises about addresses reading inside raw twin copies); next: the certificate in the kernel; no joinable pair; RTA #97 open; reviewed once, 0 blocking / 3 major (notes §124). Stage 532 (kernel): the **pair-product certificate is a kernel theorem** — for twin sides that are K-free, normal, distinct and neither a subterm of the other (explicit hypotheses), a tree automaton accepting the context with the hole as y, closed under S-steps and under replacing an applied y by either side, whose least table of state pairs (leaves S / S, y / first side, second side / y, componentwise application) avoids the root pair, proves the two fillings non-joinable; the lifting and join-anatomy lemmas are library theorems over arbitrary reductions, and the twin property is not used; with it, **all 40 blocked (member, pair) instances are separated in the kernel**, so C72 holds on every known blocked instance (C72 itself, and C73, open); controls: H-accepted contexts fail (a pure term is accepted at the root), the mutation without the y-closure fails, the forbidden (y, y) leaf puts the root pair back; no joinable pair; RTA #97 open (notes §125). Stage 533 (recon, R70): the pair-product certificate at scale — it separates **97.7 % of all H-rejected one-hole contexts with at most 10 leaves** against the four kernel twin pairs (74,354 of 76,096; 17,196 of 18,000 in random samples at 11–13 leaves) and all 28 instances of the seven undecided 16-leaf terms, and **2,607 instances of the certified class Ω are separated for the first time**; counting every known certificate, 2,807 of Ω's 3,476 instances are separated and 669 remain open (four instances first reported open, t₃'s, were already separated in the kernel by Stage 530), and 28 instances of seven certified 15-leaf failures outside Ω were never examined; the unresolved items are time-capped and their counts depend on machine load (the reviewer closed 4 of 6 on re-run); no counterexample to C73 and no joinable pair; a certificate is, in practice, "no pure term at the root" plus sterility (no pair built on a twin leaf reaches the root on both sides; 94,349 of 94,351), a variant needing only state-set fixpoints and one product layer (PS′) held on every sampled pass, and when no accepting run applies the hole (half the census) a product-free criterion (Proposition F) suffices (on paper, reviewed once); twin sides are never nested for the T / U / V families (so for the four kernel pairs), the general case open; RTA #97 open; reviewed once, 0 blocking / 3 major (notes §126). Stage 534 (recon, R71): a compiled completion whose cut states carry the CertAut M value (a reduction invariant) and whose literal twin sides get their own states produces **pair-product certificates for 619 of the 669 open Ω instances**; the other 50 are separated only by R68's deferred elimination (re-checked by the reviewer with the kernel-faithful Stage 530 checker) — on 8 instances (3 terms) no completion closed within 520 s / 18.1 M transitions and 42 have only unverified dense passes — so **all 3,476 Ω instances are separated** and the envelope is reduced, not closed; the 28 never-examined 15-leaf instances are separated twice, so at P1–P4 no certified C61 failure of `allfails.json` is open; **Lemma M**: an M-labelled automaton never accepts a pure term at the root of an H-rejected context for the T / U / V pairs (purity is free, but only for M-labelled automata — most Stage 533 certificates are not); **Proposition A**: if one twin side never stands in argument position (and the y-rule holds for the other), the root pair is not in the table — no pair product; it holds on every certificate measured, on many vacuously; **C74** (conjecture: such an automaton always exists) implies C73 for the T / U / V pairs only; a partial 11-leaf census (five contiguous shape windows, 34,485 of 37,484 certified); a possible overrun of the stated lefford memory caps is recorded; no joinable pair; RTA #97 open; reviewed once, 0 blocking / 3 major (notes §127). Stage 535 (Lean): **Lemma M, a pure state-set fixpoint and Proposition A are kernel theorems** (`TwinPPA.lean`: `pure_free_of_Mlabel`, `pure_free_of_fix`, `pairOK_of_argFree`, `not_joinable_of_argFree` / `_mlab` / `_fix` / `_tab`) — a pair-product certificate needs no pair table: (M), (C), (Y), an M-labelling (or a pure fixpoint) and one twin side never in argument position suffice (Proposition A without the "no transition into state 1" hypothesis); a kernel-friendly table format and **254 of the 647 Stage 534 certificates pinned** (all 28 never-examined 15-leaf instances, 30 of the 44 all-four instances, 196 further Ω instances; 25–27 min added build, 7.3 GB peak, ≈ 0.38 ms per redex match), with controls for (A), the M-labelling and H-rejection; the other 393 certificates need ≈ 857 M redex matches (≈ 60–90 h of kernel time, mostly the dense phase-2 certificates), so batching them is infeasible without a much cheaper closure check; reviewed once, 0 blocking / 1 major; no joinable pair; RTA #97 open (notes §128). Stage 536 (recon, R72): **Lemma P\***: an H-rejected filling never consumes its twin side — every reduct keeps it unapplied — and so (**Theorem A\***) if one filling never builds the other twin side in argument position the two fillings are not joinable, with no automaton, no pair table and no non-nesting (both on paper, reviewed once); **C74 is false**: contexts that carry both twin sides as arguments defeat every automaton with (A), so the pair table of PP is needed in general; **C75** (conjecture): on twin-free contexts one filling never builds the other side, proved on the frozen class (Proposition F\*); exhaustive searches prove the condition on 8,007 H-rejected instances, almost all trivial (a review found the submitted 8,561 counted searches stopped exactly at their cap), and one-sided certificates exist on 497 of 784 capped ones but are all vacuous; no C75 counterexample; C74 at scale: every PP certificate on the C61-failure lists satisfies (A), and 17 terms of a partial, non-uniform 11-leaf census (32.5 %) have verified certificates that fail it, 16 of them frozen contexts; no joinable pair; RTA #97 open; reviewed once, 1 blocking / 1 major (notes §129). Stage 537 (Lean): **Lemma P\* and Theorem A\* are kernel theorems** (`TwinPStar.lean`: `lemmaPStar` by `lemmaL` on the 40-state M automaton, `theoremAStar` / `theoremAStar₂` with nothing assumed of the other side and no pair table, non-nesting or distinctness); **C74's counterexample** `S (S (S τ¹) (S τ²)) y` is kernel-checked for every automaton with (M) (both (A) checks fail; H-rejected for any sides of M value 4); a **one-sided certificate** (closure on the pure filling, the forbidden side never an argument or the root) proves H₁ and, by Theorem A*, non-joinability — 10 instances pinned (7 not pinned before) and tied to their C61 terms, all vacuous by kernel lemmas (the forbidden side never occurs at all), with controls (a non-vacuous toy certificate passes and its mutants fail; the C74 automaton is rejected; Lemma P* fails on an H-accepted context); a real twin instance with a non-vacuous certificate is still missing; reviewed once, 0 blocking / 0 major; no joinable pair; RTA #97 open (notes §130). Stage 538 (recon, R73): **Lemma B**: one filling builds a twin side unapplied exactly when its reducts reach a finite pattern (a predecessor of the side unapplied, or one of 1–5 redex shapes for the P1–P4 sides), and **Lemma L₀** reduces the filled context to a two-rule system on the context with the hole, so twin-freeness is the half of the condition without the hole's rule (both on paper, reviewed once, checked in Python); a new completion engine certifies all 17 census terms whose PP certificates failed (A): no twin side ever occurs, the 16 frozen contexts are twin-free and all 68 items are non-joinable by Theorem A* (checked in Python, 2 checkers; whether the two-sided C74^TF holds on them is untested); 118 + 5 one-sided certificates in which the forbidden side has a run, 52 on y-active twin-free contexts, are non-vacuous only at the start term (the side is consumed by the first, forced step), so a real non-vacuous instance is still missing; **C76** (conjecture): side-wise twin-freeness implies the side's H condition — no counterexample, a hunt over all 23,088 contexts `X y` with X of 9–11 leaves finds only X-made violations; uniform 12- and 13-leaf samples: the condition proved by exhaustion on 618 / 495 of 1,500, almost all trivially, one-sided certificates on 148 of 150 sampled items; the 8 no-completion instances still open; no joinable pair; RTA #97 open; reviewed once, 0 blocking / 1 major (notes §131). Stage 539 (Lean): **Lemma B, the finiteness of Pre\*, Lemma L₀, Corollary B1 and Proposition F\* are kernel theorems** (`TwinLemmaB.lean`: a twin side appears unapplied in some reduct exactly when the reducts reach the finite pattern Π, with no normality needed; the H condition of a context is the avoidance of Π by the pure filling, decidable at the P1–P4 sides from the computed Pre\* of 1–5 terms; the filled context reduces exactly as the two-rule system on the context with the hole; twin-freeness is the hole-rule-free half and implies the H condition in frozen contexts for non-nesting sides, which all P1–P4 pairs are; the y-free form of Corollary B1 stays on paper); **116 one-sided separations pinned**: 64 of the 68 census items (15 of the 16 frozen contexts and the 17th separated at all four pairs; the four items of one context need 6.4 M redex matches each and are left out) and the 52 y-active headline instances (non-vacuous only at the start term; their twin-freeness and y-activity are checked in Python only); a real non-vacuous instance is still missing; reviewed once, 0 blocking / 0 major; no joinable pair; RTA #97 open (notes §132). Stage 540 (recon): **C76 proved on right-spine contexts at the P1–P4 pairs** (Proposition N: when the context never applies hole material to hole-free material, the hole rule creates nothing new, so twin-freeness of a side is exactly its H condition there; every right-spine context is H-rejected, so twin-freeness of one side already gives non-joinability) and **localised** (Lemma T, Proposition L: the hole rule can matter only inside a fired hole-headed subterm) [paper, reviewed once; checked in Python]; **C77** (C76 for every term over S and the hole, at P1–P4) registered as a conjecture, no counterexample in about 1.8 M contexts and terms [capped]; **the first real non-vacuous one-sided certificates**: 51 certificates with the twin side created by a step in a proper reduct and always applied (absent from the context in 49), present across many reducts in the 8 persistent instances, the 40 created-once ones non-vacuous on exactly one reduct [checked in Python, 2 checkers + an independent checker]; ft10 certificates at a third of the kernel cost (not pinned); the 8 no-completion instances still open; reviewed once, 0 blocking / 0 major; no joinable pair; RTA #97 open (notes §133). Stage 541 (Lean): **Proposition N, Corollaries N1 / N2, Lemma T and Proposition L are machine-checked** (`Universality/TwinPropN.lean`): when the context never applies hole material to hole-free material, the hole rule creates no new hole-free unapplied term, so twin-freeness of a side is exactly its H condition (any number of holes, P1–P4); every right-spine context is H-rejected, so there twin-freeness of one side gives non-joinability — **C75 and C76 on right-spine contexts at P1–P4 are now kernel theorems**; the hole rule can matter only inside a fired hole-headed subterm (localisation, side conditions decided at the eight sides); 54 of R74's Task 2 one-sided certificates pinned, **with non-vacuity in the kernel** (the twin side created by a step and present, applied, in proper reducts — for the 8 persistent instances at least 11–12 pinned, a witness cap, R74 counted 11–41), plus the frozen `ft10` at one pair; reviewed once, 0 blocking / 0 major; no joinable pair; RTA #97 open (notes §134). Stage 542 (synthesis, R75): **where RTA #97 stands, as a dependency graph** (every kernel arrow checked by the reviewer); the one-hole residual splits along twin-freeness — the one-sided route needs C77 wherever one twin side is not built by the context, the pair-product route is the only one on contexts that build both sides (none among 4,035,028 capped context–pair items at ≤ 13 leaves); the bottleneck is C44′, with the twin-side typing TT (registered as C79), C77, the heterogeneous multi-hole route and the both-sides completeness statement co-equal behind it; the 8 no-completion instances are unresolved in both routes; **C77 implies a pure-S statement C78** (a twin side applied to pure arguments builds its twin only if an argument does) [paper, reviewed once], but the converse is a sketch with a gap (the length bookkeeping fails because hole projection duplicates holes; concrete counterexample to the length step); C78 proved on an infinite class of arguments (M values in {2, 6, 9, 10, 11}, an upward ideal argument, 6,240 uniform certificates) and per instance on every pure-argument hole-headed term with ≤ 9 leaves except 24 P2 items [checked in Python, 2 checkers + the reviewer's]; C78 and C79 [conjecture]; reviewed once, 0 blocking / 1 major; no joinable pair; RTA #97 open (notes §135). Stage 543 (R76): **a census of every normal pure term with ≤ 20 leaves** (4.6 % not normalised within the caps) finds 66 irreducible twin pairs (8 new), exactly the members of the known schemas Θ, Ω_k, K up to that size, all satisfying the twin-side typing TT [checked in Python, capped, reproduced by the reviewer]; **TT proved on every member of the schemas**, and its shape half (both sides `S A B`, A ≠ S) proved for every pair C44′ can produce; side condition (ii) decidable per pair, with a right-spine condition sufficient for it [paper, reviewed once]; TT's open content is non-nesting, (i) and (ii) outside the schemas, implied by schema coverage C80 [conjecture]; R75's length form of C78 is false (11 counterexamples); a repair counting parallel steps and charging the head step gives C81 ∧ Claim P ⇒ C77 [paper sketch, reviewed once], C81 and Claim P [conjecture], C81 with no evidence beyond trivial arguments; C44′ as stated does not exclude crossed fillings, so the heterogeneous multi-hole route needs a per-hole mark; reviewed once, 0 blocking / 0 major; no joinable pair; RTA #97 open (notes §136). Stage 544: **TT is now a kernel theorem on every member of the schemas** Θ, Ω_k (every k) and K, and on T, U, V, for all pure normal parameters, via a kernel Proposition RS (side condition (ii) holds whenever the right child's argument is smaller than A) and leaf counts; the M-value half of Theorem SH is in the kernel (the twin ⇒ shape half is not); the non-joinability route (Theorem A\*, Corollaries N1 / N2, C75 on right-spine contexts, Propositions F\* and L) is restated over TT, so it holds at every schema member rather than only at P1–P4; controls: reducible census pairs fail TT at (i) or (ii), an `S S b` pair fails SH's hypothesis, a new 20-leaf Θ pair runs through the route [kernel; the control pairs' twin-ness checked in Python]; TT outside the schemas still open (C80 ⇒ TT in the kernel on the pairs C80 covers; C80 itself not stated in Lean); reviewed once, 0 blocking / 0 major; no joinable pair; RTA #97 open (notes §137). Stage 545 (R77): **Claim P is proved** in a Lean prototype (disjoint parallel steps; every hole reduced by a complete reduction that fires its head and consumes every argument), and R76's C81 is false (one parallel step can contract the head redex and finish an argument's reduction) [Lean prototype + checked in Python]; the repair C82 (C81 for argument-consuming reductions) gives **C82y ∧ Claim P ⇒ C77 at every side of every TT pair**, so on every schema member [Lean prototype, reviewed once; to be pinned], where C82y allows arguments with a second inert atom (stronger than pure C82; pure C82 ⇒ C77 on {S, y}-terms a paper restriction step); C82 ⇒ C78 and C82 reduced to a no-creation statement C83 [paper, reviewed once]; C82 checked on 403,212 (side, tuple) items and C83 on 399 items, 0 violations, all at the eight P1–P4 sides, C83's evidence all capped; C82, C83 [conjecture]; **the census to 21 leaves** (5.35 % not normalised at N = 21) finds 76 new irreducible twin pairs, all schema members, and the 142 irreducible pairs ≤ 21 are exactly the schema members ≤ 21 [checked in Python, capped, reproduced by the reviewer]; two right-spine laws of twin pairs (Lemmas RB / RT) [paper, reviewed once] and an offset law C84 [conjecture] point at a proof of schema coverage C80; reviewed once, 0 blocking / 0 major; no joinable pair; RTA #97 open (notes §138). Stage 546: **Claim P is a kernel theorem**, and so is **pure C82 ⇒ C77 at every side of every TT pair** (on {S, y}-terms; C82 stated in the kernel over pure S-terms, closing R77 review m1; C82 ⇔ its y-form at TT sides), with instances at P1–P4 and at a 20-leaf Θ pair; R76's C81 is refuted in the kernel in both its τ′- and y-forms, so the relaxation of C82 that allows pending, unconsumed arguments is false; Lemma RB (right-spine nesting of arity-1 twins with a free atom) is a new kernel theorem, while Lemma RT turns out to be R60's ω-EQ, in the kernel since Stage 515 (R77 had missed the link) [kernel, 101 theorems pinned]; the converse of Proposition R is closed modulo pure C82; C82, C83, C84 [conjecture]; reviewed once, 0 blocking / 1 major (provenance of RT, fixed); no joinable pair; RTA #97 open (notes §139). Stage 547 (R78): **C82 is false on an infinite family of TT sides** — at side 1 of every Θ(S (S (S S) Y), Y) the normal argument p = B_s never shows τ_s, yet τ′ p reaches τ_s as an argument in three steps — and so are **C77, C78 and C83 in their every-TT-side form** [Lean prototype + checked in Python, reproduced by the reviewer]; C77 / C78 as registered at P1–P4 stay open, and the kernel implication `c77At_of_TT` stands but is vacuous there; the failure **reaches the A\* route**: at Θ(S (S (S S) S), S) side 1 there are H-rejected twin-free one-hole contexts (smallest `S S S y B_s`) with ¬H₁, so C75 / C76 carried to schema members fail at side 1 and non-joinability there rests on H₂ alone [open; capped searches only]; the failures need condition (δ) (3 of 284 sides), C86 (C82 at (δ)-free sides) [conjecture]; Lemma X, the anchor theorem and Theorem RS locate every possible creation of τ_s [paper, reviewed once]; C78 / C82 for every k on the V₀ class at 208 of 284 sides [checked in Python; 35 saved + 3 rebuilt certificates reproducible, 172 checked in the worker and not kept]; reviewed once, 0 blocking / 0 major; no joinable pair; RTA #97 open (notes §140). Stage 548 (R79): the 13 H₁-failing contexts at Θ(S (S (S S) S), S) side 1 are **separated** — H₂ holds at each, by a vacuous one-sided certificate on the pure C[τ¹] (τ² occurs in no reduct), `H2Theta.sep_all` via the tracked `not_joinable_of_oneOK₂` [Lean prototype, reviewed once; to be pinned]; at P and at the Θ family / Ω₀ pairs every one of the 687 H₁-failing records (679 contexts) found is H₂-certified, and within the tested ranges H₁ failures were found only at the C82-failing (δ) pairs [checked in Python, reproduced by the reviewer]; where the one-sided completion diverges a two-sided PP certificate separates (`S (S S) S (S y) S`); **C87** (H₁ ∨ H₂ for every H-rejected context twin-free on both sides), the weaker C87^PP (H₁ ∨ H₂ ∨ PP) and C87′ (the (δ) form) [conjecture]; of 48,702 H-rejected non-(N) items H₁ ∨ H₂ is certified at 48,632, PP only at 30 (open cases of C87, `S (S S) S (S y) S` among them), 40 open [open; capped]; the certificate archive is linkable to contexts only by (M) matching; reviewed once, 0 blocking / 0 major; no joinable pair; RTA #97 open (notes §141). Stage 549 (R80): **BEKW Q10 is proved** modulo exactly Theorem B's external hypotheses (top termination, Waldmann 1998; Theorem 14, Waldmann 2000; the classical hnf oracle) — `q10_iff : HnfAut.st t = 34 ↔ NoHnf t` for K-free t, composing the new `Q10Proto.st_eng_eq_34` (δ-chain: gfp {10, 13, 20, 23, 24, 25}, sole loop δ(13, 0) = 13) with the tracked, pinned `Descent.exists_stream` [Lean prototype + tracked `exists_stream`, reviewed once; to be pinned in Stage 550], for Fig. 14 as transcribed in R32; stratum (S2) is empty; deep-equality implies INF equality, the converse is open (**C91** [conjecture]; infinite hnf-only paths exist, 0 mixed groups at hnf-tree depth 10 / 14 ≤ 12 leaves [measured, capped]), so C44′ stays defined by deep-equality; C44′ open: Escape Theorem (an escaping atom makes {X[R]} pairwise INF-equal) and Lemma X (C44′ ⇒ λβη- and extensional-algebra equality) [paper, R80, reviewed once], dichotomy [sketch, fixed]; **C88** (No-Escape), C88′, **C89** (extensional completeness), **C90** (no restricted twins) [conjecture]; hunts for restricted twins, burial and escape found nothing [measured, capped]; reviewed once, 0 blocking / 1 major (INF equality ⟺ deep-equality unproved, fixed); no joinable pair; RTA #97 open (notes §142). Stage 550: **Q10 in the kernel** — `Q10.q10_iff : HnfAut.st t = 34 ↔ NoHnf t` for K-free t, with `st_eng_eq_34`, `q10_terms`, `q10_head`, modulo the K-free hnf oracle, top termination [Waldmann 1998] and `h14` = BEKW Theorem 14 [Waldmann 2000], passed as hypotheses; **erratum**: `HnfOracle` as stated since Stage 426 (specification over all terms) was uninhabitable (`K S S S`), so the kernel versions of Theorem B / C for terms, `exists_stream`, `exposure_*` and the six pinned descent lemmas were vacuous until this stage's fix (specification over K-free terms; regression control `HnfOracleAll.empty`; satisfiability checked at meta level, `probes/lean_checks/OracleNonempty.lean`, guarded by pytest only), paper results unaffected; relabel (re-review m1): `ACd.ac`, `decidable_of_AC`, `joinable_or_not_of_AC` rest on AC (C51), believed false modulo PP and Proposition T (notes §124), hence vacuous if so; Q10 axioms within [propext, Quot.sound] [kernel], for Fig. 14 as transcribed in R32; R79's 13 H₂ separations at Θ(S (S (S S) S), S) pinned (`TwinH2Theta.sep_all`, generated from a committed fixture, tied to `TwinTT.tt_theta`; twin-freeness labels per R79 review n4) [kernel]; C44′, C87, C88–C91 open; no joinable pair; RTA #97 open (notes §143). Stage 551 (R81): **C91 proved** modulo q10_iff's hypotheses — the pair gfp of BEKW-state disagreements along infinite hnf-only paths over `HnfAut.tab` is empty (arity-1 hnfs literal, unary runs finite; recomputed independently by the reviewer) [paper + checked in Python, reviewed once; the kernel needs a rank certificate], so **deep-equal ⟺ INF-equal**; C88 (No-Escape) attacked by the nesting potential: nest never increases under S steps and drops at hnf nodes [Lean prototype `Nest.lean`, reviewed once, to be pinned], No-Escape holds on the hnf part, C88 ⟸ Lemma N and an escape forces a Lemma N failure at a no-hnf node of depth ≤ nest(X[a]) (greedy descent; review m1) [paper, R81, reviewed once]; **Lemma N is false** (P₀ = `S (S (S S)) (S (S S)) (S S) S` has an infinite p-path, the F family Bᵐ c (Bⁿ c) S) [Lean prototype (p-path) + paper + Python], yet C88 holds at P₀ a (INF depth 2); escape ⟸ a closed term with INF T∞, comb lemma [paper, R81, reviewed once], **C92** (no T∞) [conjecture], complete state-23 depth ≤ 5 for terms ≤ 16 leaves [measured, capped]; extensional S-algebras of sizes 1–7 (1, 0, 0, 2, 4, 7, 11) all constant on no-hnf terms, no evidence for C89 [checked in Python; ≤ 5 reproduced]; C44′, C88, C88′, C89, C90, C92 open; reviewed once, 0 blocking / 0 major / 1 minor; no joinable pair; RTA #97 open (notes §144). Stage 552 (R82): **C92 proved** — no closed S-term has infinitary normal form T∞ (every `TinfClass`, a gfp condition, is empty; size descent via Div, the last-argument lemma and the sharpened comb lemma Bᵏ(S P)) [Lean prototype `C92P.no_Tinf`, no hypotheses, axioms [propext, Quot.sound], reviewed once; to be pinned with the reviewer's controls `gfp_is_class`, `finite_depth`, `champ_TD5`, via the `Ctx` ↔ K-free `Term` bridge]; Corollary: finite complete T∞ depth [Lean prototype]; R81 Theorem 3 vacuous, the closed-T∞ escape route closed; C88 for closed operators: α/β dichotomy and α-only escapes impossible (Propositions 4–5) [paper, R82, reviewed once], the potential's decrease along α-nodes of mixed α/β escape trees not proved (review m1) [conjecture], Div transfers to escapes; **C93** (C88 for closed operators) registered [conjecture]; (p,P)-depth never 3 to 17 leaves [measured]; poolguard SIGTERM teardown hang to ticket; C44′, C88, C88′, C89, C90, C93 open; reviewed once, 0 blocking / 0 major / 1 minor; no joinable pair; RTA #97 open (notes §145). Stage 553 (R83): **C88 ⟺ C93** — general No-Escape reduces to a closed operator applied to the atom (Lemmas 0, R in multi-atom form, Bk, T, Act; minimal-size induction; no project hypothesis) [paper, R83, reviewed once; node-by-node INF semantics, over Waldmann's INF modulo top termination with an atom]; β-feeding: blocks are atoms, every block is consumed in the next round, the β-successor Z^β is a closed escape but not smaller (3,481 of 8,367 genuine 13-leaf β-roots larger) [paper, R83, reviewed once], C93 ⟺ 𝓔_op = ∅, the C92 descent stops only at β-nodes and β q-children; **C94** (closed-class emptiness) registered [conjecture], C94 ⇒ C93; all 11,765,051 st-23 closed terms of 7–17 leaves show a, depth ≤ 5 [measured, capped; cap-dependent]; C44′, C88, C88′, C89, C90, C93, C94 open; reviewed once, 0 blocking / 0 major / 1 minor; no joinable pair; RTA #97 open (notes §146). Stage 554 (kernel pins): **C92 in the kernel over K-free terms** — `no_Tinf_head` (head reduction) and `no_Tinf_conv` (any reduction) [kernel, no hypotheses], with the reviewer's controls and consistency witnesses; `Nest.lean` (`infinite_ppath`) and `NotC82.lean` (`theta_family`) pinned [kernel]; **C91 in the kernel over hnf bisimulations** — hnf-bisimilar K-free terms have the same BEKW state (`c91`) [kernel over hnf bisimulations, modulo q10_iff's hypotheses; rank certificate over `HnfAut.tab` by `decide +kernel`; the INF ⇒ hnf-bisimulation link [paper]]; kernel-term control `champT_KTD5`, witness `bisim_R2`; 169 theorems pinned in `Audit.lean`; pytest guard for the certificate; reviewed once, 0 blocking / 0 major / 1 minor; no joinable pair; RTA #97 open (notes §147). Stage 555 (docs, R84): **Theorem 2** — if a escapes in Z a then INF(Z R) = A∞ (the all-application tree) for every closed R [paper, R84, reviewed once; modulo TopTerm]; hence **C95** (no closed S-term has INF A∞; the A∞ analogue of C92) [conjecture] ⇒ C93 ⟺ C88; Lemma βS♯ (the fed-back argument is the last argument), Proposition 9 (literal descent), Proposition 10 (β-chains of real escapes are finite) [paper, R84, reviewed once; checked in Python]; C94 open, a C94 counterexample is not by itself an escape; A∞ approximant depth never reaches 5 over all state-34 terms of 8–14 leaves [measured, capped]; reviewed once, 0 blocking / 0 major / 3 minor / 7 nits, all applied; C44′, C88, C88′, C89, C90, C93, C94, C95 open; no joinable pair; RTA #97 open (notes §148). Stage 556 (R85): C95 stays open; **Proposition 11, 11′** [paper, reviewed once]: no finite application-homomorphic abstraction (with or without a sound step relation, ≥ 1 step per unfolding) certifies C95, since the squares of a no-hnf term cycle (BEKW: {34}); the rational τ = S τ τ τ is a C95-class, so C95 needs finite terms; `C95Obstr` [Lean prototype, not in library]; tower family t_k measured depth k + 2 at K = 40…300 [measured, upper estimates; no uniform bound supported or refuted]; **C96** [conjecture] ⇒ C95 [paper]; next C97 (notes §149). Stage 557 (docs, R86): C96 open; **C96 holds for every closed S-term of ≤ 19 leaves** [checked in Python, exact, modulo `HnfAut.noHnf_of_st`; 189,381,761 state-34 terms of 8–19 leaves, independently reproduced for n ≤ 13], with no slack at 17 and 19 leaves; **Theorem U** adepth(t_k) ≤ k + 2 and **Theorem L** adepth(t_k) ≥ 2 for every k ≥ 1 [Lean prototype, not in library; Theorem L choice-free via the reviewer's `lowerL'`]; counter lemma, **Reduction Lemma** [paper, R86, reviewed once]: only residual terms can break an admissible bound; **C97** (the residual step) [conjecture] is equivalent to a size bound on A∞-depth, not a smaller sub-claim, ⇒ C95; **C98** (adepth(t_k) ≥ k + 2) [conjecture]; reviewed once, 0 blocking / 1 major / 5 minor / 6 nits, all applied except nit 2 (untracked prototype); no joinable pair; RTA #97 open (notes §150). Stage 558 (docs, R87): no size bound on the residual cases; **Proposition E** [paper, R87, reviewed once; C95 ⇒ C97 modulo TopTerm]: C97 ⇒ C95, and C95 ⇒ C97 modulo "every closed no-hnf S-term has a permanent item", so a size bound on the residual cases is C95 itself; **Prefix Reduction Lemma** [paper, R87, reviewed once] strictly extends the Reduction Lemma (2,996 of 7,535 residual terms at 12 leaves), certificate form [Lean prototype, not in library; over K-free terms — the submitted version was vacuous (review B1, `K S S S` has no certificate) and was repaired with a kernel-checked witness `BoundBelow F96 10`]; residual census 8–19 leaves [checked in Python, exact upper bounds; SO_H capped]: adepth ≤ 5 at 17 leaves, ≤ 6 at 18 and 19 (C96's bound not met there), maximum certified depth max(4, ⌊(n − 6)/2⌋) for 12 ≤ n ≤ 19; **Theorem U′** adepth(u_j) ≤ j + 1 for u_j = S (S S S S) (S S) C_j [Lean prototype]; minimal obstruction the 9-leaf head class of S S S (S S S) S (S S); **C99** (adepth(t) ≤ max(4, ⌊(|t| − 6)/2⌋)) [conjecture], ⟺ its size-obstructed case at ≥ 20 leaves modulo the item fact; reviewed once, 1 blocking / 1 major / 5 minor / 6 nits, all applied; no joinable pair; RTA #97 open (notes §151). Stage 559 (Lean): the depth prototypes are in the library over kernel terms with ONE `CertItem` / `DepthLE` (`Universality/ADepth.lean`): **Theorem U** (certificate form: `DepthLE (tk k) (k + 2)`) and the period / Theorem L glue (`DepthTower.lean`, choice-free) [kernel, certificate form], **Theorem L in certificate form** (`theoremL`: t_k has no certificate of length ≤ 1, so its certified depth lies in [2, k + 2]) [kernel]; the **Prefix Reduction Lemma** in certificate form with K-free `BoundBelow` and hypothesis witnesses at the parameters used (`boundBelow_ten`, `PRL_prefix_inst`, `PRL_item_inst`; `PRL_item_nohnf_inst`, `PRL_prefix_nonempty_inst`; controls `control_KSSS`, `not_boundBelow_zero`, `control_checkC`, `control_pathB`) and **Theorem U′** (`PrefixRed.lean`) [kernel, certificate form; adepth readings [paper], adepth having no Lean definition]; `AinfClass` with its empty witness, closure facts, the separate `TauClass` control and a bridge to `DepthLE` (`C95Obstr.lean`) [kernel]; 153 theorems pinned in `Audit.lean` (kernel review 0 B / 0 m, minors and nits applied); no joinable pair; RTA #97 open (notes §152). Stage 560 (docs, R88): **AR** reduced by Lemma η and Lemmas 0, A, B to a statement about arity-2 pairs: AR ⟺ no irreducible strict arity-2 twin of shape (Sx, Sxy) or (Sxy, Sxy) (Corollary 5; the shape clause on (Sx, Sx), (SSX, SSX) is vacuous); **Proposition 3** (every free-atom twin pair has equal BEKW states, any arity) and **Proposition 4** (every twin pair is a twin at arity ≤ 2), **Proposition 1** (AR ⟺ AR₀) [paper, R88, reviewed once; Lean prototypes where applicable, six files, 146 theorems axiom-clean, hypotheses inhabited, K-free; the least-arity choice and the conservation step are not in Lean]; C91 is vacuous on twin pairs [Lean prototype]; **C100** (strict twins peel: every strict twin has shape (Sx, Sx) or (SSX, SSX); C100 ⇒ AR) [conjecture], census 954 strict arity-2 pairs ≤ 19 leaves, all of those shapes, 0 strict arity-3, equal states [measured, capped]; **C90** route [sketch, incomplete — mixed escape]: a failure needs the dichotomy recursion, an infinite a-carrying path or a mixed escape (total escape only modulo C88), and the capped exhaustive search cannot reach pair sizes ≥ 19 (twin and conditional pairs start at 19 leaves, `dec` inert, no positive control: required before reliance) [measured, capped]; engine-different core empty within caps at ≤ 14 leaves, C₀[P1] engines not found convertible by literal keys (weak test) [measured, capped]; reviewed once, 0 blocking / 2 minor / 5 n / 6 nits, all applied; stage560/ is 866 MB and must be pruned before any promotion; next free conjecture C101; no joinable pair; RTA #97 open (notes §153). Stage 561 (docs, R89): **Theorem 1** — the cell (Sx, Sxy) of Corollary 5 is empty in every state and at every arity: for closed x, closed normal x′ ≠ S and any y′, (S x, S x′ y′) is a twin pair at no arity (guardedness vs bad occurrences, confluence) [paper, R89, reviewed once; Lean prototype `Cell1.lean`, axioms ⊆ propext / Quot.sound, hypotheses inhabited]; **Lemma η₂** (a common reduct of M₁ c, M₂ c with ≤ 2 copies of c forces M₁ ↓ M₂, so strict arity-2 pairs need ≥ 3) and the **SS-spine exclusion** [paper, reviewed once; Lean prototype; the R56 reading uses the conservation step, not in Lean]; **rigid-tail lemma** [paper, reviewed once]; hence C100 ⟺ no strict arity-2 (Sxy, Sxy) pair, and AR ⟺ no irreducible such pair in the residual class; residual census ≤ 13 leaves: 932 residual sides, 915 of shape S (S S) y of which 10 satisfy C(y), no candidate pair left in states 9, 14, 16, 17, 18 (candidates only in states 8, 10, 20) [checked in Python, capped; no positive control in the Sxy population]; Task 2 restated, item 6 and the localisation of R84 Theorem 2 [sketch]; reviewed once, 0 blocking / 0 minor / 4 n / 5 nits, all applied; next free conjecture C101; no joinable pair; RTA #97 open (notes §154). Stage 562 (docs, R90): **Theorem 2** — S (S S) y with y b c having no 2-argument S-hnf is in no pair strict at arity 2, against every partner (Lemmas L1, FH for every reduction order) [paper, R90, reviewed once; Lean prototype `Thm2.lean`, axioms ⊆ propext / Quot.sound, hypotheses inhabited]; Lemma RT now a Lean prototype; **Proposition T** — the tower sides S tᵢ tⱼ, i ∈ {2, 3, 4}, are pairwise non-twins at arity 2, for all j [paper, R90, reviewed once; Lean prototype `PropT.lean`]; **AR and C100 ⟸ C101** (the residual after Lemma η\*, η₂ and Theorem 2 is the tower class; C101 [conjecture], strictly stronger than AR needs; modulo conservation and Prop 4's least arity); residual census ≤ 15 leaves: 33 residual Sxy sides, all towers, no strict pair with an Sxy side [checked in Python, capped; the control tests only the η₂ filter and the pairing]; reviewer probe at 16 leaves: non-tower residual 0 within caps; reviewed once, 0 blocking / 0 minor / 2 n / 4 nits, all applied; next free conjecture C102; no joinable pair; RTA #97 open (notes §155). Stage 563 (docs, R91): **C101 proved** [paper, R91, reviewed once; Lean prototype `R91C.c101`, axioms ⊆ propext / Quot.sound] — the BEKW model with every atom at state 34, towers = states ≤ 5, four finite certificates; **C(y) ⟺ y a tower** for closed y [Lean prototype]; R88 Prop 1 (AR → AR₀, AR₀ → ¬¬AR) and the least-arity choice (`collapse`) in Lean; the (Sxy, Sxy) cell a Lean theorem (reviewer's `CellSxy.lean`); hence **AR (a C44′ prerequisite) and C100 are proved on paper, modulo conservation** [paper, R91, reviewed once, modulo conservation (literature theorem, term-wise form; to be a stated hypothesis or proved in Lean)], not a single Lean theorem (cross-type dispatch and the GT to Term normal-form link remain); census ≤ 13: residual = the 27 tower sides [checked in Python, capped]; reviewed once, 0 blocking / 0 minor / 4 n / 4 nits, all applied; next free conjecture C102; no joinable pair; RTA #97 open (notes §156). Stage 564 (Lean): **the AR chain is in the kernel** — the reviewed R88–R91 prototypes promoted to `Universality/AR*.lean` (shared notions once, in `ARBase`); **conservation for CL(S) with inert atoms proved** (`ARConserv.conservation`: term-wise WN ⇒ SN, SN as accessibility; was [literature]); glue (GT ↔ Term link, shape dispatch, peels on normal forms) and assembly in `ARCollapse`: `ar0_of_conservation`, `c100_of_conservation`, `ar_of_conservation`, and outright **AR₀ (`ar0`), C100 (`c100`) and AR (`ar`, choice-free: ¬¬ on each pair; R91P1.AR exactly given excluded middle on R56-reducibility, `ar_of_em`) [kernel]**, axioms ⊆ propext / Quot.sound, 393 pins, `probes/test_stage564_ar.py`; reviewed once (0 B, 0 m; n1 R56-reducibility "not known to be decidable", n2 branch-covering instances incl. a joint `cellSxy` instance); AR is a C44′ prerequisite, C44′ open; next free conjecture C102; no joinable pair; RTA #97 open (notes §157). Stage 565 (docs, R92): **Theorem M** — a mixed escape (iii) exists iff C88 fails [paper, R92, reviewed once; no project hypothesis], so (iii) ⇒ ¬C95 modulo TopTerm; **Lemma E′** [paper, R92, reviewed once] corrects R88 §2.4 (finitely many a-carrying items: false, P₀ a) and the wording of R80's Lemma E; **Proposition F** (no silent node, no bare exposed a-node), block transfer [Lean prototype `R92B.transfer_steps`] and **Theorem C** [paper, R92, reviewed once]: C44′ ∧ C88 ⟺ C88 ∧ C102 ∧ C103 ∧ C104, **a case split, not a reduction** (C102 head-hole C44′, C103 infinite exposed tree, C104 common-context form [conjecture; case split, not a reduction]; closed-form C44′ is not known to imply C88); partial escape (ii) happens (P₀ (a S)) and collapses into none of C95, C88, C92, C91; settle census ≤ 9 leaves: 0 candidates [measured, capped; reproduced by the reviewer], 10 leaves: 48 held candidates, not filled; **what resolving RTA #97 needs beyond C44′**: C47 and MH (with their per-pair facts and completeness statements), for **every** arity-1 twin pair — (S3)'s witnesses use irreducible twin pairs and R56-irreducibility is not known to be decidable, so L0's witness family is r.e. only if C47 / MH hold for reducible pairs too or irreducibility is (semi-)decidable — plus (S1) in general [paper, R33] and Q10's external hypotheses (HnfOracle, TopTerm, h14), with `q10_iff` for the deep-equality/signature link; reviewed once, 0 blocking / 2 m / 5 n / 7 nits, applied (reruns on the corrected C₀[a] and the untracked Lean docstring not done); next free conjecture C105; no joinable pair; RTA #97 open (notes §158). Stage 566 (R93): **`h14` in the kernel** — `R93Spiral.h14 : ∀ t, KFree t → ¬ ArgSpiral t` (BEKW Theorem 14, left-spine case; labelled sub-LPO; non-vacuity control `spiralK`) with no hypotheses [kernel, `Universality/NoArgSpiral.lean`]; every library theorem that took `h14` (nine: Theorem B for streams and terms, `recurrence_needs_divergent_item`, `not_literally_periodic`, `st_eng_eq_34`, `q10_terms`, `q10_head`, `q10_iff`, `c91`) has an `h14`-free corollary `_nh` [kernel]; **the Q10 line now rests on `HnfOracle` + `TopTerm` only** (`Q10.q10_iff_nh`, `C91.c91_nh`) (and, for BEKW's printed Fig. 14, on the R32 transcription — rows 22–33 and ∞ hand-copied — being exact, as Q10.lean says); `HnfOracle` is a choice parameter (classically inhabited), so `TopTerm` is the one substantive external hypothesis; TopTerm hard [sketch], HnfOracle classically inhabited, its removal from `q10_iff` plausible [sketch]; reviewed once, 0 blocking / 0 m / 5 n / 6 nits, applied; kernel review 0 B / 0 m / 3 n / 3 nits, applied (binder order of `c91_nh`; Lean-side guard `NoArgSpiralGuard.lean`; transcription caveat); next free conjecture C105; no joinable pair; RTA #97 open (notes §159). Stage 567 (R94): **Q10 and C91 rest on `TopTerm` ONLY** [kernel, `Universality/OracleFree.lean`] — `R94.q10_iff_top : TopTerm → ∀ t, KFree t → (st t = 34 ↔ NoHnf t)` and `R94.c91_top` with no `HnfOracle` and no `h14` (plus, for BEKW's printed Fig. 14, the R32 transcription being exact): `st t = 34` is decidable, so a finite refutation with constructive ¬¬-excluded-middle on head normalisation suffices (≤ 7 rank rounds, then a loop block closed by strict operator shrinking); the Q10 line does not need BEKW Theorem 14 (review m1; same likely for `Q10.st_eng_eq_34` [sketch]); `q10_head_nn` gives the hnf half double-negated (the `∃` form needs Markov or classical logic); Theorems B / C for terms still rest on `O` + `TopTerm` (stream conclusion), and Theorem B with general bounded items on `h14` [kernel]; C105 [conjecture, constructive only] registered; reviewed once, 0 blocking / 1 m / 3 n / 3 nits, applied; next free conjecture C106; no joinable pair; RTA #97 open (notes §160). Stage 568 (R95): **BEKW Q10 for K-free terms is a KERNEL THEOREM with no hypotheses** — `R95.q10_iff : ∀ t, KFree t → (st t = 34 ↔ NoHnf t)` [kernel, `Universality/TopTermination.lean`], modulo only the R32 transcription of BEKW's Fig. 14 table when read as a statement about BEKW's printed automaton; C91 likewise (`R95.c91`, over hnf bisimulations; the INF link stays [paper]): head-reduction top termination is proved (`R95.topAcc : KFree (G b) → TopAcc G b`, the core of Waldmann 1998 Thm 7.3.6 + 7.5.10, formalised from the thesis' hand argument; `noInfRootChain`), and the library's `TopTerm` follows from `HnfOracle` (`topTerm_of_oracle`) or `MarkovHead` (`topTerm_of_markov`); every library `TopTerm` consumer also takes `HnfOracle`, so none is conditional on `TopTerm` any more (Descent / Theorems B, C for terms, Exposure, the `_nh` theorems rest on `HnfOracle` only, plus `h14` [kernel] where stated); `Descent.exists_stop` uses `TopTerm`'s ∃ n positively; C106 is an open question (no constructive proof of `KFree t → st t ≠ 34 → HasHnf t` known; Markov's rule, if admissible, would answer it), not a conjecture of independence; reviewed once, 0 blocking / 3 m / 3 n / 4 nits, applied; 80 pins. **RTA #97 is still open**: Q10 settles head normalisation, not convertibility of head-divergent terms; what remains is C44′ (via C88 ⇐ C95, and C102–C104), C47 + MH for every arity-1 twin pair (or semi-decidable irreducibility), and (S1) in general; next free id C107 (notes §161). Stage 569 (R96, synthesis): the RTA #97 dependency graph after Stages 559–568 — RTA #97 ⇐ L0 + (S1) + (S2) empty [kernel] + (S3) ⇐ C44′ ∧ C47∞; the heterogeneous edge "H-accepted ⇒ fillings joinable" is [paper, easy, R58] (`C45.joinable_of_Hacc` is homogeneous); Lemma RD (C107: H-rejection preserved under twin-decomposition refinement) is **refuted** (C = □ (S □ S) S, τⱼ = S (S S κⱼ), D = S (S S □)); its arity-1 restriction is C108 [conjecture]; reviewed once, 1 blocking / 2 m / 5 n / 4 nits, applied. **RTA #97 is still open**; the open core is C44′ and C47∞ (C47 ∧ MH for normal distinct arity-1 twin pairs; or for irreducible pairs + C108); next: the C102 sensitive census at 19–24 leaves; next free id C109 (notes §162). Stage 570 (R97, census): the first C102 / C44′ census at twin-pair sizes |R| + |R′| = 19–24, through one code path (`lib570.classify`) with positive controls (C₀[P1]'s block pair and all 7 in-range twin pairs ≤ 13 leaves flagged in the C₀ contexts) — **0 candidate counterexamples within caps**, exact over the processed class pairs (all contexts ≤ 5 leaves, head-hole W ≤ 5, a 2.4 % sample of W = 6; closed normal fillers, the same R in every hole; 10 timed-out jobs excluded); 9 survivors all convertible (replayed), 187 twin-gen hits all arity 1 and H-accepted; H-rejected small contexts are common but none makes twin fillings deep-equal, so the census is silent on the C₀-like large-W region; reviewed once, 0 blocking / 3 m / 6 n / 5 nits, applied. **RTA #97 is still open**; next: W from head reducts of H-rejected, deep-equal-making contexts; next free id C109 (notes §163). Stage 571 (R98, H-rejected deep-equal-making contexts): the contexts that are certified H-rejected (kernel `CertAut.Hacc`) and make P1's fillings deep-equal on R97's ladder and on WIDE rungs to depth 20 (S-hnf cores) are **1,171 loosely tower-like one-hole cores ≤ 14 leaves**, none multi-hole ≤ 10 — this locates where C44′'s positive (twin) instances live, not where a counterexample could live; R97's 8-rung ladder is too narrow (width) and wrappers consume rung depth; adversarial, non-normal and multi-filler fillings of the 73 filled representatives and 25 fixed pairs on all 1,171 cores give **0 candidate counterexamples within caps** (40 14-leaf representatives and 133 S-hnf-both-arguments classes unfilled); R97's 10 timed-out jobs complete with 0 candidates; reviewed once, 0 blocking / 6 m / 7 n / 3 nits, applied. **RTA #97 is still open**; next: fill the unfilled strong classes with depth-adjusted rungs and a checkable tower predicate; next free id C109 (notes §164). Stage 572 (R99, from census to proof): the TOWER shape (hole path with a factor over {S (·), S A (·)} with ≥ 2 unary S) holds on all 1,171 strong cores and the 67 kernel deq contexts but is necessary, not characterising; on every context X whose atom occurs in 𝒯_X = INF(X[a]) and is always applied to ≥ k arguments (AA_k), **Theorem F** [paper, reviewed once]: INF(X[R]) depends on R only through Ψ^k_R = INF(R x₁ … x_k) (Corollary F1: equal Ψ ⇒ INF-equal fillings, deep-equal only if C91); **Theorem R** decomposes the twin-generated form of C44′|_X into **C109** (injectivity of Ψ ↦ INF(X[R]), per context) ∧ **C110** (Ψ-closure, proved classically on the Ψ-finite stratum via kernel AR) — a chaining of two conjectures, not a reduction by a proved step; C44′ on C₀ holds on the Ψ-finite stratum given AA₂(C₀) ∧ C109_{C₀}, both unproved (AA₂(C₀) checked only through depth 6); C44′ is not proved for any context; reviewed once, 0 blocking / 8 m / 10 n / 5 nits, applied. **RTA #97 is still open**; next: AA₂(C₀) and C109_{C₀}; next free id C111 (notes §165). Stage 573 (R100, AA₂(C₀)): **Theorem A** [paper, reviewed once; finite part Lean prototype; limit via literature (UN∞)]: the atom version of the kernel's W13 grammar is peel-closed, so every atom in INF(C₀[a]) has ≥ 2 arguments and k(C₀) = 2 exactly, also for every member k ≥ 3 of the C30 tower family (Theorem A_k); what C44′|_{C₀} rests on is **unchanged** (R99 as corrected needed no AA hypothesis for the INF-form chain: C111 alone, classically, on the Ψ-finite stratum; C109_{C₀} ∧ C110₂ in general), but Theorem F, Lemma Sk and a tiling of INF(C₀[R]) (Theorem T) now apply to C₀ unconditionally; Lemma H (C₀[R] has an hnf iff R x₁ x₂ has an S-headed one) and Lemma I on paper, with a head-step gap (the Lean regress proves reachability only); C109_{C₀} not proved — no candidate found among closed normal fillers ≤ 12 leaves, the grouping resting on heuristic items for 99.9 % of fillings; C44′|_{C₀} a C102 instance, not C103; C44′ is not proved for any context; reviewed once, 0 blocking / 3 m / 9 n / 5 nits, applied. **RTA #97 is still open**; next: C111 by a two-filler synchronisation invariant; next free id C112 (notes §166). Stage 574 (R101, C111 on C₀): **C111 proved on the atom-headed Ψ-finite stratum** [paper, R101, reviewed once]: for closed normal fillers R, R′ with R x₁ x₂ normalising to an atom-headed N, INF(C₀[R]) = INF(C₀[R′]) forces R′ x₁ x₂ to have no S-headed hnf and no atom-headed hnf of another root type, and, if it normalises, to have normal form N (Theorem RS: the exact round structure of the item stream; Theorem B: equal root type ⇒ equal Ψ², by reading every argument in every round; Theorem D: the root type is readable); hence the **first slice of C44′ on C₀ assuming no open conjecture** [paper, R101, reviewed once; classical; not kernel]: both fillers normalising atom-headed (≥ 98.5 % of fillers ≤ 12 leaves [measured, capped], ≈ 97.05 % of pairs), the slice proved being somewhat larger; the weakest links are RS's general-K item terms (paper only above K ≈ 6) and two standard unformalised steps; R80's Q10 caveat is discharged by the kernel `q10_iff`; a head-step regress (Lean prototype `R101H`) closes R100's gap, with the lifting to the filler and the INF of headless states on paper; an exact evaluator separates all Ψ-finite pairs ≤ 14 leaves (64,622 distinct Ψ²); still open on C₀: C112 (S-headed Ψ²), C113 (atom-headed N, non-normalising R′), and C109_{C₀} with C110₂'s non-normalising case where neither filler normalises; C44′ is not proved for any whole context; reviewed once, 0 blocking / 3 m / 10 n / 4 nits, applied. **RTA #97 is still open**; next: C112 (prove the S-headed chain first), C113, the tower family; next free id C114 (notes §167). Stage 575 (R102, C112 and the hnf strata on C₀): **C112 proved** [paper, R102, reviewed once]: by BEKW's variable-tail-terms (Def. 24, Prop. 25), R x₁ x₂ has an S-headed hnf iff R is one of the chain S, S S, S (S S), … (normal form S Fₙ Fₙ₊₁, Fibonacci trees; confirmed on all 490,912 fillers ≤ 16 leaves), and an item-index invariant separates each such filler from every other; Theorems B and D extend to infinite Ψ² with an atom-headed hnf (D∞, B∞, through a rendering lemma for infinite pieces that carries R99's UN∞ citation gap, not through R99 Theorem F), so **C109_{C₀} holds on every pair whose R x₁ x₂ both have an hnf** and C113's same-root-type half is proved; the C44′ slice on C₀ grows accordingly [paper, reviewed once; classical], with dependency chain L1–L15 whose weakest links are the general-K item terms and the UN∞ citation; an exact evaluator certified by the kernel hnf automaton separates all fillers ≤ 14 leaves with different Ψ², normalising or not (reproduced independently by the reviewer, the hardest pair at exactly depth 15); still open on C₀, exhaustively: **C114** (fillers whose R x₁ x₂ has no hnf) together with C110₂'s non-normalising case taken in full (equal infinite atom-headed Ψ² and equal headless Ψ²); on other contexts exact C109_X ≤ 12 leaves only on famCtx 3, 4, 5 (the POS cores need k(X) = 2, unproved); C44′ is not proved for any whole context; reviewed once, 0 blocking / 6 m / 9 n / 4 nits, applied. **RTA #97 is still open**; next: C114, C110₂ non-normalising; next free id C115 (notes §168). Stage 576 (R103, the headless stratum on C₀): **C114 localised, not proved** [paper, R103, reviewed once]: a headless filler's tiles are index-aligned copies of its item stream (copy lemma, on R102's rendering facts extended to headless fillers), one shared atom synchronises every configuration (Lemma P), and Theorems HH and MX settle every pair with such a shared atom; C114 holds on two first-item classes (Corollary HH₁, the second class corrected by the review); the rest is **C115**, equivalent to C114 given HH and MX — a localisation (a counterexample consists of mimics only), not a reduction; C110₂'s non-normalising case is a free-atom head-hole statement of C102's type on □ x₁ x₂ (non-convertible half, not implied by closed C44′) plus AR beyond normal forms (AR∞, convertible half); so **the C₀ route cannot close C44′ on C₀ without a C102-type head-hole theorem with free atoms plus AR∞**, which would serve the general case too, and further C₀-local work is conditional-route refinement; an exact open-term evaluator finds no two non-normalising fillers ≤ 16 leaves with equal Ψ² (vacuous as a test: the smallest non-normalising twin-generated pair has a 17-leaf member) and the exact O-scan finds no C109_{C₀} counterexample ≤ 15; reviewed once, 1 blocking / 5 m / 9 n / 4 nits, applied. **RTA #97 is still open**; next: C110₂ / C102 head-hole directly and AR∞; next free id C116 (notes §169). Stage 577 (R104, AR∞): **Q1 = T(X₀)** (a 15 / 25-leaf member of R54's twin family T(X), X₀ = S (S (S (S S)) (S (S S)))) is joinable at arity 1, its applications have no normal form, and it is not twin-generated (Lemma L: twin-generation of normal pairs is literal), so it **refutes C110_k (all k ≥ 1), C110₂ non-normalising and AR∞** under the project's normal-form hole notion (notes §103, `R91P1.Twin1`) [Lean prototype + checked in Python (independently) + kernel conservation; reviewed once]; with arity-1-joinable holes the convertible half holds for every k (Theorem J, Lean prototype; classical). Q1 **breaks the C109 ∧ C110 route to C44′** (Theorem R and the C₀ plan), and replacing C110 by the joinable-hole variant C117 does not recover C44′; it does **not** refute C44′, which would need deep-equality (C91), non-convertibility and the absence of any twin filling for C₀[Q1₁], C₀[Q1₂] — so C44′ on C₀ is left with no route and P(C44′) is lowered; exhaustive exact Ψ classes ≤ 18 leaves find no INF-equal non-convertible pair; reviewed once, 1 blocking / 4 m / 9 n / 6 nits, applied. **RTA #97 is still open**; next: (a)–(c) for C₀[Q1] or a new decomposition of C44′; next free id C118 (notes §170). Stage 578 (R105, C₀[Q1]): the applied-hole route is closed in the kernel (all-applied reduct ⟺ Certified ⟺ H-accepted; C₀ H-rejected); C₀[Q1₁], C₀[Q1₂] are **non-convertible**, a one-line kernel corollary of Theorem P*A (Stage 500; generic for any same-(st, rh) normal K-free pair, so it says nothing about Q1), independently re-certified by a 67-state tree automaton [Lean prototype] — R104's listing of (b) as open is corrected; the pair is **deep-equal on paper** (INF-equal + the kernel `R95.c91`); it refutes C44′ iff it has no NfTwin1 twin filling (C118), the single open question; C44′ not refuted and no new reason to lower P(C44′); C119 withdrawn (= C43, known on L(H) ∪ P ∪ P*A); reviewed once, 0 blocking / 4 m / 7 n / 5 nits, applied. **RTA #97 is still open**; next: C118 (P*A exposure lead, INF-level Lemma L); next free id C119 (notes §171). Stage 579 (R106, C118): **C118 proved** [paper, reviewed twice] — (C₀[Q1₁], C₀[Q1₂]) has no NfTwin1 twin filling (marked twin system + Gross–Knuth cofinality `TwinGK.cofinal_dev`, persistent normal right-spine node Z[Q1ᵢ] via `nodeAt_normal_persist`, case split via C60, ω-EQ, conservation; weakest input (F1), R104); hence **C44′ is refuted** [paper, R106, reviewed twice; deep-equality paper only (R81 §4, UN∞, R99 F1, R100 Thm A, INF ⇒ hnf-bisim; u₁, u₂ have no hnf, so `R95.c91` contributes only below the root); non-convertibility kernel (not_joinable_of_inPStarA + c30_inPStarA)]; C44′cc and C102 fall with the same labels; C89 survives; the route RTA #97 ⇐ C44′ ∧ C47∞ is dead as stated, the pair having a kernel separation; new conjectures C119 (new; ≠ the withdrawn R105 C119: C44′ with free-atom `TwinAt 1` holes) and C120 (C47∞ for such holes; its same-pair part = C43, kernel on L(H) ∪ P ∪ P*A); reviewed twice, A 0 B / 1 m / 6 n / 3 nits, B 0 B / 3 m / 7 n / 1 nit, applied. **RTA #97 is still open**; next: C119 / C120; next free id C121 (notes §172). Stage 580 (R107, synthesis): the route is rebuilt with joinable (free-atom `TwinAt 1`) holes — **RTA #97 ⇐ kernel + reviewed paper + C119 + C120(irr) + Proposition A** [paper, R107, reviewed once]: the witness family is r.e., joins of fillers are exhibited and never decided, soundness needs exactly C120(all), completeness C119 + "H-accepted ⇒ joinable"; **Proposition A** [paper + checked in Python (reproduced independently); reviewed once] — a normal hole-unapplied refinement D with every D v H-accepted has mval 1, so C120(irr) ⇒ C120(all) and C47∞(irr) ⇒ C47∞(all), R96's r.e. gap is void and C108 is not needed; **Theorem R′** [paper, reviewed once]: C119|_X ⟸ C109_X ∧ C117^nc_k; C119 is not trivial; the TwinAt 1 → TwinPair bridge is kernel (`TwinEQ.FreeTwin.twinPair`; earlier recorded as paper), as is twin-rule irrelevance (`FreeTwin.c42_eq_c43`); correction: C120's same-pair part is kernel only on L(H) ∪ P for every TwinPair, on P*A only modulo rh-EQ / rh-SUF (C60, open) — the Stage 579 "L(H) ∪ P ∪ P*A" above is wrong for P*A; C120 ⇒ C47∞, so the new soundness half is strictly stronger than R96's and must cover non-WN-application holes; P(C120(irr)) ≤ P(C47∞), route joint ≈ 0.2 or less (judgement); C119, C120 [conjecture]; reviewed once, 0 B / 3 m / 10 n / 3 nits, applied. **RTA #97 is still open**; next: stress-test C119 first, then C120 (heterogeneous P*A, rh-SUF), then the kernel bundle; next free id C121 (notes §173). Stage 581 (R108, C119 hunt): C117^nc_{1,2} has no instance ≤ 21 leaves [checked in Python, exact; 956 certificates independently re-checked] — vacuous for C119, the range has no non-convertible Ψ-equal pair; the first generator not built from twins (blind INF collisions over G ≤ 20 and all closed ≤ 18 at st 34, 98.0 M kept representatives) finds only the known C₀[P1], twin-generated with C₀ H-rejected [checked in Python; independently sampled by the reviewer; the author did not re-check the ~575k certificates, the G anagp ran with superseded code and the all ≤ 18 unresolved classes were not preserved]; **C119 survives** [conjecture, no counterexample in searched families], but no searched family can contain a Q1- or R106-type pair, so this adds essentially nothing on C119's open part; reviewed once, 0 B / 5 m / 7 n / 5 nits, applied (including a serious polling-rule breach on lefford, disclosed). **RTA #97 is still open**; next: a blind generator at 24–34 leaves on persistent-spine contexts, then the R106 mechanism with joinable holes, then C120's mixed-pair part; next free id C121 (notes §174). Stage 582 (R109, rh-SUF for joinable pairs): every FreeTwin (joinable TwinAt 1) twin pair satisfies rh-SUF unless one side is an S A B-chain extension of the other and neither application normalises [Lean prototype `R109Proto.rhSuf_or_sabExt`, axioms ⊆ [propext, Quot.sound]], so C120's same-pair part holds on L(H) ∪ P ∪ P*A for every other FreeTwin pair, and its residual on P*A is implied by the new **C121** [conjecture]: no FreeTwin pair has that shape — no counterexample with τ₁ ≤ 15, a ≤ 6, k ≤ 2 (69.7 % of candidates already kernel-excluded by `FreeTwin.st_eq`, the 116,550 others Ψ¹-separated; weak evidence); on known joinable pairs the theorem adds nothing beyond rh-EQ; a capped mixed-pair test of C120 [measured, capped; normalising fillers only] finds 0 joins among 11,736 distinct mixed pairs (≈ 47 % of rows undecided, NfTwin1 fillers only, sensitive only to twin-rule joins, Q1-type holes untested); reviewed once, 0 B / 2 m / 6 n / 3 nits, applied. **RTA #97 is still open**; next: port R109Proto, then C121, then Q1-type holes in the mixed-pair test; next free id C122 (notes §175). Stage 583 (R110, promotion): R109's theorem is now kernel — `Universality/JoinRhSuf.lean` (`JoinRhSuf.rhSuf_or_sabExt`, `rhSuf_of_freeTwin(_nf)`, `joinable_iff_Hacc_on_FH_freeTwin`; `rhSuf_of_C121`, `joinable_iff_Hacc_on_C121` with C121 an explicit hypothesis; 32 theorems pinned, axioms ⊆ [propext, Quot.sound]), so C120's same-pair part on L(H) ∪ P ∪ P*A holds in the kernel for every FreeTwin pair that is not an S A B-chain extension; on paper [R110, not reviewed] a descent lemma reduces C121 to chain extensions whose top layer or lower-side function reaches a 2-argument S-hnf (C121 ⟺ C121ᴿ), a large residual. **RTA #97 is still open**; next: C121ᴿ, Q1-type holes in the mixed-pair test; next free id C122 (notes §176). Stage 584 (R111, reviewed once): C121 ⟸ C122 — the rightmost INF path of τ x (t_{j+1} = final root-chain argument of t_j) and its length L are joinability invariants (Lemma J), and a chain extension whose lower side has finite L(τ₁ x) is not joinable (Theorem A) [paper, R111, reviewed once; kernel ingredients: CR on GT, `headSteps_of_hnf`, `hnf2_of_joinable`, `q10_head_nn`, `noHnf_of_st`; only the GT/Term bridge on paper]; the new **C122** [conjecture; checked ≤ 19] says every closed normal τ has finite L(τ x) (x inert; false with x := S), verified for all 10,237,540 closed normal τ ≤ 19, so C121 holds for every FreeTwin chain extension with τ₁ ≤ 19 leaves; R110's descent lemma confirmed and subsumed; review 0 B / 2 m / 8 n / 4 nits, applied (infinite-path count 33 → 17). **RTA #97 is still open**; next: kernel formalisation of Lemma J / Theorem A over `GT`, then C122; next free id C123 (notes §177). Stage 585 (R112, reviewed once): C121 ⟸ C122 is now a Lean prototype — `R112Proto.c121_of_c122 : C122 → JoinRhSuf.C121` [Lean prototype, reviewed once; axioms propext, Quot.sound] (`probes/prototypes/stage585/R112Path.lean`), via a relational path (`Stuck G` over all reducts) for which Lemma J and Lemma P need only kernel CR on `GT`, Theorem A, and `HPath.rpath` from the paper's head-reduction path (head normalisation re-proved on `GT`); the stronger `c121_of_c122R` needs only the relational C122R; `rpath_iff_reduct` / `rpath_of_nf` hold for C122R [Lean prototype] and for C122 only via the unformalised RPath → HPath [paper]; Proposition S [paper, R112, reviewed once; checked for 7,616 τ ≤ 14] splits L(S c d x) when d x has no S-headed hnf; the new **C123** [conjecture; checked k = 1, 2; k = 3 degenerate] (finite INF right path of c x₁ … x_k, c closed normal K-free) is the natural induction hypothesis; review 0 B / 1 m / 6 n / 3 nits, applied. **RTA #97 is still open**; C122 is the only open input to C121; next: kernel promotion, then C122 / C123; next free id C124 (notes §178). Stage 586 (R113): C121 ⟸ C122 is now a kernel theorem — `RightPath.c121_of_c122 : C122 → JoinRhSuf.C121` [kernel; axioms propext, Quot.sound] (`Universality/RightPath.lean`, promoted from the reviewed R112 prototype; imports only `JoinRhSuf`; 75 theorems pinned in Audit; review clashes renamed, e.g. `Stuck` → `RStuck`; C122 / C122R only as explicit hypotheses, bound variable `X`). **RTA #97 is still open**; C122 is the only open input to C121; next: C122 / C123; next free id C124 (notes §179). Stage 587 (R114, reviewed once): C122 is now checked exhaustively for every closed normal τ ≤ 25 leaves (4,945,087,837 terms, all paths finite) [checked in Python, exhaustive ≤ 25, independently sampled; stops by kernel `noHnf_of_st` + R111 Fact 1]; Theorem W [paper, R114, reviewed once] shows C122 ⟺ C123 (L(c x₁ … x_k) = L(W^{k−1}(c) x) − 3, W(c) = S c (S (S S S) S)) via Lemma Abs (inert substitution); Reduction K [paper, R114, reviewed once] (submitted as C125, id retired) reduces C122 to the residual class 𝒦 (d x S-headed, or d = d₀); Lemma XNC corrected with invariant (I) (review m1); the new **C124** [conjecture; checked ≤ 25] bounds L(τ x) ≤ |τ| + 1 and the path stack by |τ| − 2; review 0 B / 2 m / 7 n / 3 nits, applied. **RTA #97 is still open**; C122 is the only open input to C121; next: non-inert excursion arguments, Lean Lemma Abs / Theorem W; next free id C126 (notes §180). Stage 588 (R115, reviewed once): **Theorem RPO** [paper, R115, reviewed once] — with Waldmann's right-spine labelling and recursive path order (BEKW Thm 14) the labelled path terms strictly decrease, so an infinite path of τ x needs unbounded right-spine labels, and C122 ⟺ sup_j R(t_j) < ∞ (with top termination via kernel `R95.topAcc` and rightmost leaf x on every path term, review m1; no bound on intermediate labels needed); measure test [checked in Python, exhaustive ≤ 13, reproduced independently; RPO 0 failures to n = 15]; the new **C126** [conjecture; checked ≤ 17] bounds open subterms of path terms by rs ≤ |τ| − 2 and implies C122; **C127** [conjecture; checked ≤ 15] restated on an explicit computation sequence (false at n = 11 under a pure-head-reduction reading); literature: C122 not found; review 0 B / 2 m / 5 n / 4 nits, applied. **RTA #97 is still open**; C122 is the only open input to C121; next: Lean labelled RPO / Theorem RPO, C127 as an invariant; next free id C128 (notes §181). Stage 589 (R116, reviewed once): C126 **not proved**; **Theorem K126** [paper, R116, reviewed once] — for τ = S c d with d x inert, oP(τ) = max(1, A(c), oP(d)), so C126 holds for all τ iff it holds on the residual class 𝒦, and off 𝒦 the excess over n − 2 strictly drops (oP ≤ n − 3 off 𝒦 only if C126 holds on smaller 𝒦-terms, review m1) [checked in Python on all 7,616 inert-d τ ≤ 14, reproduced independently]; **Lemma N** [paper, reviewed once]: C127 ⟺ every contracted redex has rs(r) ≤ n − 3; **Lemma P** [paper, reviewed once]: on reducts of τ x the pair potential Φ_c cannot rise at a closed-operator step; the new **C128** [conjecture; checked ≤ 15] bounds closed-operator nodes by |f| + rs(a) ≤ n − 2, leaving C126 ⟺ the open-operator bound; the natural stronger invariants (material bound, pair potentials) fail at n = 13; review 0 B / 3 m / 9 n / 5 nits, applied. **RTA #97 is still open**; next: C128 on closed-operator chains, the open-operator redex S p q r with p closed, Lean Proposition S; next free id C129 (notes §182). Stage 590 (R117, reviewed once): the mixed-pair part of C120 on **two-label** contexts in which one label is only applied in some reduct reduces exactly to the same-pair part on the derived context (`mixed_iff_same`, `c120mixed_of_c43` [Lean prototype, reviewed once; two-label]), and is proved where that context lies in L(H) ∪ P ∪ P\*A and on the kernel MH / Θ certificate families, Q1 included; so C120(mixed, 2 labels) ⟸ C120(same-pair) ∧ C129(2 labels), with the new **C129** [conjecture] stated for any number of labels (no label only applied in any reduct) covering the rest of C120's mixed part; the kernel's general `TwinRouteH.not_joinable_of_certOKH` gives C129 a per-certificate route (review m1); a capped Q1 mixed test finds 0 joins among 93,149 distinct mixed pairs, blind to class-B joins by construction (9,924 / 12,572 class-B rows exactly separated); review 1 B / 2 m / 8 n / 3 nits, applied. **RTA #97 is still open**; open core {C119, C120 same-pair residue, C129}; next: port `R117Proto`, class-B certificates, the induction on labels; next free id C130 (notes §183). Stage 591 (R118, reviewed once): the mixed-pair part of C120 on **any number of labels** reduces exactly to the same-pair part plus C129K by induction on label occurrences — `c120mixedK_iff : C120mixedK ↔ C120same ∧ C129K` [Lean prototype, reviewed once; axioms propext, Quot.sound; all three restricted to non-SS pairs], the `→` direction trivial, the content `c120mixedK_of` (eliminate a label only applied in some reduct by its M-value-4 side, keeping joinability and the label-blind H verdict, recurse); C129K is C129 restricted to non-SS pairs, not a strengthening (review m1), non-vacuous (reviewer `CB_hyps`), with its content in non-normal class-B contexts (n2); the per-label SS restriction needs Free.Reducible ⊆ R104's J-reducibility, an unstated [paper] obligation now in the open core (m2); witness `w3lab` (3 labels, Q1 / P1 / Q1 swapped) not joinable; review 0 B / 2 m / 8 n / 3 nits, applied. **RTA #97 is still open**; open core {C119, C120 same-pair residue, C129K (non-normal class B), the SS / J-reducibility link}; next: class-B certificates on non-normal contexts, port `R118Proto`, the J-reducibility link; next free id C130 (notes §184). Stage 592 (R119): the R117 / R118 mixed-pair prototypes are kernel theorems in `Universality/MixedTwin.lean` — `MixedTwin.mixed_iff_same`, `c120mixed_applied`, `mT4_side`, `c120mixedK_iff : C120mixedK ↔ C120same ∧ C129K` [kernel; axioms ⊆ propext, Quot.sound; non-SS pairs; all 96 theorems pinned in Audit.lean]; the SS / J-reducibility link holds for FreeTwin SS pairs (`E = S S □` around a FreeTwin pair, `jred_of_ss`, `peel`) [Lean prototype, not reviewed]. **RTA #97 is still open**; open core {C119, C120 same-pair residue, C129K (non-normal class B)}; next free id C130 (notes §185). Stage 593 (R120): the per-label SS restriction of the mixed-pair C120 is removed in the kernel — `Universality/MixedTwinSS.lean`: `hacc_wrap` (the `S S`-wrap of a label preserves H), `c120mixedAll_iff : C120mixedAll ↔ C120mixedK`, hence `C120mixedAll ↔ C120same ∧ C129K` with SS labels allowed [kernel; axioms ⊆ propext, Quot.sound; 28 theorems pinned]; `ss_split` is an iff; this corrects Stage 592: the C120(all) SS residue is not open (no paper step, no Proposition A, no J-reducibility; `jred_of_ss` non-load-bearing; `Free.Reducible ⊆ J-reducibility` neither proved nor needed). **RTA #97 is still open**; open core {C119, C120 same-pair residue, C129K (non-normal class B)}; next free id C130 (notes §186). Stage 594 (R121, reviewed once): C129K reduces to all-bare contexts — `iff_bare : C120same ∧ C129K ↔ C120same ∧ C129Kbare` [Lean prototype, reviewed once; axioms ⊆ propext, Quot.sound]; C129Kbare holds on contexts with a normal all-bare reduct, and S-exposure separates unconditionally (`not_joinable_of_sx`); the R118 review's "normal class-B fillings are distinct normal forms" is false for non-bare contexts (`Cn = y₀ y₁ y₀`), and C129K on normal non-bare class-B contexts is not proved directly; census: the terminal class is fully routed at good σ (k = 2, n ≤ 8; k = 3, n ≤ 7, reproduced independently); review B1: "C130 ∧ C57 ∧ C121 ⇒ C129Kbare" is withdrawn (a `Labs` pair sits at state 10 ∉ Σ_good, reviewer's `RevBadState.lean`), C130 is restated at every `Labs`-realisable state [conjecture]. **RTA #97 is still open**; open core {C119, C120 same-pair residue, C129Kbare on non-normal all-bare class-B contexts without an sx reduct}; next free id C131 (notes §187). Stage 595 (R122): the R121 prototype is a kernel module — `Universality/MixedTwinBare.lean`: `iff_bare : C120same ∧ C129K ↔ C120same ∧ C129Kbare`, `c120mixedAll_iff_bare`, unconditional S-exposure separation `not_joinable_of_sx`, C129Kbare on contexts with a normal all-bare reduct [kernel; axioms ⊆ propext, Quot.sound; 58 theorems pinned]; the `S (S S) □` wrap peels like `S S □` (`sss_split` iff, `C120mixedAll ↔ C120mixed3`) [Lean prototype `Peel3.lean`, not reviewed]; on samples the bad states left after both peels are {10, 20}, only from tower wraps `S (S^k (S S)) □`, k ≥ 1 (H-neutral; core direction open). **RTA #97 is still open**; open core unchanged; next free id C131 (notes §188). Stage 596 (R123): the `S (S S) □` peel step is a kernel module — `Universality/MixedTwinPeel.lean`: `sss_split` (iff), `C120mixedAll ↔ C120mixed3`, non-vacuity witnesses, general lifts `S a □` / `S □ a`, the tower wrap `S (S^k (S S)) □` has M-value 1 for every k [kernel; axioms ⊆ propext, Quot.sound; 33 theorems pinned]; correction of §188: nested left / right wraps also reach the bad state 31 via `S (S S Q1ᵢ) S`, which is `Labs3`-admissible and not a tower (kernel witness `st31_*`), so the tower lemma alone does not cover the census wrap set. **RTA #97 is still open**; open core unchanged; next free id C131 (notes §189). Stage 597 (R124, synthesis, reviewed once): R107's soundness statement for the twin-witness family W_J is exactly the kernel `MixedTwinSS.C120mixedAll`, so the (S3) / W_J half of soundness is a kernel iff of two open Props (`C120mixedAll ⟺ C120same ∧ C129Kbare`); the soundness side keeps two paper edges, (S1) conflict-path soundness [paper, R33; cheap kernel port] and the L0 assembly [paper, trivial]; Proposition A is off the route (this supersedes the Stage 580 line's "RTA #97 ⇐ … C120(irr) + Proposition A"); open leaves C119, C43^FT_off, C121 (⟸ C122R ⟸ C122), and C129Kbare on all-bare class-B contexts with no normal form and no `sxB` / `sxF` reduct; Proposition A / Corollary A1 is the general peel but moves the bad-state obstruction into the new conjecture **C131 (C57^FT)**: every side of a J-irreducible non-SS FreeTwin pair has state in Σ_good; corrected implication C120same ∧ C130|Σ_good ∧ C131 ∧ C121 ⇒ C120mixedAll [proposed, not reviewed]. **RTA #97 is still open**; next free id C132 (notes §190). Stage 598 (R125): (S1) is now [kernel] — `Universality/ConflictPath.lean`: an inductive conflict-path relation `CPath` with one constructor per schema lemma (`stNe` ↔ `HnfAut.not_joinable_of_st_ne`, `arity` ↔ `not_joinable_hnf_arity`, B ↔ `HnfSep.not_joinable_hnf_args`, A ↔ `HnfSep.not_joinable_of_outer_st34`), `not_joinable : CPath t u → ¬ Joinable t u` (R33 "every conflict path is a witness"), `not_conv`, and a sound Boolean checker (`check_sound`) with `decide`-certified instances by st / arity / B / A [kernel; axioms ⊆ propext, Quot.sound; 14 theorems pinned]; the converse is not claimed. The remaining soundness paper edge is L0 (trivial assembly). **RTA #97 is still open**; next free id C132 (notes §191). Stage 599 (R126, reviewed once): C119 under joinable holes — Lemma O [paper]: R106's persistent-node obstruction survives FreeTwin holes (ρ < h sub-cases by kernel `JoinRhSuf.rhSuf_or_sabExt`; the ρ ≥ h sub-case stays open as case (L)); `R126C0.c0_sep` [Lean prototype]: C₀ separates every two distinct normal K-free fillers; Proposition C [paper] is a sandwich on C₀, not an exact reduction — every C119 counterexample there yields a C117^nc₂ counterexample (Theorem R′ at C₀, modulo C109_{C₀} / C114), and a C117^nc₂ counterexample with ¬Zj ∧ ¬(L) is a C119 counterexample; Zj / (L) pairs are of unknown status; context- and filler-level falsification searches in the Q1 range found 0 survivors [checked in Python]. **C119 open; RTA #97 is still open**; next free id C132 (notes §192). Stage 600 (R127, reviewed twice): escape (L) on C₀ — Lemma PS [paper]: the persistent normal right spine of C₀[R] is S, S S, B, B^k Z[R]; Theorem L₀ [paper]: Lemma O's case (L) forces Zj on C₀, so every FreeTwin filling of (C₀[R], C₀[R′]) forces FTD ∨ Zj (not "(L) ⟺ Zj": R126's (L) ⟹ Zj for arbitrary spine-extension pairs stays open, unneeded); Lemma A [paper]: Zj ⟺ conv₂^S (R (S y₃ y₄) y₂ ~ R′ (S y₃ y₄) y₂); Proposition C′ [paper]: {Ψ²eq ∧ ¬FTD ∧ ¬conv₂^S} ⊆ CE ⊆ {Ψ²eq ∧ ¬FTD ∧ ¬conv₂}, so C117^nc₂ ⟹ C119|_{C₀,nf} (mod C109_{C₀} / C114) and C119|_{C₀,nf} ∧ C132 ⟹ C117^nc₂; new conjecture **C132**: for closed normal R, R′, conv₂^S ⟹ conv₂ (evidence ≈ 117 normalising pairs, NN untested); Lemma CS's extension to filling holes refuted; "Q1 one level up" hunt (12.2 M fillings, 1.07 M NN) found 0 candidates [checked in Python]. **C119 open; RTA #97 is still open**; next free id C133 (notes §193). Stage 601 (R128, reviewed twice): **C132 proved** [Lean prototype, modulo a trivial y₂ ↦ x₂ renaming] in the general form `R128.reflect` (substituting a fresh generic S-hnf S y₃ y₄ for an atom reflects joinability, all terms); Zj ⟺ conv₂ and B-tower rigidity (B^a Z[R] x ~ B^b Z[R′] x ⟺ a = b ∧ conv₂) [Lean prototype]; hence on C₀ every FreeTwin filling forces FTD (Theorem L₀′ [paper]), CE = Ψ²eq ∧ ¬FTD and C119|_{C₀,nf} ⟺ C117^nc₂ in R107's form (conv₂ or joinable-twin-generated) with no C132 hypothesis; FTD ⇏ conv₂ (S (S S) (S P1₁) vs S (S S) (S P1₂)); a minimal C117^nc₂ counterexample is NN and not of shape (S a, S a′) or (S S c, S S c′) [paper]. **C119 open; RTA #97 is still open**; next free id C133 (notes §194). Stage 602 (R129, reviewed twice): R128's mixed residual (S a vs S S c′) closed and S S c′ excluded as a partner of S a b (a ≠ S) [paper, on Lean prototype lemmas `R129.no_x1_two`, `R129.no_x1x2`: Ψ²_R has root x₁ x₂ □ iff R = S S c]; (a2) (S a b, S a′) excluded for |S a b| ≤ 21 by an exact τ-shape check (40.6 M terms) [checked in Python]; exhaustive Ψ² collisions of all 221.8 M closed normal R ≤ 22 leaves: 1,959 pairs, all conv₂, 0 candidates, so every C117^nc₂ counterexample has a side ≥ 23 leaves; residual (a1) (S a b, S a′ b′), a, a′ ≠ S, or (a2) with |S a b| ≥ 22. **C117^nc₂ and C119 open; RTA #97 is still open**; next free id C133 (notes §195). Stage 603 (R130, reviewed twice): for (a2) (S a b, S a′), a ≠ S, S a b x₁ x₂ descends to H (x₁ N ⋯, N x₂-free) or J (u′ Y (x₁ Y) ⋯) [Lean prototype `R130.descent_Sab`], and the J junk x₁ Y is an inert atom [Lean prototype `Sim.projs`, `Sim.lifts`, `junk_sim`]; (a2) closed for H-type a at all sizes and for J-type a with an hnf Ψ² root (R81 Theorem 1 at nest 1) [paper, mod TopTerm]; open only for headless J-type roots, |S a b| ≥ 22, where it hinges on C88⁺ (C88 No-Escape, open since Stage 549, for terms with extra inert atoms; C88⁺ ⇒ C88 ⟺ C93 ⟸ C95, converse not established) — the submitted "C133" was withdrawn as C88; (a1) split by descent / root type, no separation, (H, H) → C117^nc₁ slots [sketch]. **C117^nc₂, C88 and C119 open; RTA #97 is still open**; next free id C133 (notes §196). Stage 604 (R131, reviewed twice): for J-type a, the first root round of S a b x₁ x₂ is (α) (no S p q), (βp) (junk-headed p) or (βq) (rigid bottom block x₁ Y v⃗′ x₂); (α) and (βp) are separated at all sizes and (βq) unless both right paths are infinite [paper on Lean prototype `Headless.lean`, mod TopTerm / UN∞; identification Lemma I and path-visit step paper], so (a2) ⇐ C88 ∨ C122 (R114 Theorem W; not subsumed by the route, whose leaf is C121); black-hole substitution (an inert atom replaced by a term with no S-hnf reduct, e.g. Ω₀ = S (S S S) S (S S S)) gives C88⁺ ⟺ C88 [paper on Lean prototype; refines R103 §2.3]; (a1): (α) and (β) terms are never Ψ²-equal, (α, α) pairs are exactly C117^nc₁ instances, an H-type C117^nc₁ counterexample is (★) or yields a smaller one, (H, H) holds for max side ≤ 23; residue (β, β) pairs + (α, α) via C117^nc₁. **C117^nc₂, C117^nc₁, C88, C122 and C119 open; RTA #97 is still open**; next free id C133 (notes §197). Stage 605 (R132, reviewed twice): for Ψ²-equal (β, β) pairs the rigid block pins the top comb slot (Ψ¹-equal top slots; (βq) needs one finite right path ⟸ C122), so top-slot pairs reduce to C117^nc₁ on a smaller pair [paper, mod TopTerm / UN∞] — all 49 (β, β) pairs ≤ 22 are of this kind; the top-slot swap is a sketch with a gap (single-argument comb ancestors), leaving residue (R1)–(R5), not shown exhaustive; root chains of terms with atoms are finite [Lean prototype `RootChain.lean` on kernel `R95.topAcc`; finiteness choice-free, b_final existence classical], closing R131 Lemma I's gap; (★)'s (c, c′) must be Ψ¹eq ∧ FTD ∧ ¬conv₁, and a twin-filler search finds 12 probable normal such pairs (smallest 21 / 24 leaves, P1 hole; Ψ¹-equal to depth 24–40, no certificate; ¬conv₁ not proved), so "Ψ¹eq ∧ FTD ⟹ conv₁" is probably false; C117^nc₁ is not affected (the pairs are FTD). **C117^nc₂, C117^nc₁, C88, C122 and C119 open; RTA #97 is still open**; no new conjecture; next free id C133 (notes §198). Stage 606 (R133, reviewed twice): all 12 R132 survivors are not arity-1 convertible [Lean prototype `Exposed606.lean`: kernel SpineBottom exposure of a closed instance, lifted to the atom by substitution], and the smallest pair E₀[P1₁] / E₀[P1₂] (21 / 24 leaves; also survivor 10) is Ψ¹-equal [paper on Lean prototype `Engine606.lean` + R99 F1 extended to a second inert atom + UN∞], so "Ψ¹eq ∧ FTD ⟹ conv₁" and "Ψ²eq ∧ FTD ⟹ conv₂?" are false (Theorem Q, a theorem, not a conjecture); the top-slot swap is now a proof for equal comb depth (a FreeTwin pair is never (S X, S X″)), so the (β, β) residue (R1), (R2), (R3), (R5′) (+ (R4) under ¬C122) is exhaustive [paper]; R132's printed engine A₃ had one S too many (erratum in notes §199); (★) open; C117^nc₁ is not affected (the pairs are FTD). **C117^nc₂, C117^nc₁, C88, C122 and C119 open; RTA #97 is still open**; no new conjecture; next free id C133 (notes §199). Stage 607 (R134, reviewed twice): a right-spine barrier (Theorem B: two proper right-spine nodes with equal finite rightmost paths in joinable hosts are joinable; a short corollary of kernel `RightPath`) makes (★) impossible for all 12 R133 survivors with any r, r′ [Lean prototype `Star607.lean`], and in general (★) forces L(c x) = L(c′ x) = ∞ (Theorem C [paper, mod TopTerm / UN∞ + Lemma I]), so C122 excludes (★) and, with Theorem H, under C122 a size-minimal C117^nc₁ counterexample is not an (H, H) pair (mixed (H, J), (J, J) and non-(α) counterexamples remain); no FTD hole sits at a left child of a closed normal term, so R133's residue (R5′) shrinks to (R5″) (comb depth m′ < m only) [paper]; C122 is now the common input of (a2), (β, β) top slots and (★). **C117^nc₂, C117^nc₁, C88, C122 and C119 open; RTA #97 is still open**; no new conjecture; next free id C133 (notes §200). Stage 608 (R135, reviewed twice): C122 is neither proved nor refuted; a certified right-spine growth engine — for every u and k, T u k = Q u ((S u)^k (Q u)) with Q u = S (S (S u)) (S u) has no finite rightmost path [Lean prototype `Engine608.lean`] — and its 8-leaf seed S S S (S (S x)) (S x) (R114's third capped XNC candidate, now proved infinite) satisfies Lemma XNC, Lemma E and Lemma H [Lean prototype], so the invariants proved so far do not imply finiteness and a proof needs a stronger invariant excluding every T u k up to conversion; any reduct of τ x carrying T u k on its right spine would refute C122 (a sufficient criterion, `not_c122R_of_reach`); exhaustive slices S A A (|A| ≤ 24, to 49 leaves) and S a S (|a| = 24) beyond the 25-leaf census are all finite [checked in Python]. **C122, C117^nc₂, C117^nc₁, C88 and C119 open; RTA #97 is still open**; no new conjecture; next free id C133 (notes §201).

## Goal 3 — is reachability between pure S-terms decidable?

**Status: CLOSED. Yes, for K-free sources.**

`stepsDecidable` / `steps_decidable_of_kFree` (`Decidability.lean`). Stage 2
monotonicity confines every path inside a finite universe; `enum_complete`
(`Census/Completeness.lean`) proves that universe is exhaustively enumerable; a
`deficit` measure then bounds how long saturation can take, so the certified
per-instance procedure `reachable?` always returns a verdict.

Honest framing, also in the module header: on paper this is folklore-adjacent —
"monotone size ⇒ bounded search" is two lines given Stage 2. The machine-checked
version is the claim.

---

## Goal 4 — how far this setup pushes Lean on genuine research mathematics

**Status: ONGOING BY DESIGN — it is a deliverable, not a target.** The spec says
plainly: *"if Stage 5 never terminates, the notebook is the result."*
`LAB_NOTEBOOK.md` is that deliverable. Its most transferable content:

- **Nine `Classical.choice` leaks** (the fifth in Stage 69 — Stage 9's `BEq`
  trap again, sixty stages later, in a file that quotes it; the SIXTH in
  Stage 76 was PRE-EXISTING — `occurs_bracket`'s `grind` had leaked since it
  was written, tainting `combinatory_completeness`, and was found only when
  new code imitated the old tactic). Five caught by a per-stage
  `#print axioms`; the sixth showed per-stage auditing certifies stages, not
  the tree — so the claim is now BUILD-ENFORCED (`Audit.lean` pins every
  headline theorem's exact footprint with `#guard_msgs`). The SEVENTH leak
  (Stage 79) was caught by that audit one stage after it was built, and came
  through a new door: `omega` aimed at a non-arithmetic goal routes through
  `Classical.choice`; the EIGHTH (Stage 93) was the same door again —
  the mechanism recurs because contradictory-hypothesis branches invite it; the
  NINTH (Stage 101) is a new variant of the same door: `omega` proving a
  CONJUNCTION-INSIDE-DISJUNCTION goal routes through choice even though plain
  disjunctions of equalities are clean (verified by experiment)
  audit and none by review, all originating in core's `BEq`/instance layer or in
  `omega` discharging a non-arithmetic goal. Three were fixed by rewriting; the
  fourth was resolved by *weakening a decorative claim* rather than paying the
  axiom.
- **A difficulty-estimate tally**: four under-estimates, one over-estimate,
  with the same cause in both directions — estimating from the first
  representation that came to mind rather than from the problem.
- **Four prototypes that found bad news**, each cheap, each preventing a larger
  rewrite. Naming the risky piece has been reliable; rating its difficulty has
  not.

---

## The conjectures

`C1`–`C6` were census output, not goals. Current standing:

| | Claim | Status |
|---|---|---|
| C1(a) | some pure-S term has no normal form | **PROVED** `c1a` — `Recurrence.lean`, via a regular-tree-language certificate |
| C1(b) | none with ≤ 6 leaves does, so 7 is the floor | **PROVED** `no_small_divergence` |
| C2 | no proper cycles in pure-S reduction | **PROVED** `no_pure_S_cycle` (probably external too) |
| C3 | growth-pattern regularities | **RETIRED** as a census artifact |
| C4 | no one-rule first-order basis hosts SK | **PROVED** `no_pathEncoding_SK_poly` |
| C5 | conservation for pure S (WN ⇒ SN) | **PROVED** `conservation` — *not* an import; proved from Stages 1, 2, 6 and C2 |
| C6 | divergence density → 1 | **probed**, open, low materiality |

C1(a) is proved by a **recurrence set** (Endrullis–Zantema 2014): a
six-state deterministic tree automaton whose accepted language is non-empty,
closed under reduction, and contains no normal forms. Witness:
`S S S (S S S) (S S S (S S S))`, twelve leaves. C5 supplies the last step —
"admits an infinite reduction" ⟹ "has no normal form" is not automatic for
pure S, it *is* the conservation theorem.

The certificate is not tight: C1(b) proves the true divergence floor is **seven**
leaves, and the automaton rejects both seven-leaf candidates, so `c1` and `c2`
remain individually open.

C1(a)'s **loop route** (Stages 37–42) is closed off and was prior art —
Waldmann 2000 proved CL(S) admits no ground loops. What survives from those
stages is reusable machinery (`Subterm`, `Step.subterm_split'`,
`step_growth_eq`, `selfEmbed_imp_halfShape`) and one live pointer: the
**open-term** version, `t ⟶* C[tσ]`, is open in the literature. Everything
here is ground.

Every entry carries a **materiality** and a **prior-art** line in the ledger.
Those two fields were added in Stage 7 after nine stages went into C1, whose
materiality was low from the start and whose prior art was discoverable in an
hour.

---

## The relaxation ladder — an ACYCLICITY ladder (spec Stage 5, second component)

The spec's Stage 5 has **two** components. The north star — reachability
decidability — is Goal 3 above and is closed. The other is the *bracketing
program*: "classify universality of bases between {S} and {S,K} — e.g., {S,I},
{S,B}, {S,C} — each rung a publishable partial result that narrows where
universality is lost." Sixteen stages engaged only with the first; the ladder was
opened in Stage 17.

**THE LADDER IS COMPLETE** (Stage 96): every rung settled, the two two-combinator
bases split in opposite directions.

**WHAT THIS LADDER ANSWERS, AND WHAT IT DOES NOT.** The spec says "classify
**universality** of bases." What this program can answer per rung is
**acyclicity** — and acyclicity only bounds *refutability*: an acyclic basis can
be refuted as a host of SK by the existing mechanism, a cyclic one cannot be
touched by it. **No rung below settles universality.** Rung one does *not* say
`{S,I}` is or is not universal; it says the program's refutation tool cannot
reach it. Stated here because rung one otherwise reads like a universality
result, which would be the same misreading the `Tag → Tag` result was scoped
against in Stage 16.

| rung | basis | acyclicity verdict |
|---|---|---|
| 0 | `{S}` | **acyclic** (`no_pure_S_cycle`); hence refuted as a host of SK |
| 1 | `{S,I}` | **cyclic** (`omegaSI_cycle`). NO monotone measure exists in either direction (`SI_no_strict_measure`, `SI_no_decreasing_measure`) — so the mechanism is not merely unhelpful here, it is provably inapplicable |
| 2 | `{S,B}` | **CLOSED — ACYCLIC (Stage 83: `SB_acyclic`), hence CANNOT HOST SK (`no_pathEncoding_SK_SB`).** The right-spine depth never decreases along any step and strictly increases at root steps; Stage 81's localization supplies the root step on every cycle. Subsumes all fragment results and census bounds. The route: 80 typechecked (termination dead), 81 localized (root steps forced), 82 dichotomized, 83 closed | No counting measure is monotone (`no_monotone_counting_measure`). No cycle under **any** strategy up to 8 leaves within a 30-leaf cap, cap-insensitive to 120 (`onCycleAny`); the cap is not liftable by brute force. **τ strictly drops on every B-reduction and every τ-light S-reduction, so the τ-light fragment is ACYCLIC** (`sbLight_acyclic`) — hence any cycle must fire an S-reduction duplicating a τ-**heavy** argument (`sbCycle_needs_heavy_S`) |
| 3 | `{S,C}` | **CLOSED — CYCLIC (Stage 96: `SC_cycle`, `SC_not_acyclic`, axiom-free witness).** With `h = C S C`: `S (C h) C h ⟶ C h h (C h) ⟶ h (C h) h ⟶ S (C h) C h` — a 3-cycle, 9 leaves, found by CHASING THE SURVIVING BRANCH of the impossibility hunt. Minimal cycle length is EXACTLY 3 (`sc_minimal_cycle_length`); the minimal cycle is NOT unique (Stage 99: the 13-leaf w-cycle, `C (w w) w w`, `w = S (C C)`); and the CLASSIFICATION is a theorem (Stage 101, `sc_root_three_cycle_classified`): every root 3-cycle is the h-cycle at basepoint A or B, or the w-cycle. `{S,C}` closes OPPOSITE to `{S,B}`; `PathEncoding.refute_of_acyclic` can never apply. The census stopped at 6 leaves; the witness sits at 9. Hosting: see THE HOSTING THREAD section below |
| top | `{S,K}` | **cyclic** — by the Ω ↔ M cycle, and independently by inheritance from rung one (`SK_not_acyclic_via_rung1`) |

**A standing caveat on census evidence here.** Cycle hunts based on a single
reduction strategy are **leftmost-outermost only**. Stage 0 flagged that for pure S; Stage 21
gave it a concrete witness — rung one's cycle is *kernel-proved to exist* and
leftmost-outermost reduction provably never returns to it (`omegaSI` grows
6,8,7,10,9,8,12,… forever). So "no cycle found" at any rung bounds LO cycles only,
never the reduction relation. Pure S is unaffected because C2 *proved* acyclicity by
a measure, not by the census. **Stage 22 replaced the rung-two hunt with a
strategy-independent one** (`onCycleAny`, all one-step successors, validated by
finding rung one's cycle) — so rung two's evidence is no longer subject to this
caveat, only to a size cap.

**The rungs are not independent — the ladder is a hierarchy.** Cycles propagate
along path encodings (`not_acyclic_of_pathEncoding`, axiom-free), so a cyclic
basis makes every system it path-encodes into cyclic as well. Rung one is
therefore an **upward-closed family**, not a point: any basis with a definable
`I` inherits its cycle. `siInSK` witnesses this at the top of the ladder, and
`SK_not_acyclic_via_rung1` re-derives SK's non-acyclicity by that route —
independent of the Ω ↔ M cycle, so the two agree.

### What each rung has ESTABLISHED

The spec's purpose for a rung is *"a publishable partial result that narrows where
universality is lost"* — not a full acyclicity proof. Every rung is now SETTLED
(rungs 2 and 3 closed in opposite directions, Stages 83 and 96); here is what each
has delivered.

- **Rung 0 `{S}`** — acyclicity PROVED (`no_pure_S_cycle`), and refuted as an SK host.
  Also a genuine decision procedure for reachability, because monotonicity confines
  every path.
- **Rung 1 `{S,I}`** — cyclic, PROVED, and **upward-closed**: any basis with a
  definable `I` inherits the cycle (`not_acyclic_of_pathEncoding`, `siInSK`). Also the
  witness that erasure-freeness does *not* explain rung 0's acyclicity, and that
  **arity** is the discriminator.
- **Rung 2 `{S,B}`** — **CLOSED at Stage 83: ACYCLIC (`SB_acyclic`), hence not an SK
  host (`no_pathEncoding_SK_SB`)** — by right-spine-depth monotonicity composed with
  Stage 81's cycle localization. Everything below is subsumed, and kept as the record
  of the route (and of the six-stage miss the closure exposed — see the Stage 83
  notebook entry):
  - no counting measure is monotone (`no_monotone_counting_measure`);
  - the τ-light fragment is ACYCLIC (`sbLight_acyclic`), so a cycle must fire an
    S-reduction on a τ-**heavy** argument — threshold bootstrapped from τ ≥ 4 to an
    *average* of τ ≥ 14, with the argument family's cap recorded at τ ≈ 24;
  - the **S-only fragment is ACYCLIC** (`sbSOnly_acyclic`), so a cycle must contain a
    **B-reduction** (`sbCycle_needs_B`) — C2's squeeze transplanted, since S-only
    {S,B} is pure S over a two-symbol alphabet;
  - no I-like combinator AT ANY SIZE (`sb_no_I_like`, Stage 98 — upgraded from the
    7-leaf census: every step result is an application, so `t S ⟶* S` is a nonempty
    path ending at a leaf, impossible), closing the transport route unconditionally;
  - censused clean to 8 leaves under *any* strategy, cap-insensitive to 120.

  - the **no-B-duplication fragment is ACYCLIC** (`sbNoBDup_acyclic`) — a three-level
    squeeze on `#B`, then `leafCount`, then τ — so a cycle must contain an S-reduction
    whose duplicated argument **contains a `B`** (`sbCycle_needs_B_duplication`). This
    fragment strictly contains the S-only one, so it *subsumes* `sbSOnly_acyclic`.

  Composed, these give a **proved syntactic** necessary condition: a cycle requires an
  S-reduction whose third argument has ≥ 3 leaves, and an S-reduction whose third
  argument contains a `B`. (Measured: this does *not* prune a seed-filtered search —
  99.6% of 8-leaf terms survive — because it constrains a cycle's *steps*, not a
  search's *seeds*. Pruning during exploration is also unavailable: it would need a
  localizable unreachability certificate, and these constraints are global sums.)
- **Rung 3 `{S,C}`** — **CLOSED at Stage 96: CYCLIC (`SC_cycle`, `SC_not_acyclic` —
  axiom-free witness; minimal cycle length EXACTLY 3, `sc_minimal_cycle_length`).**
  With `h = C S C`, the 3-cycle is
  `S (C h) C h ⟶S C h h (C h) ⟶C h (C h) h ⟶C·appL S (C h) C h` — nine leaves,
  three above the census horizon, found by chasing the surviving branch of the
  impossibility hunt: Stage 95's budgets forced any S-rooted 3-cycle to carry two
  root fires, and the single consistent assignment through the injections is
  inhabited. The rung closes OPPOSITE to `{S,B}`; the acyclicity route to refuting
  `{S,C}` as an SK host (`PathEncoding.refute_of_acyclic`) is permanently closed.
  Everything below is the route that cornered the witness — six necessary
  conditions and two impossibility sweeps, every one satisfied by the cycle:
  two impossibility sweeps: the τ-light fragment is acyclic (`scLight_acyclic`); the
  S-only fragment is acyclic (`scSOnly_acyclic`); the no-C-duplication fragment is
  acyclic (`scNoCDup_acyclic`), so any cycle needs a C-duplicating S-reduction
  (`scCycle_needs_C_duplication`); any cycle passes through a root redex
  (`sc_acyclic_of_no_root_cycle`, Stage 81); any cycle fires a FLATTENING `C`
  (`scCycle_needs_flat_C`, Stage 84); and any root cycle's return path reaches a
  SECOND root redex, at the root or immediately left of it
  (`scCycle_second_redex`, Stage 88 — cycles cannot avoid the top-left spine). The
  collapse escape is narrowed (Stage 89): leaf-headed collapse is dead
  (`sc_no_leaf_collapse`) and every collapse fires a root redex from a right-nested
  subterm (`sc_collapse_needs_root`), and leaf-headed terms can never reach a root
  redex (`sc_leafLeft_no_root_reach`), giving the CYCLE ANATOMIES (Stage 90): a root
  S-cycle returns through a whole-term root step or `f` is an application and both
  projections carry root fires (`sc_root_S_anatomy`); a root C-cycle returns through
  a whole-term root step or `x` is an application with the left projection firing
  and `y ⟶* z` (`sc_root_C_anatomy`). Leaf-headed-argument root cycles must return
  through whole-term root steps. The frontier invariant is ROTATE OR DESCEND
  (`scCycle_rotate_or_descend`, Stage 91): every cycle carries a root cycle that
  either contains another root cycle on itself (through its return's whole-term
  root fire) or has an app-headed head argument whose `app head last` projection
  fires a root redex on a strictly smaller term. The well-foundedness scaffold is in
  place (Stage 92): length-indexed paths (`RS.StepsN`), a choice-free descent engine
  (`RS.acyclic_of_cycle_descent` — strictly-shortening cycle surgery proves
  acyclicity), and the conservation fact that rotation preserves total cycle length
  (`scRootCycle_rotate_same_length`) — rotation cannot escape a length descent.
  First purchase (Stage 93): the dichotomy and localization redone with lengths
  (`sc_stepsN_facts`, `sc_cycle_needs_root_length`), so MINIMAL CYCLES ARE ROOT
  CYCLES exactly (`sc_minimal_cycle_is_root`), no step is a self-loop
  (`scStep_irrefl`), and minimal cycles have length ≥ 2
  (`sc_cycle_length_ge_two`). Second purchase (Stage 94): a root fire is never
  undone in one step (`sc_no_root_two_cycle` — the live branch dies on the frozen
  left), so there are no 2-cycles and MINIMAL CYCLE LENGTH ≥ 3
  (`sc_cycle_length_ge_three`). Third purchase (Stage 95): collapse costs at least
  two steps (`sc_no_step_collapse`, `sc_collapse_length_ge_two`), and the return
  dichotomies carry exact budgets (`sc_root_S_return_length`,
  `sc_root_C_return_length`: sandwiches account for every step, projections split
  it, the S-side collapse costs ≥ 2) — so an S-rooted root cycle with a rootless
  return has cycle length ≥ 4 (`sc_root_S_projection_length`); short cycles must be
  C-rooted or carry second fires — and Stage 96's witness carries exactly the two
  fires the budget demanded. Termination routes were provably dead
  (`SC_not_normalizing`), positional measures provably insufficient (C permutes),
  the τ×ρ braid provably failed (Stage 85, witnessed), and the spine calculus
  (`scSpine_S_root`, `scSpine_C_root`, `sc_no_leaf_self_embed`) supplied the
  frozen-left theorem that closed the case analyses. The census stopped at 6 leaves;
  the witness sits at 9. The necessary conditions stand as theorems ABOUT the
  cycle space of `{S,C}` — no longer steps toward an acyclicity proof, but the
  sharpest published description of what its cycles must look like, verified against
  the one now known to exist.

**Shared machinery.** Every acyclic-fragment result above — and C2's original argument —
is an instance of one lemma, `RS.Acyclic.of_three_level`: three measures where each level
pins the next (`m1` never rises; when it holds still `m2` never falls; when that holds
still too `m3` strictly drops). Written by hand four times before being abstracted.

### The rung procedure

Order is load-bearing. Rung one ran this before it was written down.

```
0. PRECONDITION: the basis {S, X} and X's rule as a rewrite schema.

1. Compute each rule's leafCount delta at minimal instantiation.
   -> know whether leafCount is monotone up, down, or neither.  [arithmetic]

2. IF every rule strictly increases: RS.Acyclic.of_strict_measure -> refuted.
   STOP. [one line -- where iota and all of C4 land]

3. ELSE hunt for a cycle. Canonical attempt: Omega = (S X X)(S X X).
   -> a cycle KILLS every monotone measure in both directions, so step 4
      becomes provably futile; or the attempt terminates, weak evidence
      toward acyclic. [small; absence of a cycle is not proof of none]

4. ONLY IF no cycle: hunt a combined measure -- lexicographic, since by
   step 1 no single component is monotone. [a full slice, as C2 was]

5. Record the rung, and say which question was answered (acyclicity,
   not universality).
```

**Step 3 must precede step 4**, because a cycle makes step 4 provably
impossible. At rung one that ordering saved the expensive step entirely — by
luck rather than design, which is why it is written down now. Steps 1 and 3 are
independent and can run together.

**Stage 96 postscript — step 3 has a second form.** The census (bounded cycle
hunt) is step 3's cheap form and it can miss: rung 3's cycle sits at 9 leaves,
three above where the census stopped. The expensive form is PROOF-GUIDED
SEARCH: run step 4's impossibility machinery with EXACT accounting (budgets,
not bounds), and when a branch refuses to die, its constraints are a
construction recipe -- unification either kills the branch or builds the
witness. Rung 3 fell to that form: sixteen stages of necessary conditions
specified the cycle up to one assignment. The procedure gains a step 4-prime:
if step 4 stalls with one surviving branch, instantiate it.

**What rung 1 establishes.** The program's entire negative apparatus routes
through one mechanism, `RS.Acyclic.of_strict_measure` — and that mechanism
**stops dead at the first rung**. It covers `{S}`, first-order ι, and every
one-combinator one-rule system (C4); it provably cannot touch `{S,I}`. Also:
erasure-freeness is *not* what keeps pure S acyclic, since `{S,I}` erases nothing
either and still cycles. Higher rungs need positive constructions or new
mechanisms.

## The hosting thread — SK ≤ `{S,C}`, the constructive half (Stages 98–113)

Rung 3's closure (cyclic) killed the refutation route and opened the opposite
question: can `{S,C}` — no erasure, no identity, no selectors — host
computation? Sixteen stages later the answer is a machine-checked stack, ALL OF
IT AXIOM-FREE (pure constructions, no `propext`, no `Quot.sound`):

| Capability | Theorem(s) | Stage |
|---|---|---|
| No I-like combinator, at any size (both `{S,B}` and `{S,C}`) | `sc_no_I_like`, `sb_no_I_like` | 98 |
| `{S,C}` path-encodes into SK (upward closure complete) | `scInSK` | 100 |
| Unbounded convergence (C-towers shred to `C C C`) — the naive erasure-impossibility is false | `sc_unbounded_convergence` | 102 |
| No one-application selector; the cyclic ROTATOR exists (`C C u v w ⟶* v w u`) | `scv_no_single_selector`, `scRot_beta` | 103 |
| Branching WITHOUT selectors: tags `C`/`C C` head-promote an arm under one uniform protocol, the untaken arm parked not erased | `scTagA_dispatch`, `scTagB_dispatch` | 104 |
| The word layer: normal, stable two-symbol words with per-symbol traversal (swap parity selects the arm) | `scWord_step_false/true`, `scWord_normal` | 105 |
| The re-launcher and the recycling arm: the parked arm is the next first arm | `scRelaunch_beta`, `scArm_step`, `scTraversal_step_*` | 106 |
| Payload regeneration: `scDup = S (C C) (C C)` (the w-cycle seed applied to a tag) duplicates the parked arm; UNBOUNDED TRAVERSAL; **the first machine hosted on any upper rung** | `scDup_step`, `scRun`, **`tailInSC : PathEncoding RS.TailB RS.SC`** | 107 |
| Production-carrying cells (differentiation is free at encoding time); the 3-arg driver protocol | `scPCell_step`, `scPCell_step_acc` | 108 |
| Runtime cons: the accumulator is writable, four fires, zero residue | `scCons_beta`, `scQCell_step` | 109 |
| **THE ONE-TAG-STEP**: read the cell, append its wrapper to the pile, advance, arms regenerated | `scTCell_step`, **`scTWord_step`** | 112 |
| Multi-symbol productions by cell layering | `scTCell2_step` | 113 |

**The method that carried it** — model, bound, edge, construct: Stage 110's
searches found mid-spine insertion census-dead across three protocols;
Stage 111 PROVED the bound in the searched model (opaque literals freeze the
spine at head — `scv_varHead2_step` — so at most one literal lands behind the
last atom) and located its edge (real cells are C-headed compounds, exempt);
Stage 112 constructed past it in two fires (`scTCell W rest = C (C rest scDup)
W` — the arms are CONSTANTS, so the cell supplies a fresh literal arm and
demotes a spare to accounted pile-junk).

**The member calculus** (the thread's working theory of `{S,C}` interrogation):
three moves — prefix-edit, passenger-step-back, z-nest — one terminator (an
atom reaching the head freezes the spine), one permanence (the last member is
immovable, so piles are LIFO by law; LIFO fold of LIFO pile restores FIFO).
MACHINE-CHECKED as of Stages 123–125 (`SCMembers.lean`): `scvStep_members`
(the member-action characterization — every step is an S-fire or C-fire on
the first three members, or one member stepping in place), the count laws
(`scvSteps_countVar_mono`, the squeeze), and `scv_cross_last` — THE CROSSING
CONFIGURATION: on count-preserving steps, moving a member behind a
last-position variable forces the three-member C-fire shape. Stage 126 lifted
it to paths (`scv_lastVar_step`, `scv_lastVar_steps`, pinned): along any
count-preserving reduction, a last-position variable RIDES THE TAIL until the
one configuration that can consume it — handed back with its full sandwich
(the path to it, the step out, the path onward). Stage 127 assembled THE
FUNNEL (`scv_pair_funnel`, pinned, with `scv_varHead_frozen` — vars freeze at
the head — and `scv_pair_pred` — the ONLY step into `s a b` is the root
C-fire from `C s b a`): every pairing path `P a b s ⟶* s a b` threads the
crossing configuration `C x y s` (`x` machine-headed, `s`-free on both
members, payload variables split one-each across `x` and `y`) and then the
canonical predecessor. Stages 128–129 CLOSED THE DEADLOCK: with `Stuck`
(a variable heading the term or a compound member — forever, by
`scv_stuck_steps`) supplying the dead ends, the invariant `Ahead` (both
payload variables ahead of `s` in the member list) is inductive on
count-preserving steps — the only fire that could break it needs `s` third
and both payloads in the two slots ahead, promoting one of them — and so
**ARRIVAL-ORDER PAIRING IS IMPOSSIBLE IN `{S,C}`** (`scv_no_pair`, pinned):
no machine `P`, however large, reduces `P a b s` to `s a b` on opaque
arguments. Open since Stage 103; the census bound (≤ 9 leaves) is now a
theorem at every size. This is the program's second complete impossibility
at the interrogation level (after the one-application selector, Stage 103)
and its first CLOSED standing conjecture from the hosting thread's
negative side. Stage 131 completed the FAMILY: the swapped order is
impossible too (`scv_no_pair_swapped`, via the generic predecessor
`scv_sel_pred`), while payload-headed rearrangement is TWO FIRES
(`scv_swap_reachable`, axiom-free: `C C a b s ⟶* (b s) a`). The wall is
exactly about `s` reaching the head — `{S,C}` shuffles arguments freely
but never hands control to the one that arrived last.
Non-erasure forbids UNACCOUNTED waste, not waste: every surviving gadget gives
each forced passenger a job.

**What remains for a full tag `Simulation` into `{S,C}`**: the FOLD phase —
and Stage 144 SPLIT IT IN HALF. Its production step FELL: `sc_cell_synth` /
`scv_cell_synth` (pinned, axiom-free) — a traversal cell is all constant
except its wrapper, so ONE S-fire mints `scTCell w rest` at runtime from the
prefab `scCellPrefab rest`, even for an opaque `w`; the genetic-closure law
(Stage 115) stands, but its documented seam (S-fires nest spine members into
elements) does the work its prose had written off. Stage 145 conjectured
the accumulation half impossible (C7, the mid-insertion obstruction);
Stage 146 REFUTED C7 in a day: the obstruction is real about moves but
assumed `scTCell`'s child order. THE QUEUE CELL (`scQCell acc W =
C (C scDup acc) W`, children in stream order, constants only at heads) is
runtime-synthesizable in three one-fire nests (`sc_qcell_synth₁–₃`) and
delivers the IDENTICAL one-tag-step protocol in seven fires
(`scQCell_fire`; word layer `scQWord`/`scQWord_step` — all axiom-free,
pinned). The fold ledger: production ✓, accumulation ✓, protocol ✓. Full
tag hosting — and with it the undecidability side of the rung-3
equivalence — hangs on ONE remaining design problem: C8, DRIVER
SELF-REGENERATION (the quine). The stakes are now explicit: a quine
driver ⟹ tag `Simulation` into `{S,C}` ⟹ rung-3 reachability
undecidable ⟹ the frontier equivalence resolves negative. Stage 147
mapped C8's first wall (THE ARM-JUNK BARRIER — spent arms are
non-erasable and block the synthesis position; 2,286 end-markers, zero)
and Stage 148's co-design DISSOLVED it: THE BIODEGRADABLE ARCHITECTURE
(`scBCell acc W = C (C C acc) W`, arms `C C`) makes every auxiliary leaf
pure C, so exact C-conservation burns all machinery — five-fire protocol
(`scBCell_fire`), and a two-cell word ends at literally `E W₂ W₁`
(`scBWord_two`, axiom-free, pinned): ZERO RESIDUE and the wrappers in
FIFO ORDER — the tag queue's append order, free. Two of the three
architectural walls (arm junk, LIFO piles) were scDup-era artifacts. C8
now reads concretely: from `E W₂ W₁`, erect the next word with a working
accumulator and re-armed driver (re-erection is live — `scDup W₂ W₁`
runs a cell in two fires — but mints a junk accumulator). Stages 149–152
measured the remaining gap exactly: THE FUEL LAW (`scBWord_run` — leading
wrappers burn as arms; only the final two arrive) and FUEL BLINDNESS
(`scBCell_fuel_blind` — all fuels deliver bitwise-identical states: the
furnace reads nothing); and on the positive side THE GENERATION CYCLE
(`sc_generation_cycle` — the one-symbol self-tag hosts as a five-fire
`{S,C}` CYCLE, the end marker acting as return address) and THE ATTRACTOR
(`sc_words_decay` — every `scDup`-ended word pops to empty then pulses in
that cycle forever; the naive multi-symbol loop is dead). All axiom-free,
pinned. C8, final form after Stages 153–156: THE
CONSTRUCTOR GAP. The growth step exists (`sc_growth_step` — four fires,
word +1 cell, marker and arms surviving verbatim, via the co-designed
`scQuine`), a third protocol moves information inward instead of burning
it (`sc_cellArm_pop` — cell-arms hand their CONTENTS forward; the arm is
the program), and the Q-family's complete law is pinned
(`sc_spiral_pop`/`sc_spiral_descends` into a universal 14-cycle). But the
books cannot balance: pops strip arm depth, growth restores arms flat, so
the family caps at tower-3 (measured from both directions). What remains
is a self-reproducing CONSTRUCTOR — a marker that mints for the word and
deepens both arms while surviving. Everything below that one design
object is pinned theorem. The boustrophedon framing was itself corrected (Stage 116): front-push and
front-pop INTERLEAVE, so the induced dynamics are PREFIX REWRITING — a
deterministic stack process with a finite wrapper alphabet, pushdown-flavored,
and generational separation would need a mid-spine barrier that cannot exist.
THE FRONTIER QUESTION REFRAMED: is `{S,C}`-reachability DECIDABLE? Formal
transport (Stage 116, `Simulation.steps_iff` + `Simulation.transferDecidable`,
axiom-free): reachability is equivalent across a Simulation, so deciding the
host decides the source — a Simulation of SK into a reachability-decidable
host would decide SK-reachability (undecidable, external). Decidability of
`{S,C}` would therefore close the negative half at the Simulation class. The
C-FRAGMENT is settled (Stage 117, `scStepsC_conservation`, `SCC_acyclic`,
pinned): every C-fire loses exactly one leaf, so the fragment obeys EXACT
CONSERVATION (a length-`n` path loses exactly `n` leaves), terminates, is
acyclic (every full-system cycle fires an S — the dual of `scSOnly_acyclic`,
closing the fragment square), and has finite reachable sets (fragment
reachability decidable in principle). The dichotomy
(`scStep_leafCount_dichotomy`) pins the escape: the non-decreasing steps are
exactly the S-fires. Full-`{S,C}` decidability = whether S-fires can be
accounted — and the accounting now has its exact laws (Stage 118,
`scSteps_shrink_le`, `scSteps_growth_le`, pinned): the TWO-SIDED SPEED LIMIT —
no step loses more than one leaf (the anti-erasure law quantified; SK's K
erases mountains in one step, `{S,C}` pays retail) and no step more than
doubles. Every `{S,C}` path is metered on both sides. The member-sequence
abstraction collapses under S-compounding and non-erasing TRSs are
Turing-complete in general, so the question is genuinely about these rules;
SC-CONFLUENCE is now IN PLACE (Stage 119, `SC_confluence`, `sc_nf_unique`,
pinned at `[propext]` — matching SK's footprint): the Takahashi proof
transported arm for arm, with both redex inversions at depth three since
neither `{S,C}` rule erases. Normal forms are characterized (Stage 120, `SCNF_iff`, pinned — axiom-free):
exactly the spine-width-≤-2 shapes. BOUNDED REACHABILITY IS DECIDABLE
(Stage 121, `scReachFrom_iff`, `scReachWithin_decidable`, pinned): a verified
successor function and its n-step closure compute exactly the ≤-n-step cone.
The single remaining piece for full decidability is the BOUNDED-INTERMEDIATE
question — an intermediate bound plus the shrink limit would bound path
lengths, and `scReachWithin` would then decide `t ⟶* u` outright. The
question is now STATED PRECISELY (`RS.StepsLe`, Stage 132) and has its first
hard datum: THE MINIMAL MOUNTAIN (`sc_no_max_bound`, pinned) — a six-leaf
term whose only step climbs to seven on its way to a six-leaf target, so any
bounding function exceeds the identity; probe data (all starts ≤ 8 leaves)
force `f(8,8) ≥ 31`, an explosive trend consistent with the doubling speed
limit and with genuine computation happening between the endpoints. THE
BACKBONE IS A THEOREM (Stages 133–134, `sc_decidable_of_bound`, pinned): if
ANY computable `f` bounds witnessing paths' intermediates, `{S,C}`
reachability is decidable — via a verified capped-universe enumerator,
constructive pigeonhole (over a hand-rolled `listRemove`; core's
`List.erase` lemmas carry `Classical.choice` — the tenth leak, first found
in the library rather than a tactic), and saturation of the capped engine;
CAPPED reachability is decidable unconditionally (`scStepsLe_decidable`).
The rung-3 frontier is now one sharp alternative: a computable bound
(decidable, negative Simulation half closes) or mountains beyond every
bound (undecidable — and the hosting thread is the reduction's raw
material). The program's two research threads have converged. Stage 139
made the alternative an EQUIVALENCE (`sc_decidable_iff_bound`, pinned):
`{S,C}` reachability is decidable IF AND ONLY IF a computable function of
the endpoint sizes bounds witnessing paths' intermediates — the converse
assembles the bound from any decision procedure via a hand-rolled
choice-free find (core has no `Nat.find`; `Acc.rec` eliminates into data).
The one open goal-level question is now a single well-posed sentence, and
it has PINNED QUANTITATIVE FLOORS (Stages 140/142/181, `sc_bound_floor_6`/
`_44`/`_25`/`_186`): every valid `f` obeys `f(6,6) ≥ 7`, `f(8,32) ≥ 44`,
`f(9,10) ≥ 25`, `f(10,142) ≥ 186`, `f(12,234) ≥ 291`, and
`f(12,18) ≥ 87` — via the TALL, STEEP, n=10, and two n=12 MOUNTAINS
(forced prefixes of 49, 13, 300, 400, and 400 steps; the n=10 rung from
an exhaustive census of all 4,978,688 ten-leaf terms, the n=12 rungs
from its graft neighborhood and a 1.5M random sweep — two different
mountain species: tall-peak/big-endpoint and modest-peak/tiny-endpoint).
Best-witness excess reads 12 → 44 → 69 → 86 → 101 at n = 8 → 10 → 12 →
14 → 16 (n=14: `f(14,280) ≥ 366`; n=16: `f(16,207) ≥ 308`, march-600) —
five rungs, ONE structural family of climbers whose parameter is
itself a numeral. The endgame question is registered — and Stage 233 transformed it:
scMt5T is a CORRIDOR (forced for 60,000+ fires, peaks past 3,500,
probe), so every post-peak dip is a certified mountain
(`scForced_mountain_last`), and one term carries an unbounded
staircase: `sc_bound_floor_666` (excess 151 at (12,515), march-2109
kernel decide) with 241+ deeper. If the corridor's oscillation
TEMPLATES, excess → ∞ on one term is a theorem and bounded
intermediates falls negatively, with the frontier equivalence
waiting. The corridor wave is the program's next great object — and Stage 234
resolved its anatomy: THE SPIRAL, a fifth recurrence kind (linearly
growing period, spacing exactly 252+6k; +25 peak, +1 block, +3-leaf
tower contexts per cycle, exact through eighty consecutive cycles).
Registered as C11 (the spiral law), C9-shaped and fully de-risked: its
proof makes the corridor INFINITE and the floor staircase a parametric
family — though corridor excess is linear-plus-constant, so the
undecidability endgame still needs superlinear excess from elsewhere.
Stage 235 closed the loop of the whole program: the spiral's cycles are
EXACTLY six fires per block — the corridor IS a word machine (a walker
on a self-extending tape), the architecture the hosting campaign tried
to build by hand, running wild inside the census's best climber. C11's
proof plan is concrete and C9-shaped: block-step lemma, Φ(k) family,
traversal induction — and Stage 236 laid the ground floor: `scSpiral j`
defined exactly (its vocabulary is the pass-through grammar), the
anchor pinned axiom-free (44 fires from the climber onto `scSpiral 0`),
and `scSpiralLaw` registered as the formal target — its first two
turns certified axiom-free at Stage 237 (30 and 36 fires, the 30+6j
schedule live), leaving the law resting on a single six-fire lemma — identified at
Stage 238 (third turn certified, 42 fires) as a TOWER-MILL lemma: the
block run never ignites; the cycle is head-metabolism that re-reads
the growing tower layer by layer, six fires each. The spiral is the
first pinned process whose period grows because its own state does.
Stage 239 read the mill exactly: three-fire C-triplets, two passes per
layer (down-strip to T₀, up-rebuild one taller) — C11's proof is a
five-phase parametric assembly in C9's strip-and-rebuild shape, every
fire already emitted in the three certified turns. Stage 240 delivered it: THE MILL LAWS
(`sc_mill_descent`/`sc_mill_turnover`, six fires each, axiom-free,
parametric in everything) — the spiral is a two-counter machine that
rebuilds its counter as a copy of its own tower, one duplication per
revolution. C11 PROVED (`sc_mill_cycle`); the spiral is eternal
(`sc_mill_eternal`); and THE CORRIDOR IS INFINITE
(`sc_corridor_unbounded`): the 12-leaf climber's reachable set is
unbounded, certified end to end. Two conjectures now closed by
template (C9, C11); the mill is the calculus's fourth named engine.
Stage 241's corridor census mapped term space's phases: 67% halt, 33%
branch, 0.15% CORRIDOR (7,311 at n=10, median peak 1,048 leaves) — the
forced-eternal phase is rare, stable across sizes, and enormous
inside; the mill was not a miracle but the phase's expected anatomy.
The bounded-intermediates endgame ran its finite screen (Stage 243):
all 7,311 corridors deep-marched — NO CRASHER EXISTS; maximum drop 211,
maximum ratio 2.50, the mill's own asymptote 3. THE CORRIDOR PHASE IS
LINEAR, exhaustively at n=10, and the frontier hypothesis FLIPS:
registered as C12 (the linear-excess law, f(n,m) ≈ 3m + g(n)) — whose
proof would make {S,C} reachability DECIDABLE via the frontier
equivalence. THE LINE (Stage 255, `sc_mt5T_line`): the
climber's reachable set is totally ordered by reduction — one infinite
road; corridors are lines, storms are trees that never descend, and
confluence makes even the trees rejoin. STAGE 399: C26 (the Conway route, one register) is infeasible in the
P/K format — ÷2 iterates for fixed n, but ×k and mod p die on the buried invariant; the Stage-389
"dead" scratch re-runs when PUSH-topped (corrected). THE σ₁ DANCE: `w_k (S (C S C)) S` halts on an
irregular set of k (a subtractive register machine on σ₁ numerals, found by the fate-spectrum census);
C27: not eventually periodic, which would make {S,C} WN non-regular. STAGE 400: the dance DECODED —
numerals are decrementing rotators (`N_{j+1} a b ⟶² a b N_j`); phase 1 is a clocked piecewise-affine map
F on (a, b, c, d) (a subtract-the-minimum countdown), and k halts ⇔ its orbit ends with a·b = 0 (k ≤ 400,
three exceptions). C27 is arithmetic modulo phase-2 divergence. STAGE 401: pinned in `SigmaDance.lean` (rotator, triple
countdown, entry, the four cases of F, `sc_dance_run`); the predicted halting set has ≍ √K members below K
(density zero), so C27 ⇐ infinitely many halts + density-one divergence. STAGE 402: phase 2 certified
by regular recurrence sets for every ending with k ≤ 6000 (5,633 certificates), so the halting set is
known EXACTLY to 6000: {a·b = 0 endings} ∪ {4, 6, 15}. STAGE 403: THE DIAGONAL — `S N_a N_1 S N_d` halts
on a = d + 1 (an equality test) and is certified divergent at every point above it (d ≤ 40, a ≤ 70); by
pigeonhole on automaton states, C27' (uniform divergence above the diagonal) would prove {S,C} WN is NOT a
regular tree language. STAGE 404a (pinned): `sc_diagonal_halts` and `sc_wn_not_regular_of_C27Diagonal` —
no finite tree automaton recognizes {S,C} WN, modulo C27' alone. STAGES 404b–405: C27' on a strip of width 10,000 (residue chaotic); then THE EQUALITY
TESTER `N_d N_a N_d P Q` (P = S C C (C S C), Q = C N_1) halts exactly when a = d — both obligations fixed facts,
so non-regularity should be provable unconditionally. STAGE 406 — PROVED: `sc_wn_not_regular` — no finite tree
automaton recognizes {S,C} weak normalization (contrast Waldmann: regular for pure S); `sc_eq_tester`:
`N_d N_a N_d P Q` normalizes iff a = d (d ≤ a). STAGE 407: prior art — adjacent (Endrullis–de Vrijer–
Waldmann 2010, Ex. 7.4), the {S,C} instance appears new; THE RELATION SPECTRUM — natural comparators, designed
slope-2 and sum testers, and the census-found triangular descent Q0 (two numerals falling at different
rates; quadratic halting boundary, C28 ⇒ non-semilinear). STAGE 408 (pinned): `sc_tri_full` — the complete
halting rule of Q0 for all a < d; `sc_tri_column` — the column maximum T(a) + 2a + 1 is quadratic, so the
relation WN decides is not semilinear (paper lemma). FORK B, Stage 398: the latent push is not found — 5.84 M symbolic
instruction runs ≤ 10 leaves (0 latent pushes, 0 grown relaunches, 3.7 M ok relaunches) and
over-approximate adversarial reachability (none within 7–10 calls). FORK B, THE LATENT PUSH (Stage 397, `scv_latent_call`,
`scv_c25_of_no_latent_push`): C25's kernel is a theorem conditional on the unreachability of one
spine pattern — a rest-holding program callee, an own program second, a data item third — whose
impossibility is the own-origin order. FORK B, C25 MODULO THE LATENT LEMMA (Stage 396,
`scv_c25_of_latent`): over abstract calls with program callees the phase space Clean ∨ Buried ∨
Dead is preserved and every relaunch is ungrown; the single hypothesis is the latent lemma (a
program callee containing the rest keeps the phase), whose content is the own-origin order. FORK B, CLEAN STATES (Stage 395): grown items, clean states,
`scv_clean_relaunch` (ungrown first argument), `scv_clean_call` (clean, buried or dead after an
r-free program call), `scv_step_not_grown`; C25 residual = one callee shape (latent carriers). FORK B, THE BURIED LAW (Stage 394, `scv_buried_steps`): two data
items ahead of the rest are never cleared by program steps, so the rest is never relaunched; C25
is formal in its stale-first and buried phases, with one bridge lemma (one data item ahead) left. FORK B, Stage 393: the stale-first law iterated (`scv_stale_first_steps`)
and NO GROWTH AT RELAUNCH (`scv_relaunch_first_arg`); C25's residual is the post-event phase
(second invariant: two data items ahead of the rest never clear). FORK B, THE STALE-FIRST LAW formalized (Stage 392, `scv_stale_first`
over variable terms): from a state with the rest ahead of the back word, a step preserves it or is
one of five events, and a copy of the back word has the rest as its `f` (stale-first relaunch) or
`g` (frozen relaunch); the C25 kernel is a theorem except the overtake clause. FORK B, THE ADVANCE LAW (Stage 391, `sc_advance_law`): a call
consumes exactly three spine arguments and only the third advances; with the new-argument law it
gives the stale-first argument — the kernel of C25: after a pop the rest is first, so any copy of
the back word relaunches the rest stale-first or freezes it; own-material pushes bury the rest. FORK B, THE P/K CYCLE (Stage 389): two-level cells with PUSH = `C S g`
(F1 → F2) and KILL = `C (C S)` (F2 → F1) push one cell with dead junk and pushed words CAN be read
back (`sc_push_cell`, `sc_kill_cell`, `sc_pk_cycle`). Price: C25 THE HALVING LAW — every push needs
a kill, a pushed word pushes at most half its length, the two-word machine halts. FORK B, destructive read (Stage 388b): `C (C C p) q B' X ⟶³ B' q p X`
(`sc_destructive_read`) reads a pushed word down to its symbols as an item stack, innermost on top;
the rebuild into an own-rest word is blocked by THE TWIN BETWEEN — every wrapping copy leaves its
stale copy between the live word and the next item (no rest-last own-rest cell ≤ 9 leaves). FORK B, the item stack (Stage 388): the inserting cell `C (C W') A`
(pop + insert, 2 fires, no junk, `sc_insert_cell`) and the core handoff `C I₁ I₂ I₃ → I₁ I₃ I₂`
(`sc_core_handoff`) exhibit the forced march as a stack machine: pop-only program word at the head,
one external stack; fork B = two live stacks; both routes to a second stack leave a stale copy on
top (twin-first + the flip). Two-run search (pushed cell read with its twin): 0 of 637,763. FORK B, the mill road (Stage 387): three pinned gadgets — the
INSERTING LAYER `S (S (C C A) C x)` (a mill layer that inserts an item in front of the third word,
`sc_insert_layer`), the READ-AND-PUSH CELL `S (C (C (C W')) (C a)` (pop + push `C a ·` onto the back
word in 4 fires, stale copy behind, format stable, `sc_read_push`), and THE FLIP
(`sc_pushed_read_flips`: reading a pushed cell puts the stale copy in front). Censuses: no layer
pushes onto the third word ≤ 8 leaves; no instruction reads a cell in the flipped format ≤ 8
leaves (637,763). The back word can be written but not read back — C22 as "reading what you
wrote". Stage 385's "no junk behind the live slots" corrected (`g x` lands behind `x`). FORK B, the self-carrying cell (Stage 386, design open): cell
`C (T D X C) ·` carrying its instruction `T`, deliverer `D = C C T`, absorbed junk and a spare
`C`; verified fire sequences DELIVER (7), ASSEMBLE (`Φ T ⟶⁴ p (C C T) (T (C C T))`, no junk),
WRAP, REFILL, RELAUNCH (twin into the junk slot). Symbolic searches empty ≤ 9 leaves (862,118
heads) — the gadget is a quine, ~30–40 leaves; continuation `p` still to synthesize. FORK B, control in the word (Stage 385): THE NEW-ARGUMENT LAW
(`sc_new_argument_law`: an argument after a step is old, released from an old one, a reduct of
one, or `g x` of two old ones — arguments nest only by copying) and THE TWIN-FIRST LAW
(`sc_twin_first`: a pushed cell `C C V` is `g x` from `S f (C C) V`, the twin `V` right before
it). No persistent pusher among 312,904 arm pairs ≤5 leaves; no one-step pusher head ≤8 leaves
(symbolic). A reversal step needs the word copied into an argument and ≥5 S-fires; persistent
differing arms must contain each other — the mill's program-in-the-data pattern. Next: the
self-carrying cell (instruction + twin as payload). FORK B, THE RELAUNCH LAW (Stage 384): every step landing `word W Y` is a relaunch
(`C word Y W`, both arms already arguments), a transcription (`S word g W`, second arm a copy of
the first), a push onto the word, eat-C, or a marker corner — pinned (`sc_relaunch_law`,
`sc_relaunch_law_true`, via the spine dichotomy); a wrapper is born only as a σ₂ push at the head
and spent by the next fire. Hence no re-wrapper (8,880 pairs over the P/K/D alphabet) and no
strongly connected arm automaton (133,464 seeds with countdown partners, 462 closed orbits, all
with sinks): arms-as-control is closed — what persists copies and forgets, what remembers wraps
and is spent. Positive: `(A k, A k)` is a counter mod k+1 for every k (`sc_reader_cycle_k`).
Next: control in the WORD (the reversal step, pushes are free). FORK B, control (Stage 383): THE ARM CALCULUS pinned — swap, rotate (`C (C C v)` arm
unwraps and rotates), refill (`D` copies); the countdown family `A k` is a finite
automaton over the word with a σ₂-cycle `(A2,A2)→(A2,A1)→(A2,A0)→(A2,A2)` pinned
(`sc_reader_cycle`, `sc_reader_cycles`): the first persistent multi-state reader. σ₁ reads
drain it (`sc_reader_drains`); a re-wrapper is a K3 event and needs P-copies. FORK B, memory (Stages 381–382): THE BLIND-ARM LEMMA pinned (a σ₂-cell is one fire that
swaps the arms; equal arms forget). But a 5-leaf arm pair `C (S S S) C` TRANSCRIBES a
word into a parked pair recording everything after the first symbol — 94 distinct
residues at length 8 — in a mixed encoding; no clean word-to-word transcriber ≤6 leaves. FORK B, first gadget (Stages 379–380): persistent dispatching arms — no self-returning
differing pair (302,500 pairs ≤5 leaves; 40,268 with one arm D, other ≤7) and no finite
multi-state orbit of arm pairs (302,500 seeds). What persists forgets; what remembers absorbs
the word. C22 in the queue encoding. THE NORMALIZATION FORK (Stage 378): exact reachability has two walls (C22, C24); weak
normalization has one — junk is a normal form, so the mill counter is admissible in a
reduction from halting to "reaches a normal form". Recommended next arc. THE GROWTH BOUND (Stage 376, pinned): a tower of height a in a one-hole context that
reaches the same context at height b has b ≤ a + the `C C`s copied on the way (+2 per
S-fire copying a bare `C`). Every census rise is a one-shot copied supply, as a theorem.
C23's remaining content is that this bound is zero on loops — the copies' twins. THE DISPATCH LAW (Stage 375, pinned): a C-fire moves the tower-occurrence count by at
most one either way, gains one only by assembling the base, and loses one only when the
base itself is the redex head. The local laws are complete: every path's counter change
is copies + assemblies/landings − peels/dispatches, each a pinned redex shape. THE OCCURRENCE LAW, S-half (Stage 374, pinned): an S-fire adds at least the towers in its
copied argument and at most two more, the excess only bases ASSEMBLED from `C` and
`C C C` (`sc_base_assembled`: a C-fire can build the base; layers cannot be made, bases
can). The disposal half of C23 now reduces to one clause about a single occurrence's
history. THE PEEL LAW (Stage 373, pinned): S-fires never destroy a layer; a C-fire destroys at
most one, and only as a PEEL — the tower at the head, `C C N z → C z N`, `z ≠ C`. With
the prefab law, every path's layer change is copied layers + landings − peels. THE TRICHOTOMY (Stage 370): a copy's twin is burned (no growth, C23 — per numeral),
kept (growth in lockstep, C22 — the Stage-158 counter grows with NO junk and locked twins),
or excreted (growth with seed junk, C24). The untried construction: a grower that consumes
its own excreted core each cycle. THE TRADEOFF MAP (Stage 369) is the standing reference for the constructive arc
360–368 (CONJECTURES.md): numerals, drivers, junk grades, the pinned laws, C22–C24, and
the refutation conditions on each side. THE COPY BUDGET (Stage 368, pinned): along any recorded path `|u| + #fires = |t| +
copied leaves` and `countS u + #S-fires = countS t + copied S's`; a loop copies exactly
its fires and its S-fires copy exactly as many S's as there are S-fires. Junk has
GRADES: dead (eaten), killable (the reader's — 660 one-shot killers, no persistent one),
seed (the mill's — no eater, killer, or two-phase launderer among 260,115 driver-built
heads). THE EATERS (Stage 367): dead junk launders — pinned eaters for `C`, `S`, `C C`, and the
driver `D` (eaten by the tower base), and `sc_eater_clears`; seed junk (engine cores)
has none at any size reached, under any schedule. Mill-numeral and eatable-core loop
detectors (~800k contexts) find no loop that nets a layer. C23 + C24 stand as THE
JUNK–GROWTH TRADEOFF. THE SCOPE CORRECTION (Stage 366): the 360–365 results concern the `(C C)^k` numeral
only. The mill (Stage 240, pinned) and the Stage-158 counter grow OTHER numerals
unboundedly under the forced schedule, shedding junk. C23 is the clean half of THE
JUNK–GROWTH TRADEOFF (growing numerals shed junk; clean numerals cannot grow), not the
single-clock lemma. The crux is laundering: no term of ≤ 9 leaves eats the mill's junk
block (`E B2 ⟶* E`, 862,118 tried) and none of ≤ 8 eats the reader's — registered as
C24 (THE LAUNDERING CONJECTURE), the history wall's precise form. THE GROWTH CENSUS (Stage 365): dropping the exact-recurrence requirement entirely —
per-counter maximum height over 300–400 leftmost fires, 680,736 contexts of the
engine alphabet — every rise (up to +4) is a one-shot prefab supply; the 641 late
risers at 5 macro leaves are delayed one-shots (A counts down, then the prefabs
land once), rise ≤ +3 at 3,000 fires with counters up to 8. C23 restated: no {S,C} machine raises
a tower counter unboundedly under the forced schedule. THE ENGINE SEARCH (Stage 364): the copy-free increment `C (C (C C)) u C ⟶³ C C u`
is pinned (`sc_inc2`, no copy of the counter), and with it and seven D-shaped drivers
in the alphabet, 625,458 two-counter contexts yield 192,424 uniform loops, every one
losing 1 or 3 layers per period; none nets a layer. C23 holds at ~25 leaves of
machinery. THE PREFAB LAW (Stage 363, C23's kernel, pinned): C-fires never create a `C C`
(`scStepC_CCs`) and never raise the free-prefab count `scCCs − scLayers`
(`scStepC_free`); S-fires create `C C`s only as copies of their duplicated argument
(`scStepS_CCs`, `sc_prefab_law`). Layers are copied and moved, never made. THE LAYER LAW (Stage 362, C23): minting a `C C` onto a tower is free and pinned
(`sc_dup_mint`: `D N_k ⟶² C N_{k+1} N_k`, a copy of the old counter beside the new),
but a LOOP DETECTOR census (context recurrence with height delta, 9,776 uniform
loops at ≤5 macro leaves) finds every exact-context loop strictly LOSES total tower
height (−1 or −3 per period, never ≥ 0). No increment loop, no transfer loop.
C23 ⟹ C22. THE FORCED TWO-COUNTER PROBE (Stage 361): Stage 360's clean counter gadgets are
now theorems uniform in k (`sc_tower_inc`/`_peel`/`_ride`/`_collect`), the residue
corrected to the zero numeral (`D D` is a RESET); the sequential two-counter program
`N_a D D N_{b+1} ⟶* C N_b C` is pinned for all a, b. Under the forced schedule
SEQUENCING two counters is free; a TRANSFER step (A--, B++, control back at A) has
no stable instance among 49,976 head-counter layouts (615 transient ones, all a
prefab `C C` fired away as a permuter). C22 refined: the wall is the loop's
RETURN, not the counters. COVERABILITY ROUTE RETRACTED (Stage 359): d=2
monotonicity FAILS 2.2% under heavy testing (earlier 0% were
small-sample); no truncated multiset order is both monotone and a WQO
(sound XOR terminating is fundamental). Mathlib import aborted (target
theorem false). Structural findings (semilinear/sharing/relevant-logic
placement) survive; no decidability route does. Crux-first testing
saved the formalization. THE COVERABILITY ROUTE (Stages 356–358): d=2
truncated-multiset subsumption is sound-monotone (0/40 natural
adversarial pairs — the test tree-embedding FAILED), terminating,
finite-alphabet — a genuine WSTS candidate ⟹ decidable COVERABILITY
for storms (a first). Exact reachability stays VAS-hard. The ideonomy
arc advanced the frontier (relevant-logic/VAS placement, semilinearity,
shared-DAG, coverability route) without cracking the exact core.
THE SWEET SPOT → COVERABILITY (Stages 356–357):
d≤2 truncated-multiset subsumption is sound+terminating (first order
with both) → decidable COVERABILITY via WSTS backward algorithm (a
genuine first for storms). BUT (357 correction, tempering 356)
coverability ≠ reachability: exact storm reachability stays at the
VAS-reachability frontier (Leroux-hard), exactly as the VAS placement
predicts. THE SWEET SPOT (Stage 356): depth-d-truncated
multiset subsumption is BOTH sound (0%) AND terminating at d≤2 — the
FIRST order in the program with both (the ideonomy skill's substitution
operator found it). Establishes a sound+terminating COVERABILITY layer
(the enabling piece C20 lacked); exact-reachability recovery via
Presburger band membership + decision-soundness verification is next.
THE KRIPKE MULTISET ANGLE (Stage 355): multiset-
subterm-inclusion is the first SOUND subsumption order (0/341
monotonicity failures vs 13% tree-embed) but NOT a WQO (non-
terminating, depth 106) — complementary tradeoff. The ideonomy skill
(now installed) points to the sweet spot: bounded-depth-subterm
multiset (finite alphabet → Dickson-WQO → terminating), sound?
THE RELEVANT-LOGIC CONNECTION (Stage 354, ideonomy
VII): {S,C} IS the relevant (weakening-free) combinatory fragment
(grounded: complementarity = no K = no weakening) — Urquhart's
classical decidable/undecidable boundary (full R UNDECIDABLE 1984;
decidable fragments via Kripke's-lemma multiset-WQO). Softens the lean
(undecidability now a live classical possibility) and imports two
techniques (Kripke multiset-WQO / Urquhart encoding). THE SHARED REPRESENTATION (Stage 353, ideonomy
VI, C21): the tree explosion is ~60x illusory SHARING — the DAG (shared)
state grows sublinearly in fires while trees explode. The DAG IS the
VAS configuration (uniform junk shares to O(1), counters are chains);
the semilinear structure lives natively there. The right state space
is the shared DAG, not the tree. IDEONOMY V / MATHLIB ASSESSED (Stage 352): the
core is a MATH gap, not a formalization gap — Mathlib doesn't unblock
it (Kruskal/VAS not in Mathlib; costs axiom purity), so DO NOT import.
Last fresh hypothesis (storms = engine + bounded halo) refuted:
growth-loops branch heavily (median 46). The verified result is
complete; the core needs a research breakthrough. THE FRACTAL OBSTRUCTION (Stage 350): the
composite embedding is better (9% vs 13%) but still not monotone —
reduction promotes grown material into protected SUBTERM positions, so
the obstruction recurs at every depth. Finite-depth protection leaks;
full-depth collapses to isomorphism (non-WQO). Hardness now
characterized at three levels (no local invariant / no naive WSTS / no
finite-depth acceleration), all one self-similar critical-boundary
tension. THE ACCELERATION CRUX (Stage 349): C20's two
naive embeddings sit on opposite horns — full Kruskal terminates but
unsound; arity-fixed sound but non-terminating (storm arity grows,
7/12). The target is a redex-site-protected + Higman-tail composite
(WQO by Higman/Kruskal, monotone by site-protection), viable IFF it is
reduction-monotone — the single subtle question the program now rests
on. THE ACCELERATION ROUTE (Stage 348, ideonomy IV,
C20): embedding-subsumed exploration TERMINATES for storms (tiny finite
trees, by Kruskal) — the first GLOBAL method producing a finite object,
unifying VAS/Kruskal/semilinearity/head-obstruction into one decision-
procedure skeleton (finite coverability tree + semilinear accelerated
bands + Presburger membership); the one gap is head-aware soundness of
subsumption. THE UNBOUNDED-JUMP OBSTRUCTION (Stage 347): the
convergence-bound attempt refuted both local strategies (size-transient,
affine invariant); pinned why — sc_countS_jump_unbounded: a single fire
can raise countS by any B, so no inductive invariant confines the band.
The bound needs a GLOBAL semilinear argument (VAS/Leroux-style), not
per-step walls — beyond probe-scale. C18' ≡ L1, THE FRONTIER UNIFIED (Stage 346): the
band-slope is a real invariant but reached through a variable transient
(early predicts late in only 15/24), so semilinear-law-computability
reduces to computable band-convergence = L1. The open problem is ONE
thing stated three ways — decidability / storm-stabilization /
computable-semilinear-geometry — with the transient-convergence bound
its irreducible core. BAND THIN & LINEAR ACROSS STORMS (Stage 345):
20-storm batch — reachable (leaf,countS) image is a bounded-width
(≤20, non-growing) fixed-per-storm-slope band = linear-set signature;
the per-storm slope is an emergent S-per-leaf invariant. C18' hinges
on whether that law is prefix-extractable (⟹ sound Presburger decider).
SEMILINEARITY / C18 RE-STRENGTHENED (Stage 344,
ideonomy III): the reachable feature-image {(leaf,countS): t→*u} is
SEMILINEAR — thin fixed-slope periodic bands (one exactly countS=leaf)
— the defining signature of a VAS reach-set (Leroux). On the semilinear
axis {S,C} looks DECIDABLE-side. Opens a SOUND route: computable
semilinear description ⟹ Presburger-decidable membership (C18').
C19 REFUTED / THE CRITICAL-BOUNDARY THEME (Stage 343): the WSTS route fails — monotonicity (needs head/arity protected)
and WQO (needs free arity growth) are incompatible for {S,C}. Meta:
{S,C} reachability sits EXACTLY on the boundary of VAS (C18), WSTS
(C19), and Minsky (complementarity) frameworks — a critical system,
which is why it is genuinely hard. THE WSTS LEAD (Stage 342, ideonomy II, C19): a
new sound-decidability route — {S,C} might be a well-structured
transition system (⟹ decidable coverability by backward analysis).
Naive Kruskal embedding fails (~13%, all head-spine insertions),
pointing to a head-protected order; whether it is monotone AND a WQO
is open. RICH FEATURES CLOSE THE GAP, HEURISTICALLY (Stage
341): all 13 gap pairs are non-reachable (400k search) and separated
by rich features — 100% sample resolution — BUT feature-membership is
unsound (features not preserved; storm feature-sets never stabilize).
Sound certificates stay atom-freeness + walls + true VAS; C18's target
looks separable but is unproven. FEATURE CHECK SOUND-NOT-FAITHFUL (Stage 340):
the 13 gap pairs stay unreached after 150k-state search — the naive
5-feature vector over-approximates, so C18 needs finer (structural-
wall) certificates; the refined target is a two-tier algebra
(quantitative features + qualitative walls) whose completeness = C18.
NON-REACHABILITY CERTIFICATES (Stage 339,
`sc_sfree_not_reach`/`sc_cfree_not_reach`): atom-freeness is preserved,
so an atom-free source cannot reach an atom-bearing target — the first
pinned instances of the co-semidecider's provable half; the algebra's
completeness is L1/C18 in certificate form. THE VAS PLACEMENT (Stage 338, ideonomy, C18): the
complementarity bars the zero-test, placing {S,C} storms on the VAS
(decidable) side of the Minsky line — WHY decidability should hold; a
feature-vector certificate + forward search already resolves 98% of
random pairs. C18: {S,C} reachability is inter-decidable with VAS
reachability (⟹ decidable by Leroux). THE RESIDUE IS REAL (Stage 336, correcting 335):
random sampling finds ~7% BRANCHING-UNBOUNDED storms (grow AND branch
forever) OUTSIDE the proved bracket — the champions were a
forced-selected sample. L1 ("every unbounded term eventually forced")
is FALSE; storm→storm genuinely contains hard branching terms. The
proved bracket (SN ⊂ bounded-orbit ⊂ forced-prefix, Stage 335) is
real but does NOT nearly cover storm→storm. The complementarity still
gives no-universal-machine for them; a decision procedure does not
exist yet. The reduction theorem is unchanged.
BOUNDED-ORBIT DECIDABILITY (Stage 334,
`sc_bounded_orbit_decide`): first storm slice of L1 — any term whose
orbit stays within a size cap is decidable, even if it branches/cycles
forever. The frontier is stratified (SN ⊂ bounded-orbit ⊂ eventually-
corridor ⊂ … ⊂ all storms); L1 sharpens to "every unbounded-orbit
term is eventually a climb/pump engine." THE DEVIL'S ADVOCATE DEFEATED (Stage 332): the
last crack — a WN-only machine running discarded branches — fails,
because collecting a branch by running it costs a BUSY BEAVER per
instruction (4/15/1723/15044 at n=6..9), unbounded and non-uniform.
Both horns closed; lean firm: DECIDABLE, no universal machine,
obstruction = the complementarity. THE S-EROSION LIMIT + THE VISE (Stage 330,
`sc_countS_erosion`): indirection confirmed not to collect S-heavy
branches; S-count drops <=1/fire, so discarding an S-heavy branch
requires RUNNING it (>=1 fire per S) — discard=run, run=execute-or-
diverge. Constant-cost if-then-else is impossible; the program's
considered lean is DECIDABLE, obstruction = the complementarity.
THE COMPLEMENTARITY (Stage 329, `sc_sfree_SN`):
the construction sprint could NOT build a machine, and the reason is a
theorem — erasable garbage must be S-free, S-free code strongly
normalizes (pure C = permutation, not computation). The lean swings
back toward DECIDABILITY; C17 registered; the sole gap is whether
computation can route through S-free indirection. THE GADGETS COMPOSE (Stage 328): decrement +
zero-test built and measured — forced, bounded per-step garbage,
terminal head distinguishes k=0 (C) from k>0 (S). Every machine-shop
part now exists with O(1)-per-step garbage; the sole crux is C16
(uniform-garbage): can branch-not-taken garbage always be made
computable-from-counters? A construction question, not a probe.
THE HANDLES ARE COMPLETE (Stage 327): both
decidable-given-a-bound formulations are already pinned — PEAK bound
(Stage 132 backbone) and LENGTH bound (Stage 121); the length bound
grows busy-beaver-fast, so the peak formulation stays the only tame
route. No cheap slice remains; the open content is irreducibly the
existence of a computable bound. THE REACHABILITY REDUCTION (Stage 325,
`sc_reach_dec_of_either_wn`): reachability is decidable whenever
EITHER endpoint weakly normalizes — the sole open region is
storm-to-storm, delimited by theorem; the Wolfram-adjacent question
is reduced to one named phase-local problem. (Corrects Stage 324's
over-stated equivalence.) THE BURN-TAX (Stage 324):
erasability is an S-density property (S/C-mixed branches net-erase to
a constant; pure-S resist) — the embedding window exists but its
sufficiency is a construction question no probe settles. The program
has REDUCED the whole frontier to one classical property: is {S,C}
weak normalization decidable? — every other phase proved decidable.
THE S-COUNT DELTA LAW (Stage 323, correction):
S-count is NOT conserved — the S-rule duplicates (sc_countS_S: grows
by countS x − 1 per S-fire); the erasure asymmetry is real but not a
linear invariant, C15 weakened to argument-position inertness, and
the embedding question is wider open than Stage 322 suggested. Key
tension: burn-requires-duplicate-requires-grow. THE ERASURE OBSTRUCTION (Stage 322): a normal
argument is NEVER shrunk (min size of (E W) = |W|+1 over all small E)
— non-erasure blocks true if-zero, so branch-garbage accumulates and
halt-configs encode history; the frontier reduces to ONE question —
can a branch be ignited-and-burned (undecidable) or only parked
(decidable)? C15 (persistence wall) registered. THE MACHINE SHOP OPENS (Stage 321, `sc_call_law`
+ `sc_park_law`, axiom-free): the swapmill's reseed/rebirth abstract
to call-with-any-payload and unpark-any-payload — the procedure-call
and return primitives; scSwapB is the self-call instance. THE PIVOT (Stage 320): the program's lean is
SUSPENDED — every ingredient of a two-counter embedding has a
demonstrated realization (towers/dispatch/countdown-then-call/
readable riders/burnable garbage — the beaver burns 357→9); what
remains is gadget engineering, and the ranked next arc is the
undecidability construction itself. Either outcome resolves the
frontier. THE EMBEDDING AUDIT (Stage 319): the question is
TWO-SIDED for the first time since Stage 253 — writable counters,
zero-test dispatch, and looping control are all demonstrated by
pinned engine theorems; the decidability lean rests solely on the
halt-configuration/garbage obstruction, and the metronome shows
garbage can be computable. THE HUNT'S VERDICT (Stage 317): n=9 beaver-pair
excess > 83 (range (92, 357]); the beaver-pair excess sequence ~0,
39, >83 roughly doubles per leaf — C12's AFFINE form is disfavored;
the general computable-bound form remains open and is now a purely
mathematical question (probes cannot settle computability).
THE BEAVER'S CORRECTION (Stage 313): the
diagonal plateau is RETRACTED — the n=9 beaver pair needs minimal
peak > 59 (excess ≥ 51 vs 23 at n=8); the earlier n=10 sweep's skip
heuristics hid the mountain class. Peaks GROW (slowly); the
two-curves gap survives at four orders of magnitude (≥51 vs 15,044);
C12 is alive but harder than the plateau suggested. THE DEV TOWER IS COFINAL (Stage 307,
`sc_dev_cofinal`, [propext]): every reachable term rejoins one
computable line per term — dev-monotonicity fell to a double
triangle; reachability now factors through tower geometry.
THE TWO CURVES (Stage 305): minimal peaks stay
FLAT (1, 23, 20) while normalization lengths EXPLODE (4, 15, 150,
≥284) — C12 is a path-steering theorem, not a path-existence bound;
the projection tower is pinned. THE PHASE BOUNDARY (Stage 303,
`sc_storm_closed`, [propext]): storms only reach storms — the open
territory is exactly storm-to-storm reachability; C12's content is
the computability of the (existing) minimal-peak function.
CONSERVATION (Stage 302, `sc_wn_sn` +
`sc_wn_decide`): WN = SN in {S,C}, and reachability from any
normalizing term is DECIDABLE — pillar one complete, proved by the
projection method in three stages; ONE conjecture (C12-on-storms)
stands between the program and full decidability. THE PROJECTION
METHOD (Stage 300): conservation
without residuals — innermost occurrences are disjoint, frozen, and
absent from their own contracta; collapse-and-count replaces the
whole residual apparatus; two lemmas from WN = SN. THE FD KERNEL (Stage 299, `SCParD` + `mu` +
`toDev`): parallel derivations as data with the finite-development
weight — conservation's remaining pieces are three scoped lemmas.
THE SN-CLASS DECIDER (Stage 298,
`sc_sn_decide`): reachability from any SN term is decidable — every
regime now has its mechanism formally in place; the program's
remaining mathematics is exactly two hypotheses (conservation, C12).
SHAPE STABILITY + THE ROUTE SCOPED (Stage 296):
the classical regress named; {S,C}'s single-redex residuals stay
pairwise disjoint, making finite developments trivial — conservation
reduces to elementary position bookkeeping. THE ROOT EXPANSION
LEMMAS (Stage 295,
`sc_sn_S_step`/`sc_sn_C_step`, AXIOM-FREE, first-try green): SN of
the contractum forces SN of the redex — conservation is one
induction away. THE CONSERVATION ARC (Stage 294): SN founded
(accessibility; subterm laws axiom-free; SN ⟹ WN pinned); route
chosen — the {S,C}-specific critical lemma first, walls in hand.
THE CLIMB PRINCIPLE (Stage 293,
`sc_climb_eternal`): pump + climb over two family laws — FOUR generic
theorems cover every eternal machine ever found or predicted.
CONSERVATION (Stage 292): {S,C} is non-erasing,
so WN = SN classically — probed 300/300 (greedy-grow always
terminates on normalizers) — the 96% needs NO C12, only finite
search; the assembly is three pillars: conservation + engine theorems
+ C12-on-storms. THE PUMP PRINCIPLE (Stage 291,
`sc_pump_eternal`, [propext]): one theorem makes every pump eternal —
the corridor phase's known dynamics are covered by THREE generic
theorems. THE TENSTROKE (Stage 290, `sc_ten_law`,
axiom-free): the second pump pinned — period ten, four riders per
stroke; the metronome method is a production process. PURITY V2 +
THE PUMP FAMILY (Stage 289):
left-heavy pure-C slots ignite (completable spines), starved S-slots
survive, and TWO new pumps surfaced (periods ~8 and ~19) — fixed-
period engines are a family. THE GRID CENSUS (Stage 288): 44 synthesized
seeds — eternal engines exist EXACTLY at pure-C slots (six engines,
five climbers, one pump); the purity law registered; the corridor
phase looks like a Catalan-indexed CATALOG. THE MILL FAMILY LAW (Stage 287,
`sc_millfam_law`, axiom-free): both driver motifs are one-law
families — the corridor phase is a two-parameter family study; the
enumeration of {S,C}'s eternal machines is in hand. THE THIRD
PORTRAIT (Stage 286): the metronome's
full trichotomy in ONE stage, first-try green — pipeline stage-counts
per portrait: 9 → 5 → 1; the pipeline is regime-independent.
THE METRONOME (Stage 284, `sc_metro_law` +
`sc_metro_eternal`, both AXIOM-FREE): the grid predicted, synthesis
delivered — a fixed-period oscillator (core returns exactly every 17
fires), the first constant-period eternal engine and the first whose
eternity needs no axioms; C13 can enumerate its own unknown corners.
THE C13 GRID (Stage 283): engine = slot X ×
layer grammar × junk policy; species-3 descent pinned (axiom-free);
the grid now PREDICTS unseen species — synthesis is the next test.
MOUNTAIN HEIGHT PLATEAUS (Stage 282): exhaustive
n=10 minimax over 4.98M terms — max excess 20, BELOW n=8's 23; the
diagonal f-ladder plateaus and C12 survives its hardest test.
THE DRIVER LAW (Stage 281, `sc_driver_law`,
axiom-free): the swap-driver's turnover parametric in its third slot —
species as instances of family-level laws; C13's enumeration has its
first axis. THE C12 LANDSCAPE (Stage 279): median excess
ZERO over 548 random pairs — a flat plain with rare mountains, every
mountain an engine; refined attack = C12-on-the-bulk + C13-on-the-
tail, assembled regime by regime. C12, STATED (Stage 278, `scLinearExcess` +
`sc_c12_decides`): the central question is now formally one
quantitative law away — C12 implies decidability via Stage 132's
backbone; every measurement supports C12 with small constants.
THE κ-FLOOR FALSIFIED (Stage 277): duplication
compounds — digs reach 4.4× inventory at n=12; C14 restated as a
depth-weighted potential (or retreat to C12's bounded-intermediates
form, which suffices for decidability). The walls survive untouched.
THE FLOOR PROBE (Stage 276): dig = Cinv EXACTLY
in 12/15 storm states — the inventory is the realized dig; outliers
(≤ 2×) localize C14's last gap to the boundary mints, and either an
S-guard or a κ-multiplicative floor closes it. THE SPECIES CENSUS (Stage 275): the remaining
champions decompose into the SAME two motifs (swap-driver and mill-K)
under varied layer grammars — C13 becomes: enumerate motif
compositions. THE CHAMPION NEVER RESTS (Stage 274,
`sc_champ170_no_nf`): the census's wild fifth champion anchored into
the swapmill family in 22 fires and carried forever — two wild terms,
two engines, one pipeline. THE SECOND DECIDER (Stage 273,
`scSwapReach_decidable`): reachability from the swapmill seed,
certified — full theorem-for-theorem parity between the two engine
species, from one generic pipeline. THE LINE, GENERIC (Stage 272,
`sc_forced_family_line`): total order extracted into the generic
pipeline; the swapmill's line is a one-line instance. THE SECOND
TRICHOTOMY CORE (Stage 271,
`sc_swapseed_no_nf` + `sc_swapseed_reach_iff`): species two matches
species one theorem for theorem, with zero new ideas — C13 is a
classification program. THE FORCED REVOLUTION (Stage 270,
`sc_swap_rev_forced`): all 4j+9 fires forced, first-try green — the
second trichotomy's assembly is underway. THE FORCED SWAPMILL (Stage 269): every phase of
the revolution is the only possible move — the second trichotomy is
now assembly against the generic 244–248 pipeline, not invention.
THE SWAPMILL IS ETERNAL (Stage 268,
`sc_swap_eternal`/`sc_swap_unbounded`): the second engine runs
forever — a fifteen-leaf pure seed with unbounded reachable set; two
complete engine cores now pinned. THE RIDDEN REVOLUTION (Stage 267,
`sc_swap_revolution`): the swapmill's full cycle under any rider
stack — 4j+9 fires, tower +2, junk pair emitted, stack untouched;
the junk block is a PARKED COPY OF THE DRIVER (rebirth by unparking).
Species two's core is complete. THE INTEGRATED MINTING LAW (Stage 266,
`sc_minting_run`): the ledger summed along any path — descent speed
and minting rate now cap every reduction from both sides. THE MINT
IS DIG-INERT (Stage 265): across 96
measured hot fires, achievable cold descent rises by median ZERO
(max 6) — minted redexes sit in the copy and cannot undo the
duplication that paid for them; the C14 endgame is a copy-tracking
floor theorem. THE MINTING LAW (Stage 263, `sc_minting_law`,
tenth wall): inventory growth is paid for in leaves — C14's per-step
ledger closed (drops ← C-fires ← inventory ← growth, at bounded
exchange); remaining gap is one integration/locality step. THE COLD
LAW (Stage 262, `sc_cold_law`, ninth
wall): C-fires never mint C-redexes — the storm floor's cold half is
a theorem; C14's remaining debt is one lemma (the hot minting bound).
THE COLD FRAGMENT (Stage 261, `sc_descent_speed`):
non-growing fires exhaust in ≤14 rounds from storm states — the storm
floor is now an exact terminating computation, and C14's proof shape
is a minting-rate bound. THE UNIT DROP LAW (Stage 260, `sc_unit_drop`):
no fire loses more than one leaf — descent is bounded by C-fire count,
and probes show the dig budget IS the C-redex inventory (median 9);
C14 now has a mechanism with named parts. THE SWAPMILL CYCLE (Stage 258, `sc_swap_cycle`):
turnover + descent composed parametrically — regrowth is free, the
tower gains its layer by being wrapped; the G-machine efficiency
frontier has two data points and wrapping looks like the floor.
THE SWAPMILL (Stage 257): the +4-period
champions' engine pinned — bare C-chain counter, ping-pong descent,
three-fire turnover re-emitting the first mill's own x·(C x) pattern;
two species, one phenomenon — C13's shape firms. C14 FORTIFIED (Stage 256): adversarial beam
search digs at most 26 leaves from storm peaks of 700–1500 — descent
in a storm is structurally unavailable; formal target identified (a
weighted step-monotone measure). C14 (THE STORM FLOOR, Stage 254): storms are
shallow — random-path drops ≤ 23 vs corridor drops of 200+ — so
bounded-drop plus finite search would decide the storm regime; the
central question now decomposes regime by regime, each with its own
decidability mechanism. THE THREE REGIMES (Stage 253): normalizers
(~96%), corridors (rigid, decidable by pipeline), and S-STORMS —
branchy exponential growers (~3.5%) where the divergent residue lives;
they are NOT corridors in disguise (median late forced-fraction 0.00),
and the program's central question now lives entirely in the storm
regime. THE BRANCH PHASE DECOMPOSES (Stage 252): with
confluence on the shelf, 88.2% of BRANCH terms leftmost-normalize
within 1000 fires; the undecidability search space shrinks to the
~3.5% divergent-growing residue — the C13 suspicion is they are all
embedded G-machines. THE TRICHOTOMY (Stage 250, `sc_mt5T_flat`): the
climber is size-unbounded, dynamically rigid, and numerically FLAT —
no reachable register deeper than one; the wildest term is no C10
witness, and C10 leans harder false. C13 (THE RIGIDITY CONJECTURE, Stage 249): every
corridor is eventually a G-machine — all six n=12 drop-leaders probed
fully forced (6000 fires, zero branches, arithmetic revolution
periods; 500-fire certificates pinned). REACHABILITY FROM THE CLIMBER
IS DECIDABLE
(Stage 248, `scMt5TReach_decidable`): a certified decision procedure —
the wildest term in the census is the term whose reachability question
is now completely solved. THE CORRIDOR, EXACTLY (Stage 247,
`sc_mt5T_reach_iff`): a term is reachable from the climber IFF it is a
generation start or on a generation's forced chain — the wildest known
term's reachable set in closed form; wildness here is rigidity, not
chaos. THE PARAMETRIC STAIRCASE (Stage 246,
`sc_corridor_excess`) pins unbounded excess along the corridor — at
every scale d, a peak at least d leaves above ground the peak still
reaches — retiring the hand-built floor ladder's upper rungs in one
theorem. The corridor is now INESCAPABLE, not merely
unbounded: `sc_mt5T_no_nf` (Stage 245) pins that every term reachable
from the census's twelve-leaf climber still has a step — no reachable
normal form, the first pinned non-normalization of a wild term. The
program's central question now has a live conjecture
on each side — and Stage 244 firmed the decidable side twice over: the
n=12 screen (1,500 corridors) returns the SAME max drop as n=10 (211)
with ratios ≤ 3.44 (median 1.23) — C12 is two-generation stable — and
the NO-NORMAL-FORM PRINCIPLE (`sc_forced_forever_no_nf`) plus the
rider lemma leave the climber's non-normalization one assembly from
theorem. Stage 242 made the mill FORCED
parametrically (`sc_mill_descent_forced`/`sc_mill_turnover_forced` —
the program's first parametric SCForced): the mill path is the only
path, and the parametric staircase is pure assembly. All certified by the forced-march toolkit
(`scForcedMarch`/`scForced_mountain`/`scChained_steps`: chains computed by
the verified successor, certificates linear in the path; the n=9 census
found 13,721 such mountains, exhaustively). And the equivalence is now
GENERIC (Stage 142, `RS.SuccKit.decidable_iff_bound`, pinned): any rung
with a verified successor function and bounded enumeration gets it —
instantiated at RUNG 0 (`sk_decidable_iff_bound`, pinned): SK faces the
IDENTICAL question with the opposite expected answer (its reachability is
externally undecidable, so no computable bound exists there). Stage 143
equipped rungs 1 and 2 as well (`si_decidable_iff_bound`,
`sb_decidable_iff_bound`, pinned): the relaxation ladder — built to
compare acyclicity — now compares the reachability frontier uniformly at
all four rungs with one generic instrument. THE GLIDER
(Stage 135, `sc_glider`, pinned; pump axiom-free): an eight-leaf term whose
reachable set is infinite — `p p p` with `p = S (C (S S))` reproduces
itself under a wrapper every three fires, growing five leaves per loop,
traced 1500 steps without ever branching. Non-cyclic divergence at eight
leaves: `{S,C}` runs deterministic unbounded computation from tiny seeds,
and only CONTROL (halting on a condition — the fold problem, seen from the
other side) separates that from an undecidability reduction. Stage 136
CERTIFIED the march: the trajectory is exactly five shapes with singleton
successor lists (`GliderTraj`, `scSucc_wrap`), so reduction from the seed
is deterministic (`scGlider_deterministic`, pinned) and the seed has NO
NORMAL FORM (`scGlider_no_normal_form`, pinned) — the first
machine-checked normal-form-free `{S,C}` term. Stage 137 gave the engine
FIXPOINT DETECTION (`scReachCapped_excludes`, pinned): a decidable
stable-round check certifies unreachability under a cap — the minimal
mountain re-certified purely by `decide` — and the verified control probe
found 164 FUELED MOUNTAINS (machines that burn a `C C`-tower into linear
peak work, then strongly normalize to 5–7 leaves): halting-on-fuel exists
in `{S,C}`; what remains open is whether fuel can encode arbitrary
computation. Stage 115
also corrected Stage 111's prose invariant (atoms CAN sit at member heads via
S-fires, witnessed in-file; the freeze theorem and one-behind bound survive).
Negative standing results shaping any route: arm-level differentiation
homogenizes, arrival-order pairing IMPOSSIBLE (Stage 129, `scv_no_pair` —
formerly a ≤ 9 census conjecture), opaque mid-spine insertion impossible.

## The open item — CLOSED (Stage 75)

**Does SK certifiably host a genuine tag system?** Concretely: is there a
`Simulation (RS.Tag T) RS.SK`?

**YES — `tagABInSK : Simulation (RS.Tag tagAB) RS.SK`** (`DriverShell.lean`,
Stage 75): a genuine two-symbol, deletion-number-two tag system —
inspect, dispatch, append, guarded on its halting condition — hosted inside
SK in the demanding encoding class, encoder/decoder/`fwd`/`bwd` all
machine-checked, axioms `[propext, Quot.sound]`. The route, Stages 65–75:
`bwd` proved FALSE for the unguarded driver (65); the guard (66); the
rigidity audit and clean rebuild (67–68); the word-drift layer by
completion — canonical forms, injectivity, literalness restoration
(69–71); the frame corrections (72–73, four mechanisms refuted); the shell
factorization invariant (74); and the semantic data layer, under which
`bwd` is an INVERSION rather than a tracking argument (75) — the order was
in the slots, not the steps.

Honest scope, unchanged in kind since Stage 16: `tagAB` belongs to the
Cocke–Minsky universal CLASS (m = 2), but this two-symbol instance is not
itself proven universal and no such claim is made. Spec piece (v) — a
tag-step driver with a real `Simulation` — is discharged in full.

**Stages 76–79 completed the scaling**: `tagTInSK` (any m = 2 system, given
a four-hypothesis dispatch interface) and `finTagInSK` (the interface
discharged for every `Fin n` alphabet via selectors). Every concrete
known-universal 2-tag system in the literature is an instance of a
machine-checked theorem; universality of any particular table remains
EXTERNAL knowledge, cited not checked, as the repository has always
scoped it.

The original framing follows, for the record.

This is the one substantive thing left, and Stage 29 upgraded it from
"research-blocked" to a **stated structural obstruction**: the two candidate
abstractions fail for *opposite* reasons. The syntactic one is too **fine** — `S f g x`
duplicates `x`, the copies drift, and it loses track (`naiveAbs_not_stuttering`). The
joinability one is too **coarse** — it relates every trajectory state to every other, so
it is never functional on `enc`'s image (`RS.joinable_abs_not_functional`), which is
exactly the hypothesis the relational adequacy lemma needs. A workable abstraction must
sit strictly between, and neither obvious construction does.

Infrastructure in place for any future attempt: `RS.bwd_of_abstraction_rel` (adequacy
from a *relational* abstraction, with Stage 8's function version as a special case).

The older framing follows. The obstruction is `bwd`, and it is load-bearing: a positive
certification must be made in the demanding class (Stage 7's asymmetry), so it
cannot be weakened away. Stage 8 reduced `bwd` to supplying a stuttering
abstraction, which makes the obligation standard rather than open-ended — but
Stages 10 and 13 then showed the obvious abstraction fails, because `S f g x`
duplicates `x` and the copies drift, and transient duplicates are unavoidable in
SK (moving a value past another costs a copy). The abstraction must therefore be
insensitive to doomed subterms — up to `Joinable`, or reading only the live
spine. That is a research obligation.

Infrastructure already in place for it: pieces (i) and (ii) of the decomposition
(`ofTerm`/`toTerm` bridge, `abs2`/`abs2_beta`), plus `normalForm_bracket` (all
machine code is normal, so a fixpoint's self-application is safe).

## What this program does not claim

- It resolves the Wolfram prize question only in the program's pinned sense
  (Stage 411, `docs/pure-s-verdict.md`): **no computable `Simulation` of a system
  with undecidable halting into pure S exists**, so the Reach, Norm and Conv cells
  are all refuted for pure S against every universal reference, and bare
  normalization-based encodings are refuted via Waldmann 2000. It does NOT decide
  the bare equational reading — whether halting can be many-one reduced to
  convertibility of S-terms — because that is RTA open problem #97 (Barendregt
  1975), the word problem for S. Two steps are external and stay so: 2-tag
  halting is undecidable (Minsky 1961; Cocke–Minsky 1964), and a
  `Classical.choice`-free Lean term is a program.
- It does not claim priority on C1, C2, or C5 — all are external or probably so.
- It does not claim `Simulation` is the right definition of universality. It
  claims the definition is *pinned*, *calibrated in both directions*, and that
  the unpinned alternatives provably measure nothing.
