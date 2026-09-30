# Referee report and copy edit: "Weak Normalization of {S,C}-Terms Is Neither Regular Nor Semilinear" (draft rev 26)

Reviewer stance: an adversarial referee for FSCD or LMCS, plus a copy editor. Draft reviewed:
`scratchpad/paper_draft_rev26.md` (227 lines).

Evidence tags used below:
- **[V-Lean]**: checked against the Lean statement in the repository (file and theorem named).
- **[V-data]**: checked against `CONJECTURES.md`, a probe script or its `.out` file, or `docs/prior-art-sc-nonregularity.md`.
- **[Opinion]**: the reviewer's judgement, not checked against anything.
- **[Unverified]**: a claim I could not check. The author should confirm it.

---

## Overall verdict

**Recommendation: major revision. I would not accept rev 26 as it stands. After revision it is a plausible LMCS paper and a borderline-to-reasonable FSCD regular paper.**

The mathematics checks out. Every step count, parameter range and side condition in §3 to §5 agrees with the Lean statements in `SigmaDance.lean`. The headline theorems carry the axiom pins the paper claims (`Audit.lean`, built by default through `CombinatorCalculusPlayground.lean`). There is no `sorry`, `native_decide` or Mathlib in the repository. The paper-only non-semilinearity argument is correct, but it needs a citation and two small repairs.

What must change before submission:

1. **§6 misstates its own data** (blocker). The 426,916 count double-counts. The triangular descent did not come from the census the text names. "Almost every family was periodic" is false as written. A paper that keeps its discovery story cannot get the discovery facts wrong.
2. **AI-assistance and tooling disclosure** (blocker, policy). The venue's rules need checking and the draft needs an acknowledgement.
3. **The title and the non-semilinearity framing make a category error** (major). A tree language is not semilinear or non-semilinear. The paper also never states the fact that links the two theorems (regular ⇒ the numeral relation is recognizable ⇒ semilinear).
4. **Theorem 2 has no proof in the paper** (major), only "a case analysis of the exits, formalized in full". The Corollary in fact needs only the column-maximum theorem, and the text should say so.
5. **The novelty claim and several citations need repair** (major). The "first proof…" sentence is exposed. The conservation theorem is attributed wrongly. Gilleron–Tison is cited for the wrong kind of result. Waldmann's thesis question is stretched into something Theorem 1 "answers".
6. **Standard material is missing** (major for FSCD/LMCS): orthogonality and non-erasingness defined, a remark that nondeterministic automata are covered, a contributions paragraph, and an artifact DOI.
7. **The prose has many machine-sounding habits** (category 3). They are individually small but together unmistakable.

On significance [Opinion]: EdVW 2010 Ex. 7.4 already exhibits the technique (a tie between two unary counters in an orthogonal non-erasing TRS). The value of Theorem 1 is the instance: the minimal combinatory extension of Waldmann's S, with a small witness and a formal proof. Theorem 2 (non-semilinearity) and the formalized conservation theorem are what lift this above a note. The paper should put more weight on them and less on the pigeonhole.

---

## 1. Mathematical correctness and rigor

### 1.1 What I checked and found correct [V-Lean]

All of the following match `SigmaDance.lean` exactly, including step counts and ranges:

- Lemma 1 = `sc_num_rotator` (2 steps; axiom-free); the §3 display = `sc_triple_step` (6 steps).
- Lemma 2: the three displays = `sc_triple_first` (6m), `sc_triple_second` (6m+2, **output order swapped** to `S N_y N_x`, correctly shown), `sc_triple_third` (6m+4).
- The §3 equality-test display is `sc_triple_first d (a−d) 0`.
- Lemma 3 = `sc_eq_tester_halts` + `sc_eq_tester_tail`. It takes 6d + 21 steps: 19 head fires and then 2 internal steps inside the two copies of P. The normal form `S (S (S P′ Q)) (S P′ Q)` with `P′ = C U (C U)` agrees with `scEqNf`.
- Lemma 4 = `sc_eq_tester_run` / `sc_pq_entry` / `sc_pq_cycle`. The path is 6d + 1 + 2 + 13 = 6d + 16 steps, and `L R` agrees with `scPQLoop`. The cycle is 5 head steps and does not touch R.
- Corollary = `sc_eq_tester` (`d ≤ a`).
- Theorem 1 = `sc_wn_not_regular` over `SCAutomaton` (deterministic, bottom-up, `Fin n` states, `accept : Fin n → Bool`).
- Lemma 5 = `sc_tri_entry` (6a+2, via `sc_triple_second a x (x+1)`).
- Lemma 6 = `sc_tri_round` (6Q+13 = 1 + 2 + 2 + (6(Q+1)+2)). The prose "Four steps later" is consistent: the S step plus four steps makes five.
- Lemma 7 = `sc_tri_descent` with r = x+1. The arithmetic (a+1) + a + … + 2 = T(a) + a, plus a from the entry, gives T(a) + 2a. Correct.
- Lemma 8 = `sc_tri_end_big` (6y+27 = 6r+9 for r = y+3 ≥ 3), `sc_tri_end_two` (23 steps), `sc_tri_end_one` (9 steps to H, then `H →^{13} H V C`).
- Theorem 2 = `sc_tri_full`. The five additive disjuncts are exactly offsets {1, −1, −3, −4, −6}.
- Column maximum = `sc_tri_column`.
- Trust base: `SCWN t := ∃ n, t →* n ∧ scSucc n = []` (SCDecidability.lean:10169); `SCSN` = `Acc` of the converse step (:9095); `scSucc_sound/complete` (:36, :49); `SCStep` (Ladder.lean:814) is exactly the two rules plus `appL`/`appR`.
- Lean v4.28.0 (`lean-toolchain`); `lake-manifest.json` has no packages (no Mathlib).
- The pins for `sc_wn_not_regular`, `sc_eq_tester`, `sc_tri_full`, `sc_tri_column`, `sc_tri_descent` and others are `[propext, Quot.sound]`. `sc_rep_not_sn` and `SC_confluence` are `[propext]`. `sc_num_rotator` and `sc_pq_cycle` use no axioms.

### 1.2 Findings

**M1 (minor): the gloss of Lemma 2 is false in two of the three cases.** §3:
> "The countdown is a subtract-the-minimum step: two of the three numbers survive, reduced by the minimum, and the minimum itself is spent."

In cases 2 and 3 the survivors fall by m + 1, not m (x = p − m − 1). Case 2 also swaps their order. The displays are right; the sentence is wrong. [V-Lean: `sc_triple_second/third`, `scT`.]
*Fix:* "If the minimum is in the first position, the other two numerals are lowered by m. If it is in the second or third position, they are lowered by m + 1 (in the second case they also change places), because the head numeral makes one or two further rotations before S surfaces."

**M2 (minor): the Lemma 2 preamble is garbled.**
> "Let m = min(p, q, s). The countdown stops the first time a head numeral is N₀ = S, which happens after the first minimum in the order p, q, s:"

p, q, s never appear in the displays, and "after the first minimum" has no clear meaning.
*Fix:* "Lemma 2 (triple countdown). Let m, x, y ∈ ℕ and let R be a list of terms. Then [three displays]. Every triple of numerals falls under exactly one case: the first if the first numeral is a minimum, the second if the second is the strict first minimum, the third otherwise."

**M3 (minor): the Theorem 1 proof contradicts the paper's own definition of spine.** §4 proof:
> "The terms E(d₂, d₁) and E(d₁, d₁) differ only in the second spine argument, N_{d₂} versus N_{d₁}"

§2 defines a spine as `h t₁ … tₙ` with `h ∈ {S, C}`. Under that definition the spine of E(a,d) is `C C N_{d−1} N_a N_d P Q` for d ≥ 1, so N_a is the fourth argument (the first when d = 0). [V-Lean: `scNum`, `scEq`.]
*Fix:* "The two terms differ only in the displayed occurrence of N_a. Since run(E(a,d)) = δ(δ(δ(δ(run N_d, run N_a), run N_d), run P), run Q), they receive the same state."

**M4 (minor): the formal pigeonhole is not the paper's pigeonhole.** The paper uses n + 1 numerals and a single state collision. `sc_wn_not_regular` goes through `sc_numeral_collision`, which applies a pigeonhole over n² state *pairs* on (N_d, N_{d+1}) with d ≥ 2. That is left over from the Stage 404 diagonal route and is more than Theorem 1 needs. Both are correct, but the paper's proof is not the one that was machine-checked. [V-Lean: lines 544–553, 731–745.]
*Fix:* either simplify the Lean proof (optional) or add in §7: "The formal proof uses a slightly stronger collision lemma (equal states on (N_d, N_{d+1})) inherited from an earlier approach."

**M5 (major): the link between the two theorems is never stated, so "strengthens Theorem 1" is unsupported.** §5:
> "The corollary strengthens Theorem 1: normalization in CL(S,C) decides, on pairs of numerals, a relation that is not even Presburger-definable."

The strengthening holds for the following reason, which the paper has to give. If WN is regular, then since run(N_{j+1}) = δ(δ(q_C, q_C), run N_j), the state sequence of the numerals is ultimately periodic. So for any context with numeral holes, the set {(a,d) : context[N_a, N_d] ∈ WN} is a finite union of products of ultimately periodic sets, i.e. a *recognizable* subset of ℕ². Recognizable ⊊ semilinear. The Corollary therefore implies Theorem 1 on paper. Theorem 1's relation (a = d on a ≥ d) is semilinear but not recognizable, which is exactly why the pigeonhole works. [Opinion, standard.]
*Fix:* add a Proposition after §2's tree-automata paragraph: "If WN is regular then for every context K with two numeral holes, {(a,d) : K[N_a,N_d] is WN} is recognizable, hence semilinear." Then say plainly that the Corollary gives a second, unformalized proof of Theorem 1, and that the relation it exhibits is outside a class strictly larger than the one Theorem 1 excludes.

**M6 (major): the title, abstract and §9 use "semilinear" for a tree language.** Title: "…Is Neither Regular Nor Semilinear". §9.1: "Theorems 1 and 2 rule out regular and semilinear descriptions." Semilinearity is a property of subsets of ℕᵏ. The obvious reading for a tree language is its *Parikh image*, and the Parikh image of a regular tree language is always semilinear. A referee may therefore read the title as a claim about the Parikh image of WN, which the paper does not address. "Semilinear descriptions" of a tree language is undefined. [Opinion.]
*Fix:* retitle, for example "Weak Normalization in CL(S,C) Is Not Regular" (subtitle optional: "…and Defines a Non-Semilinear Relation on Numerals"). In §9.1: "Theorem 1 rules out a finite-automaton description. Theorem 2 shows that any description must also be able to express non-Presburger relations between numerals, which excludes, for instance, [name a concrete class, e.g. automata whose numeral-relations are Presburger] — or drop the second clause."

**M7 (major): Theorem 2 has no proof in the paper.** §5:
> "When d is too small for all a rounds to run, the descent exits early. A case analysis of the exits, formalized in full, gives the complete rule."

This is the whole proof of the second headline theorem. A referee is entitled to a paper proof. The Lean proof has a clear structure that should be written out [V-Lean: `sc_tri_fate`, `sc_tri_exit`, `sc_tri_z_halts`, `scTriDiv_round`]:
- (i) the invariant `scTriDiv` is preserved by a legal round;
- (ii) an illegal round at counter ≥ 4 leads, in at most four macro steps `S N_{A+1} N_B N_{C+1} R →⁵ N_B N_{C+1} N_A N_C R` each followed by a countdown, to a state `S S N_B N_C X Y` with B ≤ C, and every such state normalizes;
- (iii) nine fixed exits at counters 1–3 are decided by computation: four head-prefix repetitions and five normal forms.

This also explains where the negative offsets come from: only exits at small counters diverge.
*Fix:* give (i)–(iii) as a proof sketch of about half a page, and list the nine fixed exits in a table (counter, x, fate, certificate length).

**M8 (minor): the Corollary does not need Theorem 2 in full.** Finiteness of the columns of Z follows from `sc_tri_column` alone: every d > T(a)+2a+1 is WN and d > a, so the column is contained in (a, T(a)+2a+1]. The Corollary therefore depends only on Lemmas 5–8, which is much simpler. [V-Lean.]
*Fix:* "Every column of Z is finite, since by the column-maximum theorem it lies in (a, T(a)+2a+1]." Cite `sc_tri_column`, not Theorem 2.

**M9 (minor): the non-semilinearity proof is correct but needs three repairs.** §5, proof of the Corollary. I checked the argument: the generator step, the bound d − d₀ = Σ kᵢqᵢ ≤ c Σ kᵢpᵢ ≤ c(a − a₀), and the quadratic contradiction. qᵢ < 0 cannot occur because generators lie in ℕ². Missing pieces:
- (a) "Semilinear sets are closed under Boolean operations" and "equivalently, definable in Presburger arithmetic" (§2) need a citation (Ginsburg and Spanier 1966, *Pacific J. Math.* 16). Also say that {(a,d) : a < d} is semilinear.
- (b) c is undefined when no generator has qᵢ > 0. Set c = 0 in that case.
- (c) Every point of a linear set has a ≥ a₀, so a linear set contributes nothing to columns a < a₀. The final bound should read "the column maximum of Z at a is at most max_j (d₀⁽ʲ⁾ + c_j a)", a maximum over finitely many linear functions, which is itself O(a).
*Fix (rewritten proof):*
> *Proof.* Write W for the set in question and Z = {(a,d) : a < d} ∖ W. Semilinear subsets of ℕ² are closed under Boolean operations [Ginsburg–Spanier], so it suffices to show that Z is not semilinear. Suppose Z = L₁ ∪ … ∪ L_k with L_j = v₀ʲ + ℕv₁ʲ + … + ℕv_{m_j}ʲ, all vectors in ℕ². By the column-maximum theorem every column of Z is finite. So a generator (p, q) of any L_j with q > 0 has p > 0, since otherwise L_j would contain infinitely many points in one column. Let c_j be the largest ratio q/p over generators of L_j with q > 0 (c_j = 0 if there is none). Every (a,d) ∈ L_j then satisfies a ≥ a₀ʲ and d ≤ d₀ʲ + c_j(a − a₀ʲ). Hence the largest d with (a,d) ∈ Z is at most max_j (d₀ʲ + c_j a), which is O(a). But (a, T(a)+2a+1) ∈ Z for every a, a contradiction for large a. ∎

**M10 (major): the conservation theorem is misattributed.** §2:
> "Conservation. CL(S,C) is non-erasing, so WN implies SN (Church's theorem for λI, in its combinatory form)."

What is used is the first-order statement: *in an orthogonal, non-erasing TRS, a term is WN iff it is SN*. It is usually credited to O'Donnell (1977) and Klop (1980, thesis) and presented in Terese (2003), Ch. 4. Church's λI conservation theorem is the λ-calculus analogue. It does not apply directly to an applicative TRS, and "in its combinatory form" is not a citable result. The Lean proof uses the stronger form "every reduct of a WN term is SN" (`scSN_of_wn_reduct`), which is what makes "a term reaching a cycle is not WN" go through. [V-Lean: `sc_wn_sn`, SCDecidability.lean:10136, :10186. The attribution is my recollection; confirm theorem numbers in Terese before citing. [Unverified]]
*Fix:* "Conservation. CL(S,C) is orthogonal and non-erasing (every variable of a left-hand side occurs in the right-hand side). For such systems a term is weakly normalizing iff it is strongly normalizing [O'Donnell 1977; Klop 1980; Terese 2003, Ch. 4]. This is the first-order counterpart of Church's conservation theorem for λI. We use it in the form: every reduct of a WN term is SN (formalized as `sc_wn_sn`)." Also: `[Church 1941]` is in the bibliography but never cited in the text. Cite it or remove it.

**M11 (minor): orthogonality ⇒ confluence needs a definition and a citation, and confluence is never used.** §2:
> "Confluence. CL(S,C) is orthogonal, so normal forms are unique."

Orthogonality is never defined. No argument in §3–§5 uses uniqueness of normal forms. WN is shown by exhibiting a path, and non-WN by conservation. "Three facts are used throughout" is therefore inaccurate. [V-Lean: none of `sc_eq_tester*`, `sc_tri_*` refers to `SC_confluence`. SCDecidability imports SCConfluence, and I did not check whether the conservation proof uses confluence internally.]
*Fix:* define orthogonal (left-linear, no critical pairs). In applicative form the left-hand sides are `@(@(@(S,x),y),z)` and `@(@(@(C,x),y),z)`, and no proper non-variable subterm of either is a redex. Cite Rosen 1973 or Terese Ch. 4 for confluence. Then say "Confluence is not needed for our results. We record it because it makes 'the normal form' well defined." Or drop it.

**M12 (minor): state that the automaton model covers all regular tree languages.** §2 and Theorem 1 speak only of "finite deterministic bottom-up tree automata". The abstract says "not recognized by any finite tree automaton". A referee will want the (standard) remark that nondeterministic bottom-up automata, top-down nondeterministic automata and regular tree grammars all define the same class, so Theorem 1 says WN is not a regular tree language [TATA, Ch. 1]. Also state the ranked alphabet: constants S, C and binary @. [Opinion.]
*Fix:* add one sentence plus a TATA citation.

**M13 (minor): Lemma 8 uses H and V without defining them.** §5:
> "For r = 1 it reaches a head state H with H →^{13} H V C"

[V-Lean: `scTriW = C C C (S (C C C)) (S (C C))`, `scTriV = S (C C) W`, `scTriH = W V C`.]
*Fix:* "…it reaches, in 9 steps, H = W V C, where W = C C C (S (C C C)) (S (C C)) and V = S (C C) W. Then H →^{13} H V C, so by the head-loop lemma the term is not WN."

**M14 (nit): Lemma 6 says "against P" but means against N_{P−1}.**
> "One copy of the counter is spent in a triple countdown against P"

The countdown runs on `N_{P−1} N_{Q+1} N_{P−1}`.
*Fix:* "…in a triple countdown between two copies of N_{P−1}."

**M15 (nit): the integer subtraction in Theorem 2 should be marked.** `d − T(a) − 2a ∉ {…}` includes negative values, so the subtraction is in ℤ. The Lean statement is additive (`d + 1 = T a + 2a`, …).
*Fix:* "(subtraction in ℤ)".

**M16 (minor): the abstract says "decrements itself".**
> "a numeral applied to two arguments rotates them and decrements itself"

The numeral does not decrement. It places its predecessor N_j behind the two arguments. §1 has the same problem: "becomes its own predecessor".
*Fix:* "a numeral N_{j+1} applied to a and b reduces in two steps to a b N_j".

**M17 (minor): the abstract says both witnesses came from exhaustive search.**
> "Both witnesses were found by exhaustive search over small terms and then decoded by hand."

E was *designed*: the countdown shape was fixed by hand, and only P and Q were searched (475 pairs, |P| ≤ 6, |Q| ≤ 5). D came from a *template* search built around E. See D1. [V-data: `probes/stage405_pq_search.py` header; `probes/stage407_census.py` TEMPLATES.] §1 and §6 give a more accurate account, so the abstract contradicts the body.
*Fix:* "Both witnesses came out of computer searches over small terms: a census of one-parameter families suggested the mechanism, a search for two constants completed the first witness, and a template search found the second."

**M18 (nit): §2 "WN" is used both as a property and as a set.** "`A` recognizes WN". Define WN ⊆ T(S,C) as the set of weakly normalizing closed terms.

---

## 2. Bad arguments, overclaims, appeals to computation, jargon

**D1 (blocker): §6 misreports the second census and where the triangular descent came from.** §6:
> "A second census over two-numeral families (426,916 of them, up to 7 leaves) then found the natural comparators of §4 and the triangular descent of §5."

Two errors [V-data]:
- (a) `stage407_census.py` `src_gen` enumerates every tree with ≤ MAXN leaves (`for n in range(2, MAXN + 1)`). The 7-leaf run (397,154 families) therefore already contains the 6-leaf run (29,762). 426,916 = 29,762 + 397,154 double-counts. The correct number is 397,154.
- (b) D has 10 leaves (4 holes + `C C C` + `S (C C)`), so it cannot be in a ≤ 7-leaf census. `stage407_census_summary.out` line 111 shows D was found in `stage407_census_tmpl4.jsonl`, a *designed template* search ("templates around the Stage 405 tester", pattern `D A D A X Y` with closed X, Y ≤ 4 leaves). That run was interrupted by SIGINT after about 85 minutes, around 74k of 148k template families (`stage407_census_tmpl4.out`, last line).
*Fix:* "A census of all two-hole trees with at most 7 leaves (397,154 families, including holes) found the one-sided comparators of the Remark in §4. A second search over spines of the form N_d N_a N_d N_a X Y and similar patterns built around E, with closed X, Y of at most 4 leaves (about half of the 148,000 candidates were examined), found D."

**D2 (major): §6 misreports the first census.** §6:
> "A census of one-parameter families E[N_k] ran 25.2 million leftmost-outermost normalizations (every one-hole context of at most 7 leaves, six numeral families, k ≤ 40). Divergence was accepted only with a certificate: an earlier state recurring as a subterm of a later one. Almost every family was periodic in k, and the periodic ones were all explained by a known parity mechanism. One was not: …"

[V-data: `probes/stage399_fate_spectrum.out`, CONJECTURES Stage 399.]
- (a) The runs were fuel-bounded (4000, with unknowns re-run at 40,000), not "normalizations". 2,456,362 runs were re-run and a large number stayed unknown (1.93 M in one family alone).
- (b) The contexts are the one-hole contexts ≤ 7 leaves *plus* E·N and N·E for E of 7 leaves (102,301 contexts).
- (c) "Almost every family was periodic" is wrong. The overwhelming majority are *constant* (all halt) or eventually constant. Eventually periodic families number in the hundreds.
- (d) "The periodic ones were all explained" holds only for the *certified* mod-2 fates (C-chain parity). Many eventually periodic classes contain unknowns.
- (e) "One was not" is wrong: about 1,190 families were classified "irregular", every one with unknown points (sig1 518, sig2 595, prefab 76, tower 3). The σ₁ family was *selected* from these as the one irregular lead that looked worth pursuing.
- (f) "Divergence was accepted only with a certificate" is contradicted by the next sentence, "explodes otherwise". For w_k, divergence was *not* certified in the census (Stage 399c: "Divergence of the non-halting k is NOT certified"). It was certified later, for k ≤ 6000, by the recurrence-set probe.
*Fix:*
> "We ran 25.2 million fuel-bounded leftmost-outermost reductions: 102,301 one-hole contexts of at most 7 leaves (together with E·N and N·E for 7-leaf E), each filled with six families of numerals for k ≤ 40. A run was counted as divergent only when a later state contained an earlier one as a subterm; otherwise it was left undecided. Most families halt for every k or from some k on. The few with a certified period all have period 2 and come from the parity of a chain of C's [one sentence of explanation or a reference]. About 1,200 families had an irregular pattern of halting and undecided points. We examined the smallest of these, w_k (S (C S C)) S with w_k = N_k, by hand. It halts for k ∈ {0–9, 11, 12, 14, 15, 20, 21, 25, …}. For every other k ≤ 40 the term grew without bound within the fuel limit; divergence for these k was certified later (below)."

**D3 (major): "known parity mechanism" is project-internal.** §6. This refers to the repository's Stage 158 "parity register". A reader cannot know it.
*Fix:* explain it in one sentence ("for example S (C C) S (H C) C applied to C^k S halts for even k and enters a cycle of period k + 4 for odd k") or drop the clause.

**D4 (major): the empirical figures need clear labels and correct scope.**
- §6: "We determined it exactly for k ≤ 6000 (with divergence certified by regular recurrence sets)." [V-data, Stage 402.] The exact set for 3 ≤ k ≤ 6000 rests on three things: Lean for phase 1 only where `scOrbitOk` is `#guard`ed (k ≤ 1000), Python for phase-1 validity up to 6000, and 5,633 recurrence sets *checked by Python scripts, not by Lean*. §7 says every result is machine-checked, so the reader will assume these were too.
  *Fix:* "…by a combination of the Lean lemmas for the first phase and 5,633 non-termination certificates (regular sets of configurations closed under head reduction, in the style of Endrullis and Zantema) produced and checked by a separate Python program. These certificates are not part of the Lean development."
- §6 and §9.4: "about 4.9√K members below K", "hence density zero". [V-data, Stage 403.] The 4.9√K law comes from the *predicted* halting set up to k = 3·10⁵, computed from the phase-1 criterion. That criterion has only been validated up to 6000. "Hence density zero" is an extrapolation.
  *Fix (§9.4):* "The halting set is known exactly for k ≤ 6000 (365 values). Extrapolating the first-phase criterion to k ≤ 3·10⁵ suggests about 4.9√K members below K. If the set is infinite and has density zero, it is not eventually periodic, and the one-parameter family alone would prove Theorem 1." Also: "If both hold" in rev 26 has no clear antecedent.
- §4 Remark: "checked for d ≤ 24, a ≤ 60" is correctly labelled. Add "(not formalized)", and say what "checked" means (certified head-prefix repetitions for the divergent points). [V-data: `stage407_census_summary.out`, `A D D (S (C C) C)`.]
- §9.3: "We found equality, one-sided comparisons, a sum and a quadratic boundary." The sum (a = d + e + 1, three parameters, d, e ≤ 12) and the slope-2 testers are empirical, appear nowhere else in the paper, and "sum" is undefined here.
  *Fix:* "Besides the relations proved here, experiments (not formalized) give testers for a = 2d + 1 and a = d + e + 1."
- §6: "A four-minute search" is irrelevant detail (it is the runtime quoted in the script header).
  *Fix:* "A search over pairs with |P| ≤ 6 and |Q| ≤ 5 (475 candidate pairs survived the first filter)".

**D5 (minor): an empirical observation is stated as a fact.** §6:
> "Tracing that family with numerals abbreviated showed that after 13 steps it never leaves the fragment generated by numerals. There the two rules of §3 are the whole calculus"

"The fragment generated by numerals" is undefined. It is also not closed under reduction: `N_{j+1} a → C a N_j` leaves it. The claim is about the head-reduction trace, checked for k ≤ 40 ("NC fates = {S,C} fates for k ≤ 40", Stage 400). §3 contains one rule (the rotator); the S rule is in §2. [V-data.]
*Fix:* "After 13 steps (Lean: `sc_dance_entry`), every state on the head-reduction path, for k ≤ 40, is an application of numerals to numerals. On such states head reduction is given by the rotator rule and the S rule, with numerals treated as atoms."

**D6 (major): the novelty claim is exposed.** §8:
> "Theorem 1 is, to our knowledge, the first proof of non-regularity for a combinatory basis extending S by a single non-erasing combinator."

- (a) The prior-art check is web-based. Bimbó 2011 (TOC only), Curry–Feys (not read) and Dörges 2002 (not accessed) are unchecked, and the report itself recommends asking Waldmann or Endrullis. [V-data: prior-art report §4, §5, "Checks to do".]
- (b) The phrase invites a trivial counterexample. If some single non-erasing combinator X makes {S, X} λI-complete, then WN for {S, X} is undecidable by Church and so trivially non-regular. It is then the "first proof" only in a pedantic sense. I have not checked whether such an X exists among proper combinators (for improper, one-point λI bases I believe they exist). [Unverified.] In any case the claim should be tied to the property that makes {S,C} interesting: its normalization problem is *not* known to be undecidable.
- (c) The paper never says why Church's theorem does not apply to {S,C}. A one-line argument: I is not definable, because every reduct of an application is an application (both contracta are applications), so F x →* x is impossible. Hence {S,C} is not λI-complete.
*Fix:* "We know of no earlier non-regularity result for a combinatory basis whose normalization problem is not already known to be undecidable. In particular, {S,C} is not λI-complete: every reduct of an application is again an application, so no term F satisfies F x →* x, and Church's undecidability theorem does not transfer." Before submission, email Waldmann or Endrullis as the prior-art report advises.

**D7 (major): Waldmann's thesis question is stretched.** §8:
> "His thesis closes by asking how far the rationality result generalizes. Theorem 1 gives a negative answer at the first step beyond S: one extra non-erasing combinator suffices to break it."

[V-data: prior-art report §2.] The thesis asks for "a general argument that tells why rational languages can describe CL(S)" and "generalizations applicable to a larger class of rewrite systems". That is a request for a method, not a yes/no question, so it has no "negative answer". "The first step beyond S" is rhetoric: {S, C} is one of many one-combinator extensions (and {S, I}, {S, B} are just as "first"). Waldmann is a likely referee.
*Fix:* "His thesis closes by asking for a general explanation of why rational languages describe CL(S), and for generalizations to larger classes of rewrite systems. Theorem 1 marks a limit: rationality does not survive the addition of C."

**D8 (major): Gilleron–Tison is cited for the wrong kind of result, and the condition S violates is misnamed.** §8:
> "General decidability results for reachability via tree automata [Jacquemard 1996; Nagaya and Toyama 2002; Gilleron and Tison 1995] require linearity or shallowness conditions that S violates."

[V-data: prior-art report §6; all three are marked **[abstract]**.]
- Gilleron–Tison 1995 shows that preservation of regularity is *undecidable*. It is not a decidability result.
- Jacquemard (linear growing) and Nagaya–Toyama (left-linear growing) are the relevant results. S is left-linear, so "linearity" is not what it violates. The condition that fails is *growing*: variables shared between the two sides occur at depth > 1 in the left-hand side. That holds for C as well as S.
- These results are about the *regularity of the set of terms that have a normal form*, which is the paper's own topic. "Decidability results for reachability" undersells their relevance.
*Fix:* "For linear growing TRSs [Jacquemard 1996] and left-linear growing TRSs [Nagaya and Toyama 2002], the set of terms with a normal form is regular. In applicative form neither the S rule nor the C rule is growing (the variables x and y lie at depth 3 and 2), so these results say nothing about CL(S,C). In general, whether a TRS preserves regularity is undecidable [Gilleron and Tison 1995]." Better still, read at least Jacquemard's paper beyond the abstract before relying on the exact conditions.

**D9 (minor): EdVW's contribution is overstated.** §8:
> "Endrullis, de Vrijer and Waldmann characterize when the set of normalizing terms of a rewriting system is regular: exactly when a Nerode-style congruence has finitely many classes [EdVW 2010, §7]."

That is Myhill–Nerode for tree languages, which EdVW *apply* (their Cor. 7.5). Crediting them with the characterization will look odd to an expert. [V-data: prior-art report §2.]
*Fix:* "Endrullis, de Vrijer and Waldmann [EdVW 2010, §7] use the Myhill–Nerode theorem to analyse the normalizing terms of CL(S) and of δ, and give (Example 7.4) an orthogonal non-erasing TRS…"

**D10 (minor): sources used as fact but read only at second hand.** Probst–Studer ("strong normalization of J") is marked **[secondary]**. Waldmann 1998b and 2000 (the decision procedure and the rationality theorem) are **[abstract]**. Church's λI undecidability is **[secondary]**. The uses are mild, but at least Waldmann 2000 must be read in full before the Introduction attributes specific content to it. The thesis itself says the rationality proof was "by computer only partially completed". Consider citing EdVW 2010 Prop. 7.1, which *was* read and restates the theorem, alongside Waldmann 2000. [V-data.]

**D11 (minor): project-internal and undefined jargon.** Each occurrence below needs a definition or plainer wording. [Opinion.]
- "census", "fate spectrum" (the diagram), "tester" (§4, Theorem 2's name "triangular tester"), "tie"/"no tie" (Lemma 3/4 names), "head state" (§2, Lemma 8), "head loop" (define once in §2, as is partly done), "clocked piecewise-affine map" (§6: "clocked" means one coordinate drops by exactly 1 per step; say so), "rounds", "entry", "endgame", "exits" (§5), "shape" (§9.2 "return to its starting shape"), "parked" (diagram), "explodes" (§6), "drift" (§7), "single fixed facts" (§4 Remark), "counter".
- *Fix examples:* "tester" → "test term". "single fixed facts" → "each outcome is a statement about one fixed closed term". "return to its starting shape" → "reach a term of the same form N_{i'} … N_{j'} R with i' = i + 1 and j' = j − 1".

**D12 (minor): the Minsky-machine sentence overclaims.** §9.2:
> "Such a transfer step, with the zero test the numerals already provide …, would give a Minsky-machine encoding and undecidability."

A transfer loop and a zero test are necessary ingredients, not sufficient ones. Control states, composition of instructions and the halting ↔ WN correspondence all remain. The repository's own C22 history (independence of two counters) shows this is exactly where the difficulty lies.
*Fix:* "…would supply the main missing ingredient of an encoding of two-counter machines." Also give the size of "our searches" or drop the sentence.

**D13 (nit): §9.5 is badly posed.**
> "Where does regularity of the normalizing set fail between {S} and {S, K}?"

{S, K} is combinatorially complete and trivially non-regular, and "between" is not an order on bases unless definability is meant.
*Fix:* "For which non-erasing combinators X is the set of normalizing {S, X}-terms regular? Is it regular for {S, B}? For {S, I}?"

**D14 (nit): Theorem 2 is phrased as "decides a relation".** §1: "weak normalization decides a relation whose boundary is quadratic". "Decides" suggests computation.
*Fix:* "the set of pairs (a, d) for which a fixed two-numeral term normalizes is not semilinear".

---

## 3. Machine-sounding phrasing ("Claudisms")

All items are [Opinion]. Severity is nit unless marked. Each gives the quote, its section, and a plainer rewrite.

**C1 (minor), Abstract: "We go further."** A formulaic transition.
*Rewrite:* delete it and start with "A second term, N_d N_a N_d N_a (C C C) (S (C C)), …".

**C2, Abstract: "The witness is small and explicit."** Inflated self-description.
*Rewrite:* delete it and let the formula speak: "Let N_j = (C C)^j S, P = …, Q = …. For a ≥ d, the term N_d N_a N_d P Q is weakly normalizing iff a = d."

**C3, Abstract: "The mechanism is a *triple countdown*: a numeral applied to two arguments rotates them and decrements itself, so three numerals at the head of the spine count down in lockstep and tie exactly when two of them are equal."** Colon-explainer, anthropomorphism, and a false "decrements itself".
*Rewrite:* "The proof rests on the reduction N_{j+1} a b →² a b N_j. Three numerals at the head of a term therefore decrease together, and the reduct records which of them reached zero first."

**C4, Abstract: "Waldmann proved … We show that adding the permutator C … destroys this."** "Destroys this" has no antecedent noun.
*Rewrite:* "…that this fails when the permutator C is added."

**C5, §1: "The fragment is weak in a precise sense: S cannot erase, and its normalizing terms are simple enough to be described by finitely many states."** "In a precise sense" followed by a colon, and circular (regularity explained by regularity).
*Rewrite:* delete it. If some motivation is wanted: "S cannot erase, so in CL(S) weak and strong normalization coincide."

**C6 (minor), §1: "The basis {S, C} still cannot erase and has no identity, yet it is not combinatorially complete."** The "X, yet Y" template, used illogically: incompleteness *follows* from non-erasure.
*Rewrite:* "Like {S}, the basis {S, C} cannot erase. Hence it is not combinatorially complete, and since I is not definable in it (see §8), it is not λI-complete either."

**C7, §1: "We answer a weaker question. Waldmann's method — describe the normalizing terms by a tree automaton — cannot work for CL(S,C):"** Signposting, em-dash aside, and a list introduced by a colon.
*Rewrite:* "We show that Waldmann's method, which describes the normalizing terms by a finite tree automaton, does not extend to CL(S,C)."

**C8 (minor), §1: "The key object is a numeral system in which the numeral itself does the arithmetic."** A "The key X is" template plus anthropomorphism.
*Rewrite:* "We use the numerals N_j = (C C)^j S. A numeral applied to two arguments a, b reduces to a b N_{j−1} (§3)."

**C9, §1: "…and the halting set traces a parabola (§5)."** Poetic.
*Rewrite:* "…and the largest non-normalizing d in column a is T(a) + 2a + 1 (§5)."

**C10, §1: "The witnesses were not designed from first principles." / §6: "Neither witness was designed from first principles."** Stated twice, the second time as a summary restatement. "From first principles" is filler.
*Rewrite:* keep one statement, in §1: "Both terms were found by computer search (§6)." Open §6 directly with the census.

**C11, §1: "…a redesign that kept the map's comparison mechanism and discarded its chaotic part"** and **§6: "The decisive step was to keep the mechanism and discard the family."** A keep/discard antithesis used twice, plus "The decisive step was…".
*Rewrite (§6):* "The one-parameter family was hard to analyse, but the countdown inside it is easy: it returns (0, 0) exactly when two of the numerals are equal. We therefore looked for constants P, Q such that N_d N_a N_d P Q normalizes when a = d and loops when a > d without inspecting the leftover numeral."

**C12, §2: "Three facts are used throughout; all three are proved in the accompanying formalization."** A triplet framing, and inaccurate (see M11).
*Rewrite:* "We use the following facts, all formalized."

**C13, §3 title "Numerals that count themselves down" and "The numeral carries its own predecessor."** Cute title, aphoristic sentence.
*Rewrite:* title "Numerals and the triple countdown". Delete the sentence, or: "Thus N_{j+1} contains N_j as a subterm."

**C14 (minor), §3: "So a numeral with two arguments moves them to the front, puts its predecessor behind them, and hands control to the first. If the first argument is itself a numeral, the process repeats."** A verb triplet, anthropomorphism ("hands control"), and a restatement of the display just above.
*Rewrite:* "If a is itself a numeral, Lemma 1 applies again to the reduct. For three numerals at the head, three applications give"

**C15, §3: "The tail R is never read."** / §4: "The leftover numeral N_x rides in R and is never read". Anthropomorphic ("rides", "read").
*Rewrite:* "No step contracts a redex inside R." / "N_x is one of the arguments in R and is not affected by any of these steps."

**C16, §3: "Section 4 turns that difference into normalization versus divergence."** Over-signposting.
*Rewrite:* delete it; §4 begins right after.

**C17 (minor), bold run-in heads inside sections:** "**The equality test.**" (§3), "**Terms and reduction.**" etc. (§2), "**Trust base.**", "**Proof engineering.**" (§7), and the run-in heads in §8. Paragraph heads are acceptable in LIPIcs (`\paragraph`), but there are too many. §3's "The equality test" should be a numbered corollary or plain prose.

**C18 (minor), §5: "…the counter by 1: **two numerals falling at different rates**, driven by duplication."** Bold inside a sentence, colon punchline, and "driven by".
*Rewrite:* "In each round the first numeral decreases by Q + 2 and the counter by 1. The difference in rates comes from the S step, which duplicates the counter."

**C19 (minor), §5: "When d is too small for all a rounds to run, the descent exits early. A case analysis of the exits, formalized in full, gives the complete rule."** Hand-waving (see M7).

**C20, §5: "The corollary strengthens Theorem 1: normalization in CL(S,C) decides, on pairs of numerals, a relation that is not even Presburger-definable."** Colon punchline and "not even" (see M5).
*Rewrite:* "By Proposition X, this gives a second proof of Theorem 1. The relation it exhibits is not even semilinear, whereas the relation behind Theorem 1 (a = d) is semilinear but not recognizable."

**C21, §4 Remark: "We use E because both of its outcomes are single fixed facts."**
*Rewrite:* "We use E because the proof that it normalizes and the proof that it loops each come down to one fixed closed term, independent of d."

**C22, §4: "The tester uses N_d twice. This is harmless for the pigeonhole: both occurrences carry the same state, and only N_a is exchanged."** Defensive, and redundant once M3 is fixed.
*Rewrite:* delete it; the formula for run(E) in M3's fix makes the point.

**C23, §6: "It is sparse (about 4.9√K members below K) and shows no structure we could exploit."** Also "resisted analysis" (§9.4).
*Rewrite:* "We could not find a closed description of it. It has about 4.9√K members below K (see §9)."

**C24, §8: "The proof technique of §4 is therefore standard. What is new is finding such a tie inside a combinatory basis, with a small explicit witness, next to Waldmann's positive result."** A "therefore standard. What is new is…" template and a triplet.
*Rewrite:* "The method of §4 is the same. Our contribution is an instance inside a combinatory basis, adjacent to Waldmann's positive result for S."

**C25, §8: "These works concern one combinator at a time and termination, not the regularity of normalizing sets for a two-combinator basis."** A "not X but Y" contrast.
*Rewrite:* "All of these concern termination for a single combinator."

**C26, §8: "That is a conjecture about a different calculus."** Punchy one-liner.
*Rewrite:* merge it: "…in contrast to Waldmann's theorem; this concerns the λ-calculus image of S, not a combinatory basis."

**C27, §8: "Our theorems do not settle it; they rule out one family of decision methods."** and **§9.1: "A positive answer would need a more expressive invariant; a negative one needs a reduction from an undecidable problem."** Balanced semicolon antitheses. The §9.1 sentence is also vacuous.
*Rewrite (§9.1):* delete the second sentence. §8: "Our results leave the question open."

**C28, §8 heading "Normalization of S elsewhere."** This duplicates the earlier "Normalization of S." heading. Merge the BEKW paragraph into the first.

**C29, §7: "…so any drift fails compilation."**
*Rewrite:* "…so a change in the axioms used causes the build to fail."

**C30, header: "Sep 30, 2026 · @Nathan Douglas · Draft".** A document-tool artifact. Replace it with a proper author block: name, affiliation, email, ORCID.

**C31, sentence rhythm, whole paper.** Almost every paragraph is a run of short declaratives of 10–20 words, closed by a one-line summary ("By conservation, a term that reaches a cycle is not WN." "That is a conjecture about a different calculus."). Human papers in this area vary their sentences more and let proofs carry the rhythm. On revision, merge adjacent short sentences where one gives the reason for the other, and cut closing summary sentences.

**C32, recurring colon-punchlines.** At least 10 sentences end with ": <punchline>" (abstract ×2, §1 ×2, §5 ×3, §8 ×2, §2). Keep colons for introducing displays and lists.

**C33, §1 list items "1. **Theorem 1.** …".** Bold theorem labels inside a numbered list inside the introduction look generated. Use a sentence or a standard "Contributions" paragraph (see S3).

---

## 4. Structure and conventions (FSCD / LMCS)

**S1 (blocker, policy): no disclosure of AI assistance.** The draft was written by an AI assistant from a project whose Lean proofs, probe scripts and prior-art search were also AI-produced. Most publishers and many venues now require disclosure of generative-AI use in writing and research, and none accepts an AI as an author. [Unverified: check the FSCD 2027 call for papers and LIPIcs author instructions, or the LMCS policy, for the exact wording required.] Wanting the paper to read as carefully written by a human does not remove the obligation to disclose.
*Fix:* an acknowledgement such as "The Lean development, the search programs and a first draft of this text were produced with the help of an AI assistant (Claude, Anthropic). The author checked all statements and proofs; the formal results are kernel-checked." Adjust to the venue's policy.

**S2 (major): no artifact availability.** FSCD (LIPIcs) and LMCS both expect a persistent link for a formalization. The paper names no repository, commit or DOI, and the probes (census, recurrence-set certifier) are not mentioned as available.
*Fix:* archive a tagged commit on Zenodo or Software Heritage and add "Supplementary Material" (LIPIcs `\supplement`), naming the entry points `SigmaDance.lean`, `Audit.lean` and the build command. Say that the probes are included but unverified.

**S3 (major): no contributions paragraph; the formalized conservation theorem is undersold.** The introduction lists Theorems 1 and 2 but not (i) the formalization, (ii) the formal conservation theorem for CL(S,C) (`sc_wn_sn`, part of a 13,830-line file). That is a real contribution in its own right, since it is not in any proof assistant library as far as I know [Unverified]. (iii) The certified census data is also a contribution.
*Fix:* a short paragraph: "Contributions. (1)… (2)… (3) a Lean 4 formalization, including a proof of WN = SN for CL(S,C)…".

**S4 (major): orthogonality and non-erasingness are undefined** (see M10, M11). Also say "closed terms" (there are no variables) and fix the applicative signature.

**S5 (minor): Theorem 2's proof structure and the nine small exits are absent** (see M7). A table is expected.

**S6 (minor): the discovery diagram is a placeholder.** "[embedded content: discovery path · census to theorems, 6 steps]" must become a real figure with a caption. The side note "the one-parameter family itself is chaotic: parked" uses "chaotic" (unsupported) and "parked" (jargon).
*Suggested caption:* "How the two test terms were found. Solid arrows: steps described in §6. The one-parameter family w_k (S (C S C)) S (dashed) remains unanalysed; see §9.4."

**S7 (minor): related-work placement and length.** For FSCD, §8 at the end is fine, but its first sentence should appear in the introduction: the EdVW 2010 Ex. 7.4 analogue has to be conceded early, or a referee will feel it was hidden. [Opinion.] §6 (discovery) is about 0.7 pages. Under an FSCD page limit, compress it to one paragraph plus the figure and move the numbers to an appendix.

**S8 (minor): LIPIcs front matter is missing:** 2012 ACM CCS concepts (e.g. "Theory of computation → Rewrite systems; Tree languages; Logic and verification"), keywords, and a funding/acknowledgements section.

**S9 (minor): the formalization table leaves out Lemma 8 and the conservation, head-loop and confluence lemmas.** §7 table.
*Fix:* add rows for `sc_tri_end_big`, `sc_tri_end_two`, `sc_tri_end_one` (Lemma 8), `sc_wn_sn` / `scSN_of_wn_reduct` (conservation), `sc_rep_not_sn` (head loops) and `SC_confluence`. Also state that §4's Remark and all of §6 are **not** formalized; §7 currently lists only the corollary as an exception.

**S10 (minor): the project size is not reproducible.** §7: "within a project of roughly 36,700 lines". `git ls-files '*.lean' | xargs wc -l` gives 41,175 lines. SigmaDance.lean is 1,394 ("about 1,400" is fine). [V-data.]
*Fix:* either state how the number was counted or give the size of what the headline theorems actually depend on (SigmaDance + SCDecidability + their imports), which is more informative.

**S11 (nit): the §7 wording about `scLORun` suggests more than was proved.**
> "a verified leftmost-outermost runner (`scLORun`, with a soundness theorem) evaluated by `rfl`"

Only soundness is proved: every returned pair is a genuine reduction. That the runner is leftmost-outermost follows from the order of `scSucc` (root, then left, then right), not from a theorem, and nothing depends on it. [V-Lean: SCDecidability.lean:16–22, SigmaDance.lean:1031–1047.]
*Fix:* "…by a reduction runner that follows the leftmost-outermost strategy and is proved sound (every run it reports is a reduction). Its results are checked by kernel evaluation (`rfl`), not by `native_decide`."

### 4.1 Citations and references

**R1 (minor): the BEKW 2017 entry uses a Semantic Scholar link for a book chapter.**
*Fix:* "H. Barendregt, J. Endrullis, J. W. Klop, J. Waldmann. Dance of the Starlings. In M. Fitting, B. Rayman (eds.), *Raymond Smullyan on Self Reference*, Outstanding Contributions to Logic 14, Springer, 2017, pp. 67–111. doi:10.1007/978-3-319-68732-2_5." [V-data: prior-art report. The editor names are my recollection. [Unverified]]

**R2 (minor): DOIs are missing.**
- Waldmann 2000: doi:10.1006/inco.2000.2874 [V-data].
- Probst–Studer 2001: doi:10.1016/S0304-3975(00)00379-0 [V-data].
- Nakano–Iwami 2024: doi:10.1007/978-3-031-71112-1_19, plus page range [V-data].
- EdVW 2010: LMCS DOI 10.2168/LMCS-6(3:20)2010 [format from memory; verify].
- Ikebuchi–Nakano 2020: 10.23638/LMCS-16(2:8)2020 [format from memory; verify].
- Nagaya–Toyama 2002: add the I&C DOI, and note the RTA 1999 original.
- Waldmann 1998b: doi:10.1007/BFb0052367.
- Jacquemard 1996: doi:10.1007/3-540-61464-8_65.

**R3 (minor): the in-text key "[Waldmann 1998, 2000]" (§1) is ambiguous.** The bibliography has 1998a and 1998b. §8 uses "[Waldmann 1998a, 1998b, 2000]".

**R4 (major, with M10): references are missing.**
- Ginsburg and Spanier 1966 (semilinear = Presburger; Boolean closure).
- TATA (Comon et al.) for tree automata and determinization.
- Terese 2003 and/or Klop 1980 and O'Donnell 1977 for orthogonality ⇒ confluence and non-erasing ⇒ (WN ⇔ SN).
- The Lean 4 system (de Moura and Ullrich, CADE 2021).
- Church 1936 ("An unsolvable problem…") for the λI undecidability used in §8, if Church 1941 is not the intended source.
- Optionally Hindley–Seldin or Barendregt 1984 for combinatory logic background.

**R5 (nit): the reference style.** Author-year keys like "[EdVW 2010]" and "[Endrullis and Zantema 2014]" do not match LIPIcs' default numeric style (LMCS accepts either). Convert to BibTeX and let the class format them.

**R6 (nit): "Regular recurrence sets certify non-termination [Endrullis and Zantema 2014, 2015]".** "Recurrence set" is program-analysis terminology (Gupta et al. 2008). Endrullis and Zantema speak of regular languages closed under rewriting that contain no normal forms.
*Fix:* "Non-termination can be certified by a regular set of terms that is closed under rewriting and contains no normal form [EZ 2014, 2015]."

### 4.2 Notation consistency

**N1 (minor): symbol clashes.** Q is both the tester constant (`Q = C N₁`, §4) and the counter index in Lemma 6 ("For all Q, x and R"). P is both the tester constant and "P = Q + x + 3" in the gloss of Lemma 6. R is an argument *list* (Lemmas 1–2, 5–6) while R₁…Rₖ are *terms* (§2 head loops). X, Y (§5) are fine.
*Fix:* in §5 use k for the counter and M for the first numeral; in §2 use t →⁺ t u₁ … uₖ.

**N2 (nit): subscripts are mixed** (N₀, Nₙ, N_{d₁}, N_{j+1}, d₀, a₀). Switch to LaTeX throughout ($N_0$, $N_{d_1}$) in the real submission.

**N3 (nit): arrow notation varies.** It appears as `→²`, `\to^{2}`, `→⁵`, `\to^{6m}`, `→⁺`, `→*` and `\to^{*}`. Fix one convention in §2: →ⁿ for exactly n steps, →⁺, →*.

**N4 (nit): L is written two ways.** `L R` in the display versus `L(N_x, Q)` in the text (§4). Use `L N_x Q`.

**N5 (nit): T(a) is used with integer subtraction but defined on ℕ;** see M15. In §7, say that `scTri` is defined by recursion, T(0) = 0 and T(k+1) = T(k) + k + 1, not by the closed form.

**N6 (nit): P′ (Unicode prime) versus P' (Lean doc comments).** Harmless; use $P'$.

**N7 (nit): the set is called "WN" but the property is written "is WN" / "not WN".** Fine once WN is defined as a set (M18).

---

## Counts

| Category | Blocker | Major | Minor | Nit | Total |
| --- | --- | --- | --- | --- | --- |
| 1. Correctness and rigor (M1–M18) | 0 | 4 (M5, M6, M7, M10) | 11 | 3 | 18 |
| 2. Overclaims, empirical labels, jargon (D1–D14) | 1 (D1) | 6 (D2, D3, D4, D6, D7, D8) | 5 | 2 | 14 |
| 3. Machine-sounding phrasing (C1–C33) | 0 | 0 | 7 | 26 | 33 |
| 4. Structure and conventions (S1–S11, R1–R6, N1–N7) | 1 (S1) | 4 (S2, S3, S4, R4) | 10 | 9 | 24 |
| **Total** | **2** | **14** | **33** | **40** | **89** |
