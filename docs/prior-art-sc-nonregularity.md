# Prior-art check: non-regularity of {S,C} weak normalization (Stage 407a)

**Result being checked** (`sc_wn_not_regular`, `Universality/SigmaDance.lean`, Stage 406): in
combinatory logic with only S (`S x y z → x z (y z)`) and C (`C x y z → x z y`), the set of weakly
normalizing closed terms is **not** recognized by any finite deterministic bottom-up tree automaton.
The witness family is the equality tester `N_d N_a N_d P Q`, with `N_j = (C C)^j S`,
`P = S C C (C S C)` and `Q = C (C C S)`. It normalizes iff `a = d` (for `a ≥ d`). The proof finishes
with a pigeonhole on the automaton states of the numerals.

**Date of search:** 2026-09-29. Tools: web search, direct reading of arXiv/LMCS/DROPS PDFs, and
Waldmann's thesis chapters from his home page. Each source below is marked **[read]** (I read the
relevant full text), **[abstract]** (I read only the abstract or metadata), or **[secondary]** (I only
saw it described by another source).

---

## Bottom line

**Verdict: (b). There is closely related work, but the result looks new.**

- I found no statement anywhere that the WN set of {S,C}, or of any I-free and K-free multi-combinator
  basis, is non-regular. I also found none that it is regular.
- I found no statement that WN, SN or reachability is decidable or undecidable for {S,C}, {S,B,C} or
  {B,C,W} (bases without I or K). **This is the one thing that could make the result trivial.** If
  {S,C}-WN were known to be undecidable, non-regularity would follow at once, because membership in a
  regular tree language is decidable. I found no such result. The repository itself also treats
  {S,C} decidability as open (Stages 116ff, C22).
- For **{S,B,C,I}** (Smullyan's "aristocratic system", which is complete for λI), WN is undecidable.
  That follows from Church's undecidability for λI together with Waldmann's statement that
  CL_I(S,B,C,I) is CL_I-complete. So non-regularity is trivially known for that basis, but it uses I
  and B.
- Endrullis, de Vrijer and Waldmann (LMCS 2010, Example 7.4) give a first-order orthogonal non-erasing
  TRS (`a(b(x)) → x`, `c(c(d)) → c(c(d))`) whose normalizing set has infinitely many Nerode classes.
  The mechanism is the same as here: `aⁿbᵐ` counting plus a loop on a tie. So the **technique**
  (Myhill–Nerode or pigeonhole on unary counters, and in orthogonal non-erasing systems WN = SN) is
  folklore. The new part is producing this inside a **combinatory basis** that contains Waldmann's S,
  where every known single-combinator case (S, Owl δ, J, B) has a regular WN set, or is SN and so
  trivially regular.
- General regularity-preservation theorems (linear or left-linear growing, shallow) do not cover S or C.

---

## 1. Decidability of WN/SN/reachability for {S,C} and related I-free, K-free bases

**Found:**
- **Church (1936) / λI.** Church's unsolvability of having a normal form was proved for λI-β-conversion
  (Hindley–Seldin; SEP entry) **[secondary]**. The repository already cites the λI conservation
  theorem (Church 1941; Barendregt §9.5).
- **Waldmann, PhD thesis *The Combinator S*, Jena 1998, Ch. I §3.10 "Non-erasing Combinators"
  [read].** Theorem 3.10.2: *"CL_I(S,B,C,I) is CL_I-complete"*. The bracket abstraction uses I for the
  variable, C when x occurs only on the left, B when x occurs only on the right, and S when it occurs on
  both sides. Together with Church, this makes WN undecidable for {S,B,C,I}. The thesis does not
  discuss {S,C} or any basis without I.
- **Esolang "Combinatory logic" wiki [read]:** BCSI and its equivalents BTMI and IJ (Rosser) form the
  "aristocratic system". It lists open questions about one-combinator bases of that system, but says
  nothing on I-free bases.
- **Statman, "On the Word Problem for Combinators", RTA 2000, LNCS 1833, 203–213 [secondary:
  search-engine summary of its introduction; full text paywalled].** It proves the word problem
  decidable for all co-compositors plus finitely many instances of compositors. This is about the word
  problem (βη-equality), not WN, and not about {S,C}.
- **TLCA open problem #7 / RTA LOOP #96 (Statman 1993) [read TLCA page].** The question is whether
  the word problem for all proper combinators of order < 3 is decidable. S and C have order 3, so this
  does not apply.

**Not found:** any Turing-completeness, undecidability or decidability claim for {S,C}, {S,B,C},
{B,C,W} or {B,C,S} without I. General sources (Wikipedia/SEP/esolang) state undecidability only for
SK, SKI and BCKW. One page says "I is not definable from B, C, W", which is consistent with I-free
bases not being combinatorially complete, but says nothing about whether they are Turing-universal.

**Caveat (inference, not literature):** absence from web-indexed sources is weak evidence. A
Curry–Feys-era or Bimbó-book remark on I-free λI fragments could exist in print only. I could not
read Bimbó's book (see §4).

**Verdict for item 1: (c).** Nothing settles {S,C}. The trivial route through undecidability is
known only for bases that contain I (or K).

## 2. Waldmann's thesis and follow-ups

- **Waldmann, *The Combinator S*, PhD thesis, FSU Jena 1998**, <https://www.imn.htwk-leipzig.de/~waldmann/pub/phdthesis/>
  **[read: abstract, Ch. 0, I, III, IV; Ch. II (2.5 MB) not read].** Results claimed: CL(S) is
  top-terminating, has no ground loops, S-normalization is decidable, and the normalizing S-terms are
  rational (*"cum grano salis ... proof by computer only partially completed"*). The conclusion (Ch. III)
  asks for *"a general argument that tells why rational languages can describe CL(S)"* and
  *"generalizations applicable to a larger class of rewrite systems"*. It names the word problem as
  the main open question. **It says nothing about which other bases have rational normalizing sets,
  and it makes no non-regularity claim.**
- **Waldmann, "The Combinator S", *Information and Computation* 159 (2000) 2–21**, doi:10.1006/inco.2000.2874 **[abstract]**.
- **Waldmann, "Normalization of S-terms is decidable", RTA 1998, LNCS 1379, 138–150**, doi:10.1007/BFb0052367 **[abstract]**.
- **Waldmann, "Deciding head normalization and proving top termination for CL(S)", WST 1999** **[title only]**.
- **Endrullis, de Vrijer, Waldmann, "Local Termination: Theory and Practice", LMCS 6(3:20) 2010**,
  <https://arxiv.org/abs/1006.4955> **[read §7]**. This is the most relevant adjacent paper:
  - Prop. 7.1 restates Waldmann: *"The set of normalising ground S-terms is a rational language."*
  - Lemma 7.3: for WN = SN systems, each Nerode class of N is closed under rewriting and expansion.
    Cor. 7.5: N is regular iff it has finitely many Nerode classes.
  - **Example 7.4:** an orthogonal non-erasing first-order TRS with *infinitely many* Nerode classes.
    Terms `c(aⁿ(bⁿ(c(d))))` are non-terminating, and those with n ≠ m terminate. This has the same
    shape as the equality tester (a tie on two unary counters decides looping versus halting), but it
    is in an ad hoc signature, not a combinatory basis.
  - It computes the minimal automata for Owl δ (2 states) and for CL(S) (38 states; Waldmann's grammar
    minimizes to 39 states, not his claimed 43). It raises no question about multi-combinator bases.
- **Geser, Hofbauer, Waldmann, Zantema, "Tree automata that certify termination of left-linear TRSs",
  RTA 2005** **[title only; listed on Waldmann's page]**. It is about termination certificates, not
  WN-set regularity.
- **Cheilaris, Ramirez, Zachos, "Checking in linear time if an S-term normalizes", 8th Panhellenic Logic
  Symposium 2011** **[secondary; from Wolfram's bibliography]**.

**Verdict for item 2: (b).** This is the framework (regular WN ⇔ finitely many Nerode classes) and a
generic non-regular example, but nothing about {S,C} or any combinatory basis.

## 3. Nakano–Iwami, Endrullis–Zantema, Probst–Studer, Dance of the Starlings

- **Nakano & Iwami, "Disproving Termination of Non-erasing Sole Combinatory Calculus with Tree
  Automata", CIAA 2024, LNCS 14839**, doi:10.1007/978-3-031-71112-1_19; full version
  <https://arxiv.org/abs/2406.14305> **[read intro and related work]**. It covers single combinators only.
  It disproves termination for 8 of Iwami's 10 open Smullyan combinators (P, P₃, D₁, D₂, Φ, Φ₂, S₁, S₂)
  using SAT-found tree automata with a final sink state. For prior work it cites B SN (Ikebuchi–Nakano),
  J SN (Probst–Studer), S and O non-terminating, and *"the set of normalizing S-terms is recognizable"*
  (Waldmann). **It has nothing on multi-combinator bases or on non-regularity.**
- **Iwami & Nakano, "Disproving Termination of O and S-like Combinators by Tree Automata", J. Information
  Processing 34 (2026) 39–44**, <https://www.jstage.jst.go.jp/article/ipsjjip/34/0/34_39/_article>
  **[abstract]**. It covers families generalizing M, O, P and Curry–Feys Sₙ. Again single combinators,
  about non-termination.
- **Endrullis & Zantema, "Proving non-termination by finite automata", RTA 2015, LIPIcs 36, 160–176**,
  <https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.RTA.2015.160>; extended version
  arXiv:1505.00478 **[read relevant parts]**. It builds non-WN and non-SN certificates as regular
  languages closed under rewriting, with examples for the S-rule and δ. The certificates are regular
  *subsets* of the non-normalizing terms, not a characterization of WN. Also Endrullis & Zantema,
  "Non-termination using Regular Languages", WST 2014, arXiv:1405.5662 **[skimmed]**.
  - Relation to this project: the Stage 402/404b "regular recurrence set" certificates are this
    technique. Non-regularity of WN does not rule them out; it only rules out a single automaton for
    all of WN.
- **Probst & Studer, "How to normalize the Jay", TCS 254 (2001) 677–681**, doi:10.1016/S0304-3975(00)00379-0 **[secondary]**. J is SN.
- **Ikebuchi & Nakano, "On properties of B-terms", LMCS 16(2:8) 2020**, arXiv:1901.11010 **[skimmed]**.
  B is SN. In the conclusion they list open ρ-property decidability for BCK and BCI terms and mention
  Waldmann's rational representation. They do not cover {S,C}.
- **Barendregt, Endrullis, Klop, Waldmann, "Dance of the Starlings", in *Raymond Smullyan on Self
  Reference*, Outstanding Contributions to Logic 14, Springer 2017, 67–111**, doi:10.1007/978-3-319-68732-2_5
  **[not read; the full text is on ResearchGate/Springer and I could not access it]**. From its
  description it is a survey of S alone. **Recommendation: read this before submission.** It is the
  most likely place for a remark on S combined with other combinators.
- **Klop, "New fixed point combinators from old", 2007** **[secondary via LMCS 2010]**: the normalizing
  Owl terms are known, and the set is regular with 2 states.

**Verdict for item 3: (b).** This is the active research line (tree automata for single-combinator
normalization). None of it covers multi-combinator bases or non-regularity.

## 4. Bimbó, Statman, Curry–Feys

- **Bimbó, *Combinatory Logic: Pure, Applied and Typed*, CRC 2011** **[table of contents only]**. The
  chapters include "Reductions and combinatory bases", "Second fixed point theorem and undecidability",
  "Undecidability of weak equality" and "Dual combinators". I could not check whether it discusses I-free
  λI bases.
- **Bimbó, SEP "Combinatory Logic" (rev. 2024)** **[read via summarizer]**. It covers the {B,C,W,I}
  base for "all functions that depend on all of their arguments", and {I,J}. It says nothing on {S,C},
  on I-free bases, or on Waldmann or Statman.
- Bimbó's relevance-logic work (e.g., decidability of T→, "Ticket entailment is decidable" type results)
  concerns **typed** combinators and implicational logics, and is not relevant to untyped normalization
  **[abstract/secondary]**.
- **Statman, "The word problem for Smullyan's lark combinator is decidable", J. Symb. Comput. 7 (1989)
  103–112** **[abstract]**. Also Sprenger & Wymann-Böni, "How to decide the lark", TCS 110 (1993)
  **[title]**. Both are single-combinator word problems.
- **Curry–Feys (1958), *Combinatory Logic I*** **[not read]**. The Sₙ family and the λI/non-erasing
  bases originate there, according to secondary sources.

**Verdict for item 4: (c).** Nothing relevant was found in what I could read. Bimbó's book is unchecked.

## 5. Wolfram, *Combinators: A Centennial View* (2021) and the S-prize discussion

- Essay: <https://writings.stephenwolfram.com/2020/12/combinators-a-centennial-view/> **[read via
  summarizer]**. It discusses only S and K. It says halting is undecidable in general for SK and asks
  whether S alone is universal. **There is no mention of {S,C} or other two-combinator bases.**
- **Wolfram, "A Bibliography of Combinators", arXiv:2106.11729** **[read the relevant section]**. It
  lists the S-alone literature (Zachos 1978; Shultis 1985; Waldmann 2000; Dörges 2002 Diplomarbeit
  "Unendliche Reduktionen in der kombinatorischen Logik", Leipzig, which I could not access; Cheilaris et
  al. 2011; Dance of the Starlings 2017). No entry is about {S,C} or non-regularity.
- **Vatan, "On Universality of the S Combinator", arXiv:2210.12893** **[read the start]**. It shows K is
  not S-definable and answers Wolfram's question in the definability sense. Nothing on {S,C}.

**Verdict for item 5: (c).**

## 6. General theory: regularity of normalizing sets for TRSs

- **TATA** (Comon, Dauchet, Gilleron, Löding, Jacquemard, Lugiez, Tison, Tommasi), *Tree Automata
  Techniques and Applications* **[secondary]**. For left-linear R the set NF(R) is regular.
  WN = pre*(NF) is regular whenever pre* preserves regularity.
- **Jacquemard, "Decidable approximations of term rewriting systems", RTA 1996, LNCS 1103, 362–376**
  **[abstract]**. For **linear growing** TRSs, *"the set of ground terms having a normal form ... is
  recognized by a finite tree automaton"*. Relaxing the conditions yields undecidable reachability.
- **Nagaya & Toyama, "Decidability for left-linear growing TRSs", RTA 1999; I&C 178 (2002) 499–514**
  **[abstract]**. Extends this to left-linear, right-non-linear growing systems.
- **Gilleron & Tison, "Regular tree languages and rewrite systems", Fundamenta Informaticae 24 (1995)
  157–175** **[abstract]**. Preservation of regularity is undecidable.
- **Genet, "Decidable approximations of sets of descendants and sets of normal forms", RTA 1998**
  **[title]**. Approximations only.

**Applicability (my own check, not from the literature).** In applicative form the S rule is
`@(@(@(S,x),y),z) → @(@(x,z),@(y,z))`. It is left-linear but right-non-linear (z is duplicated), and
the shared variables x and y sit at depths 3 and 2 in the left-hand side. So it is **not growing**,
not shallow, and not right-linear. Inverse S is non-left-linear. C is linear, but its variables are
also at depth > 1. None of these positive results apply, so they neither predict regularity (which
Waldmann needed a bespoke proof for) nor refute it. No general theorem implies non-regularity for a
specific system; Gilleron–Tison only says the question is undecidable in general.

**Verdict for item 6: (b)/(c).** The framework exists but settles nothing about {S,C}.

---

## Overall assessment and honest framing

1. **Novelty.** The specific claim, that the WN set of the {S,C} basis is not a regular tree language
   (in contrast to Waldmann's theorem for {S}), appears new. I found no prior statement. The standard
   way to make it trivial would be undecidability of {S,C}-WN, and I found no result either way.
2. **What is not new:**
   - the pigeonhole/Nerode method;
   - the existence of orthogonal non-erasing TRSs with non-regular WN sets (LMCS 2010, Ex. 7.4, same
     tie-on-two-counters mechanism);
   - non-regularity for complete or λI-complete bases (they are undecidable).
3. **Honest framing:**
   - The contribution is a **minimal combinatory separation**: adding the linear permutator C to S
     makes WN non-regular, so Waldmann's rational method cannot extend to {S,C}. The witness is small
     and explicit (`P`, `Q` of size ≤ 6) and the proof is **machine-checked in Lean 4** with a small
     axiom footprint.
   - It should **not** be presented as undecidability, or as evidence for it. Non-regular languages can
     be decidable, and here decidability is the program's open core (C22).
   - Cite LMCS 2010 Ex. 7.4 as the generic analogue.
   - Say explicitly that {S,B,C,I} is trivially non-regular (λI-complete) and that the point is the
     I-free, B-free two-element basis.
4. **Checks to do before submission (not done here):**
   - read Dance of the Starlings (2017);
   - skim Bimbó 2011 Ch. on bases and Curry–Feys §§ on λI/I-free combinators;
   - skim Dörges 2002;
   - consider emailing J. Waldmann or J. Endrullis, who would know any folklore on this.

## Suggested venues

1. **WST (International Workshop on Termination)**, as a 2–5 page extended abstract. This is the
   natural home of the CL(S) and tree-automata-for-combinators line (Waldmann WST 1999, Endrullis–Zantema
   WST 2014), and it has a low bar for a crisp separation note.
2. **FSCD** (the successor of RTA, where Waldmann 1998 and Endrullis–Zantema 2015 appeared), as a short
   or regular paper. For a full paper, pair the theorem with the Lean formalization and the
   recurrence-set certification results.
3. **LMCS or Information Processing Letters**, as a journal note. LMCS hosted both Local Termination
   (2010) and B-terms (2020). IPL fits a self-contained ~6-page non-regularity proof.

An **arXiv (cs.LO) preprint** first is also reasonable. CIAA (the venue of Nakano–Iwami 2024) is
another option if the automata angle is emphasized.

---

## Sources

- J. Waldmann, *The Combinator S*, PhD thesis, FSU Jena, 1998. <https://www.imn.htwk-leipzig.de/~waldmann/pub/phdthesis/> [read Ch. 0, I, III]
- J. Waldmann, "The Combinator S", *Information and Computation* 159(1–2):2–21, 2000. doi:10.1006/inco.2000.2874 [abstract]
- J. Waldmann, "Normalization of S-terms is decidable", RTA 1998, LNCS 1379:138–150. <https://link.springer.com/chapter/10.1007/BFb0052367> [abstract]
- J. Waldmann, publication list. <https://www.imn.htwk-leipzig.de/~waldmann/pub/> [read]
- J. Endrullis, R. de Vrijer, J. Waldmann, "Local Termination: Theory and Practice", LMCS 6(3:20), 2010. <https://arxiv.org/abs/1006.4955> [read §7]
- J. Endrullis, H. Zantema, "Proving non-termination by finite automata", RTA 2015, LIPIcs 36:160–176. <https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.RTA.2015.160>; arXiv:1505.00478 [read relevant parts]
- J. Endrullis, H. Zantema, "Non-termination using Regular Languages", WST 2014. arXiv:1405.5662 [skimmed]
- K. Nakano, M. Iwami, "Disproving Termination of Non-erasing Sole Combinatory Calculus with Tree Automata", CIAA 2024, LNCS 14839. doi:10.1007/978-3-031-71112-1_19; <https://arxiv.org/abs/2406.14305> [read intro/related work]
- M. Iwami, K. Nakano, "Disproving Termination of O and S-like Combinators by Tree Automata", J. Inf. Process. 34:39–44, 2026. <https://www.jstage.jst.go.jp/article/ipsjjip/34/0/34_39/_article> [abstract]
- M. Ikebuchi, K. Nakano, "On properties of B-terms", LMCS 16(2:8), 2020. arXiv:1901.11010 [skimmed]
- D. Probst, T. Studer, "How to normalize the Jay", TCS 254:677–681, 2001. doi:10.1016/S0304-3975(00)00379-0 [secondary]
- H. Barendregt, J. Endrullis, J. W. Klop, J. Waldmann, "Dance of the Starlings", in *Raymond Smullyan on Self Reference*, Springer, 2017, 67–111. doi:10.1007/978-3-319-68732-2_5 [READ in full, 2026-09-30, from a copy supplied by the user — see addendum]
- J. W. Klop, "New fixed point combinators from old", in *Reflections on Type Theory, λ-Calculus, and the Mind*, 2007, 197–210 [secondary]
- R. Statman, "On the Word Problem for Combinators", RTA 2000, LNCS 1833:203–213. doi:10.1007/10721975_14 [secondary]
- R. Statman, "The word problem for Smullyan's lark combinator is decidable", J. Symb. Comput. 7:103–112, 1989 [abstract]
- TLCA Open Problem #7 (Statman: word problem for proper combinators of order < 3). <https://tlca.di.unito.it/opltlca/opltlcasu14.html> [read]
- K. Bimbó, *Combinatory Logic: Pure, Applied and Typed*, CRC, 2011 [TOC only]; K. Bimbó, "Combinatory Logic", SEP (rev. 2024). <https://plato.stanford.edu/entries/logic-combinatory/> [read via summarizer]
- S. Wolfram, "Combinators: A Centennial View", 2020/2021. <https://writings.stephenwolfram.com/2020/12/combinators-a-centennial-view/> [read via summarizer]
- S. Wolfram, "A Bibliography of Combinators". arXiv:2106.11729 [read relevant section]
- F. Vatan, "On Universality of the S Combinator". arXiv:2210.12893 [read opening]
- Esolang wiki, "Combinatory logic". <https://esolangs.org/wiki/Combinatory_logic> [read via summarizer]
- F. Jacquemard, "Decidable approximations of term rewriting systems", RTA 1996, LNCS 1103:362–376. <https://link.springer.com/chapter/10.1007/3-540-61464-8_65> [abstract]
- T. Nagaya, Y. Toyama, "Decidability for left-linear growing term rewriting systems", RTA 1999; *I&C* 178:499–514, 2002 [abstract]
- R. Gilleron, S. Tison, "Regular tree languages and rewrite systems", *Fundamenta Informaticae* 24:157–175, 1995 [abstract]
- T. Genet, "Decidable approximations of sets of descendants and sets of normal forms", RTA 1998, LNCS 1379:151–165 [title]
- H. Comon et al., *Tree Automata Techniques and Applications* (TATA) [secondary]


## Addendum (2026-09-30): "Dance of the Starlings" read

Barendregt, Endrullis, Klop, Waldmann (2017), read in full from a copy supplied by the user. It is a survey of
CL(S) with open questions (termination, word problem, λ-translation, infinitary behaviour, automata methods).
 - No discussion of {S,C} or of any basis extending S by one combinator. The only other basis mentioned is
   CLI = {I, S, B, C}, in connection with λ-translations and convertibility.
 - §3 restates Waldmann's Theorem 9 (normalizing closed S-terms form a regular tree language, via the Nerode
   congruence) and the automatic construction of [Endrullis et al.]; Question 10 conjectures a regular
   automaton for head-normalizing S-terms.
 - Closest remark — Question 34 and the sentence after it: "Experiments suggest that the set of terminating
   S-terms in λ-calculus is not regular. Note that by contrast, this set is regular in Combinatory Logic." A
   conjecture about the λ-translation of S, not a combinatory basis.
Verdict unchanged: (b) adjacent work, the {S,C} result appears new. Cite Question 34 as the nearest remark.
