# Revision log: draft rev 26 → rev 44

Response to `review-rev26.md`. The draft itself lives in the Claude doc
"Weak Normalization in CL(S,C) Is Not Regular" (https://claude.ai/code/artifact/de47d171-c1c6-4d58-a87f-c05d47d80d4c).

## Addressed

| Finding | Change |
| --- | --- |
| D1 (blocker) | §6: the census count is 397,154 (the 7-leaf run contains the 6-leaf run). D is credited to the template search around E, which was stopped after about half of its 148,000 candidates. |
| S1 (blocker) | New Acknowledgements section with draft AI-assistance wording. Dagstuhl Publishing (LIPIcs) requires declaring substantive GenAI use; no LMCS policy was found. **The author must finalize the wording.** |
| D2, D3, D5 | §6 rewritten from the probe outputs: fuel-bounded runs, undecided results, "most families normalize for every k or eventually", certified periods are all 2 (parity of a C chain, with an explicit example), about 1,200 irregular families. The step-13 claim is now restricted to the head-reduction path for k ≤ 40. |
| D4 | The 5,633 recurrence certificates are labelled as Python-checked and outside Lean. The `scOrbitOk` guard is scoped to k ≤ 1000. The 4.9√K figure is labelled as an extrapolation; the §4 Remark is labelled as not formalized. |
| D6 | "First proof" is replaced by "no earlier non-regularity result for a basis whose normalization problem is not already known to be undecidable". §1 now has the one-line proof that `{S,C}` is not λI-complete. |
| D7, D8, D9 | Waldmann's thesis question is described accurately. Gilleron–Tison is cited as an undecidability result. The condition S and C violate is named "growing", with depths. EdVW are credited with applying Myhill–Nerode. |
| D11–D14 | Jargon removed or defined ("test term", "head loop", "bad" pairs). The Minsky sentence is weakened to "main missing ingredient". §9.5 is re-posed. "Decides a relation" is removed. |
| M1, M2 | Lemma 2's case conditions are stated precisely. The gloss is corrected: numerals before the minimum lose m + 1, those after it lose m. Note that the review's suggested wording was itself wrong for case 2. |
| M3, M4 | The Theorem 1 proof gives the explicit run formula. §7 notes that the formal proof uses the pair-collision lemma. |
| M5, M6 | Proposition 1 is added (regular WN ⇒ numeral relations recognizable ⇒ semilinear). The title is now "Weak Normalization in CL(S,C) Is Not Regular". Corollary 4 is framed as a second proof of Theorem 1. |
| M7, M8, M9 | Theorem 2 has a proof sketch (four cases plus a table of the nine small exits, checked against `scTriDiv` and the Lean case split). The Corollary rests on Corollary 3 only. The non-semilinearity proof is repaired (c_j = 0 case, a ≥ a₀, maximum of finitely many linear bounds, citation). |
| M10, M11, M12 | Conservation is attributed to O'Donnell 1977, Klop 1980 and Terese 2003. Orthogonal and non-erasing are defined. Confluence is marked as not needed. The automaton-model equivalence is cited (TATA). |
| M13–M18 | H, V and W are defined. Counter variables renamed (k, and G(x, k)). Subtraction in ℤ is marked. "Decrements itself" is gone from the abstract. The abstract now describes how each witness was found. WN is defined as a set. |
| C1–C33 | Machine-sounding phrasing reworked throughout. Most bold mini-heads inside running text removed; remaining ones are paragraph heads. |
| S2, S3, S4, S9–S11 | Availability paragraph added (GitHub, public). A contributions list is added, including the formalized conservation theorem. The §7 table now covers conservation, head loops, confluence, Lemma 8, the Theorem 2 case analysis and §6. The runner is described as sound only. Sizes are reproducible (SigmaDance 1,394 lines; SCDecidability 13,830; 41,175 tracked). All 28 cited theorems are confirmed pinned in `Audit.lean`. |
| R1–R4, R6 | References rebuilt. BEKW is given with editors (Fitting, Rayman; confirmed via Crossref). DOIs added and resolved. Ginsburg–Spanier, TATA, Terese, Klop, O'Donnell, Lean 4 and Church 1936 added; Church 1941 dropped. |

## Still open (for the author or a later pass)

- Final AI-disclosure wording (S1); author block and affiliation (C30); personal acknowledgements.
- Archived snapshot with a persistent identifier (Zenodo / Software Heritage) (S2).
- LIPIcs front matter: ACM CCS concepts, keywords (S8). BibTeX conversion and venue reference style (R5). LaTeX notation (N2, N3).
- Read Waldmann 2000, Jacquemard 1996 and Nagaya–Toyama 2002 in full before relying on their exact statements (D8, D10). Consider emailing Waldmann or Endrullis about folklore (D6).
- The reviewer's unverified question: whether some single non-erasing X makes `{S, X}` λI-complete. The new novelty sentence no longer depends on it.
- Final figure for the discovery diagram (S6); page-limit compression of §6 for FSCD (S7).
- Optional: simplify the Lean proof of Theorem 1 to the single-state pigeonhole (M4).
