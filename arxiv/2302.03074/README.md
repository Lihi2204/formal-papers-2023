# Rational functions via recursive schemes (`arXiv:2302.03074`)

Lean 4 formalization of **Siddharth Bhaskar, Jane Chandlee, and Adam Jardine**, *"Rational functions via recursive schemes"* (`arXiv:2302.03074`).

Every definition, lemma, and theorem of the paper — including syntactic composition of order-preserving Boolean Monadic Recursive Schemes (BMRS), blank enrichment, the Elgot–Mezei decomposition theorem, and the characterization of subsequential and rational string functions — is formalized and proved unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) in namespace `Papers.arxiv_2302_03074`.

## Source & Attribution

- **Title**: *Rational functions via recursive schemes*
- **Author(s)**: Siddharth Bhaskar, Jane Chandlee, Adam Jardine
- **Copyright**: Copyright © 2023 Siddharth Bhaskar, Jane Chandlee, Adam Jardine (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2302.03074 (`arXiv:2302.03074`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Structure

- `Papers/arxiv_2302_03074.lean` — Top-level entry module re-exporting all submodules.
- `Papers/arxiv_2302_03074/Defs.lean` — String structures (`strMin`, `strMax`, `strSucc`, `strPred`), BMRS syntax (`Term`) and big-step semantics (`HeadlessBMRS.Eval`), multiheaded schemes, order-preserving interpretations (`Interpretation`), transductions (`Interpretation.transduction`), left-right syntactic duality (`Interpretation.dual`), and the Section 4 worked example (`section4Example`).
- `Papers/arxiv_2302_03074/NormalForm.lean` — Section 6.1 normal-form reduction (`normalizeInterp`, `normalize`) eliminating index-level `if-then-else` expressions and flattening `S`/`P` chains to unary calls while preserving `Eval`, `WellDefined`, `Strict`, `IsPredBMRS`, and `IsSuccBMRS`.
- `Papers/arxiv_2302_03074/Composition.lean` — Blank deletion (`deleteBlanks`), strictification (`strictify`), de-strictification (`destrictify`), copy-indexed substitution (`substTerm`, `substBMRS`, `eval_substBMRS_iff`), strict syntactic composition (`strictComp`, `transduction_strictComp`), and counterexamples for literal `m > 1` substitution (`naiveSubst_counterexample_fundamental_adjunction`, `naiveStrictComp_counterexample`).
- `Papers/arxiv_2302_03074/BlankEnrichment.lean` — Non-blank index maps (`starIdx`, `succNonBlank`, `predNonBlank`), `maxc`/`minc` detection (`maxMinBMRS`, `eval_maxc_iff`, `eval_minc_iff`), guarded star transformation (`starTerm`, `starBMRS`, `eval_starBMRS_of_eval`), blank enrichment (`blankEnrich`, `blankEnrich_strict`, `deleteBlanks_transduction_blankEnrich`), general syntactic composition (`comp`, `comp_wellDefined`, `transduction_comp`), and counterexamples to literal `maxc` (`literalMaxc_counterexample`) and unguarded `def:T star` (`unguardedStar_counterexample`).
- `Papers/arxiv_2302_03074/Transducers.lean` — Left-subsequential (`LeftSubsequentialTransducer`), right-subsequential (`RightSubsequentialTransducer`), and nondeterministic finite-state (`NondetTransducer`) transducers instantiating `Cslib.Automata.Transducer`, reversal duality (`isRightSubsequential_iff_reverse`), and an unconditional proof of the Elgot–Mezei decomposition theorem (`elgot_mezei`).
- `Papers/arxiv_2302_03074/Bekic.lean` — Bekić's Lemma on complete lattices (`bekic_lfp`, built on `Mathlib.Order.FixedPoints`) and crossing-profile least-fixed-point semantics for normal-form BMRS (`globalLfp`, `eval_call_iff_globalLfp`, `profile`, `globalLfp_eq_profile_next`, `profile_const_of_isPredBMRS`).
- `Papers/arxiv_2302_03074/Rational.lean` — Unconditional proofs of `thm:subseq` (`transduction_isLeftSubsequential`, `transduction_isRightSubsequential`, `exists_predBMRS_of_isLeftSubsequential`, `exists_succBMRS_of_isRightSubsequential`, `exists_predBMRS_iff_isLeftSubsequential_and_nil`, `exists_succBMRS_iff_isRightSubsequential_and_nil`), Theorem 6 (`transduction_isRational`, `exists_bmrs_of_isRational`, `exists_bmrs_iff_isRational_and_nil`), the empty-string boundary witness (`const_nonempty_not_bmrs`), and the non-strict two-way joint non-vacuity witness (`lastTrueFilterExample_witness`).

## Paper-to-Lean Fidelity Mapping

All Lean identifiers below are in `namespace Papers.arxiv_2302_03074`.

| Source Item (`main.tex`) | Lean Declaration(s) | Status / Notes |
| --- | --- | --- |
| Sec. 2 Defs. 1–2 (`main.tex:140-166`) | `strMin`, `strMax`, `strSucc`, `strPred` | Exact string structure on `Fin s.length`. |
| Sec. 3 Def. 3 & Fig. `fig:terms` (`main.tex:185-270`) | `SortType`, `Term` | Two-sorted (`ind`, `bool`) grammar of BMRS terms. |
| Sec. 3 Def. 4 (`main.tex:290-299`) | `HeadlessBMRS` | Headless `α`-BMRS over finite recursive function names `F`. |
| Sec. 3 Def. 5 & Fig. `fig:semantics` (`main.tex:303-434`) | `HeadlessBMRS.Eval`, `HeadlessBMRS.Eval.deterministic` | Exact big-step operational semantics and determinacy. |
| Sec. 3 Defs. 6–7 (`main.tex:439-449`) | `MultiHeadBMRS`, `HeadlessBMRS.IsPredBMRS`, `HeadlessBMRS.IsSuccBMRS` | Multiheaded schemes, `BMRS^P` (no `S`), `BMRS^S` (no `P`). |
| Sec. 4 Defs. 8–10 (`def:transduction`, `main.tex:454-474`) | `Interpretation`, `Interpretation.WellDefined`, `Interpretation.Strict`, `Interpretation.transduction`, `Interpretation.activePairs`, `Interpretation.transduction_getElem_eq_iff` | Exact lexicographic transduction + Section 4 worked example `section4Example`. |
| Sec. 4 Thm. `thm:subseq` (`main.tex:504-508`) | `transduction_isLeftSubsequential`, `transduction_isRightSubsequential`, `exists_predBMRS_of_isLeftSubsequential`, `exists_succBMRS_of_isRightSubsequential`, `exists_predBMRS_iff_isLeftSubsequential_and_nil`, `exists_succBMRS_iff_isRightSubsequential_and_nil` | Forward unconditional; backward sharp with `f [] = []` (see Note 4 below). |
| Sec. 4 Def. `def:substitution` & Lem. `lem:fundamental adjunction` (`main.tex:514-526`) | `substTerm`, `substBMRS`, `eval_substBMRS_iff` | Copy-indexed repair for all `m > 0` + counterexample `naiveSubst_counterexample_fundamental_adjunction` (see Note 1 below). |
| Sec. 5.2 Def. 12 & Lem. `lem:strictification correctness` (`main.tex:602-624`) | `strictify`, `strictify_strict`, `deleteBlanks_transduction_strictify` | Exact strictification via `Option α` (`□ = none`). |
| Sec. 5.3 Def. 13 & Lem. `lem:destrictification correctness` (`main.tex:630-645`) | `destrictify`, `destrictify_wellDefined`, `transduction_destrictify` | Exact de-strictification dropping the blank head. |
| Sec. 5.4 Def. 14 & Lem. `lem:strict comp correctness` (`main.tex:700-736`) | `strictComp`, `strictComp_strict`, `transduction_strictComp` | Exact strict composition for all `m, n` via copy-indexed substitution + counterexample `naiveStrictComp_counterexample` (see Note 1 below). |
| Sec. 6.1 Normal form (`main.tex:774-780`) | `Term.IsNormalForm`, `HeadlessBMRS.IsNormalForm`, `Interpretation.IsNormalForm`, `normalizeInterp`, `normalize`, `transduction_normalize` | Eliminates index-level `ite` and flattens `S`/`P` chains while preserving `IsPredBMRS`/`IsSuccBMRS`. |
| Sec. 6.2 Def. 15 & Rem. `rem:properties of blanked out string` (`main.tex:787-816`) | `starIdx`, `succNonBlank`, `predNonBlank`, `maxMinBMRS`, `eval_maxc_iff`, `eval_minc_iff`, `succNonBlank_strSucc_of_some`, `predNonBlank_strPred_of_some` | Repaired `maxc`/`minc` + repaired Rem. 1(7) with `literalMaxc_counterexample` (see Notes 2–3 below). |
| Sec. 6.2 Defs. 16–17 (`def:T star`) & Thm. `thm:correctness of star transf` (`main.tex:819-882`) | `starTerm`, `starBMRS`, `eval_starBMRS_of_eval`, `eval_starBMRS_succ_of_eval`, `eval_starBMRS_pred_of_eval` | Guarded `f(S x)`/`f(P x)` translation + `unguardedStar_counterexample` (see Note 3 below). |
| Sec. 6.3 Def. 18, Lem. 5, Thm. `thm:correctnes of pi_b` (`main.tex:887-925`) | `blankEnrich`, `blankEnrich_strict`, `deleteBlanks_transduction_blankEnrich` | Exact blank-enrichment preservation and correctness. |
| Sec. 7 Def. `def:comp` & Thm. `thm:comp` (`main.tex:933-950`) | `comp`, `comp_wellDefined`, `transduction_comp` | Exact general syntactic composition `ρ ⊗ π = (ρ'_b ⊗ π')†`. |
| Sec. 7 Thm. `thm:em` (`main.tex:954-957`) | `elgot_mezei` | Self-contained unconditional proof of Elgot–Mezei on `NondetTransducer`. |
| Sec. 7 Thm. 6 (`main.tex:960-967`) | `transduction_isRational`, `exists_bmrs_of_isRational`, `exists_bmrs_iff_isRational_and_nil` | Forward unconditional via Bekić's Lemma (`bekic_lfp`); backward exact Section 7 proof with `f [] = []` (see Note 4 below). |

## Axioms

All transducers (`LeftSubsequentialTransducer`, `RightSubsequentialTransducer`, `NondetTransducer`) instantiate the upstream `Cslib.Automata.Transducer` class (`Cslib.Computability.Automata.Transducers.Transducer`), and the fixed-point crossing-profile semantics (`Bekic.lean`) builds directly on `Mathlib.Order.FixedPoints` (`OrderHom.lfp`). Both Elgot–Mezei (`elgot_mezei`) and the forward direction of `thm:subseq` and Theorem 6 are proved from first principles under standard Lean axioms.

## Formalization Notes

During formalization of `arXiv:2302.03074`, four places were identified where a literal reading of the source preprint requires a minor refinement for formal soundness. For each item, a compiling counterexample theorem under standard Lean axioms is included alongside the repaired construction and all downstream proofs:

1. **Substitution and strict composition for copy count `m > 1` (`main.tex:514-526`, `main.tex:700-716`, `arXiv:2302.03074`)**:
   - In Definition `def:substitution` (`main.tex:514-516`), forming `p^π_i` by replacing only character predicates `σ` with `π(σ, i)` leaves `min`, `max`, `S`, and `P` interpreted over the input string `s` (of length `|s|`) rather than `⟦π⟧(s)` (of length `m|s|`). For `m = 2`, `s = [()]`, `x = 0`, and `T = max(x)`, `⟦π⟧(s)` has length `2` so `max(0)` is `false` in `⟦π⟧(s)` whereas `max(0)` is `true` in `s`; the same mismatch breaks literal `lem:strict comp correctness` when `ρ` uses `max`.
   - **Witnesses**: `Papers.arxiv_2302_03074.naiveSubst_counterexample_fundamental_adjunction` and `Papers.arxiv_2302_03074.naiveStrictComp_counterexample` (in `Composition.lean`).
   - **Repair**: Normalize `p` (resp. `ρ`) into Section 6.1 normal form, duplicate its recursive function symbols over `Fin m × F₁`, translate `min`/`max` by testing `(min(x) ∧ r = 0)` / `(max(x) ∧ r = m - 1)`, and route `f(S x)`/`f(P x)` to the next/previous copy index `(q, r + 1)` or `(S q, 0)` (resp. `(q, r - 1)` or `(P q, m - 1)`). This yields `substTerm`, `substBMRS`, `eval_substBMRS_iff`, `strictComp`, `strictComp_strict`, and `transduction_strictComp` for all `m, n`.

2. **Swapped `□` branches in `maxc` (`main.tex:797-798`, `arXiv:2302.03074`)**:
   - The literal equations `maxc(x) ≡ if □(x) then f(x) else ff` and `f(x) ≡ if max(x) then tt else (if □(S x) then ff else f(S x))` (`main.tex:797-798`) invert the `then`/`else` branches of both `□` tests, causing `maxc(0)` to evaluate to `false` on the string `a□` even though index `0` is the maximum non-blank position.
   - **Witness**: `Papers.arxiv_2302_03074.literalMaxc_counterexample` (in `BlankEnrichment.lean`).
   - **Repair**: Swapping both `□`-conditional branches (`maxMinDef`, `maxMinBMRS`) restores Remark 1 items (2)–(5) (`eval_maxc_iff`, `eval_minc_iff`).

3. **Trailing/leading blanks in Remark 1(7) and `def:T star` (`main.tex:813`, `main.tex:831-833`, `main.tex:846-852`, `arXiv:2302.03074`)**:
   - In Remark 1(7) (`main.tex:813`), `S(x⋆) = (S x)^S` does not hold when `x` is the rightmost non-blank index of `s` followed by trailing blanks (e.g. `s = a□`, `x = 0`), because `(S 0)^S = 1^S` is undefined while `S(0⋆) = 0`. Consequently, the literal clauses `f(S x) ↦ f^S(S x)` and `f(P x) ↦ f^P(P x)` in `def:T star` (`main.tex:831-833`) cause `f^S` to loop on trailing blanks (`S(1) = 1`) rather than terminating, falsifying literal `thm:correctness of star transf` (`main.tex:846-852`) and Lemma 5. (In the running example at `main.tex:793`, `4^P` is likewise `1` rather than `2`.)
   - **Witness**: `Papers.arxiv_2302_03074.unguardedStar_counterexample` (in `BlankEnrichment.lean`), proving that on `s = [some (), none]` at `x = 0`, `f(S x)` evaluates to `true` on `d(s) = [()]` while literal `f^S(S x)` has no derivation to either `true` or `false`.
   - **Repair**: Guard successor and predecessor recursive calls with `maxc`/`minc` (`f(S x) ↦ if maxc(x) then f⋆(x) else f^S(S x)` and `f(P x) ↦ if minc(x) then f⋆(x) else f^P(P x)` in `starTerm`, `starBMRS`), recovering `eval_starBMRS_of_eval`, `eval_starBMRS_succ_of_eval`, `eval_starBMRS_pred_of_eval`, `blankEnrich_strict`, `deleteBlanks_transduction_blankEnrich`, and `transduction_comp`.

4. **Empty-string output in `thm:subseq` and Theorem 6 (`main.tex:504-508`, `main.tex:960-963`, `arXiv:2302.03074`)**:
   - Because Sections 2–4 model input strings directly on domain `Fin s.length` without sentinel boundary markers (such as `⋊ s ⋉`), the empty string has empty domain and every order-preserving BMRS interpretation satisfies `⟦π⟧([]) = []` (`Interpretation.transduction_nil`). Standard subsequential and rational functions need not map `[]` to `[]`.
   - **Witness**: `Papers.arxiv_2302_03074.const_nonempty_not_bmrs` (in `Rational.lean`), proving that `fun _ ↦ [a]` is left-subsequential, right-subsequential, and rational, yet is not computed by any BMRS interpretation.
   - **Repair**: The forward directions (`transduction_isLeftSubsequential`, `transduction_isRightSubsequential`, `transduction_isRational`) hold unconditionally, and the backward and equivalence theorems (`exists_predBMRS_iff_isLeftSubsequential_and_nil`, `exists_succBMRS_iff_isRightSubsequential_and_nil`, `exists_bmrs_iff_isRational_and_nil`) state the exact sharp hypothesis `f [] = []`.
