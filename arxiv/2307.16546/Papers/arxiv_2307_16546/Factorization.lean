module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Johannes Siegele, Martin Pfurner, "An
   Overconstrained Vertical Darboux Mechanism", arXiv:2307.16546 (v1),
   https://arxiv.org/abs/2307.16546v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_16546.Factorization.DarbouxDecomp
public import Papers.arxiv_2307_16546.Factorization.RightSquareFactor
public import Papers.arxiv_2307_16546.Factorization.QuotientQ
public import Papers.arxiv_2307_16546.Factorization.FactorTP3
public import Papers.arxiv_2307_16546.Factorization.CircularUniqueness
public import Papers.arxiv_2307_16546.Factorization.GenericFactors
public import Papers.arxiv_2307_16546.Factorization.SpecialFactors
public import Papers.arxiv_2307_16546.Factorization.InitialMode

/-!
# Factorization of the Vertical Darboux Motion into Five Revolute Factors

Umbrella module re-exporting all Section 3 and Section 3.1 factorization modules of
`Papers.arxiv_2307_16546`:
* `Papers.arxiv_2307_16546.Factorization.DarbouxDecomp`: vertical Darboux translation-rotation
  decomposition (`verticalOscTransPoly`, `verticalDarbouxPoly_eq_trans_mul_rot`) and `P4Poly` norm.
* `Papers.arxiv_2307_16546.Factorization.RightSquareFactor`: Plücker invariance, uniqueness, and
  degenerate sharpness witness for `P₄` (`right_square_factor_verticalDarbouxPoly_eq_P4Poly`,
  `exists_right_square_factor_degenerate`).
* `Papers.arxiv_2307_16546.Factorization.QuotientQ`: degree-3 Darboux quotient `QPoly` and
  `QPaperPoly` discrepancy witness (`mul_P4Poly_sq_eq`, `QPaperPoly_erratum_counterexample`).
* `Papers.arxiv_2307_16546.Factorization.FactorTP3`: third factor `P3Poly` and quotient
  division `QPoly = TPoly * P3Poly` (`QPoly_eq_TPoly_mul_P3Poly`, `normPoly_TPoly`).
* `Papers.arxiv_2307_16546.Factorization.CircularUniqueness`: circular translation conditions and
  uniqueness of `(y₁, y₂)` (`TPoly_circular_translation_conditions`,
  `y1_y2_unique_of_circular_translation`).
* `Papers.arxiv_2307_16546.Factorization.GenericFactors`: generic five-factor decomposition
  (`verticalDarbouxPoly_five_factor_generic`).
* `Papers.arxiv_2307_16546.Factorization.SpecialFactors`: special five-factor decomposition,
  `z1SpecialPaper`/`z2SpecialPaper` discrepancy witness, and infinitely many 3-factor decompositions
  of `QPoly` (`verticalDarbouxPoly_five_factor_special`, `QPoly_non_vertical_three_factors`).
* `Papers.arxiv_2307_16546.Factorization.InitialMode`: initial 4RC vertical Darboux operation
  mode (`P4Poly_evalPoly_sq_eq_smul`, `verticalDarboux_initial_operation_mode`).

## Formalization notes

* `4rc.tex:274`: `QPaperPoly` prints `- 2 t (q₂ t + q₁) j` in the dual `j`-component, which agrees
  with `(t^2 + 1) M / P₄^2` if and only if `q₂ = 0` (`QPaperPoly_mul_P4Poly_sq_iff`,
  `QPaperPoly_erratum_counterexample`); `QPoly` uses `+ 2 t (q₂ t - q₁) j` (`mul_P4Poly_sq_eq`).
* `4rc.tex:313,317`: `z1SpecialPaper` and `z2SpecialPaper` (`[z₁, z₂] = z [b q₂ + c q₁,
  -b q₁ + c q₂]`) have the opposite sign in `z` relative to `P1SpecialPoly` (`4rc.tex:317`),
  witnessed by `P1SpecialPoly_erratum_counterexample`; `z1Special` and `z2Special` negate `z` so
  that `P1SpecialPoly * P2SpecialPoly = TPoly` holds (`P1SpecialPoly_mul_P2SpecialPoly`).
-/
