module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bartłomiej Polaczyk,
   "Concentration bounds for sampling without replacement and Hoeffding statistics",
   arXiv:2301.03096 (v1), https://arxiv.org/abs/2301.03096. Original paper copyright (c) 2023
   Bartłomiej Polaczyk, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original author is implied. See README.md.
-/

public import Papers.arxiv_2301_03096.Herbst
public import Papers.arxiv_2301_03096.InterchangeMLS
public import Papers.arxiv_2301_03096.SupremumHoeffding
public import Papers.arxiv_2301_03096.SingleHoeffding
public import Papers.arxiv_2301_03096.SamplingSuprema
public import Papers.arxiv_2301_03096.SamplingBennett
public import Papers.arxiv_2301_03096.RademacherComparison
public import Papers.arxiv_2301_03096.NonSymmetricExample

/-!
# Concentration Bounds for Sampling Without Replacement and Hoeffding Statistics

Formalization in Lean 4 (under standard Lean axioms) of Bartłomiej Polaczyk,
*Concentration bounds for sampling without replacement and Hoeffding statistics*,
`arXiv:2301.03096v1` (<https://arxiv.org/abs/2301.03096>).

## Module architecture

* `Papers.arxiv_2301_03096.Herbst`: Herbst exponential-entropy argument (`Appendix C`,
  Propositions C.1, C.2, C.3).
* `Papers.arxiv_2301_03096.InterchangeMLS`: modified log-Sobolev inequality for the
  interchange process (`Section 1.2`), built on `PaperLib.Probability.LogSobolev.Interchange`.
* `Papers.arxiv_2301_03096.SupremumHoeffding`: Bernstein and positive MGF inequalities for
  suprema of Hoeffding statistics (`Section 4`, Proposition 4.1, Lemma 4.2).
* `Papers.arxiv_2301_03096.SingleHoeffding`: Bennett, Bernstein, and double-centered Bennett
  inequalities for single Hoeffding statistics (`Section 3`, Theorems 3.1, 3.3, Proposition 3.4,
  Remark 3.2).
* `Papers.arxiv_2301_03096.SamplingSuprema`: Hoeffding convex-increasing comparison (`Lemma 2.1`,
  `Appendix A`) and Bernstein inequality (`Proposition 2.5`) for suprema under sampling without
  replacement.
* `Papers.arxiv_2301_03096.SamplingBennett`: Ledoux MGF bound (`Lemma 2.4`, `Appendix B`) and
  Bennett inequality (`Theorem 2.2`, `C₁ = 36`, `C₂ = 46`) for suprema under sampling without
  replacement.
* `Papers.arxiv_2301_03096.RademacherComparison`: Rademacher symmetrization, contraction, and
  variance-proxy comparison (`Section 2`, Remark 2.3).
* `Papers.arxiv_2301_03096.NonSymmetricExample`: non-symmetric set separation example
  (`Appendix D`) and concrete `Fin 4` non-vacuity and double-centering witnesses (`Remark 3.2`).
-/

public section

namespace Papers.arxiv_2301_03096

end Papers.arxiv_2301_03096
