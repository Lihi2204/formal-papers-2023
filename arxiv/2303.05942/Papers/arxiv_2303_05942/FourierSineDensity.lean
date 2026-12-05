module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paavo Salminen, Christophe Vignat,
   "Probabilistic aspects of Jacobi theta functions", arXiv:2303.05942,
   https://arxiv.org/abs/2303.05942, DOI: https://doi.org/10.7146/math.scand.a-148416. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.DirichletSineDensity

/-!
# Sine-Basis Density Identification on `(-1, 1)`

Specializes `PaperLib.Analysis.Fourier.DirichletSineDensity` to the symmetric interval
`(-1, 1)`, identifying nonnegativity and measure uniqueness from Dirichlet sine moments
$\sin((k + 1)\pi(y + 1)/2)$ for finite measures concentrated on `(-1, 1)`. Used to identify the
killed Brownian transition density `(ee11)` in `KilledBrownianDensity.lean`.

## Main declarations

* `Papers.«arxiv-2303.05942».continuous_nonneg_of_sin_integral_eq`: if a finite measure `μ`
  concentrated on `(-1, 1)` agrees with a continuous function `g` on all Dirichlet sine moments
  `sin ((k + 1) * π * (y + 1) / 2)`, then `∫ φ dμ = ∫ y in Ioo (-1) 1, g y * φ y` for all
  continuous `φ` vanishing outside `(-1, 1)` and `0 ≤ g y` on `(-1, 1)`.
* `Papers.«arxiv-2303.05942».measure_eq_withDensity_of_sin_integral_eq`: uniqueness of the
  continuous density `g` on `(-1, 1)` from its Dirichlet sine moments.

## Source correspondence

Supporting analytic uniqueness bridge for `main.tex`
(`arXiv:2303.05942v1`, Section 3, `(ee11)`, lines 350–365).
-/

public section

noncomputable section

open MeasureTheory
open scoped ENNReal Real

namespace Papers.arxiv_2303_05942

/-- If a finite measure `μ` concentrated on `(-1, 1)` has the same Dirichlet sine moments as a
continuous function `g`, then `∫ φ ∂μ = ∫ y in (-1, 1), g y * φ y` for all continuous `φ`
vanishing outside `(-1, 1)`, and `0 ≤ g y` on `(-1, 1)`. -/
theorem continuous_nonneg_of_sin_integral_eq
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsupp : μ (Set.Ioo (-1 : ℝ) 1)ᶜ = 0)
    (g : ℝ → ℝ) (hg_cont : Continuous g)
    (hsin : ∀ k : ℕ, ∫ y, Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2) ∂μ =
      ∫ y in Set.Ioo (-1 : ℝ) 1,
        g y * Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2)) :
    (∀ {φ : ℝ → ℝ}, Continuous φ → (∀ y ∉ Set.Ioo (-1 : ℝ) 1, φ y = 0) →
      ∫ y, φ y ∂μ = ∫ y in Set.Ioo (-1 : ℝ) 1, g y * φ y) ∧
    (∀ y ∈ Set.Ioo (-1 : ℝ) 1, 0 ≤ g y) := by
  refine Real.integral_eq_and_nonneg_of_dirichletSineMode_integral_eq
    (by norm_num : (-1 : ℝ) < 1) μ hsupp g hg_cont fun k ↦ ?_
  simpa only [Real.dirichletSineMode_neg_one_one] using hsin k

/-- Measure uniqueness on `(-1, 1)` from Dirichlet sine moments
`sin ((k + 1) * π * (y + 1) / 2)`. -/
theorem measure_eq_withDensity_of_sin_integral_eq
    (μ : Measure ℝ) [IsFiniteMeasure μ]
    (hsupp : μ (Set.Ioo (-1 : ℝ) 1)ᶜ = 0)
    (g : ℝ → ℝ) (hg_cont : Continuous g)
    (hsin : ∀ k : ℕ, ∫ y, Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2) ∂μ =
      ∫ y in Set.Ioo (-1 : ℝ) 1,
        g y * Real.sin ((k + 1 : ℝ) * Real.pi * (y + 1) / 2)) :
    μ = (volume.restrict (Set.Ioo (-1 : ℝ) 1)).withDensity
      fun y ↦ ENNReal.ofReal (g y) := by
  refine Real.measure_eq_withDensity_of_dirichletSineMode_integral_eq
    (by norm_num : (-1 : ℝ) < 1) μ hsupp g hg_cont fun k ↦ ?_
  simpa only [Real.dirichletSineMode_neg_one_one] using hsin k

end Papers.arxiv_2303_05942

end
end
