module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meghna Sharma, Naveen Kumar Jain, Sushil
   Kumar, "Constrained Radius Estimates Of Certain Analytic Functions", arXiv:2305.16210,
   https://arxiv.org/abs/2305.16210. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_16210.Defs
public import Papers.arxiv_2305_16210.KernelBounds

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Starlike Radii for the Class $\mathcal{K}^3_{b,c}$ (Theorem 3: Polynomials & Lower Bounds)

Formalization of the ten radius polynomials, smallest-root radii in `(0, 1 / 2)`, and universal
lower bounds of Theorem 3 in `arXiv:2305.16210` for the constrained analytic class
`InClassK3 b c` across the ten Ma–Minda starlike subclasses $\mathcal{S}^*_P$,
$\mathcal{S}^*(\alpha)$ (`0 ≤ α < 1`), $\mathcal{S}^*_L$, $\mathcal{S}^*_e$, $\mathcal{S}^*_c$,
$\mathcal{S}^*_{\sin}$, $\mathcal{S}^*_{\leftmoon}$, $\mathcal{S}^*_R$, $\mathcal{S}^*_{N_e}$,
and $\mathcal{S}^*_{SG}$. Left-boundary sharpness at `b = c = 0` for the six left-boundary cases
is established in `Papers/arxiv_2305_16210/Theorem3Sharpness.lean`.

## Main declarations

- Radius polynomials and smallest-root radii: `thm3PolyParabolic`, `thm3RadiusParabolic`,
  `thm3PolyStarlikeOrder`, `thm3RadiusStarlikeOrder`, `thm3PolyLemniscate`, `thm3RadiusLemniscate`,
  `thm3PolyExponential`, `thm3RadiusExponential`, `thm3PolyCardioid`, `thm3RadiusCardioid`,
  `thm3PolySine`, `thm3RadiusSine`, `thm3PolyLune`, `thm3RadiusLune`, `thm3PolyRational`,
  `thm3RadiusRational`, `thm3PolyNephroid`, `thm3RadiusNephroid`, `thm3PolySigmoid`,
  `thm3RadiusSigmoid`, together with `_def` unfolding equations and `_mem_Ioo`, `_eq_zero`, and
  `_lt_half` root localization theorems.
- Universal lower bounds: `thm3Radius*_le_starlikeRadius` for all ten Ma–Minda subclasses and all
  `b c : ℂ`.

## Source correspondence

In `2022-RadiusEstimates-Meghna.tex` (`arXiv:2305.16210`):

- Theorem 3 (`L878-1190`), equations `\label{K2-S-P}`, and `\label{K2-S-SG}`.

## Formalization Notes

None (all ten polynomials and lower bounds are faithful).
-/

public section

namespace Papers.arxiv_2305_16210

open Complex Filter Metric PaperLib.Complex Set Topology

/-! ### Ten radius polynomials and smallest-root radii -/

section PolynomialsAndRadii

/-- Radius polynomial for `parabolicKernel` on `InClassK3 b c`. -/
def thm3PolyParabolic (u v r : ℝ) : ℝ :=
  1 - (u + v) * r - (15 + 3 * u * v) * r ^ 2 - (17 * u + 12 * v) * r ^ 3 -
    (17 + 12 * u * v) * r ^ 4 - (15 * u + 3 * v) * r ^ 5 - (1 + u * v) * r ^ 6 + u * r ^ 7

theorem thm3PolyParabolic_def (u v : ℝ) : thm3PolyParabolic u v = fun r ↦
    1 - (u + v) * r - (15 + 3 * u * v) * r ^ 2 - (17 * u + 12 * v) * r ^ 3 -
      (17 + 12 * u * v) * r ^ 4 - (15 * u + 3 * v) * r ^ 5 - (1 + u * v) * r ^ 6 +
      u * r ^ 7 := by
  ext r; rw [thm3PolyParabolic]

/-- Smallest unit-interval root of `thm3PolyParabolic u v`. -/
noncomputable def thm3RadiusParabolic (u v : ℝ) : ℝ :=
  smallestRootInUnitInterval (thm3PolyParabolic u v)

theorem thm3RadiusParabolic_def (u v : ℝ) :
    thm3RadiusParabolic u v = smallestRootInUnitInterval (thm3PolyParabolic u v) := by
  rw [thm3RadiusParabolic]

/-- Radius polynomial for `starlikeOrderKernel α` on `InClassK3 b c`. -/
def thm3PolyStarlikeOrder (α u v r : ℝ) : ℝ :=
  1 - α - (u * α + v * α) * r - (7 + u * v + α + u * v * α) * r ^ 2 -
    (8 * u + 6 * v + u * α) * r ^ 3 - (9 + 6 * u * v - α) * r ^ 4 -
    (8 * u + 2 * v - u * α - v * α) * r ^ 5 - (1 + u * v - α - u * v * α) * r ^ 6 +
    α * u * r ^ 7

theorem thm3PolyStarlikeOrder_def (α u v : ℝ) : thm3PolyStarlikeOrder α u v = fun r ↦
    1 - α - (u * α + v * α) * r - (7 + u * v + α + u * v * α) * r ^ 2 -
      (8 * u + 6 * v + u * α) * r ^ 3 - (9 + 6 * u * v - α) * r ^ 4 -
      (8 * u + 2 * v - u * α - v * α) * r ^ 5 - (1 + u * v - α - u * v * α) * r ^ 6 +
      α * u * r ^ 7 := by
  ext r; rw [thm3PolyStarlikeOrder]

/-- Smallest unit-interval root of `thm3PolyStarlikeOrder α u v`. -/
noncomputable def thm3RadiusStarlikeOrder (α u v : ℝ) : ℝ :=
  smallestRootInUnitInterval (thm3PolyStarlikeOrder α u v)

theorem thm3RadiusStarlikeOrder_def (α u v : ℝ) :
    thm3RadiusStarlikeOrder α u v = smallestRootInUnitInterval (thm3PolyStarlikeOrder α u v) := by
  rw [thm3RadiusStarlikeOrder]

/-- Radius polynomial for `lemniscateKernel` on `InClassK3 b c`. -/
noncomputable def thm3PolyLemniscate (u v r : ℝ) : ℝ :=
  1 - Real.sqrt 2 + (2 * u - Real.sqrt 2 * u + 2 * v - Real.sqrt 2 * v) * r +
    (8 + 3 * u * v - Real.sqrt 2 * u * v) * r ^ 2 + (8 * u + 4 * v + Real.sqrt 2 * v) * r ^ 3 +
    (3 + Real.sqrt 2 + 3 * u * v + Real.sqrt 2 * u * v) * r ^ 4 + (2 * u + Real.sqrt 2 * u) * r ^ 5

theorem thm3PolyLemniscate_def (u v : ℝ) : thm3PolyLemniscate u v = fun r ↦
    1 - Real.sqrt 2 + (2 * u - Real.sqrt 2 * u + 2 * v - Real.sqrt 2 * v) * r +
      (8 + 3 * u * v - Real.sqrt 2 * u * v) * r ^ 2 + (8 * u + 4 * v + Real.sqrt 2 * v) * r ^ 3 +
      (3 + Real.sqrt 2 + 3 * u * v + Real.sqrt 2 * u * v) * r ^ 4 +
      (2 * u + Real.sqrt 2 * u) * r ^ 5 := by
  ext r; rw [thm3PolyLemniscate]

/-- Smallest unit-interval root of `thm3PolyLemniscate u v`. -/
noncomputable def thm3RadiusLemniscate (u v : ℝ) : ℝ :=
  smallestRootInUnitInterval (thm3PolyLemniscate u v)

theorem thm3RadiusLemniscate_def (u v : ℝ) :
    thm3RadiusLemniscate u v = smallestRootInUnitInterval (thm3PolyLemniscate u v) := by
  rw [thm3RadiusLemniscate]

/-- Radius polynomial for `exponentialKernel` on `InClassK3 b c`. -/
noncomputable def thm3PolyExponential (u v r : ℝ) : ℝ :=
  1 - Real.exp 1 + (u + v) * r + (1 + 7 * Real.exp 1 + u * v + Real.exp 1 * u * v) * r ^ 2 +
    (u + 8 * Real.exp 1 * u + 6 * Real.exp 1 * v) * r ^ 3 -
    (1 - 9 * Real.exp 1 - 6 * Real.exp 1 * u * v) * r ^ 4 -
    (u - 8 * Real.exp 1 * u + v - 2 * Real.exp 1 * v) * r ^ 5 -
    (1 - Real.exp 1 + u * v - Real.exp 1 * u * v) * r ^ 6 - u * r ^ 7

theorem thm3PolyExponential_def (u v : ℝ) : thm3PolyExponential u v = fun r ↦
    1 - Real.exp 1 + (u + v) * r + (1 + 7 * Real.exp 1 + u * v + Real.exp 1 * u * v) * r ^ 2 +
      (u + 8 * Real.exp 1 * u + 6 * Real.exp 1 * v) * r ^ 3 -
      (1 - 9 * Real.exp 1 - 6 * Real.exp 1 * u * v) * r ^ 4 -
      (u - 8 * Real.exp 1 * u + v - 2 * Real.exp 1 * v) * r ^ 5 -
      (1 - Real.exp 1 + u * v - Real.exp 1 * u * v) * r ^ 6 - u * r ^ 7 := by
  ext r; rw [thm3PolyExponential]

/-- Smallest unit-interval root of `thm3PolyExponential u v`. -/
noncomputable def thm3RadiusExponential (u v : ℝ) : ℝ :=
  smallestRootInUnitInterval (thm3PolyExponential u v)

theorem thm3RadiusExponential_def (u v : ℝ) :
    thm3RadiusExponential u v = smallestRootInUnitInterval (thm3PolyExponential u v) := by
  rw [thm3RadiusExponential]

/-- Radius polynomial for `cardioidKernel` on `InClassK3 b c`. -/
def thm3PolyCardioid (u v r : ℝ) : ℝ :=
  2 - (u + v) * r - (22 + 4 * u * v) * r ^ 2 - (25 * u + 18 * v) * r ^ 3 -
    (26 + 18 * u * v) * r ^ 4 - (23 * u + 5 * v) * r ^ 5 - (2 + 2 * u * v) * r ^ 6 + u * r ^ 7

theorem thm3PolyCardioid_def (u v : ℝ) : thm3PolyCardioid u v = fun r ↦
    2 - (u + v) * r - (22 + 4 * u * v) * r ^ 2 - (25 * u + 18 * v) * r ^ 3 -
      (26 + 18 * u * v) * r ^ 4 - (23 * u + 5 * v) * r ^ 5 - (2 + 2 * u * v) * r ^ 6 +
      u * r ^ 7 := by
  ext r; rw [thm3PolyCardioid]

/-- Smallest unit-interval root of `thm3PolyCardioid u v`. -/
noncomputable def thm3RadiusCardioid (u v : ℝ) : ℝ :=
  smallestRootInUnitInterval (thm3PolyCardioid u v)

theorem thm3RadiusCardioid_def (u v : ℝ) :
    thm3RadiusCardioid u v = smallestRootInUnitInterval (thm3PolyCardioid u v) := by
  rw [thm3RadiusCardioid]

/-- Radius polynomial for `sineKernel` on `InClassK3 b c`. -/
noncomputable def thm3PolySine (u v r : ℝ) : ℝ :=
  Real.sin 1 - (u + v - u * Real.sin 1 - v * Real.sin 1) * r -
    (8 + 2 * u * v - Real.sin 1 - u * v * Real.sin 1) * r ^ 2 -
    (9 * u + 6 * v - u * Real.sin 1) * r ^ 3 - (12 + 6 * u * v + Real.sin 1) * r ^ 4 -
    (11 * u + 5 * v + u * Real.sin 1 + v * Real.sin 1) * r ^ 5 -
    (4 + 4 * u * v + Real.sin 1 + u * v * Real.sin 1) * r ^ 6 - (3 * u + u * Real.sin 1) * r ^ 7

theorem thm3PolySine_def (u v : ℝ) : thm3PolySine u v = fun r ↦
    Real.sin 1 - (u + v - u * Real.sin 1 - v * Real.sin 1) * r -
      (8 + 2 * u * v - Real.sin 1 - u * v * Real.sin 1) * r ^ 2 -
      (9 * u + 6 * v - u * Real.sin 1) * r ^ 3 - (12 + 6 * u * v + Real.sin 1) * r ^ 4 -
      (11 * u + 5 * v + u * Real.sin 1 + v * Real.sin 1) * r ^ 5 -
      (4 + 4 * u * v + Real.sin 1 + u * v * Real.sin 1) * r ^ 6 -
      (3 * u + u * Real.sin 1) * r ^ 7 := by
  ext r; rw [thm3PolySine]

/-- Smallest unit-interval root of `thm3PolySine u v`. -/
noncomputable def thm3RadiusSine (u v : ℝ) : ℝ :=
  smallestRootInUnitInterval (thm3PolySine u v)

theorem thm3RadiusSine_def (u v : ℝ) :
    thm3RadiusSine u v = smallestRootInUnitInterval (thm3PolySine u v) := by
  rw [thm3RadiusSine]

/-- Radius polynomial for `luneKernel` on `InClassK3 b c`. -/
noncomputable def thm3PolyLune (u v r : ℝ) : ℝ :=
  2 - Real.sqrt 2 + (u - Real.sqrt 2 * u + v - Real.sqrt 2 * v) * r -
    (6 + Real.sqrt 2 + Real.sqrt 2 * u * v) * r ^ 2 - (7 * u + Real.sqrt 2 * u + 6 * v) * r ^ 3 -
    (10 - Real.sqrt 2 + 6 * u * v) * r ^ 4 -
    (9 * u - Real.sqrt 2 * u + 3 * v - Real.sqrt 2 * v) * r ^ 5 -
    (2 - Real.sqrt 2 + 2 * u * v - Real.sqrt 2 * u * v) * r ^ 6 - (u - Real.sqrt 2 * u) * r ^ 7

theorem thm3PolyLune_def (u v : ℝ) : thm3PolyLune u v = fun r ↦
    2 - Real.sqrt 2 + (u - Real.sqrt 2 * u + v - Real.sqrt 2 * v) * r -
      (6 + Real.sqrt 2 + Real.sqrt 2 * u * v) * r ^ 2 -
      (7 * u + Real.sqrt 2 * u + 6 * v) * r ^ 3 - (10 - Real.sqrt 2 + 6 * u * v) * r ^ 4 -
      (9 * u - Real.sqrt 2 * u + 3 * v - Real.sqrt 2 * v) * r ^ 5 -
      (2 - Real.sqrt 2 + 2 * u * v - Real.sqrt 2 * u * v) * r ^ 6 -
      (u - Real.sqrt 2 * u) * r ^ 7 := by
  ext r; rw [thm3PolyLune]

/-- Smallest unit-interval root of `thm3PolyLune u v`. -/
noncomputable def thm3RadiusLune (u v : ℝ) : ℝ :=
  smallestRootInUnitInterval (thm3PolyLune u v)

theorem thm3RadiusLune_def (u v : ℝ) :
    thm3RadiusLune u v = smallestRootInUnitInterval (thm3PolyLune u v) := by
  rw [thm3RadiusLune]

/-- Radius polynomial for `rationalStarKernel` on `InClassK3 b c`. -/
noncomputable def thm3PolyRational (u v r : ℝ) : ℝ :=
  3 - 2 * Real.sqrt 2 + (2 * u - 2 * Real.sqrt 2 * u + 2 * v - 2 * Real.sqrt 2 * v) * r -
    (5 + 2 * Real.sqrt 2 - u * v + 2 * Real.sqrt 2 * u * v) * r ^ 2 -
    (6 * u + 2 * Real.sqrt 2 * u + 6 * v) * r ^ 3 - (11 - 2 * Real.sqrt 2 + 6 * u * v) * r ^ 4 -
    (10 * u - 2 * Real.sqrt 2 * u + 4 * v - 2 * Real.sqrt 2 * v) * r ^ 5 -
    (3 - 2 * Real.sqrt 2 + 3 * u * v - 2 * Real.sqrt 2 * u * v) * r ^ 6 -
    (2 * u - 2 * Real.sqrt 2 * u) * r ^ 7

theorem thm3PolyRational_def (u v : ℝ) : thm3PolyRational u v = fun r ↦
    3 - 2 * Real.sqrt 2 + (2 * u - 2 * Real.sqrt 2 * u + 2 * v - 2 * Real.sqrt 2 * v) * r -
      (5 + 2 * Real.sqrt 2 - u * v + 2 * Real.sqrt 2 * u * v) * r ^ 2 -
      (6 * u + 2 * Real.sqrt 2 * u + 6 * v) * r ^ 3 - (11 - 2 * Real.sqrt 2 + 6 * u * v) * r ^ 4 -
      (10 * u - 2 * Real.sqrt 2 * u + 4 * v - 2 * Real.sqrt 2 * v) * r ^ 5 -
      (3 - 2 * Real.sqrt 2 + 3 * u * v - 2 * Real.sqrt 2 * u * v) * r ^ 6 -
      (2 * u - 2 * Real.sqrt 2 * u) * r ^ 7 := by
  ext r; rw [thm3PolyRational]

/-- Smallest unit-interval root of `thm3PolyRational u v`. -/
noncomputable def thm3RadiusRational (u v : ℝ) : ℝ :=
  smallestRootInUnitInterval (thm3PolyRational u v)

theorem thm3RadiusRational_def (u v : ℝ) :
    thm3RadiusRational u v = smallestRootInUnitInterval (thm3PolyRational u v) := by
  rw [thm3RadiusRational]

/-- Radius polynomial for `nephroidKernel` on `InClassK3 b c`. -/
def thm3PolyNephroid (u v r : ℝ) : ℝ :=
  2 - (u + v) * r - (22 + 4 * u * v) * r ^ 2 - (25 * u + 18 * v) * r ^ 3 -
    (38 + 18 * u * v) * r ^ 4 - (35 * u + 17 * v) * r ^ 5 - (14 + 14 * u * v) * r ^ 6 -
    11 * u * r ^ 7

theorem thm3PolyNephroid_def (u v : ℝ) : thm3PolyNephroid u v = fun r ↦
    2 - (u + v) * r - (22 + 4 * u * v) * r ^ 2 - (25 * u + 18 * v) * r ^ 3 -
      (38 + 18 * u * v) * r ^ 4 - (35 * u + 17 * v) * r ^ 5 - (14 + 14 * u * v) * r ^ 6 -
      11 * u * r ^ 7 := by
  ext r; rw [thm3PolyNephroid]

/-- Smallest unit-interval root of `thm3PolyNephroid u v`. -/
noncomputable def thm3RadiusNephroid (u v : ℝ) : ℝ :=
  smallestRootInUnitInterval (thm3PolyNephroid u v)

theorem thm3RadiusNephroid_def (u v : ℝ) :
    thm3RadiusNephroid u v = smallestRootInUnitInterval (thm3PolyNephroid u v) := by
  rw [thm3RadiusNephroid]

/-- Radius polynomial for `sigmoidKernel` on `InClassK3 b c`. -/
noncomputable def thm3PolySigmoid (u v r : ℝ) : ℝ :=
  1 - Real.exp 1 + (2 * u + 2 * v) * r +
    (9 + 7 * Real.exp 1 + 3 * u * v + Real.exp 1 * u * v) * r ^ 2 +
    (10 * u + 8 * Real.exp 1 * u + 6 * v + 6 * Real.exp 1 * v) * r ^ 3 +
    (11 + 13 * Real.exp 1 + 6 * u * v + 6 * Real.exp 1 * u * v) * r ^ 4 +
    (10 * u + 12 * Real.exp 1 * u + 4 * v + 6 * Real.exp 1 * v) * r ^ 5 +
    (3 + 5 * Real.exp 1 + 3 * u * v + 5 * Real.exp 1 * u * v) * r ^ 6 +
    (2 * u + 4 * Real.exp 1 * u) * r ^ 7

theorem thm3PolySigmoid_def (u v : ℝ) : thm3PolySigmoid u v = fun r ↦
    1 - Real.exp 1 + (2 * u + 2 * v) * r +
      (9 + 7 * Real.exp 1 + 3 * u * v + Real.exp 1 * u * v) * r ^ 2 +
      (10 * u + 8 * Real.exp 1 * u + 6 * v + 6 * Real.exp 1 * v) * r ^ 3 +
      (11 + 13 * Real.exp 1 + 6 * u * v + 6 * Real.exp 1 * u * v) * r ^ 4 +
      (10 * u + 12 * Real.exp 1 * u + 4 * v + 6 * Real.exp 1 * v) * r ^ 5 +
      (3 + 5 * Real.exp 1 + 3 * u * v + 5 * Real.exp 1 * u * v) * r ^ 6 +
      (2 * u + 4 * Real.exp 1 * u) * r ^ 7 := by
  ext r; rw [thm3PolySigmoid]

/-- Smallest unit-interval root of `thm3PolySigmoid u v`. -/
noncomputable def thm3RadiusSigmoid (u v : ℝ) : ℝ :=
  smallestRootInUnitInterval (thm3PolySigmoid u v)

theorem thm3RadiusSigmoid_def (u v : ℝ) :
    thm3RadiusSigmoid u v = smallestRootInUnitInterval (thm3PolySigmoid u v) := by
  rw [thm3RadiusSigmoid]

end PolynomialsAndRadii

/-! ### Shared root-localization and disc-bound helpers -/

section Helpers

private def Thm3PosProps (P : ℝ → ℝ) : Prop :=
  ContinuousOn P (Set.Icc 0 1) ∧ 0 < P 0 ∧ smallestRootInUnitInterval P ∈ Set.Ioo (0 : ℝ) 1 ∧
    P (smallestRootInUnitInterval P) = 0 ∧ smallestRootInUnitInterval P < 1 / 2

private def Thm3NegProps (P : ℝ → ℝ) : Prop :=
  ContinuousOn P (Set.Icc 0 1) ∧ P 0 < 0 ∧ smallestRootInUnitInterval P ∈ Set.Ioo (0 : ℝ) 1 ∧
    P (smallestRootInUnitInterval P) = 0 ∧ smallestRootInUnitInterval P < 1 / 2

private lemma thm3_sqrt_two_bounds : (1 : ℝ) < Real.sqrt 2 ∧ Real.sqrt 2 < 3 / 2 := by
  have h1 : (1 : ℝ) < Real.sqrt 2 := by simpa using Real.sqrt_lt_sqrt zero_le_one one_lt_two
  have h2 : Real.sqrt 2 < 3 / 2 := by
    rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 2)]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  exact ⟨h1, h2⟩

private lemma thm3_pos_neg_props {P : ℝ → ℝ} (hcont : ContinuousOn P (Set.Icc 0 1))
    (h0 : 0 < P 0) (hhalf : P (1 / 2) < 0) (h1 : P 1 < 0) : Thm3PosProps P := by
  have hmem := smallestRootInUnitInterval_mem_of_pos_neg hcont h0 h1
  have heq := smallestRootInUnitInterval_eq_zero_of_pos_neg hcont h0 h1
  have hle := smallestRootInUnitInterval_le_of_nonpos hcont h0 (by norm_num) hhalf.le
  have hne : smallestRootInUnitInterval P ≠ 1 / 2 := fun h ↦ by linarith [h ▸ heq]
  exact ⟨hcont, h0, hmem, heq, lt_of_le_of_ne hle hne⟩

private lemma thm3_neg_pos_props {P : ℝ → ℝ} (hcont : ContinuousOn P (Set.Icc 0 1))
    (h0 : P 0 < 0) (hhalf : 0 < P (1 / 2)) (h1 : 0 < P 1) : Thm3NegProps P := by
  have hmem := smallestRootInUnitInterval_mem hcont h0 h1
  have heq := smallestRootInUnitInterval_eq_zero hcont h0 h1
  have hle := smallestRootInUnitInterval_le_of_nonneg hcont h0 (by norm_num) hhalf.le
  have hne : smallestRootInUnitInterval P ≠ 1 / 2 := fun h ↦ by linarith [h ▸ heq]
  exact ⟨hcont, h0, hmem, heq, lt_of_le_of_ne hle hne⟩

private noncomputable def thm3R (u v r : ℝ) : ℝ :=
  ((u + v) * r + (8 + 2 * u * v) * r ^ 2 + (9 * u + 6 * v) * r ^ 3 +
      (10 + 6 * u * v) * r ^ 4 + (9 * u + 3 * v) * r ^ 5 + (2 + 2 * u * v) * r ^ 6 +
      u * r ^ 7) /
    ((1 + r * u) * (1 + r ^ 2 + r * v) * (1 - r ^ 4))

private lemma thm3_den_pos {u v s : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (hs0 : 0 ≤ s) (hs1 : s < 1) :
    0 < 1 - s ^ 4 ∧ 0 < (1 + s * u) * (1 + s ^ 2 + s * v) * (1 - s ^ 4) := by
  have h1s4 : 0 < 1 - s ^ 4 := by
    have : s ^ 4 < 1 := pow_lt_one₀ hs0 hs1 (by norm_num)
    linarith
  exact ⟨h1s4, mul_pos (mul_pos (by positivity) (by positivity)) h1s4⟩

private lemma thm3_bound_left_check {u v s c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hpos : 0 <
      (1 - (7 + u * v) * s ^ 2 - (8 * u + 6 * v) * s ^ 3 - (9 + 6 * u * v) * s ^ 4 -
          2 * (4 * u + v) * s ^ 5 - (1 + u * v) * s ^ 6) -
        c * ((1 + s * u) * (1 + s ^ 2 + s * v) * (1 - s ^ 4))) :
    thm3R u v s < (1 + s ^ 4) / (1 - s ^ 4) - c := by
  obtain ⟨h1s4, hden⟩ := thm3_den_pos hu hv hs0 hs1
  have hdiff : ((1 + s ^ 4) / (1 - s ^ 4) - c) - thm3R u v s =
      ((1 - (7 + u * v) * s ^ 2 - (8 * u + 6 * v) * s ^ 3 - (9 + 6 * u * v) * s ^ 4 -
          2 * (4 * u + v) * s ^ 5 - (1 + u * v) * s ^ 6) -
        c * ((1 + s * u) * (1 + s ^ 2 + s * v) * (1 - s ^ 4))) /
        ((1 + s * u) * (1 + s ^ 2 + s * v) * (1 - s ^ 4)) := by
    rw [thm3R]; field_simp [h1s4.ne', hden.ne']; ring
  linarith [div_pos hpos hden]

private lemma thm3_bound_right_check {u v s c : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs0 : 0 ≤ s) (hs1 : s < 1)
    (hpos : 0 < c * ((1 + s * u) * (1 + s ^ 2 + s * v) * (1 - s ^ 4)) -
      (1 + 2 * (u + v) * s + (9 + 3 * u * v) * s ^ 2 + (10 * u + 6 * v) * s ^ 3 +
        (11 + 6 * u * v) * s ^ 4 + (10 * u + 4 * v) * s ^ 5 + (3 + 3 * u * v) * s ^ 6 +
        2 * u * s ^ 7)) :
    thm3R u v s < c - (1 + s ^ 4) / (1 - s ^ 4) := by
  obtain ⟨h1s4, hden⟩ := thm3_den_pos hu hv hs0 hs1
  have hdiff : (c - (1 + s ^ 4) / (1 - s ^ 4)) - thm3R u v s =
      (c * ((1 + s * u) * (1 + s ^ 2 + s * v) * (1 - s ^ 4)) -
        (1 + 2 * (u + v) * s + (9 + 3 * u * v) * s ^ 2 + (10 * u + 6 * v) * s ^ 3 +
          (11 + 6 * u * v) * s ^ 4 + (10 * u + 4 * v) * s ^ 5 + (3 + 3 * u * v) * s ^ 6 +
          2 * u * s ^ 7)) /
        ((1 + s * u) * (1 + s ^ 2 + s * v) * (1 - s ^ 4)) := by
    rw [thm3R]; field_simp [h1s4.ne', hden.ne']; ring
  linarith [div_pos hpos hden]

private lemma k3_isNormalized {b c : ℂ} :
    ∀ f ∈ ({f | InClassK3 b c f} : Set (ℂ → ℂ)), IsNormalizedAnalytic f :=
  fun _ hf ↦ hf.isNormalizedAnalytic

private lemma k3_dslope_ne {b c : ℂ} {r₀ : ℝ} (hr1 : r₀ ≤ 1) :
    ∀ f ∈ ({f | InClassK3 b c f} : Set (ℂ → ℂ)),
      ∀ z ∈ Metric.ball (0 : ℂ) r₀, dslope f 0 z ≠ 0 :=
  fun _ hf _ hz ↦ hf.dslope_ne_zero (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hz).trans_le hr1))

private lemma k3_disc {b c : ℂ} {r₀ : ℝ} (hr1 : r₀ ≤ 1) :
    ∀ f ∈ ({f | InClassK3 b c f} : Set (ℂ → ℂ)),
      ∀ z ∈ Metric.ball (0 : ℂ) r₀,
        ‖logDerivNormalized f z - (((1 + ‖z‖ ^ 4) / (1 - ‖z‖ ^ 4) : ℝ) : ℂ)‖ ≤
          thm3R ‖2 * c - 3 * b‖ ‖2 * c‖ ‖z‖ :=
  fun _ hf _ hz ↦
    hf.norm_logDerivNormalized_sub_le
      (mem_ball_zero_iff.mpr ((mem_ball_zero_iff.mp hz).trans_le hr1))

end Helpers

/-! ### Root localization and universal lower bounds -/

section RootLocalizationAndLowerBounds

private lemma thm3PolyParabolic_props {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Thm3PosProps (thm3PolyParabolic u v) := by
  have huv : 0 ≤ u * v := mul_nonneg hu hv
  exact thm3_pos_neg_props
    (by rw [thm3PolyParabolic_def]; exact Continuous.continuousOn (by fun_prop))
    (by rw [thm3PolyParabolic_def]; norm_num) (by rw [thm3PolyParabolic_def]; linarith)
    (by rw [thm3PolyParabolic_def]; linarith)

/-- For `u, v ≥ 0`, `thm3RadiusParabolic u v ∈ Set.Ioo 0 1`. -/
theorem thm3RadiusParabolic_mem_Ioo {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    thm3RadiusParabolic u v ∈ Set.Ioo (0 : ℝ) 1 := (thm3PolyParabolic_props hu hv).2.2.1
/-- For `u, v ≥ 0`, `thm3RadiusParabolic u v` is a root of `thm3PolyParabolic u v`. -/
theorem thm3RadiusParabolic_eq_zero {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    thm3PolyParabolic u v (thm3RadiusParabolic u v) = 0 := (thm3PolyParabolic_props hu hv).2.2.2.1
/-- For `u, v ≥ 0`, `thm3RadiusParabolic u v < 1 / 2`. -/
theorem thm3RadiusParabolic_lt_half {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    thm3RadiusParabolic u v < 1 / 2 := (thm3PolyParabolic_props hu hv).2.2.2.2

/-- **Theorem 3(i):** lower bound on the `parabolicKernel` starlike radius of `InClassK3 b c`. -/
theorem thm3RadiusParabolic_le_starlikeRadius (b c : ℂ) :
    thm3RadiusParabolic ‖2 * c - 3 * b‖ ‖2 * c‖ ≤
      starlikeRadius parabolicKernel {f | InClassK3 b c f} := by
  obtain ⟨hcont, h0, hmem, -, hhalf⟩ :=
    thm3PolyParabolic_props (norm_nonneg (2 * c - 3 * b)) (norm_nonneg (2 * c))
  refine le_starlikeRadius_of_disc_bound_parabolic hmem.1 hhalf.le
    k3_isNormalized (k3_dslope_ne hmem.2.le) (k3_disc hmem.2.le) fun s hs ↦ ?_
  refine thm3_bound_left_check (norm_nonneg _) (norm_nonneg _) hs.1 (hs.2.trans hmem.2) ?_
  have hp := smallestRootInUnitInterval_pos_of_lt hcont h0 hs.1 hs.2
  rw [thm3PolyParabolic_def] at hp; linarith

private lemma thm3PolyStarlikeOrder_props {α u v : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : Thm3PosProps (thm3PolyStarlikeOrder α u v) := by
  have huv : 0 ≤ u * v := mul_nonneg hu hv
  have hau : 0 ≤ α * u := mul_nonneg hα0 hu
  have hav : 0 ≤ α * v := mul_nonneg hα0 hv
  have hauv : 0 ≤ α * (u * v) := mul_nonneg hα0 huv
  exact thm3_pos_neg_props
    (by rw [thm3PolyStarlikeOrder_def]; exact Continuous.continuousOn (by fun_prop))
    (by rw [thm3PolyStarlikeOrder_def]; linarith)
    (by rw [thm3PolyStarlikeOrder_def]; linarith) (by rw [thm3PolyStarlikeOrder_def]; linarith)

/-- For `0 ≤ α < 1` and `u, v ≥ 0`, `thm3RadiusStarlikeOrder α u v ∈ Set.Ioo 0 1`. -/
theorem thm3RadiusStarlikeOrder_mem_Ioo {α u v : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : thm3RadiusStarlikeOrder α u v ∈ Set.Ioo (0 : ℝ) 1 :=
  (thm3PolyStarlikeOrder_props hα0 hα1 hu hv).2.2.1
/-- For `0 ≤ α < 1` and `u, v ≥ 0`, `thm3RadiusStarlikeOrder α u v` is a root of
`thm3PolyStarlikeOrder α u v`. -/
theorem thm3RadiusStarlikeOrder_eq_zero {α u v : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    thm3PolyStarlikeOrder α u v (thm3RadiusStarlikeOrder α u v) = 0 :=
  (thm3PolyStarlikeOrder_props hα0 hα1 hu hv).2.2.2.1
/-- For `0 ≤ α < 1` and `u, v ≥ 0`, `thm3RadiusStarlikeOrder α u v < 1 / 2`. -/
theorem thm3RadiusStarlikeOrder_lt_half {α u v : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hu : 0 ≤ u) (hv : 0 ≤ v) : thm3RadiusStarlikeOrder α u v < 1 / 2 :=
  (thm3PolyStarlikeOrder_props hα0 hα1 hu hv).2.2.2.2

/-- **Theorem 3(ii):** lower bound on the `starlikeOrderKernel α` starlike radius of
`InClassK3 b c`. -/
theorem thm3RadiusStarlikeOrder_le_starlikeRadius {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (b c : ℂ) :
    thm3RadiusStarlikeOrder α ‖2 * c - 3 * b‖ ‖2 * c‖ ≤
      starlikeRadius (starlikeOrderKernel α) {f | InClassK3 b c f} := by
  obtain ⟨hcont, h0, hmem, -, hhalf⟩ :=
    thm3PolyStarlikeOrder_props hα0 hα1 (norm_nonneg (2 * c - 3 * b)) (norm_nonneg (2 * c))
  refine le_starlikeRadius_of_disc_bound_starlikeOrder hα1 hmem.1 (hhalf.le.trans (by norm_num))
    k3_isNormalized (k3_dslope_ne hmem.2.le) (k3_disc hmem.2.le) fun s hs ↦ ?_
  refine thm3_bound_left_check (norm_nonneg _) (norm_nonneg _) hs.1 (hs.2.trans hmem.2) ?_
  have hp := smallestRootInUnitInterval_pos_of_lt hcont h0 hs.1 hs.2
  rw [thm3PolyStarlikeOrder_def] at hp; linarith

private lemma thm3PolyLemniscate_props {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Thm3NegProps (thm3PolyLemniscate u v) := by
  obtain ⟨hs1, hs2⟩ := thm3_sqrt_two_bounds
  have huv : 0 ≤ u * v := mul_nonneg hu hv
  have hsu : 0 ≤ (66 - 15 * Real.sqrt 2) * u := mul_nonneg (by linarith) hu
  have hsv : 0 ≤ (48 - 12 * Real.sqrt 2) * v := mul_nonneg (by linarith) hv
  have hsuv : 0 ≤ (30 - 6 * Real.sqrt 2) * (u * v) := mul_nonneg (by linarith) huv
  have h1u : 0 ≤ Real.sqrt 2 * u := mul_nonneg (by linarith) hu
  have h1v : 0 ≤ Real.sqrt 2 * v := mul_nonneg (by linarith) hv
  have h1uv : 0 ≤ Real.sqrt 2 * (u * v) := mul_nonneg (by linarith) huv
  exact thm3_neg_pos_props
    (by rw [thm3PolyLemniscate_def]; exact Continuous.continuousOn (by fun_prop))
    (by rw [thm3PolyLemniscate_def]; linarith)
    (by rw [thm3PolyLemniscate_def]; linarith) (by rw [thm3PolyLemniscate_def]; linarith)

/-- For `u, v ≥ 0`, `thm3RadiusLemniscate u v ∈ Set.Ioo 0 1`. -/
theorem thm3RadiusLemniscate_mem_Ioo {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    thm3RadiusLemniscate u v ∈ Set.Ioo (0 : ℝ) 1 := (thm3PolyLemniscate_props hu hv).2.2.1
/-- For `u, v ≥ 0`, `thm3RadiusLemniscate u v` is a root of `thm3PolyLemniscate u v`. -/
theorem thm3RadiusLemniscate_eq_zero {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    thm3PolyLemniscate u v (thm3RadiusLemniscate u v) = 0 :=
  (thm3PolyLemniscate_props hu hv).2.2.2.1
/-- For `u, v ≥ 0`, `thm3RadiusLemniscate u v < 1 / 2`. -/
theorem thm3RadiusLemniscate_lt_half {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    thm3RadiusLemniscate u v < 1 / 2 := (thm3PolyLemniscate_props hu hv).2.2.2.2

/-- **Theorem 3(iii):** lower bound on the `lemniscateKernel` starlike radius of `InClassK3 b c`. -/
theorem thm3RadiusLemniscate_le_starlikeRadius (b c : ℂ) :
    thm3RadiusLemniscate ‖2 * c - 3 * b‖ ‖2 * c‖ ≤
      starlikeRadius lemniscateKernel {f | InClassK3 b c f} := by
  obtain ⟨hcont, h0, hmem, -, hhalf⟩ :=
    thm3PolyLemniscate_props (norm_nonneg (2 * c - 3 * b)) (norm_nonneg (2 * c))
  refine le_starlikeRadius_of_disc_bound_lemniscate hmem.1 hhalf.le
    k3_isNormalized (k3_dslope_ne hmem.2.le) (k3_disc hmem.2.le) fun s hs ↦ ?_
  refine thm3_bound_right_check (norm_nonneg _) (norm_nonneg _) hs.1 (hs.2.trans hmem.2) ?_
  have hp := smallestRootInUnitInterval_lt_zero_of_lt hcont h0 hs.1 hs.2
  have hmul : 0 < (1 + s ^ 2) * (-thm3PolyLemniscate ‖2 * c - 3 * b‖ ‖2 * c‖ s) :=
    mul_pos (by positivity) (by linarith)
  rw [thm3PolyLemniscate_def] at hmul; linarith

private lemma thm3PolyExponential_props {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Thm3NegProps (thm3PolyExponential u v) := by
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have huv : 0 ≤ u * v := mul_nonneg hu hv
  have heu : 0 ≤ Real.exp 1 * u := mul_nonneg (by linarith) hu
  have hev : 0 ≤ Real.exp 1 * v := mul_nonneg (by linarith) hv
  have heuv : 0 ≤ Real.exp 1 * (u * v) := mul_nonneg (by linarith) huv
  exact thm3_neg_pos_props
    (by rw [thm3PolyExponential_def]; exact Continuous.continuousOn (by fun_prop))
    (by rw [thm3PolyExponential_def]; linarith)
    (by rw [thm3PolyExponential_def]; linarith) (by rw [thm3PolyExponential_def]; linarith)

/-- For `u, v ≥ 0`, `thm3RadiusExponential u v ∈ Set.Ioo 0 1`. -/
theorem thm3RadiusExponential_mem_Ioo {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    thm3RadiusExponential u v ∈ Set.Ioo (0 : ℝ) 1 := (thm3PolyExponential_props hu hv).2.2.1
/-- For `u, v ≥ 0`, `thm3RadiusExponential u v` is a root of `thm3PolyExponential u v`. -/
theorem thm3RadiusExponential_eq_zero {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    thm3PolyExponential u v (thm3RadiusExponential u v) = 0 :=
  (thm3PolyExponential_props hu hv).2.2.2.1
/-- For `u, v ≥ 0`, `thm3RadiusExponential u v < 1 / 2`. -/
theorem thm3RadiusExponential_lt_half {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    thm3RadiusExponential u v < 1 / 2 := (thm3PolyExponential_props hu hv).2.2.2.2

/-- **Theorem 3(iv):** lower bound on the `exponentialKernel` starlike radius of `InClassK3 b c`. -/
theorem thm3RadiusExponential_le_starlikeRadius (b c : ℂ) :
    thm3RadiusExponential ‖2 * c - 3 * b‖ ‖2 * c‖ ≤
      starlikeRadius exponentialKernel {f | InClassK3 b c f} := by
  let u := ‖2 * c - 3 * b‖; let v := ‖2 * c‖
  obtain ⟨hcont, h0, hmem, -, hhalf⟩ :=
    thm3PolyExponential_props (norm_nonneg (2 * c - 3 * b)) (norm_nonneg (2 * c))
  refine le_starlikeRadius_of_disc_bound_exponential hmem.1 hhalf.le
    k3_isNormalized (k3_dslope_ne hmem.2.le) (k3_disc hmem.2.le) fun s hs ↦ ?_
  refine thm3_bound_left_check (norm_nonneg _) (norm_nonneg _) hs.1 (hs.2.trans hmem.2) ?_
  have hp := smallestRootInUnitInterval_lt_zero_of_lt hcont h0 hs.1 hs.2
  have hepos : 0 < Real.exp 1 := Real.exp_pos 1
  have hid :
      (1 - (7 + u * v) * s ^ 2 - (8 * u + 6 * v) * s ^ 3 - (9 + 6 * u * v) * s ^ 4 -
          2 * (4 * u + v) * s ^ 5 - (1 + u * v) * s ^ 6) -
        Real.exp (-1) * ((1 + s * u) * (1 + s ^ 2 + s * v) * (1 - s ^ 4)) =
      (-thm3PolyExponential u v s) / Real.exp 1 := by
    rw [thm3PolyExponential_def, Real.exp_neg 1]; field_simp [hepos.ne']; ring
  rw [show ‖2 * c - 3 * b‖ = u from rfl, show ‖2 * c‖ = v from rfl, hid]
  exact div_pos (by linarith) hepos

private lemma thm3PolyCardioid_props {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Thm3PosProps (thm3PolyCardioid u v) := by
  have huv : 0 ≤ u * v := mul_nonneg hu hv
  exact thm3_pos_neg_props
    (by rw [thm3PolyCardioid_def]; exact Continuous.continuousOn (by fun_prop))
    (by rw [thm3PolyCardioid_def]; norm_num) (by rw [thm3PolyCardioid_def]; linarith)
    (by rw [thm3PolyCardioid_def]; linarith)

/-- For `u, v ≥ 0`, `thm3RadiusCardioid u v ∈ Set.Ioo 0 1`. -/
theorem thm3RadiusCardioid_mem_Ioo {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    thm3RadiusCardioid u v ∈ Set.Ioo (0 : ℝ) 1 := (thm3PolyCardioid_props hu hv).2.2.1
/-- For `u, v ≥ 0`, `thm3RadiusCardioid u v` is a root of `thm3PolyCardioid u v`. -/
theorem thm3RadiusCardioid_eq_zero {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    thm3PolyCardioid u v (thm3RadiusCardioid u v) = 0 := (thm3PolyCardioid_props hu hv).2.2.2.1
/-- For `u, v ≥ 0`, `thm3RadiusCardioid u v < 1 / 2`. -/
theorem thm3RadiusCardioid_lt_half {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    thm3RadiusCardioid u v < 1 / 2 := (thm3PolyCardioid_props hu hv).2.2.2.2

/-- **Theorem 3(v):** lower bound on the `cardioidKernel` starlike radius of `InClassK3 b c`. -/
theorem thm3RadiusCardioid_le_starlikeRadius (b c : ℂ) :
    thm3RadiusCardioid ‖2 * c - 3 * b‖ ‖2 * c‖ ≤
      starlikeRadius cardioidKernel {f | InClassK3 b c f} := by
  obtain ⟨hcont, h0, hmem, -, hhalf⟩ :=
    thm3PolyCardioid_props (norm_nonneg (2 * c - 3 * b)) (norm_nonneg (2 * c))
  refine le_starlikeRadius_of_disc_bound_cardioid hmem.1 hhalf.le
    k3_isNormalized (k3_dslope_ne hmem.2.le) (k3_disc hmem.2.le) fun s hs ↦ ?_
  refine thm3_bound_left_check (norm_nonneg _) (norm_nonneg _) hs.1 (hs.2.trans hmem.2) ?_
  have hp := smallestRootInUnitInterval_pos_of_lt hcont h0 hs.1 hs.2
  rw [thm3PolyCardioid_def] at hp; linarith

private lemma thm3PolySine_props {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Thm3PosProps (thm3PolySine u v) := by
  have hs0 : 0 < Real.sin 1 := lt_trans (by norm_num) five_sixths_lt_sin_one
  have hs1 : Real.sin 1 < 1 := Real.sin_lt zero_lt_one
  have huv : 0 ≤ u * v := mul_nonneg hu hv
  have hsu : 0 ≤ (211 - 75 * Real.sin 1) * u := mul_nonneg (by linarith) hu
  have hsv : 0 ≤ (180 - 60 * Real.sin 1) * v := mul_nonneg (by linarith) hv
  have hsuv : 0 ≤ (120 - 30 * Real.sin 1) * (u * v) := mul_nonneg (by linarith) huv
  exact thm3_pos_neg_props (by rw [thm3PolySine_def]; exact Continuous.continuousOn (by fun_prop))
    (by rw [thm3PolySine_def]; linarith) (by rw [thm3PolySine_def]; linarith)
    (by rw [thm3PolySine_def]; linarith)

/-- For `u, v ≥ 0`, `thm3RadiusSine u v ∈ Set.Ioo 0 1`. -/
theorem thm3RadiusSine_mem_Ioo {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    thm3RadiusSine u v ∈ Set.Ioo (0 : ℝ) 1 := (thm3PolySine_props hu hv).2.2.1
/-- For `u, v ≥ 0`, `thm3RadiusSine u v` is a root of `thm3PolySine u v`. -/
theorem thm3RadiusSine_eq_zero {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    thm3PolySine u v (thm3RadiusSine u v) = 0 := (thm3PolySine_props hu hv).2.2.2.1
/-- For `u, v ≥ 0`, `thm3RadiusSine u v < 1 / 2`. -/
theorem thm3RadiusSine_lt_half {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    thm3RadiusSine u v < 1 / 2 := (thm3PolySine_props hu hv).2.2.2.2

/-- **Theorem 3(vi):** lower bound on the `sineKernel` starlike radius of `InClassK3 b c`. -/
theorem thm3RadiusSine_le_starlikeRadius (b c : ℂ) :
    thm3RadiusSine ‖2 * c - 3 * b‖ ‖2 * c‖ ≤
      starlikeRadius sineKernel {f | InClassK3 b c f} := by
  obtain ⟨hcont, h0, hmem, -, hhalf⟩ :=
    thm3PolySine_props (norm_nonneg (2 * c - 3 * b)) (norm_nonneg (2 * c))
  refine le_starlikeRadius_of_disc_bound_sine hmem.1 hhalf.le
    k3_isNormalized (k3_dslope_ne hmem.2.le) (k3_disc hmem.2.le) fun s hs ↦ ?_
  suffices h : thm3R ‖2 * c - 3 * b‖ ‖2 * c‖ s < (Real.sin 1 + 1) - (1 + s ^ 4) / (1 - s ^ 4) by
    linarith
  refine thm3_bound_right_check (norm_nonneg _) (norm_nonneg _) hs.1 (hs.2.trans hmem.2) ?_
  have hp := smallestRootInUnitInterval_pos_of_lt hcont h0 hs.1 hs.2
  rw [thm3PolySine_def] at hp; linarith

private lemma thm3PolyLune_props {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Thm3PosProps (thm3PolyLune u v) := by
  obtain ⟨hs1, hs2⟩ := thm3_sqrt_two_bounds
  have huv : 0 ≤ u * v := mul_nonneg hu hv
  have hsu : 0 ≤ Real.sqrt 2 * u := mul_nonneg (by linarith) hu
  have hsv : 0 ≤ Real.sqrt 2 * v := mul_nonneg (by linarith) hv
  have hsuv : 0 ≤ Real.sqrt 2 * (u * v) := mul_nonneg (by linarith) huv
  exact thm3_pos_neg_props (by rw [thm3PolyLune_def]; exact Continuous.continuousOn (by fun_prop))
    (by rw [thm3PolyLune_def]; linarith) (by rw [thm3PolyLune_def]; linarith)
    (by rw [thm3PolyLune_def]; linarith)

/-- For `u, v ≥ 0`, `thm3RadiusLune u v ∈ Set.Ioo 0 1`. -/
theorem thm3RadiusLune_mem_Ioo {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    thm3RadiusLune u v ∈ Set.Ioo (0 : ℝ) 1 := (thm3PolyLune_props hu hv).2.2.1
/-- For `u, v ≥ 0`, `thm3RadiusLune u v` is a root of `thm3PolyLune u v`. -/
theorem thm3RadiusLune_eq_zero {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    thm3PolyLune u v (thm3RadiusLune u v) = 0 := (thm3PolyLune_props hu hv).2.2.2.1
/-- For `u, v ≥ 0`, `thm3RadiusLune u v < 1 / 2`. -/
theorem thm3RadiusLune_lt_half {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    thm3RadiusLune u v < 1 / 2 := (thm3PolyLune_props hu hv).2.2.2.2

/-- **Theorem 3(vii):** lower bound on the `luneKernel` starlike radius of `InClassK3 b c`. -/
theorem thm3RadiusLune_le_starlikeRadius (b c : ℂ) :
    thm3RadiusLune ‖2 * c - 3 * b‖ ‖2 * c‖ ≤
      starlikeRadius luneKernel {f | InClassK3 b c f} := by
  obtain ⟨hcont, h0, hmem, -, hhalf⟩ :=
    thm3PolyLune_props (norm_nonneg (2 * c - 3 * b)) (norm_nonneg (2 * c))
  refine le_starlikeRadius_of_disc_bound_lune hmem.1 hhalf.le
    k3_isNormalized (k3_dslope_ne hmem.2.le) (k3_disc hmem.2.le) fun s hs ↦ ?_
  suffices h : thm3R ‖2 * c - 3 * b‖ ‖2 * c‖ s < (1 + s ^ 4) / (1 - s ^ 4) - (Real.sqrt 2 - 1) by
    linarith
  refine thm3_bound_left_check (norm_nonneg _) (norm_nonneg _) hs.1 (hs.2.trans hmem.2) ?_
  have hp := smallestRootInUnitInterval_pos_of_lt hcont h0 hs.1 hs.2
  rw [thm3PolyLune_def] at hp; linarith

private lemma thm3PolyRational_props {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Thm3PosProps (thm3PolyRational u v) := by
  have hs17 : (17 / 15 : ℝ) < Real.sqrt 2 := seventeen_div_fifteen_lt_sqrt_two
  have hs2 := thm3_sqrt_two_bounds.2
  have huv : 0 ≤ u * v := mul_nonneg hu hv
  have hsu : 0 ≤ Real.sqrt 2 * u := mul_nonneg (by linarith) hu
  have hsv : 0 ≤ (120 * Real.sqrt 2 - 16) * v := mul_nonneg (by linarith) hv
  have hsuv : 0 ≤ Real.sqrt 2 * (u * v) := mul_nonneg (by linarith) huv
  exact thm3_pos_neg_props
    (by rw [thm3PolyRational_def]; exact Continuous.continuousOn (by fun_prop))
    (by rw [thm3PolyRational_def]; linarith) (by rw [thm3PolyRational_def]; linarith)
    (by rw [thm3PolyRational_def]; linarith)

/-- For `u, v ≥ 0`, `thm3RadiusRational u v ∈ Set.Ioo 0 1`. -/
theorem thm3RadiusRational_mem_Ioo {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    thm3RadiusRational u v ∈ Set.Ioo (0 : ℝ) 1 := (thm3PolyRational_props hu hv).2.2.1
/-- For `u, v ≥ 0`, `thm3RadiusRational u v` is a root of `thm3PolyRational u v`. -/
theorem thm3RadiusRational_eq_zero {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    thm3PolyRational u v (thm3RadiusRational u v) = 0 := (thm3PolyRational_props hu hv).2.2.2.1
/-- For `u, v ≥ 0`, `thm3RadiusRational u v < 1 / 2`. -/
theorem thm3RadiusRational_lt_half {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    thm3RadiusRational u v < 1 / 2 := (thm3PolyRational_props hu hv).2.2.2.2

/-- **Theorem 3(viii):** lower bound on the `rationalStarKernel` starlike radius of `InClassK3 b c`.
-/
theorem thm3RadiusRational_le_starlikeRadius (b c : ℂ) :
    thm3RadiusRational ‖2 * c - 3 * b‖ ‖2 * c‖ ≤
      starlikeRadius rationalStarKernel {f | InClassK3 b c f} := by
  obtain ⟨hcont, h0, hmem, -, hhalf⟩ :=
    thm3PolyRational_props (norm_nonneg (2 * c - 3 * b)) (norm_nonneg (2 * c))
  refine le_starlikeRadius_of_disc_bound_rationalStar hmem.1 hhalf.le
    k3_isNormalized (k3_dslope_ne hmem.2.le) (k3_disc hmem.2.le) fun s hs ↦ ?_
  suffices h :
      thm3R ‖2 * c - 3 * b‖ ‖2 * c‖ s < (1 + s ^ 4) / (1 - s ^ 4) - (2 * Real.sqrt 2 - 2) by
    linarith
  refine thm3_bound_left_check (norm_nonneg _) (norm_nonneg _) hs.1 (hs.2.trans hmem.2) ?_
  have hp := smallestRootInUnitInterval_pos_of_lt hcont h0 hs.1 hs.2
  rw [thm3PolyRational_def] at hp; linarith

private lemma thm3PolyNephroid_props {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Thm3PosProps (thm3PolyNephroid u v) := by
  have huv : 0 ≤ u * v := mul_nonneg hu hv
  exact thm3_pos_neg_props
    (by rw [thm3PolyNephroid_def]; exact Continuous.continuousOn (by fun_prop))
    (by rw [thm3PolyNephroid_def]; norm_num) (by rw [thm3PolyNephroid_def]; linarith)
    (by rw [thm3PolyNephroid_def]; linarith)

/-- For `u, v ≥ 0`, `thm3RadiusNephroid u v ∈ Set.Ioo 0 1`. -/
theorem thm3RadiusNephroid_mem_Ioo {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    thm3RadiusNephroid u v ∈ Set.Ioo (0 : ℝ) 1 := (thm3PolyNephroid_props hu hv).2.2.1
/-- For `u, v ≥ 0`, `thm3RadiusNephroid u v` is a root of `thm3PolyNephroid u v`. -/
theorem thm3RadiusNephroid_eq_zero {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    thm3PolyNephroid u v (thm3RadiusNephroid u v) = 0 := (thm3PolyNephroid_props hu hv).2.2.2.1
/-- For `u, v ≥ 0`, `thm3RadiusNephroid u v < 1 / 2`. -/
theorem thm3RadiusNephroid_lt_half {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    thm3RadiusNephroid u v < 1 / 2 := (thm3PolyNephroid_props hu hv).2.2.2.2

/-- **Theorem 3(ix):** lower bound on the `nephroidKernel` starlike radius of `InClassK3 b c`. -/
theorem thm3RadiusNephroid_le_starlikeRadius (b c : ℂ) :
    thm3RadiusNephroid ‖2 * c - 3 * b‖ ‖2 * c‖ ≤
      starlikeRadius nephroidKernel {f | InClassK3 b c f} := by
  obtain ⟨hcont, h0, hmem, -, hhalf⟩ :=
    thm3PolyNephroid_props (norm_nonneg (2 * c - 3 * b)) (norm_nonneg (2 * c))
  refine le_starlikeRadius_of_disc_bound_nephroid hmem.1 hhalf.le
    k3_isNormalized (k3_dslope_ne hmem.2.le) (k3_disc hmem.2.le) fun s hs ↦ ?_
  refine thm3_bound_right_check (norm_nonneg _) (norm_nonneg _) hs.1 (hs.2.trans hmem.2) ?_
  have hp := smallestRootInUnitInterval_pos_of_lt hcont h0 hs.1 hs.2
  rw [thm3PolyNephroid_def] at hp; linarith

private lemma thm3PolySigmoid_props {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Thm3NegProps (thm3PolySigmoid u v) := by
  have he1 : 1 < Real.exp 1 := Real.one_lt_exp_iff.mpr one_pos
  have huv : 0 ≤ u * v := mul_nonneg hu hv
  have heu : 0 ≤ Real.exp 1 * u := mul_nonneg (by linarith) hu
  have hev : 0 ≤ Real.exp 1 * v := mul_nonneg (by linarith) hv
  have heuv : 0 ≤ Real.exp 1 * (u * v) := mul_nonneg (by linarith) huv
  exact thm3_neg_pos_props
    (by rw [thm3PolySigmoid_def]; exact Continuous.continuousOn (by fun_prop))
    (by rw [thm3PolySigmoid_def]; linarith) (by rw [thm3PolySigmoid_def]; linarith)
    (by rw [thm3PolySigmoid_def]; linarith)

/-- For `u, v ≥ 0`, `thm3RadiusSigmoid u v ∈ Set.Ioo 0 1`. -/
theorem thm3RadiusSigmoid_mem_Ioo {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    thm3RadiusSigmoid u v ∈ Set.Ioo (0 : ℝ) 1 := (thm3PolySigmoid_props hu hv).2.2.1
/-- For `u, v ≥ 0`, `thm3RadiusSigmoid u v` is a root of `thm3PolySigmoid u v`. -/
theorem thm3RadiusSigmoid_eq_zero {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    thm3PolySigmoid u v (thm3RadiusSigmoid u v) = 0 := (thm3PolySigmoid_props hu hv).2.2.2.1
/-- For `u, v ≥ 0`, `thm3RadiusSigmoid u v < 1 / 2`. -/
theorem thm3RadiusSigmoid_lt_half {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    thm3RadiusSigmoid u v < 1 / 2 := (thm3PolySigmoid_props hu hv).2.2.2.2

/-- **Theorem 3(x):** lower bound on the `sigmoidKernel` starlike radius of `InClassK3 b c`. -/
theorem thm3RadiusSigmoid_le_starlikeRadius (b c : ℂ) :
    thm3RadiusSigmoid ‖2 * c - 3 * b‖ ‖2 * c‖ ≤
      starlikeRadius sigmoidKernel {f | InClassK3 b c f} := by
  let u := ‖2 * c - 3 * b‖; let v := ‖2 * c‖
  obtain ⟨hcont, h0, hmem, -, hhalf⟩ :=
    thm3PolySigmoid_props (norm_nonneg (2 * c - 3 * b)) (norm_nonneg (2 * c))
  refine le_starlikeRadius_of_disc_bound_sigmoid hmem.1 hhalf.le
    k3_isNormalized (k3_dslope_ne hmem.2.le) (k3_disc hmem.2.le) fun s hs ↦ ?_
  refine thm3_bound_right_check (norm_nonneg _) (norm_nonneg _) hs.1 (hs.2.trans hmem.2) ?_
  have hp := smallestRootInUnitInterval_lt_zero_of_lt hcont h0 hs.1 hs.2
  have he1pos : 0 < 1 + Real.exp 1 := by positivity
  have hid :
      (2 * Real.exp 1 / (1 + Real.exp 1)) * ((1 + s * u) * (1 + s ^ 2 + s * v) * (1 - s ^ 4)) -
        (1 + 2 * (u + v) * s + (9 + 3 * u * v) * s ^ 2 + (10 * u + 6 * v) * s ^ 3 +
          (11 + 6 * u * v) * s ^ 4 + (10 * u + 4 * v) * s ^ 5 + (3 + 3 * u * v) * s ^ 6 +
          2 * u * s ^ 7) = (-thm3PolySigmoid u v s) / (1 + Real.exp 1) := by
    rw [thm3PolySigmoid_def]; field_simp [he1pos.ne']; ring
  rw [show ‖2 * c - 3 * b‖ = u from rfl, show ‖2 * c‖ = v from rfl, hid]
  exact div_pos (by linarith) he1pos

end RootLocalizationAndLowerBounds

end Papers.arxiv_2305_16210
