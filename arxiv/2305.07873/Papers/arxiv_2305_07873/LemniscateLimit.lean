module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yagub N. Aliyev, "Geometric Properties of
   Planar and Spherical Interception Curves", arXiv:2305.07873 (v1),
   https://arxiv.org/abs/2305.07873, DOI: https://doi.org/10.3390/axioms12070704. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07873.PlanarAppendixPursuit
public import Papers.arxiv_2305_07873.PlanarCurve
public import TauCeti.Analysis.SpecialFunctions.EllipticIntegral.Lemniscate

import Mathlib.Analysis.SpecialFunctions.ArithmeticGeometricMean
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Papers.arxiv_2305_07873.PlanarTheorems
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Analysis.SpecialFunctions.Integrals.Trigonometric.Basic

/-!
# Lemniscate Constant Asymptotics for the Planar Interception Curve

Formalization of Theorem 3 and its pursuit-comparison bound (`B^2 < 1 / 2`) from Section 2 of
Yagub N. Aliyev, *Geometric Properties of Planar and Spherical Interception Curves*
(`arXiv:2305.07873v1`).

## Main definitions

* `Papers.«arxiv-2305.07873».firstLemniscateConstant` — the first lemniscate constant
  `A = ∫_0^1 (1 - t^4)^(-1/2) dt = ϖ / 2` (Todd [10]).
* `Papers.«arxiv-2305.07873».secondLemniscateConstant` — the second lemniscate constant
  `B = π / (4 A) = ∫_0^1 x^2 / √(1 - x^4) dx = Γ(3/4)^2 / √(2π)`.
* `Papers.«arxiv-2305.07873».gaussConstant` — Gauss's constant `G = 1 / M(1, √2)`.

## Main results

* `Papers.«arxiv-2305.07873».firstLemniscateConstant_mul_secondLemniscateConstant` —
  Legendre's relation `A * B = π / 4`.
* `Papers.«arxiv-2305.07873».secondLemniscateConstant_eq_Gamma` — `B = Γ(3/4)^2 / √(2π)`.
* `Papers.«arxiv-2305.07873».secondLemniscateConstant_sq_eq_gauss` — `B^2 = 1 / (4 G^2)`.
* `Papers.«arxiv-2305.07873».secondLemniscateConstant_sq_lt_half` — `B^2 < 1 / 2`, confirming that
  the planar interception curve achieves a strictly smaller terminal separation than Bouguer's
  pursuit curve (`1 / 2`).
* `Papers.«arxiv-2305.07873».secondLemniscateConstant_sq_approx` — tight two-step AGM bracket
  `0.3588 < B^2 < 0.3589` and `|B^2 - 0.3588850048| < 1e-4`.
* `Papers.«arxiv-2305.07873».theorem3_dist_PQ_tendsto` and `theorem3_diff_PT_TQ_tendsto` —
  Theorem 3 in slope parameter `p → +∞`: both `|PQ|` and `|PT| - |TQ|` converge to
  `B^2 = Γ(3/4)^4 / (2π)`.
* `Papers.«arxiv-2305.07873».theorem3_tendsto_nhdsWithin_one` and
  `Papers.«arxiv-2305.07873».theorem3_lt_bouguerPursuit_limit` — Theorem 3 restated directly in
  abscissa `x → 1⁻` along the planar interception curve and compared against Bouguer's pursuit
  curve.

## Source correspondence

* Section 2 (`\label{sec2}`): Theorem 3 and the comparison `B^2 < 1 / 2` with Bouguer's pursuit
  curve.
-/

open scoped EuclideanGeometry Real
open Filter MeasureTheory Set

public section

namespace Papers.arxiv_2305_07873

/-! ### Lemniscate Constants and Gauss's Constant -/

/-- The first lemniscate constant `A = ∫_0^1 (1 - t^4)^(-1/2) dt = ϖ / 2` (Todd [10]). -/
noncomputable def firstLemniscateConstant : ℝ :=
  TauCeti.Real.lemniscateConstant / 2

lemma firstLemniscateConstant_def :
    firstLemniscateConstant = TauCeti.Real.lemniscateConstant / 2 := by rfl

/-- The second lemniscate constant `B = π / (4 A) = ∫_0^1 x^2 / √(1 - x^4) dx`. -/
noncomputable def secondLemniscateConstant : ℝ :=
  Real.pi / (4 * firstLemniscateConstant)

lemma secondLemniscateConstant_def :
    secondLemniscateConstant = Real.pi / (4 * firstLemniscateConstant) := by rfl

/-- Gauss's constant `G = 1 / M(1, √2)` defined via the arithmetic-geometric mean. -/
noncomputable def gaussConstant : ℝ :=
  1 / (NNReal.agm 1 (NNReal.sqrt 2) : ℝ)

lemma gaussConstant_def :
    gaussConstant = 1 / (NNReal.agm 1 (NNReal.sqrt 2) : ℝ) := by rfl

lemma firstLemniscateConstant_pos : 0 < firstLemniscateConstant :=
  half_pos TauCeti.Real.lemniscateConstant_pos

lemma secondLemniscateConstant_pos : 0 < secondLemniscateConstant := by
  unfold secondLemniscateConstant
  have hA := firstLemniscateConstant_pos
  positivity

/-- Integral representation of the first lemniscate constant:
`A = ∫_0^1 (1 - t^4)^(-1/2) dt`. -/
theorem firstLemniscateConstant_eq_integral :
    firstLemniscateConstant = ∫ t in (0 : ℝ)..1, (1 - t ^ 4) ^ (-1 / 2 : ℝ) := by
  rw [firstLemniscateConstant_def, TauCeti.Real.lemniscateConstant_def]
  ring

/-- Gamma evaluation of the first lemniscate constant: `A = Γ(1/4)^2 / (4 √(2π))`. -/
theorem firstLemniscateConstant_eq_Gamma :
    firstLemniscateConstant = Real.Gamma (1 / 4) ^ 2 / (4 * Real.sqrt (2 * Real.pi)) := by
  rw [firstLemniscateConstant_def, TauCeti.Real.lemniscateConstant_eq_Gamma]
  ring

/-- Legendre's relation `A * B = π / 4` between the first and second lemniscate constants. -/
theorem firstLemniscateConstant_mul_secondLemniscateConstant :
    firstLemniscateConstant * secondLemniscateConstant = Real.pi / 4 := by
  unfold secondLemniscateConstant
  have hA := firstLemniscateConstant_pos
  field_simp [hA.ne']

/-- Gamma evaluation of the second lemniscate constant: `B = Γ(3/4)^2 / √(2π)`. -/
theorem secondLemniscateConstant_eq_Gamma :
    secondLemniscateConstant = Real.Gamma (3 / 4) ^ 2 / Real.sqrt (2 * Real.pi) := by
  have hrefl : Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = Real.pi * Real.sqrt 2 := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 4)
    rw [show Real.pi * (1 / 4) = Real.pi / 4 by ring, Real.sin_pi_div_four,
      show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at h
    rw [h]
    field_simp
    rw [Real.sq_sqrt zero_le_two]
  have hG14 : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hG34 : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hA : firstLemniscateConstant =
      Real.Gamma (1 / 4) ^ 2 / (4 * Real.sqrt (2 * Real.pi)) :=
    firstLemniscateConstant_eq_Gamma
  unfold secondLemniscateConstant
  rw [hA]
  have h2pi : 0 < Real.sqrt (2 * Real.pi) := by positivity
  have hG14_eq : Real.Gamma (1 / 4) = Real.pi * Real.sqrt 2 / Real.Gamma (3 / 4) := by
    rw [eq_div_iff hG34.ne', hrefl]
  rw [hG14_eq, Real.sqrt_mul zero_le_two]
  field_simp [hG34.ne', Real.pi_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne',
    (Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [Real.sq_sqrt Real.pi_pos.le]

/-- `B^2 = Γ(3/4)^4 / (2π)`. -/
theorem secondLemniscateConstant_sq_eq_Gamma :
    secondLemniscateConstant ^ 2 = Real.Gamma (3 / 4) ^ 4 / (2 * Real.pi) := by
  rw [secondLemniscateConstant_eq_Gamma, div_pow, Real.sq_sqrt (by positivity)]
  ring

/-- Relation with Gauss's constant: `B = 1 / (2 G)` and `B^2 = 1 / (4 G^2)`. -/
theorem secondLemniscateConstant_sq_eq_gauss :
    secondLemniscateConstant = 1 / (2 * gaussConstant) ∧
      secondLemniscateConstant ^ 2 = 1 / (4 * gaussConstant ^ 2) := by
  have hM_pos : (0 : ℝ) < NNReal.agm 1 (NNReal.sqrt 2) :=
    NNReal.coe_pos.mpr (NNReal.agm_pos one_pos (NNReal.sqrt_pos.mpr two_pos))
  have hA : 2 * firstLemniscateConstant = Real.pi / (NNReal.agm 1 (NNReal.sqrt 2) : ℝ) := by
    rw [firstLemniscateConstant_def, mul_div_cancel₀ _ two_ne_zero,
      TauCeti.Real.lemniscateConstant_eq_pi_div_agm]
  have hB : secondLemniscateConstant = (NNReal.agm 1 (NNReal.sqrt 2) : ℝ) / 2 := by
    unfold secondLemniscateConstant
    rw [show (4 : ℝ) * firstLemniscateConstant = 2 * (2 * firstLemniscateConstant) by ring, hA]
    field_simp [Real.pi_pos.ne', hM_pos.ne']
  have hG : gaussConstant = 1 / (NNReal.agm 1 (NNReal.sqrt 2) : ℝ) := rfl
  refine ⟨?_, ?_⟩
  · rw [hB, hG]
    field_simp [hM_pos.ne']
  · rw [hB, hG]
    field_simp [hM_pos.ne']
    ring

/-- Comparison bound `B^2 < 1 / 2` between the planar interception curve limit `B^2` and
Bouguer's pursuit curve limit `1 / 2`. -/
theorem secondLemniscateConstant_sq_lt_half :
    secondLemniscateConstant ^ 2 < 1 / 2 := by
  have hM_pos : (0 : ℝ) < NNReal.agm 1 (NNReal.sqrt 2) :=
    NNReal.coe_pos.mpr (NNReal.agm_pos one_pos (NNReal.sqrt_pos.mpr two_pos))
  have hne : (1 : NNReal) ≠ NNReal.sqrt 2 := by
    intro h
    have hsq := congrArg (· ^ 2) h
    norm_num at hsq
  have hlt_agm : NNReal.agm 1 (NNReal.sqrt 2) < (1 + NNReal.sqrt 2) / 2 := by
    simpa [NNReal.agmSequences_zero] using NNReal.agm_lt_agmSequences_snd_of_ne hne 0
  have hlt_real : (NNReal.agm 1 (NNReal.sqrt 2) : ℝ) < (1 + Real.sqrt 2) / 2 := by
    have h := NNReal.coe_lt_coe.mpr hlt_agm
    push_cast at h
    exact h
  have hB : secondLemniscateConstant = (NNReal.agm 1 (NNReal.sqrt 2) : ℝ) / 2 := by
    unfold secondLemniscateConstant firstLemniscateConstant
    rw [show (4 : ℝ) * (TauCeti.Real.lemniscateConstant / 2) =
      2 * TauCeti.Real.lemniscateConstant by ring, TauCeti.Real.lemniscateConstant_eq_pi_div_agm]
    field_simp [Real.pi_pos.ne', hM_pos.ne']
  have hB_lt : secondLemniscateConstant < (1 + Real.sqrt 2) / 4 := by
    linarith
  have hB_nonneg : 0 ≤ secondLemniscateConstant := secondLemniscateConstant_pos.le
  have hsq_bound : ((1 + Real.sqrt 2) / 4) ^ 2 < 1 / 2 := by
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
    have hsqrt2 : Real.sqrt 2 < 5 / 2 := by
      nlinarith [Real.sqrt_nonneg 2]
    nlinarith [Real.sqrt_nonneg 2]
  nlinarith

/-- Tight numerical bracket for `B^2` via two AGM iterations of `M(1, √2)`:
`0.3588 < B^2 < 0.3589` and `|B^2 - 0.3588850048| < 1e-4`. -/
theorem secondLemniscateConstant_sq_approx :
    (0.3588 : ℝ) < secondLemniscateConstant ^ 2 ∧
      secondLemniscateConstant ^ 2 < 0.3589 ∧
      |secondLemniscateConstant ^ 2 - 0.3588850048| < (1e-4 : ℝ) := by
  have hM_pos : (0 : ℝ) < NNReal.agm 1 (NNReal.sqrt 2) :=
    NNReal.coe_pos.mpr (NNReal.agm_pos one_pos (NNReal.sqrt_pos.mpr two_pos))
  have hB : secondLemniscateConstant = (NNReal.agm 1 (NNReal.sqrt 2) : ℝ) / 2 := by
    unfold secondLemniscateConstant firstLemniscateConstant
    rw [show (4 : ℝ) * (TauCeti.Real.lemniscateConstant / 2) =
      2 * TauCeti.Real.lemniscateConstant by ring, TauCeti.Real.lemniscateConstant_eq_pi_div_agm]
    field_simp [Real.pi_pos.ne', hM_pos.ne']
  have hne : (1 : NNReal) ≠ NNReal.sqrt 2 := by
    intro h
    have hsq := congrArg (· ^ 2) h
    norm_num at hsq
  have hlo1 : ((NNReal.agmSequences 1 (NNReal.sqrt 2) 1).1 : ℝ) <
      (NNReal.agm 1 (NNReal.sqrt 2) : ℝ) :=
    NNReal.coe_lt_coe.mpr
      (NNReal.agmSequences_fst_lt_agm_of_pos_of_ne one_pos (NNReal.sqrt_pos.mpr two_pos) hne 1)
  have hhi1 : (NNReal.agm 1 (NNReal.sqrt 2) : ℝ) <
      ((NNReal.agmSequences 1 (NNReal.sqrt 2) 1).2 : ℝ) :=
    NNReal.coe_lt_coe.mpr (NNReal.agm_lt_agmSequences_snd_of_ne hne 1)
  have hfst0 : ((NNReal.agmSequences 1 (NNReal.sqrt 2) 0).1 : ℝ) = Real.sqrt (Real.sqrt 2) := by
    simp [NNReal.agmSequences_zero]
  have hsnd0 : ((NNReal.agmSequences 1 (NNReal.sqrt 2) 0).2 : ℝ) = (1 + Real.sqrt 2) / 2 := by
    simp [NNReal.agmSequences_zero]
  have hfst1 : ((NNReal.agmSequences 1 (NNReal.sqrt 2) 1).1 : ℝ) =
      Real.sqrt (Real.sqrt (Real.sqrt 2) * ((1 + Real.sqrt 2) / 2)) := by
    rw [NNReal.agmSequences_succ']
    push_cast
    rw [hfst0, hsnd0]
  have hsnd1 : ((NNReal.agmSequences 1 (NNReal.sqrt 2) 1).2 : ℝ) =
      (Real.sqrt (Real.sqrt 2) + (1 + Real.sqrt 2) / 2) / 2 := by
    rw [NNReal.agmSequences_succ']
    push_cast
    rw [hfst0, hsnd0]
  have h2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt zero_le_two
  have hrt2_lo : (1.41421 : ℝ) < Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have hrt2_hi : Real.sqrt 2 < (1.41422 : ℝ) := by nlinarith [Real.sqrt_nonneg 2]
  have hrt4_sq : Real.sqrt (Real.sqrt 2) ^ 2 = Real.sqrt 2 := Real.sq_sqrt (Real.sqrt_nonneg 2)
  have hrt4_lo : (1.18920 : ℝ) < Real.sqrt (Real.sqrt 2) := by
    nlinarith [Real.sqrt_nonneg (Real.sqrt 2)]
  have hrt4_hi : Real.sqrt (Real.sqrt 2) < (1.18921 : ℝ) := by
    nlinarith [Real.sqrt_nonneg (Real.sqrt 2)]
  have hprod_lo : (1.19811 : ℝ) ^ 2 < Real.sqrt (Real.sqrt 2) * ((1 + Real.sqrt 2) / 2) := by
    nlinarith
  have hfst1_lo : (1.19811 : ℝ) < ((NNReal.agmSequences 1 (NNReal.sqrt 2) 1).1 : ℝ) := by
    rw [hfst1]
    have hsq := Real.sq_sqrt (by positivity : 0 ≤ Real.sqrt (Real.sqrt 2) * ((1 + Real.sqrt 2) / 2))
    nlinarith [Real.sqrt_nonneg (Real.sqrt (Real.sqrt 2) * ((1 + Real.sqrt 2) / 2))]
  have hsnd1_hi : ((NNReal.agmSequences 1 (NNReal.sqrt 2) 1).2 : ℝ) < (1.19816 : ℝ) := by
    rw [hsnd1]
    linarith
  have hB_lo : (0.599055 : ℝ) < secondLemniscateConstant := by rw [hB]; linarith
  have hB_hi : secondLemniscateConstant < (0.59908 : ℝ) := by rw [hB]; linarith
  have hsq_lo : (0.35886 : ℝ) < secondLemniscateConstant ^ 2 := by nlinarith
  have hsq_hi : secondLemniscateConstant ^ 2 < (0.35890 : ℝ) := by nlinarith
  refine ⟨by linarith, by linarith, ?_⟩
  rw [abs_lt]
  constructor <;> linarith

/-! ### Trigonometric and Beta Integrals in Theorem 3 -/

private lemma integral_sqrt_cos_div_two_eq_integral_x_sq :
    ∫ s in (0 : ℝ)..(Real.pi / 2), Real.sqrt (Real.cos s) / 2 =
      ∫ x in (0 : ℝ)..1, x ^ 2 * (1 - x ^ 4) ^ (-(1 : ℝ) / 2) := by
  have hrefl : ∫ s in (0 : ℝ)..(Real.pi / 2), Real.sqrt (Real.cos s) / 2 =
      ∫ s in (0 : ℝ)..(Real.pi / 2), Real.sqrt (Real.sin s) / 2 := by
    have h := intervalIntegral.integral_comp_sub_left
      (fun s : ℝ ↦ Real.sqrt (Real.cos s) / 2) (Real.pi / 2) (a := 0) (b := Real.pi / 2)
    simpa [Real.cos_pi_div_two_sub] using h.symm
  have hsin_sub : ∫ s in (0 : ℝ)..(Real.pi / 2), Real.sqrt (Real.sin s) / 2 =
      ∫ t in (0 : ℝ)..1, (t ^ ((1 : ℝ) / 2) / 2) * (1 - t ^ 2) ^ (-(1 : ℝ) / 2) := by
    have hcomp := TauCeti.integral_comp_sin_eq_integral_rpow
      (abs_zero.trans_le Real.pi_div_two_pos.le)
      (le_of_eq (abs_of_pos Real.pi_div_two_pos))
      (fun t : ℝ ↦ t ^ ((1 : ℝ) / 2) / 2)
    rw [Real.sin_zero, Real.sin_pi_div_two] at hcomp
    simp only [smul_eq_mul] at hcomp
    have hcomm : (fun t : ℝ ↦ (1 - t ^ 2) ^ (-(1 : ℝ) / 2) * (t ^ ((1 : ℝ) / 2) / 2)) =
        fun t : ℝ ↦ (t ^ ((1 : ℝ) / 2) / 2) * (1 - t ^ 2) ^ (-(1 : ℝ) / 2) := by
      ext t
      ring
    rw [hcomm] at hcomp
    rw [← hcomp]
    refine intervalIntegral.integral_congr_uIoo fun s hs ↦ ?_
    rw [uIoo_of_lt Real.pi_div_two_pos] at hs
    rw [Real.sqrt_eq_rpow]
  have hlhs : ∫ t in (0 : ℝ)..1, (t ^ ((1 : ℝ) / 2) / 2) * (1 - t ^ 2) ^ (-(1 : ℝ) / 2) =
      ∫ x in (0 : ℝ)..1, x ^ 2 * (1 - x ^ 4) ^ (-(1 : ℝ) / 2) := by
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (a := 0) (b := 1) (f := fun x : ℝ ↦ x ^ 2) (f' := fun x : ℝ ↦ 2 * x)
      (g := fun t : ℝ ↦ (t ^ ((1 : ℝ) / 2) / 2) * (1 - t ^ 2) ^ (-(1 : ℝ) / 2))
      ((continuous_pow 2).continuousOn)
      (fun x _ ↦ by simpa using (hasDerivAt_pow 2 x))
      (fun x hx ↦ by
        simp only [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
        have hx0 : 0 < x := hx.1
        positivity)
    rw [zero_pow (by decide), one_pow] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr_uIoo fun x hx ↦ ?_
    rw [uIoo_of_lt zero_lt_one] at hx
    have hx0 : 0 ≤ x := hx.1.le
    dsimp [Function.comp]
    have hsq : (x ^ 2) ^ ((1 : ℝ) / 2) = x := by
      rw [← Real.sqrt_eq_rpow, Real.sqrt_sq hx0]
    have hx4 : (x ^ 2) ^ 2 = x ^ 4 := by ring
    rw [hsq, hx4]
    ring
  rw [hrefl, hsin_sub, hlhs]

/-- Beta-function evaluation of `∫_0^{π/2} (√(cos s) / 2) ds = B`. -/
theorem integral_sqrt_cos_div_two_eq :
    ∫ s in (0 : ℝ)..(Real.pi / 2), Real.sqrt (Real.cos s) / 2 = secondLemniscateConstant := by
  have hrhs : ∫ u in (0 : ℝ)..1, u ^ ((3 : ℝ) / 4 - 1) * (1 - u) ^ ((1 : ℝ) / 2 - 1) / 4 =
      ∫ x in (0 : ℝ)..1, x ^ 2 * (1 - x ^ 4) ^ (-(1 : ℝ) / 2) := by
    have hsub := intervalIntegral.integral_comp_mul_deriv_of_deriv_nonneg
      (a := 0) (b := 1) (f := fun x : ℝ ↦ x ^ 4) (f' := fun x : ℝ ↦ 4 * x ^ 3)
      (g := fun u : ℝ ↦ u ^ ((3 : ℝ) / 4 - 1) * (1 - u) ^ ((1 : ℝ) / 2 - 1) / 4)
      ((continuous_pow 4).continuousOn)
      (fun x _ ↦ by simpa using (hasDerivAt_pow 4 x))
      (fun x hx ↦ by
        simp only [min_eq_left zero_le_one, max_eq_right zero_le_one] at hx
        have hx0 : 0 < x := hx.1
        positivity)
    rw [zero_pow (by decide), one_pow] at hsub
    rw [← hsub]
    refine intervalIntegral.integral_congr_uIoo fun x hx ↦ ?_
    rw [uIoo_of_lt zero_lt_one] at hx
    have hx0 : 0 ≤ x := hx.1.le
    dsimp [Function.comp]
    have hpow4 : (x ^ 4) ^ ((3 : ℝ) / 4 - 1) = x ^ (-(1 : ℝ)) := by
      have hexp : (3 : ℝ) / 4 - 1 = -(1 : ℝ) / 4 := by norm_num
      rw [hexp, ← Real.rpow_natCast x 4, ← Real.rpow_mul hx0]
      norm_num
    have hexp2 : (1 : ℝ) / 2 - 1 = -(1 : ℝ) / 2 := by norm_num
    rw [hpow4, hexp2, Real.rpow_neg_one]
    rcases eq_or_lt_of_le hx0 with rfl | hxpos
    · simp
    · field_simp [hxpos.ne']
  have hbeta_val : ∫ u in (0 : ℝ)..1, u ^ ((3 : ℝ) / 4 - 1) * (1 - u) ^ ((1 : ℝ) / 2 - 1) / 4 =
      ProbabilityTheory.beta (3 / 4) (1 / 2) / 4 := by
    rw [intervalIntegral.integral_div,
      TauCeti.integral_rpow_mul_one_sub_rpow (by norm_num) (by norm_num)]
  rw [integral_sqrt_cos_div_two_eq_integral_x_sq, ← hrhs, hbeta_val,
    ProbabilityTheory.beta, Real.Gamma_one_half_eq, secondLemniscateConstant_eq_Gamma]
  have hG54 : Real.Gamma (5 / 4) = (1 / 4) * Real.Gamma (1 / 4) := by
    have h := Real.Gamma_add_one (by norm_num : (1 : ℝ) / 4 ≠ 0)
    norm_num at h
    exact h
  have hrefl : Real.Gamma (1 / 4) * Real.Gamma (3 / 4) = Real.pi * Real.sqrt 2 := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 4)
    rw [show Real.pi * (1 / 4) = Real.pi / 4 by ring, Real.sin_pi_div_four,
      show (1 : ℝ) - 1 / 4 = 3 / 4 by norm_num] at h
    rw [h]
    field_simp
    rw [Real.sq_sqrt zero_le_two]
  have hG14 : 0 < Real.Gamma (1 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hG34 : 0 < Real.Gamma (3 / 4) := Real.Gamma_pos_of_pos (by norm_num)
  have hG14_eq : Real.Gamma (1 / 4) = Real.pi * Real.sqrt 2 / Real.Gamma (3 / 4) := by
    rw [eq_div_iff hG34.ne', hrefl]
  rw [show (3 : ℝ) / 4 + 1 / 2 = 5 / 4 by norm_num, hG54, hG14_eq, Real.sqrt_mul zero_le_two]
  field_simp [hG34.ne', Real.pi_pos.ne', (Real.sqrt_pos.mpr zero_lt_two).ne',
    (Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [Real.sq_sqrt Real.pi_pos.le]

/-- Integral representation of the second lemniscate constant:
`∫_0^1 x^2 / √(1 - x^4) dx = B`. -/
theorem secondLemniscateConstant_eq_integral_rpow :
    ∫ x in (0 : ℝ)..1, x ^ 2 / Real.sqrt (1 - x ^ 4) = secondLemniscateConstant := by
  rw [← integral_sqrt_cos_div_two_eq, integral_sqrt_cos_div_two_eq_integral_x_sq]
  refine intervalIntegral.integral_congr_uIoo fun x hx ↦ ?_
  rw [uIoo_of_lt zero_lt_one] at hx
  have hx4 : 0 < 1 - x ^ 4 := by
    have hpow : x ^ 4 < 1 := pow_lt_one₀ hx.1.le hx.2 (by decide)
    linarith
  rw [neg_div, Real.rpow_neg hx4.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]

/-- Fundamental theorem of calculus evaluation of the complementary trigonometric integral:
`∫_0^{π/2} (√(cos s) / (2 (1 + sin s))) ds = 1 - B`. -/
theorem integral_sqrt_cos_div_two_mul_one_add_sin_eq :
    ∫ s in (0 : ℝ)..(Real.pi / 2), Real.sqrt (Real.cos s) / (2 * (1 + Real.sin s)) =
      1 - secondLemniscateConstant := by
  have hcont1 : ContinuousOn
      (fun s : ℝ ↦ Real.sqrt (Real.cos s) / (2 * (1 + Real.sin s))) (Icc 0 (Real.pi / 2)) :=
    Real.continuous_cos.sqrt.continuousOn.div
      (continuous_const.mul (continuous_const.add Real.continuous_sin)).continuousOn
      (fun s hs ↦ by
        have hsin : 0 ≤ Real.sin s :=
          Real.sin_nonneg_of_mem_Icc ⟨hs.1, hs.2.trans (by linarith [Real.pi_pos])⟩
        positivity)
  have hcont2 : ContinuousOn
      (fun s : ℝ ↦ Real.sqrt (Real.cos s) / 2) (Icc 0 (Real.pi / 2)) :=
    (Real.continuous_cos.sqrt.div_const 2).continuousOn
  have hsum_one :
      ∫ s in (0 : ℝ)..(Real.pi / 2),
        (Real.sqrt (Real.cos s) / (2 * (1 + Real.sin s)) + Real.sqrt (Real.cos s) / 2) = 1 := by
    let Φ : ℝ → ℝ := fun s ↦ -(Real.cos s * Real.sqrt (Real.cos s)) / (1 + Real.sin s)
    have hcont_Φ : ContinuousOn Φ (Icc 0 (Real.pi / 2)) :=
      (Real.continuous_cos.mul Real.continuous_cos.sqrt).neg.continuousOn.div
        (continuous_const.add Real.continuous_sin).continuousOn
        (fun s hs ↦ by
          have hsin : 0 ≤ Real.sin s :=
            Real.sin_nonneg_of_mem_Icc ⟨hs.1, hs.2.trans (by linarith [Real.pi_pos])⟩
          positivity)
    have hd_Φ : ∀ s ∈ Ioo (0 : ℝ) (Real.pi / 2),
        HasDerivAt Φ
          (Real.sqrt (Real.cos s) / (2 * (1 + Real.sin s)) + Real.sqrt (Real.cos s) / 2) s := by
      intro s hs
      have hcos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo
        ⟨by linarith [hs.1, Real.pi_pos], hs.2⟩
      have hsin : 0 < Real.sin s := Real.sin_pos_of_mem_Ioo
        ⟨hs.1, by linarith [hs.2, Real.pi_pos]⟩
      have hden : 1 + Real.sin s ≠ 0 := by linarith
      have hd_sqrt : HasDerivAt (fun u : ℝ ↦ Real.sqrt (Real.cos u))
          (-Real.sin s / (2 * Real.sqrt (Real.cos s))) s := by
        have h1 : HasDerivAt Real.cos (-Real.sin s) s := Real.hasDerivAt_cos s
        have h2 : HasDerivAt (fun u : ℝ ↦ (Real.cos u) ^ ((1 : ℝ) / 2))
            (-Real.sin s * (1 / 2) * (Real.cos s) ^ ((1 : ℝ) / 2 - 1)) s :=
          h1.rpow_const (p := (1 : ℝ) / 2) (Or.inl hcos.ne')
        have heq : (fun u : ℝ ↦ Real.sqrt (Real.cos u)) =
            fun u : ℝ ↦ (Real.cos u) ^ ((1 : ℝ) / 2) := by
          ext u
          exact Real.sqrt_eq_rpow (Real.cos u)
        rw [heq]
        convert h2 using 1
        have hsub : (1 : ℝ) / 2 - 1 = -((1 : ℝ) / 2) := by norm_num
        rw [hsub, Real.rpow_neg hcos.le, ← Real.sqrt_eq_rpow]
        field_simp [hcos.ne', (Real.sqrt_pos.mpr hcos).ne']
      have hd_num : HasDerivAt (fun u : ℝ ↦ -(Real.cos u * Real.sqrt (Real.cos u)))
          (-((-Real.sin s) * Real.sqrt (Real.cos s) +
            Real.cos s * (-Real.sin s / (2 * Real.sqrt (Real.cos s))))) s :=
        ((Real.hasDerivAt_cos s).mul hd_sqrt).neg
      have hd_den : HasDerivAt (fun u : ℝ ↦ 1 + Real.sin u) (Real.cos s) s := by
        simpa using (Real.hasDerivAt_sin s).const_add (1 : ℝ)
      convert hd_num.div hd_den hden using 1
      have hsq_cos : Real.sqrt (Real.cos s) ^ 2 = Real.cos s := Real.sq_sqrt hcos.le
      have htrig : Real.sin s ^ 2 + Real.cos s ^ 2 = 1 := Real.sin_sq_add_cos_sq s
      field_simp [hden, (Real.sqrt_pos.mpr hcos).ne']
      rw [hsq_cos]
      linear_combination -2 * Real.cos s * htrig
    have hint : IntervalIntegrable
        (fun s : ℝ ↦ Real.sqrt (Real.cos s) / (2 * (1 + Real.sin s)) + Real.sqrt (Real.cos s) / 2)
        volume 0 (Real.pi / 2) :=
      (hcont1.add hcont2).intervalIntegrable_of_Icc Real.pi_div_two_pos.le
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le Real.pi_div_two_pos.le
      hcont_Φ hd_Φ hint]
    dsimp [Φ]
    simp [Real.cos_zero, Real.sin_zero, Real.cos_pi_div_two, Real.sin_pi_div_two]
  have hadd := intervalIntegral.integral_add
    (hcont1.intervalIntegrable_of_Icc (μ := volume) Real.pi_div_two_pos.le)
    (hcont2.intervalIntegrable_of_Icc (μ := volume) Real.pi_div_two_pos.le)
  have hB := integral_sqrt_cos_div_two_eq
  calc ∫ s in (0 : ℝ)..(Real.pi / 2), Real.sqrt (Real.cos s) / (2 * (1 + Real.sin s))
      = (∫ s in (0 : ℝ)..(Real.pi / 2),
          (Real.sqrt (Real.cos s) / (2 * (1 + Real.sin s)) + Real.sqrt (Real.cos s) / 2)) -
        (∫ s in (0 : ℝ)..(Real.pi / 2), Real.sqrt (Real.cos s) / 2) := by
          rw [hadd]
          ring
    _ = 1 - secondLemniscateConstant := by
          rw [hsum_one, hB]

/-! ### Tangent Substitution `t = tan s` and Limit `p → +∞` -/

/-- Substitution `t = tan s` transforms the residual integral `(1 - x(p)) (p^2 + 1)^(1/4)` into
`∫_0^{arctan p} (√(cos s) / (2 (1 + sin s))) ds`. -/
theorem integral_planarResidual_eq_tan (p : ℝ) :
    ∫ t in (0 : ℝ)..p,
        (Real.sqrt (t ^ 2 + 1) - t) / (2 * (t ^ 2 + 1) ^ ((3 : ℝ) / 4)) =
      ∫ s in (0 : ℝ)..(Real.arctan p),
        Real.sqrt (Real.cos s) / (2 * (1 + Real.sin s)) := by
  have hθ_lt : Real.arctan p < Real.pi / 2 := Real.arctan_lt_pi_div_two p
  have hθ_gt : -(Real.pi / 2) < Real.arctan p := Real.neg_pi_div_two_lt_arctan p
  have huIcc : ∀ s ∈ uIcc (0 : ℝ) (Real.arctan p), s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
    intro s hs
    rcases le_total 0 (Real.arctan p) with h0 | h0
    · rw [uIcc_of_le h0] at hs
      exact ⟨by linarith [hs.1, Real.pi_pos], by linarith [hs.2]⟩
    · rw [uIcc_of_ge h0] at hs
      exact ⟨by linarith [hs.1], by linarith [hs.2, Real.pi_pos]⟩
  have hd_tan : ∀ s ∈ uIcc (0 : ℝ) (Real.arctan p),
      HasDerivAt Real.tan (1 / Real.cos s ^ 2) s := by
    intro s hs
    have hcos : Real.cos s ≠ 0 := (Real.cos_pos_of_mem_Ioo (huIcc s hs)).ne'
    exact Real.hasDerivAt_tan hcos
  have hcont_sec2 :
      ContinuousOn (fun s : ℝ ↦ 1 / Real.cos s ^ 2) (uIcc (0 : ℝ) (Real.arctan p)) := by
    refine continuousOn_const.div ((Real.continuous_cos.pow 2).continuousOn) fun s hs ↦ ?_
    exact pow_ne_zero 2 (Real.cos_pos_of_mem_Ioo (huIcc s hs)).ne'
  have hcont_f : Continuous
      (fun t : ℝ ↦ (Real.sqrt (t ^ 2 + 1) - t) / (2 * (t ^ 2 + 1) ^ ((3 : ℝ) / 4))) := by
    refine (((continuous_pow 2).add continuous_const).sqrt.sub continuous_id).div
      (continuous_const.mul ?_) fun t ↦ ?_
    · exact ((continuous_pow 2).add continuous_const).rpow_const fun t : ℝ ↦
        Or.inl (by positivity : t ^ 2 + 1 ≠ 0)
    · positivity
  have hsub := intervalIntegral.integral_comp_mul_deriv
    (a := 0) (b := Real.arctan p) hd_tan hcont_sec2 hcont_f
  rw [Real.tan_zero, Real.tan_arctan] at hsub
  rw [← hsub]
  refine intervalIntegral.integral_congr fun s hs ↦ ?_
  have hcos_pos : 0 < Real.cos s := Real.cos_pos_of_mem_Ioo (huIcc s hs)
  have htrig : Real.sin s ^ 2 + Real.cos s ^ 2 = 1 := Real.sin_sq_add_cos_sq s
  have h1sin_pos : 0 < 1 + Real.sin s := by
    nlinarith [sq_nonneg (Real.sin s + 1)]
  have htan_id : Real.tan s ^ 2 + 1 = (Real.cos s ^ 2)⁻¹ := by
    rw [Real.tan_eq_sin_div_cos]
    field_simp [hcos_pos.ne']
    linear_combination htrig
  have htan_sq : Real.tan s ^ 2 + 1 = (Real.cos s) ^ (-(2 : ℝ)) := by
    rw [htan_id, Real.rpow_neg hcos_pos.le]
    norm_cast
  have hsqrt_tan : Real.sqrt (Real.tan s ^ 2 + 1) = (Real.cos s)⁻¹ := by
    rw [htan_id, Real.sqrt_inv, Real.sqrt_sq hcos_pos.le]
  have hrpow34 : (Real.tan s ^ 2 + 1) ^ ((3 : ℝ) / 4) =
      (Real.cos s)⁻¹ * (Real.sqrt (Real.cos s))⁻¹ := by
    rw [htan_sq, ← Real.rpow_mul hcos_pos.le]
    have hexp : -(2 : ℝ) * ((3 : ℝ) / 4) = -(1 : ℝ) + -((1 : ℝ) / 2) := by norm_num
    rw [hexp, Real.rpow_add hcos_pos, Real.rpow_neg_one, Real.rpow_neg hcos_pos.le,
      ← Real.sqrt_eq_rpow]
  dsimp [Function.comp]
  rw [hsqrt_tan, hrpow34, Real.tan_eq_sin_div_cos]
  field_simp [hcos_pos.ne', h1sin_pos.ne', (Real.sqrt_pos.mpr hcos_pos).ne']
  linear_combination -htrig

/-- `lim_{p → +∞} (1 - x(p)) (p^2 + 1)^(1/4) = B`. -/
theorem tendsto_one_sub_planarParamX_mul_rpow :
    Tendsto (fun p : ℝ ↦ (1 - planarParamX p) * (p ^ 2 + 1) ^ ((1 : ℝ) / 4))
      atTop (nhds secondLemniscateConstant) := by
  have hident : (fun p : ℝ ↦ (1 - planarParamX p) * (p ^ 2 + 1) ^ ((1 : ℝ) / 4)) =
      fun p : ℝ ↦ 1 - ∫ s in (0 : ℝ)..(Real.arctan p),
        Real.sqrt (Real.cos s) / (2 * (1 + Real.sin s)) := by
    ext p
    have hbase : 0 < p ^ 2 + 1 := by positivity
    have hmul : (p ^ 2 + 1) ^ (-(1 : ℝ) / 4) * (p ^ 2 + 1) ^ ((1 : ℝ) / 4) = 1 := by
      rw [← Real.rpow_add hbase]
      norm_num
    have hlin : (1 - planarParamX p) * (p ^ 2 + 1) ^ ((1 : ℝ) / 4) =
        (p ^ 2 + 1) ^ ((1 : ℝ) / 4) - ∫ t in (0 : ℝ)..p, planarParamIntegrand t := by
      rw [planarParamX_def]
      calc (1 - (p ^ 2 + 1) ^ (-(1 : ℝ) / 4) * ∫ t in (0 : ℝ)..p, planarParamIntegrand t) *
            (p ^ 2 + 1) ^ ((1 : ℝ) / 4)
          = (p ^ 2 + 1) ^ ((1 : ℝ) / 4) -
              ((p ^ 2 + 1) ^ (-(1 : ℝ) / 4) * (p ^ 2 + 1) ^ ((1 : ℝ) / 4)) *
                ∫ t in (0 : ℝ)..p, planarParamIntegrand t := by ring
        _ = (p ^ 2 + 1) ^ ((1 : ℝ) / 4) - ∫ t in (0 : ℝ)..p, planarParamIntegrand t := by
              rw [hmul, one_mul]
    rw [hlin, rpow_quarter_sub_integral_eq p, integral_planarResidual_eq_tan p]
  rw [hident]
  let g : ℝ → ℝ := fun s ↦ Real.sqrt (Real.cos s) / (2 * (1 + Real.sin s))
  let g_ext : ℝ → ℝ := fun s ↦ Real.sqrt (Real.cos s) / (2 * (1 + max 0 (Real.sin s)))
  have hcont_g_ext : Continuous g_ext :=
    Real.continuous_cos.sqrt.div
      (continuous_const.mul (continuous_const.add (continuous_const.max Real.continuous_sin)))
      (fun s ↦ by
        have : 0 ≤ max 0 (Real.sin s) := le_max_left 0 _
        positivity)
  have hprim_cont : Continuous (fun θ : ℝ ↦ ∫ s in (0 : ℝ)..θ, g_ext s) :=
    intervalIntegral.continuous_primitive (fun a b ↦ hcont_g_ext.intervalIntegrable a b) 0
  have h_eq_p : ∀ᶠ p : ℝ in atTop,
      (∫ s in (0 : ℝ)..(Real.arctan p), g s) = ∫ s in (0 : ℝ)..(Real.arctan p), g_ext s := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le (Real.arctan_pos.mpr hp).le] at hs
    have hsin : 0 ≤ Real.sin s :=
      Real.sin_nonneg_of_mem_Icc
        ⟨hs.1, hs.2.trans (by linarith [Real.arctan_lt_pi_div_two p, Real.pi_pos])⟩
    simp only [g, g_ext, max_eq_right hsin]
  have h_eq_pi2 :
      (∫ s in (0 : ℝ)..(Real.pi / 2), g s) = ∫ s in (0 : ℝ)..(Real.pi / 2), g_ext s := by
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le Real.pi_div_two_pos.le] at hs
    have hsin : 0 ≤ Real.sin s :=
      Real.sin_nonneg_of_mem_Icc ⟨hs.1, hs.2.trans (by linarith [Real.pi_pos])⟩
    simp only [g, g_ext, max_eq_right hsin]
  have ht_ext : Tendsto (fun p : ℝ ↦ ∫ s in (0 : ℝ)..(Real.arctan p), g_ext s)
      atTop (nhds (∫ s in (0 : ℝ)..(Real.pi / 2), g_ext s)) :=
    (hprim_cont.tendsto (Real.pi / 2)).comp
      (tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop)
  have ht_int : Tendsto (fun p : ℝ ↦ ∫ s in (0 : ℝ)..(Real.arctan p), g s)
      atTop (nhds (∫ s in (0 : ℝ)..(Real.pi / 2), g s)) := by
    rw [h_eq_pi2]
    exact ht_ext.congr' (h_eq_p.mono fun p hp ↦ hp.symm)
  have hB : 1 - ∫ s in (0 : ℝ)..(Real.pi / 2), g s = secondLemniscateConstant := by
    simp only [g, integral_sqrt_cos_div_two_mul_one_add_sin_eq]
    ring
  rw [← hB]
  exact tendsto_const_nhds.sub ht_int

/-- `lim_{p → +∞} x(p) = 1`. -/
theorem tendsto_planarParamX_atTop :
    Tendsto planarParamX atTop (nhds 1) := by
  have hsub : Tendsto (fun p : ℝ ↦ 1 - planarParamX p) atTop (nhds 0) := by
    have h1 := tendsto_one_sub_planarParamX_mul_rpow
    have h2 : Tendsto (fun p : ℝ ↦ (p ^ 2 + 1) ^ (-(1 : ℝ) / 4)) atTop (nhds 0) := by
      have hbase : Tendsto (fun p : ℝ ↦ p ^ 2 + 1) atTop atTop :=
        tendsto_atTop_add_const_right atTop 1 (tendsto_pow_atTop (by decide : 2 ≠ 0))
      have hrpow : Tendsto (fun u : ℝ ↦ u ^ ((1 : ℝ) / 4)) atTop atTop :=
        tendsto_rpow_atTop (by norm_num)
      have hinv : Tendsto (fun p : ℝ ↦ ((p ^ 2 + 1) ^ ((1 : ℝ) / 4))⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp (hrpow.comp hbase)
      refine hinv.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with p _
      have hb : 0 ≤ p ^ 2 + 1 := by positivity
      rw [neg_div, Real.rpow_neg hb]
    have hprod := h1.mul h2
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p _
    have hb : 0 < p ^ 2 + 1 := by positivity
    have hmul : (p ^ 2 + 1) ^ ((1 : ℝ) / 4) * (p ^ 2 + 1) ^ (-(1 : ℝ) / 4) = 1 := by
      rw [← Real.rpow_add hb]
      norm_num
    calc ((1 - planarParamX p) * (p ^ 2 + 1) ^ ((1 : ℝ) / 4)) * (p ^ 2 + 1) ^ (-(1 : ℝ) / 4)
        = (1 - planarParamX p) * ((p ^ 2 + 1) ^ ((1 : ℝ) / 4) * (p ^ 2 + 1) ^ (-(1 : ℝ) / 4)) := by
            ring
      _ = 1 - planarParamX p := by rw [hmul, mul_one]
  simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hsub

/-! ### Theorem 3: Convergence of `|PQ|` and `|PT| - |TQ|` to `B^2` -/

/-- Exact formula `(1 - x(p)) y(p) / x(p) = (1 - x(p))^2 √(p^2 + 1) - (1 - x(p)) / (√(p^2 + 1) + p)`
from the proof of Theorem 3. -/
theorem planarParam_vertical_gap_identity {p : ℝ} (hp : 0 < p) :
    (1 - planarParamX p) * planarParamY p / planarParamX p =
      (1 - planarParamX p) ^ 2 * Real.sqrt (p ^ 2 + 1) -
        (1 - planarParamX p) / (Real.sqrt (p ^ 2 + 1) + p) := by
  have hx_pos : 0 < planarParamX p := (planarParam_bounds hp).1
  have hbase : 0 < p ^ 2 + 1 := by positivity
  have hden : Real.sqrt (p ^ 2 + 1) + p ≠ 0 := by positivity
  rw [planarParamY_def]
  field_simp [hx_pos.ne', hden]
  ring_nf
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- **Theorem 3 (first limit, `p → +∞`)**: `lim_{p → +∞} |P(p) Q(p)| = B^2`. -/
theorem theorem3_dist_PQ_tendsto :
    Tendsto
      (fun p : ℝ ↦ dist (planarParamPt p) (planarRayQ (planarParamX p) (planarParamY p)))
      atTop (nhds (secondLemniscateConstant ^ 2)) := by
  have hgap : Tendsto
      (fun p : ℝ ↦ (1 - planarParamX p) * planarParamY p / planarParamX p)
      atTop (nhds (secondLemniscateConstant ^ 2)) := by
    have hterm1 : Tendsto
        (fun p : ℝ ↦ (1 - planarParamX p) ^ 2 * Real.sqrt (p ^ 2 + 1))
        atTop (nhds (secondLemniscateConstant ^ 2)) := by
      have hsq := tendsto_one_sub_planarParamX_mul_rpow.pow 2
      refine hsq.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with p _
      have hb : 0 < p ^ 2 + 1 := by positivity
      have hrpow : ((p ^ 2 + 1) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt (p ^ 2 + 1) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast ((p ^ 2 + 1) ^ ((1 : ℝ) / 4)) 2,
          ← Real.rpow_mul hb.le]
        norm_num
      calc ((1 - planarParamX p) * (p ^ 2 + 1) ^ ((1 : ℝ) / 4)) ^ 2
          = (1 - planarParamX p) ^ 2 * ((p ^ 2 + 1) ^ ((1 : ℝ) / 4)) ^ 2 := by ring
        _ = (1 - planarParamX p) ^ 2 * Real.sqrt (p ^ 2 + 1) := by rw [hrpow]
    have hterm2 : Tendsto
        (fun p : ℝ ↦ (1 - planarParamX p) / (Real.sqrt (p ^ 2 + 1) + p))
        atTop (nhds 0) := by
      have hnum : Tendsto (fun p : ℝ ↦ 1 - planarParamX p) atTop (nhds 0) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_planarParamX_atTop
      have hden : Tendsto (fun p : ℝ ↦ Real.sqrt (p ^ 2 + 1) + p) atTop atTop :=
        tendsto_atTop_mono (fun p ↦ le_add_of_nonneg_left (Real.sqrt_nonneg _)) tendsto_id
      exact hnum.div_atTop hden
    have hdiff := hterm1.sub hterm2
    rw [sub_zero] at hdiff
    refine hdiff.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    exact (planarParam_vertical_gap_identity hp).symm
  have h1x : Tendsto (fun p : ℝ ↦ 1 - planarParamX p) atTop (nhds 0) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_planarParamX_atTop
  have hrad : Tendsto
      (fun p : ℝ ↦ Real.sqrt ((1 - planarParamX p) ^ 2 +
        ((1 - planarParamX p) * planarParamY p / planarParamX p) ^ 2))
      atTop (nhds (secondLemniscateConstant ^ 2)) := by
    have hsum := (h1x.pow 2).add (hgap.pow 2)
    have hsqrt := hsum.sqrt
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add,
      Real.sqrt_sq (sq_nonneg secondLemniscateConstant)] at hsqrt
    exact hsqrt
  refine hrad.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  have hx_pos : 0 < planarParamX p := (planarParam_bounds hp).1
  rw [planarParamPt_def, planarRayQ_def, dist_planePt]
  congr 1
  field_simp [hx_pos.ne']
  ring

/-- **Theorem 3 (second limit, `p → +∞`)**: `lim_{p → +∞} (|P(p) T(p)| - |T(p) Q(p)|) = B^2`. -/
theorem theorem3_diff_PT_TQ_tendsto :
    Tendsto
      (fun p : ℝ ↦
        dist (planarParamPt p) (planarTangentT (planarParamX p) (planarParamY p) p) -
          dist (planarTangentT (planarParamX p) (planarParamY p) p)
            (planarRayQ (planarParamX p) (planarParamY p)))
      atTop (nhds (secondLemniscateConstant ^ 2)) := by
  have hgap : Tendsto
      (fun p : ℝ ↦ (1 - planarParamX p) * planarParamY p / planarParamX p)
      atTop (nhds (secondLemniscateConstant ^ 2)) := by
    have h1 := theorem3_dist_PQ_tendsto
    have h1x : Tendsto (fun p : ℝ ↦ 1 - planarParamX p) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_planarParamX_atTop
    have hsub : Tendsto
        (fun p : ℝ ↦
          dist (planarParamPt p) (planarRayQ (planarParamX p) (planarParamY p)) ^ 2 -
            (1 - planarParamX p) ^ 2)
        atTop (nhds ((secondLemniscateConstant ^ 2) ^ 2)) := by
      simpa using (h1.pow 2).sub (h1x.pow 2)
    have hsqrt := hsub.sqrt
    rw [Real.sqrt_sq (sq_nonneg secondLemniscateConstant)] at hsqrt
    refine hsqrt.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
    have hx_pos : 0 < planarParamX p := (planarParam_bounds hp).1
    have hy_pos : 0 < planarParamY p := (planarParam_bounds hp).2.2
    have hx1 : planarParamX p < 1 := (planarParam_bounds hp).2.1
    rw [planarParamPt_def, planarRayQ_def, dist_planePt, Real.sq_sqrt (by positivity)]
    have hsq : (planarParamX p - 1) ^ 2 + (planarParamY p - planarParamY p / planarParamX p) ^ 2 -
        (1 - planarParamX p) ^ 2 =
        ((1 - planarParamX p) * planarParamY p / planarParamX p) ^ 2 := by
      field_simp [hx_pos.ne']
      ring
    rw [hsq, Real.sqrt_sq (by positivity)]
  have htail : Tendsto
      (fun p : ℝ ↦ (1 - planarParamX p) / (Real.sqrt (p ^ 2 + 1) + p))
      atTop (nhds 0) := by
    have hnum : Tendsto (fun p : ℝ ↦ 1 - planarParamX p) atTop (nhds 0) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub tendsto_planarParamX_atTop
    have hden : Tendsto (fun p : ℝ ↦ Real.sqrt (p ^ 2 + 1) + p) atTop atTop :=
      tendsto_atTop_mono (fun p ↦ le_add_of_nonneg_left (Real.sqrt_nonneg _)) tendsto_id
    exact hnum.div_atTop hden
  have hsum := htail.add hgap
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with p hp
  obtain ⟨hx_pos, hx1, _⟩ := planarParam_bounds hp
  have hode := planarParam_satisfies_ODE p
  obtain ⟨_, _, hTQ, hPT⟩ := theorem1_segment_formulas hx_pos hx1 hode
  rw [planarParamPt_def, hPT, hTQ]
  have hden : Real.sqrt (1 + p ^ 2) + p ≠ 0 := by positivity
  rw [add_comm (1 : ℝ) (p ^ 2)] at hden ⊢
  field_simp [hx_pos.ne', hden]
  ring_nf
  rw [Real.sq_sqrt (by positivity)]
  ring

/-- **Theorem 3 (parametrization independence)**: any inverse function `p_of_x : ℝ → ℝ`
satisfying `planarParamX (p_of_x x) = x` on `(0, 1)` satisfies `0 < p_of_x x` on `(0, 1)` and
both `x → 1⁻` limits in `theorem3_tendsto_nhdsWithin_one`. -/
theorem theorem3_p_of_x_unique {p_of_x : ℝ → ℝ}
    (hp : ∀ x ∈ Ioo (0 : ℝ) 1, planarParamX (p_of_x x) = x) :
    (∀ x ∈ Ioo (0 : ℝ) 1, 0 < p_of_x x) ∧
    Tendsto
      (fun x : ℝ ↦
        dist (planarParamPt (p_of_x x))
          (planarRayQ x (planarParamY (p_of_x x))))
      (nhdsWithin 1 (Iio 1)) (nhds (secondLemniscateConstant ^ 2)) ∧
    Tendsto
      (fun x : ℝ ↦
        dist (planarParamPt (p_of_x x))
          (planarTangentT x (planarParamY (p_of_x x)) (p_of_x x)) -
        dist (planarTangentT x (planarParamY (p_of_x x)) (p_of_x x))
          (planarRayQ x (planarParamY (p_of_x x))))
      (nhdsWithin 1 (Iio 1)) (nhds (secondLemniscateConstant ^ 2)) := by
  have hmono : StrictMono planarParamX :=
    strictMono_of_deriv_pos deriv_planarParamX_pos
  have hp_pos : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < p_of_x x := by
    intro x hx
    by_contra hle
    push Not at hle
    have : planarParamX (p_of_x x) ≤ planarParamX 0 := hmono.monotone hle
    rw [hp x hx, planarParamX_zero] at this
    linarith [hx.1]
  have hinv_atTop : Tendsto p_of_x (nhdsWithin 1 (Iio 1)) atTop := by
    rw [tendsto_atTop]
    intro B
    let B' := max B 1
    have hB'_pos : 0 < B' := by positivity
    have hxB' : planarParamX B' < 1 := (planarParam_bounds hB'_pos).2.1
    filter_upwards [Ioo_mem_nhdsLT hxB'] with x hx
    have hx0 : 0 < x := lt_trans (planarParam_bounds hB'_pos).1 hx.1
    have hx01 : x ∈ Ioo (0 : ℝ) 1 := ⟨hx0, hx.2⟩
    have hpx : planarParamX (p_of_x x) = x := hp x hx01
    have hlt : B' < p_of_x x := by
      by_contra hle
      push Not at hle
      have := hmono.monotone hle
      linarith [hx.1]
    exact le_trans (le_max_left B 1) hlt.le
  refine ⟨hp_pos, ?_, ?_⟩
  · have hcomp := theorem3_dist_PQ_tendsto.comp hinv_atTop
    refine hcomp.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    dsimp [Function.comp]
    rw [hp x hx]
  · have hcomp := theorem3_diff_PT_TQ_tendsto.comp hinv_atTop
    refine hcomp.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
    dsimp [Function.comp]
    rw [hp x hx]

/-- **Theorem 3 (`x → 1⁻` parametrization-independent statement)**: Along the planar interception
curve `(x, y(x))` for `x ∈ (0, 1)`, as `x → 1⁻`, both `|PQ|` and `|PT| - |TQ|` converge to
`B^2 = Γ(3/4)^4 / (2π) = 1 / (4 G^2)`. -/
theorem theorem3_tendsto_nhdsWithin_one :
    ∃ p_of_x : ℝ → ℝ,
      (∀ x ∈ Ioo (0 : ℝ) 1, 0 < p_of_x x ∧ planarParamX (p_of_x x) = x) ∧
      Tendsto
        (fun x : ℝ ↦
          dist (planarParamPt (p_of_x x))
            (planarRayQ x (planarParamY (p_of_x x))))
        (nhdsWithin 1 (Iio 1)) (nhds (secondLemniscateConstant ^ 2)) ∧
      Tendsto
        (fun x : ℝ ↦
          dist (planarParamPt (p_of_x x))
            (planarTangentT x (planarParamY (p_of_x x)) (p_of_x x)) -
          dist (planarTangentT x (planarParamY (p_of_x x)) (p_of_x x))
            (planarRayQ x (planarParamY (p_of_x x))))
        (nhdsWithin 1 (Iio 1)) (nhds (secondLemniscateConstant ^ 2)) := by
  have hmono : StrictMono planarParamX :=
    strictMono_of_deriv_pos deriv_planarParamX_pos
  have hcont : Continuous planarParamX :=
    Differentiable.continuous (fun p ↦ (hasDerivAt_planarParamX p).differentiableAt)
  have hsurj : ∀ x ∈ Ioo (0 : ℝ) 1, ∃ p : ℝ, 0 < p ∧ planarParamX p = x := by
    intro x hx
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp tendsto_planarParamX_atTop (1 - x) (sub_pos.mpr hx.2)
    have hM_lt : x < planarParamX M := by
      have hM0 := hM M le_rfl
      rw [Real.dist_eq] at hM0
      linarith [(abs_lt.mp hM0).1]
    have hM_pos : 0 < M := by
      by_contra hle
      push Not at hle
      have : planarParamX M ≤ planarParamX 0 := hmono.monotone hle
      rw [planarParamX_zero] at this
      linarith [hx.1]
    have hx_mem : x ∈ Icc (planarParamX 0) (planarParamX M) := by
      rw [planarParamX_zero]
      exact ⟨hx.1.le, hM_lt.le⟩
    obtain ⟨p, hp_mem, hp_eq⟩ := intermediate_value_Icc hM_pos.le hcont.continuousOn hx_mem
    refine ⟨p, ?_, hp_eq⟩
    by_contra hle
    push Not at hle
    have : planarParamX p ≤ planarParamX 0 := hmono.monotone hle
    rw [hp_eq, planarParamX_zero] at this
    linarith [hx.1]
  choose p_of_x hp_pos hp_eq using fun x (hx : x ∈ Ioo (0 : ℝ) 1) ↦ hsurj x hx
  let invP : ℝ → ℝ := fun x ↦ if hx : x ∈ Ioo (0 : ℝ) 1 then p_of_x x hx else 0
  have hinv_spec : ∀ x ∈ Ioo (0 : ℝ) 1, 0 < invP x ∧ planarParamX (invP x) = x := by
    intro x hx
    simp only [invP, hx, ↓reduceDIte]
    exact ⟨hp_pos x hx, hp_eq x hx⟩
  obtain ⟨_, h1, h2⟩ := theorem3_p_of_x_unique (fun x hx ↦ (hinv_spec x hx).2)
  exact ⟨invP, hinv_spec, h1, h2⟩

/-- Direct terminal-separation comparison (`untitled-2.tex:238`): as `x → 1⁻`, the planar
interception curve satisfies `|PQ| → B^2` while Bouguer's pursuit curve satisfies `|PQ| → 1 / 2`,
and `B^2 < 1 / 2`. -/
theorem theorem3_lt_bouguerPursuit_limit :
    ∃ (p_of_x : ℝ → ℝ) (L₁ L₂ : ℝ),
      (∀ x ∈ Ioo (0 : ℝ) 1, 0 < p_of_x x ∧ planarParamX (p_of_x x) = x) ∧
      Tendsto
        (fun x : ℝ ↦
          dist (planarParamPt (p_of_x x)) (planarRayQ x (planarParamY (p_of_x x))))
        (nhdsWithin 1 (Iio 1)) (nhds L₁) ∧
      Tendsto
        (fun x : ℝ ↦
          dist (planePt x (bouguerPursuitY x))
            (planePt 1 (bouguerPursuitY x + (1 - x) * deriv bouguerPursuitY x)))
        (nhdsWithin 1 (Iio 1)) (nhds L₂) ∧
      L₁ = secondLemniscateConstant ^ 2 ∧ L₂ = (1 / 2 : ℝ) ∧ L₁ < L₂ := by
  obtain ⟨p_of_x, hinv, hlim1, _⟩ := theorem3_tendsto_nhdsWithin_one
  exact ⟨p_of_x, secondLemniscateConstant ^ 2, 1 / 2, hinv, hlim1,
    bouguerPursuit_dist_and_tendsto.2, rfl, rfl, secondLemniscateConstant_sq_lt_half⟩

end Papers.arxiv_2305_07873
