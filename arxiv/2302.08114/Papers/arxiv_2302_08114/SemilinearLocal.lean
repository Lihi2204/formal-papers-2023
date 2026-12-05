/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ryo Ikehata, Xiaoyan Li, "Energy decay for
   wave equations with a potential and a localized damping", arXiv:2302.08114,
   https://arxiv.org/abs/2302.08114, DOI: https://doi.org/10.1007/s00030-023-00906-3. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_08114.FiniteSpeed
public import Papers.arxiv_2302_08114.Poincare

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Topology.MetricSpace.Contracting
import TauCeti.Analysis.Semigroups.GrowthBound
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Convolution Decay Estimate, Nemytskii Power Nonlinearity, and Local Mild Well-Posedness

Proves the fundamental convolution decay estimate for `(1 + t - s)^{-1/2} (1 + s)^{-θ}` (`θ > 1`),
constructs the power Nemytskii operator `u ↦ |u|^p` on `H¹(ℝ)` into `L²(ℝ)` (`p > 1`) with
Gagliardo–Nirenberg and local Lipschitz bounds, establishes local existence, uniqueness, and
concatenation of mild Duhamel solutions to the semilinear damped wave equation, and proves finite
speed of propagation for semilinear mild solutions.

## Main declarations

* Convolution decay: `convolution_decay_rpow_le`.
* Nemytskii operator: `nemytskiiPower`, `coeFn_nemytskiiPower_ae`, `nemytskiiPower_zero`,
  `norm_nemytskiiPower_le_gagliardoNirenberg`, `norm_nemytskiiPower_le`,
  `norm_nemytskiiPower_sub_le`, `continuous_nemytskiiPower`.
* Mild solutions & local well-posedness: `IsSemilinearWaveMild`, `IsGlobalSemilinearWaveMild`,
  `eqOn_of_isSemilinearWaveMild`, `eqOn_of_isGlobalSemilinearWaveMild`,
  `exists_local_isSemilinearWaveMild`, `IsSemilinearWaveMild.concat`.
* Finite speed of propagation: `isCompactlySupportedData_of_isSemilinearWaveMild`,
  `isCompactlySupportedData_of_isGlobalSemilinearWaveMild`.

## Source correspondence

From `main.tex` (`arXiv:2302.08114`, compiled lines 510, 544–606):

* Section 3, Lemma 3.1: `convolution_decay_rpow_le`.
* Section 3, equations `\eqref{eqn2}` & `\eqref{29}`: `nemytskiiPower`, `IsSemilinearWaveMild`,
  `IsGlobalSemilinearWaveMild`, `eqOn_of_isSemilinearWaveMild`,
  `exists_local_isSemilinearWaveMild`, `IsSemilinearWaveMild.concat`.
* Section 3 (`\text{supp}\, u(s, \cdot) \subset B_{R + s}`):
  `isCompactlySupportedData_of_isSemilinearWaveMild`.

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter MeasureTheory Metric Set TopologicalSpace
open scoped BoundedContinuousFunction ENNReal NNReal Topology

namespace Papers.arxiv_2302_08114

local instance instFactOneLeTwoSemilinearLocal : Fact (1 ≤ ((2 : ℝ≥0) : ℝ≥0∞)) := ⟨by norm_num⟩

/-! ### 1. Convolution Decay Estimate -/

private lemma integral_one_add_rpow_neg_le {θ : ℝ} (hθ : 1 < θ) {a : ℝ} (ha : 0 ≤ a) :
    ∫ s in (0 : ℝ)..a, (1 + s) ^ (-θ) ≤ (θ - 1)⁻¹ := by
  have hne : -θ + 1 ≠ 0 := by linarith
  have hsub : θ - 1 ≠ 0 := by linarith
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) a,
      HasDerivAt (fun x : ℝ ↦ (1 + x) ^ (-θ + 1) / (-θ + 1)) ((1 + s) ^ (-θ)) s := fun s hs ↦ by
    rw [uIcc_of_le ha] at hs
    have hpos : 0 < 1 + s := by linarith [hs.1]
    have hd1 : HasDerivAt (fun x : ℝ ↦ 1 + x) 1 s := (hasDerivAt_id' s).const_add 1
    have hd2 := (Real.hasDerivAt_rpow_const (Or.inl hpos.ne') (p := -θ + 1)).comp s hd1
    refine (hd2.div_const (-θ + 1)).congr_deriv ?_
    simp only [mul_one, add_sub_cancel_right]
    field_simp [hne]
  have hint : IntervalIntegrable (fun s : ℝ ↦ (1 + s) ^ (-θ)) volume 0 a :=
    ((continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦ Or.inl (by
      rw [uIcc_of_le ha] at hs
      change 1 + s ≠ 0
      linarith [hs.1])).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  simp only [add_zero, Real.one_rpow]
  have hnn : 0 ≤ (1 + a) ^ (-θ + 1) := Real.rpow_nonneg (by linarith) _
  have heq : (1 + a) ^ (-θ + 1) / (-θ + 1) - 1 / (-θ + 1) =
      (1 - (1 + a) ^ (-θ + 1)) / (θ - 1) := by
    have hneg : -θ + 1 = -(θ - 1) := by ring
    rw [hneg]; field_simp [hsub]; ring
  rw [heq]
  exact ((div_le_div_iff_of_pos_right (by linarith : 0 < θ - 1)).mpr (by linarith)).trans_eq
    (one_div _)

private lemma integral_one_add_sub_rpow_neg_half_le {t : ℝ} (ht : 0 ≤ t) :
    ∫ s in (t / 2)..t, (1 + t - s) ^ (-(2⁻¹ : ℝ)) ≤ 2 * (1 + t) ^ (2⁻¹ : ℝ) := by
  have hht : t / 2 ≤ t := by linarith
  have hderiv : ∀ s ∈ uIcc (t / 2) t,
      HasDerivAt (fun x : ℝ ↦ -2 * (1 + t - x) ^ (2⁻¹ : ℝ)) ((1 + t - s) ^ (-(2⁻¹ : ℝ))) s :=
    fun s hs ↦ by
      rw [uIcc_of_le hht] at hs
      have hpos : 0 < 1 + t - s := by linarith [hs.2]
      have hd1 : HasDerivAt (fun x : ℝ ↦ 1 + t - x) (-1) s :=
        (hasDerivAt_id' s).const_sub (1 + t)
      have hd2 := (Real.hasDerivAt_rpow_const (Or.inl hpos.ne') (p := (2⁻¹ : ℝ))).comp s hd1
      refine (hd2.const_mul (-2)).congr_deriv ?_
      have hexp : (2⁻¹ : ℝ) - 1 = -(2⁻¹ : ℝ) := by norm_num
      rw [hexp]; ring
  have hint : IntervalIntegrable (fun s : ℝ ↦ (1 + t - s) ^ (-(2⁻¹ : ℝ))) volume (t / 2) t :=
    ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦ Or.inl (by
      rw [uIcc_of_le hht] at hs
      change 1 + t - s ≠ 0
      linarith [hs.2])).intervalIntegrable
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
  have h0 : 1 + t - t = 1 := by ring
  have h1 : 1 + t - t / 2 = 1 + t / 2 := by ring
  rw [h0, h1, Real.one_rpow]
  have hle : (1 + t / 2) ^ (2⁻¹ : ℝ) ≤ (1 + t) ^ (2⁻¹ : ℝ) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
  linarith

private lemma rpow_half_add_le_two_rpow {t : ℝ} (ht : 0 ≤ t) {r : ℝ} (hr : r ≤ 0) :
    (1 + t / 2) ^ r ≤ (2 : ℝ) ^ (-r) * (1 + t) ^ r := by
  have hpos1 : 0 < 1 + t := by linarith
  have hpos2 : 0 < 1 + t / 2 := by linarith
  have hle : 1 + t ≤ 2 * (1 + t / 2) := by linarith
  have hpow := Real.rpow_le_rpow_of_nonpos hpos1 hle hr
  rw [Real.mul_rpow (by norm_num) hpos2.le] at hpow
  have hcancel : (2 : ℝ) ^ (-r) * ((2 : ℝ) ^ r * (1 + t / 2) ^ r) = (1 + t / 2) ^ r := by
    rw [← mul_assoc, ← Real.rpow_add (by norm_num), neg_add_cancel, Real.rpow_zero, one_mul]
  calc (1 + t / 2) ^ r
      = (2 : ℝ) ^ (-r) * ((2 : ℝ) ^ r * (1 + t / 2) ^ r) := hcancel.symm
    _ ≤ (2 : ℝ) ^ (-r) * (1 + t) ^ r :=
        mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by norm_num) _)

/-- **Convolution decay estimate** for `θ > 1`: there exists `C_θ > 0` such that for all `t ≥ 0`,
`∫_0^t (1 + t - s)^{-1/2} (1 + s)^{-θ} ds ≤ C_θ (1 + t)^{-1/2}`. -/
theorem convolution_decay_rpow_le {θ : ℝ} (hθ : 1 < θ) :
    ∃ C_θ : ℝ, 0 < C_θ ∧ ∀ {t : ℝ}, 0 ≤ t →
      ∫ s in (0 : ℝ)..t, (1 + t - s) ^ (-(2⁻¹ : ℝ)) * (1 + s) ^ (-θ) ≤
        C_θ * (1 + t) ^ (-(2⁻¹ : ℝ)) := by
  refine ⟨(2 : ℝ) ^ (2⁻¹ : ℝ) * (θ - 1)⁻¹ + 2 * (2 : ℝ) ^ θ, by positivity, fun {t} ht ↦ ?_⟩
  have hht : 0 ≤ t / 2 := by linarith
  have hht2 : t / 2 ≤ t := by linarith
  have hcont : ContinuousOn (fun s : ℝ ↦ (1 + t - s) ^ (-(2⁻¹ : ℝ)) * (1 + s) ^ (-θ))
      (Set.Icc 0 t) :=
    ((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦
      Or.inl (by change 1 + t - s ≠ 0; linarith [hs.2])).mul
      ((continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦
        Or.inl (by change 1 + s ≠ 0; linarith [hs.1]))
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    ((hcont.mono (Icc_subset_Icc_right hht2)).intervalIntegrable_of_Icc (μ := volume) hht)
    ((hcont.mono (Icc_subset_Icc_left hht)).intervalIntegrable_of_Icc (μ := volume) hht2)
  have hint1_rhs : IntervalIntegrable
      (fun s : ℝ ↦ ((2 : ℝ) ^ (2⁻¹ : ℝ) * (1 + t) ^ (-(2⁻¹ : ℝ))) * (1 + s) ^ (-θ))
      volume 0 (t / 2) :=
    (((continuousOn_const.add continuousOn_id).rpow_const fun s hs ↦ Or.inl (by
      rw [uIcc_of_le hht] at hs
      change 1 + s ≠ 0
      linarith [hs.1])).const_mul _).intervalIntegrable
  have hI1 : ∫ s in (0 : ℝ)..(t / 2), (1 + t - s) ^ (-(2⁻¹ : ℝ)) * (1 + s) ^ (-θ) ≤
      ((2 : ℝ) ^ (2⁻¹ : ℝ) * (θ - 1)⁻¹) * (1 + t) ^ (-(2⁻¹ : ℝ)) := by
    have hmono := intervalIntegral.integral_mono_on hht
      ((hcont.mono (Icc_subset_Icc_right hht2)).intervalIntegrable_of_Icc hht) hint1_rhs
      fun s hs ↦ by
        have h1 : (1 + t - s) ^ (-(2⁻¹ : ℝ)) ≤ (1 + t / 2) ^ (-(2⁻¹ : ℝ)) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hs.2]) (by norm_num)
        have h2 : (1 + t / 2) ^ (-(2⁻¹ : ℝ)) ≤ (2 : ℝ) ^ (2⁻¹ : ℝ) * (1 + t) ^ (-(2⁻¹ : ℝ)) := by
          simpa only [neg_neg] using rpow_half_add_le_two_rpow ht (r := -(2⁻¹ : ℝ)) (by norm_num)
        exact mul_le_mul_of_nonneg_right (h1.trans h2) (Real.rpow_nonneg (by linarith [hs.1]) _)
    rw [intervalIntegral.integral_const_mul] at hmono
    refine hmono.trans ?_
    calc ((2 : ℝ) ^ (2⁻¹ : ℝ) * (1 + t) ^ (-(2⁻¹ : ℝ))) * ∫ s in (0 : ℝ)..(t / 2), (1 + s) ^ (-θ)
        ≤ ((2 : ℝ) ^ (2⁻¹ : ℝ) * (1 + t) ^ (-(2⁻¹ : ℝ))) * (θ - 1)⁻¹ :=
          mul_le_mul_of_nonneg_left (integral_one_add_rpow_neg_le hθ hht) (by positivity)
      _ = ((2 : ℝ) ^ (2⁻¹ : ℝ) * (θ - 1)⁻¹) * (1 + t) ^ (-(2⁻¹ : ℝ)) := by ring
  have hint2_rhs : IntervalIntegrable
      (fun s : ℝ ↦ ((2 : ℝ) ^ θ * (1 + t) ^ (-θ)) * (1 + t - s) ^ (-(2⁻¹ : ℝ)))
      volume (t / 2) t :=
    (((continuousOn_const.sub continuousOn_id).rpow_const fun s hs ↦ Or.inl (by
      rw [uIcc_of_le hht2] at hs
      change 1 + t - s ≠ 0
      linarith [hs.2])).const_mul _).intervalIntegrable
  have hI2 : ∫ s in (t / 2)..t, (1 + t - s) ^ (-(2⁻¹ : ℝ)) * (1 + s) ^ (-θ) ≤
      (2 * (2 : ℝ) ^ θ) * (1 + t) ^ (-(2⁻¹ : ℝ)) := by
    have hmono := intervalIntegral.integral_mono_on hht2
      ((hcont.mono (Icc_subset_Icc_left hht)).intervalIntegrable_of_Icc hht2) hint2_rhs
      fun s hs ↦ by
        have h1 : (1 + s) ^ (-θ) ≤ (1 + t / 2) ^ (-θ) :=
          Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith [hs.1]) (by linarith)
        have h2 : (1 + t / 2) ^ (-θ) ≤ (2 : ℝ) ^ θ * (1 + t) ^ (-θ) := by
          simpa only [neg_neg] using rpow_half_add_le_two_rpow ht (r := -θ) (by linarith)
        calc (1 + t - s) ^ (-(2⁻¹ : ℝ)) * (1 + s) ^ (-θ)
            = (1 + s) ^ (-θ) * (1 + t - s) ^ (-(2⁻¹ : ℝ)) := mul_comm _ _
          _ ≤ ((2 : ℝ) ^ θ * (1 + t) ^ (-θ)) * (1 + t - s) ^ (-(2⁻¹ : ℝ)) :=
              mul_le_mul_of_nonneg_right (h1.trans h2) (Real.rpow_nonneg (by linarith [hs.2]) _)
    rw [intervalIntegral.integral_const_mul] at hmono
    have hexp : (1 + t) ^ (-θ) * (1 + t) ^ (2⁻¹ : ℝ) ≤ (1 + t) ^ (-(2⁻¹ : ℝ)) := by
      rw [← Real.rpow_add (by linarith)]
      exact Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    calc ∫ s in (t / 2)..t, (1 + t - s) ^ (-(2⁻¹ : ℝ)) * (1 + s) ^ (-θ)
        ≤ ((2 : ℝ) ^ θ * (1 + t) ^ (-θ)) * ∫ s in (t / 2)..t, (1 + t - s) ^ (-(2⁻¹ : ℝ)) := hmono
      _ ≤ ((2 : ℝ) ^ θ * (1 + t) ^ (-θ)) * (2 * (1 + t) ^ (2⁻¹ : ℝ)) :=
          mul_le_mul_of_nonneg_left (integral_one_add_sub_rpow_neg_half_le ht) (by positivity)
      _ = (2 * (2 : ℝ) ^ θ) * ((1 + t) ^ (-θ) * (1 + t) ^ (2⁻¹ : ℝ)) := by ring
      _ ≤ (2 * (2 : ℝ) ^ θ) * (1 + t) ^ (-(2⁻¹ : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp (by positivity)
  rw [← hsplit]
  linarith

/-! ### 2. Nemytskii Power Nonlinearity `|u|^p` on `H¹(ℝ)` -/

/-- Superlinear Nemytskii power nonlinearity `u ↦ |u|^p` mapping `H¹(ℝ)` into `L²(ℝ)` for
`p > 1`. -/
def nemytskiiPower (p : ℝ) (hp : 1 < p) (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    Lp ℝ 2 (volume : Measure ℝ) :=
  (memLp_abs_rpow_h1ValueL hp u).toLp (fun x : ℝ ↦ |TauCeti.h1ValueL u x| ^ p)

theorem nemytskiiPower_def (p : ℝ) (hp : 1 < p) (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    nemytskiiPower p hp u =
      (memLp_abs_rpow_h1ValueL hp u).toLp (fun x : ℝ ↦ |TauCeti.h1ValueL u x| ^ p) := (rfl)

/-- Pointwise almost-everywhere representative of `nemytskiiPower p hp u`. -/
theorem coeFn_nemytskiiPower_ae (p : ℝ) (hp : 1 < p) (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    (nemytskiiPower p hp u : ℝ → ℝ) =ᵐ[volume] fun x : ℝ ↦ |TauCeti.h1ValueL u x| ^ p := by
  rw [nemytskiiPower_def]
  exact (memLp_abs_rpow_h1ValueL hp u).coeFn_toLp

/-- Vanishing of `nemytskiiPower` at the origin `0 ∈ H¹(ℝ)`. -/
@[simp, grind =]
theorem nemytskiiPower_zero (p : ℝ) (hp : 1 < p) : nemytskiiPower p hp 0 = 0 := by
  apply Lp.ext
  filter_upwards [coeFn_nemytskiiPower_ae p hp 0,
    Lp.coeFn_zero ℝ 2 (volume : Measure ℝ)] with x hx hz
  rw [hx, map_zero, hz, Pi.zero_apply, abs_zero, Real.zero_rpow (by linarith)]

/-- Gagliardo–Nirenberg `L²(ℝ)` bound for `nemytskiiPower`:
`‖|u|^p‖_{L²} ≤ ‖u‖_{L²}^{(p + 1)/2} ‖u'‖_{L²}^{(p - 1)/2}`. -/
theorem norm_nemytskiiPower_le_gagliardoNirenberg {p : ℝ} (hp : 1 < p)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    ‖nemytskiiPower p hp u‖ ≤
      ‖TauCeti.h1ValueL u‖ ^ ((p + 1) / 2) * ‖TauCeti.h1DerivL u‖ ^ ((p - 1) / 2) := by
  rw [nemytskiiPower_def]
  exact norm_toLp_abs_rpow_le hp u

/-- Sobolev `H¹(ℝ)` norm bound `‖|u|^p‖_{L²} ≤ ‖u‖_{H¹}^p`. -/
theorem norm_nemytskiiPower_le {p : ℝ} (hp : 1 < p)
    (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    ‖nemytskiiPower p hp u‖ ≤ ‖u‖ ^ p := by
  refine (norm_nemytskiiPower_le_gagliardoNirenberg hp u).trans ?_
  have h1 : ‖TauCeti.h1ValueL u‖ ^ ((p + 1) / 2) ≤ ‖u‖ ^ ((p + 1) / 2) :=
    Real.rpow_le_rpow (norm_nonneg _) (TauCeti.norm_h1ValueL_le u) (by linarith)
  have h2 : ‖TauCeti.h1DerivL u‖ ^ ((p - 1) / 2) ≤ ‖u‖ ^ ((p - 1) / 2) :=
    Real.rpow_le_rpow (norm_nonneg _) (TauCeti.norm_h1DerivL_le u) (by linarith)
  refine (mul_le_mul h1 h2 (Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg (norm_nonneg _) _)).trans_eq ?_
  rcases eq_or_lt_of_le (norm_nonneg u) with hu0 | hupos
  · rw [← hu0, Real.zero_rpow (by linarith), Real.zero_rpow (by linarith), zero_mul,
      Real.zero_rpow (by linarith)]
  · rw [← Real.rpow_add hupos]
    congr 1; ring

private lemma norm_h1ToBCF_le_norm (u : TauCeti.W1p (volume : Measure ℝ) ⊤ 2) :
    ‖h1ToBCF u‖ ≤ ‖u‖ := by
  have hsq : ‖h1ToBCF u‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    calc ‖h1ToBCF u‖ ^ 2
        ≤ ‖TauCeti.h1ValueL u‖ * ‖TauCeti.h1DerivL u‖ := norm_h1ToBCF_sq_le u
      _ ≤ ‖u‖ * ‖u‖ := mul_le_mul (TauCeti.norm_h1ValueL_le u) (TauCeti.norm_h1DerivL_le u)
          (norm_nonneg _) (norm_nonneg _)
      _ = ‖u‖ ^ 2 := (sq ‖u‖).symm
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- Local Lipschitz estimate for `nemytskiiPower` on balls of radius `R` in `H¹(ℝ)`. -/
theorem norm_nemytskiiPower_sub_le {p : ℝ} (hp : 1 < p) {R : ℝ} (hR : 0 ≤ R)
    {u v : TauCeti.W1p (volume : Measure ℝ) ⊤ 2} (hu : ‖u‖ ≤ R) (hv : ‖v‖ ≤ R) :
    ‖nemytskiiPower p hp u - nemytskiiPower p hp v‖ ≤ 2 * p * R ^ (p - 1) * ‖u - v‖ := by
  set L := p * R ^ (p - 1)
  have hL_nn : 0 ≤ L := by positivity
  have hsharp : ‖nemytskiiPower p hp u - nemytskiiPower p hp v‖ ≤
      L * ‖TauCeti.h1ValueL (u - v)‖ := by
    have hsq_lhs : ‖nemytskiiPower p hp u - nemytskiiPower p hp v‖ ^ 2 =
        ∫ x : ℝ, ((nemytskiiPower p hp u - nemytskiiPower p hp v) x) ^ 2 := by
      simpa only [Real.norm_eq_abs, sq_abs] using
        (Lp.integral_norm_sq_eq_norm_sq (nemytskiiPower p hp u - nemytskiiPower p hp v)).symm
    have hsq_rhs : (L * ‖TauCeti.h1ValueL (u - v)‖) ^ 2 =
        ∫ x : ℝ, L ^ 2 * (TauCeti.h1ValueL (u - v) x) ^ 2 := by
      have hnorm : ‖TauCeti.h1ValueL (u - v)‖ ^ 2 =
          ∫ x : ℝ, (TauCeti.h1ValueL (u - v) x) ^ 2 := by
        simpa only [Real.norm_eq_abs, sq_abs] using
          (Lp.integral_norm_sq_eq_norm_sq (TauCeti.h1ValueL (u - v))).symm
      rw [mul_pow, hnorm, ← MeasureTheory.integral_const_mul]
    rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hL_nn (norm_nonneg _)), hsq_lhs, hsq_rhs]
    refine integral_mono_ae
      ((Lp.memLp (nemytskiiPower p hp u - nemytskiiPower p hp v)).integrable_sq)
      (((Lp.memLp (TauCeti.h1ValueL (u - v))).integrable_sq).const_mul (L ^ 2)) ?_
    filter_upwards [Lp.coeFn_sub (nemytskiiPower p hp u) (nemytskiiPower p hp v),
      coeFn_nemytskiiPower_ae p hp u, coeFn_nemytskiiPower_ae p hp v,
      coeFn_h1ToBCF_ae u, coeFn_h1ToBCF_ae v,
      Lp.coeFn_sub (TauCeti.h1ValueL u) (TauCeti.h1ValueL v)]
      with x hsub hnu hnv hbu hbv hsubv
    rw [hsub, Pi.sub_apply, hnu, hnv]
    have hux : |TauCeti.h1ValueL u x| ≤ R := by
      rw [← hbu]
      exact (Real.norm_eq_abs _ ▸ BoundedContinuousFunction.norm_coe_le_norm (h1ToBCF u) x).trans
        ((norm_h1ToBCF_le_norm u).trans hu)
    have hvx : |TauCeti.h1ValueL v x| ≤ R := by
      rw [← hbv]
      exact (Real.norm_eq_abs _ ▸ BoundedContinuousFunction.norm_coe_le_norm (h1ToBCF v) x).trans
        ((norm_h1ToBCF_le_norm v).trans hv)
    have hpt : |(|TauCeti.h1ValueL u x| ^ p - |TauCeti.h1ValueL v x| ^ p)| ≤
        L * |TauCeti.h1ValueL (u - v) x| := by
      rw [map_sub, hsubv, Pi.sub_apply]
      refine (abs_rpow_sub_abs_rpow_le hp.le _ _).trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow (le_max_of_le_left (abs_nonneg _)) (max_le hux hvx) (by linarith))
          (by linarith))
        (abs_nonneg _)
    have hsq := (sq_le_sq₀ (abs_nonneg _) (mul_nonneg hL_nn (abs_nonneg _))).mpr hpt
    simpa only [sq_abs, mul_pow] using hsq
  have h1 : ‖nemytskiiPower p hp u - nemytskiiPower p hp v‖ ≤ p * R ^ (p - 1) * ‖u - v‖ :=
    hsharp.trans (mul_le_mul_of_nonneg_left (TauCeti.norm_h1ValueL_le (u - v)) hL_nn)
  have hnn : 0 ≤ p * R ^ (p - 1) * ‖u - v‖ := by positivity
  linarith

/-- Continuity of `nemytskiiPower p hp : H¹(ℝ) → L²(ℝ)` for every `p > 1`. -/
theorem continuous_nemytskiiPower (p : ℝ) (hp : 1 < p) : Continuous (nemytskiiPower p hp) := by
  rw [Metric.continuous_iff]
  intro u₀ ε hε
  set R : ℝ := ‖u₀‖ + 1
  have hR : 0 ≤ R := by positivity
  set L : ℝ := 2 * p * R ^ (p - 1) + 1
  have hL : 0 < L := by positivity
  refine ⟨min 1 (ε / L), lt_min zero_lt_one (div_pos hε hL), fun u hu ↦ ?_⟩
  rw [dist_eq_norm] at hu ⊢
  have hu1 : ‖u - u₀‖ < 1 := hu.trans_le (min_le_left _ _)
  have huR : ‖u‖ ≤ R := by
    have htri : ‖u‖ ≤ ‖u - u₀‖ + ‖u₀‖ := by
      calc ‖u‖ = ‖(u - u₀) + u₀‖ := by rw [sub_add_cancel]
        _ ≤ ‖u - u₀‖ + ‖u₀‖ := norm_add_le _ _
    exact htri.trans (by dsimp only [R]; linarith only [hu1])
  have hu₀R : ‖u₀‖ ≤ R := by dsimp [R]; linarith
  calc ‖nemytskiiPower p hp u - nemytskiiPower p hp u₀‖
      ≤ 2 * p * R ^ (p - 1) * ‖u - u₀‖ := norm_nemytskiiPower_sub_le hp hR huR hu₀R
    _ ≤ L * ‖u - u₀‖ := mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _)
    _ < L * (ε / L) := mul_lt_mul_of_pos_left (hu.trans_le (min_le_right _ _)) hL
    _ = ε := mul_div_cancel₀ ε hL.ne'

/-! ### 3. Semilinear Mild Solutions and Local Well-Posedness -/

/-- Mild Duhamel solution predicate on `[0, T]` for the semilinear damped wave equation
`u_{tt} - u_{xx} + V(x) u + a(x) u_t = |u|^p` in `WavePhase = H¹(ℝ) × L²(ℝ)`. -/
def IsSemilinearWaveMild (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) (p : ℝ) (hp : 1 < p)
    (U₀ : WavePhase) (T : ℝ) (U : ℝ → WavePhase) : Prop :=
  0 ≤ T ∧ ContinuousOn U (Set.Icc 0 T) ∧
    ∀ t ∈ Set.Icc 0 T,
      U t = (waveSemigroup a V ha hV).duhamel
        (fun s ↦ wavePair 0 (nemytskiiPower p hp (wavePos (U s)))) U₀ t

theorem isSemilinearWaveMild_def (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) (p : ℝ) (hp : 1 < p)
    (U₀ : WavePhase) (T : ℝ) (U : ℝ → WavePhase) :
    IsSemilinearWaveMild a V ha hV p hp U₀ T U =
      (0 ≤ T ∧ ContinuousOn U (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T,
          U t = (waveSemigroup a V ha hV).duhamel
            (fun s ↦ wavePair 0 (nemytskiiPower p hp (wavePos (U s)))) U₀ t) := by
  rw [IsSemilinearWaveMild]

@[simp, grind =]
theorem isSemilinearWaveMild_iff (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) (p : ℝ) (hp : 1 < p)
    (U₀ : WavePhase) (T : ℝ) (U : ℝ → WavePhase) :
    IsSemilinearWaveMild a V ha hV p hp U₀ T U ↔
      0 ≤ T ∧ ContinuousOn U (Set.Icc 0 T) ∧
        ∀ t ∈ Set.Icc 0 T,
          U t = (waveSemigroup a V ha hV).duhamel
            (fun s ↦ wavePair 0 (nemytskiiPower p hp (wavePos (U s)))) U₀ t := Iff.rfl

theorem IsSemilinearWaveMild.nonneg {a V : ℝ → ℝ} {ha : IsBC a} {hV : IsBC V} {p : ℝ} {hp : 1 < p}
    {U₀ : WavePhase} {T : ℝ} {U : ℝ → WavePhase}
    (h : IsSemilinearWaveMild a V ha hV p hp U₀ T U) : 0 ≤ T := h.1

theorem IsSemilinearWaveMild.continuousOn {a V : ℝ → ℝ} {ha : IsBC a} {hV : IsBC V} {p : ℝ}
    {hp : 1 < p} {U₀ : WavePhase} {T : ℝ} {U : ℝ → WavePhase}
    (h : IsSemilinearWaveMild a V ha hV p hp U₀ T U) : ContinuousOn U (Set.Icc 0 T) := h.2.1

theorem IsSemilinearWaveMild.eq_duhamel {a V : ℝ → ℝ} {ha : IsBC a} {hV : IsBC V} {p : ℝ}
    {hp : 1 < p} {U₀ : WavePhase} {T : ℝ} {U : ℝ → WavePhase}
    (h : IsSemilinearWaveMild a V ha hV p hp U₀ T U) {t : ℝ} (ht : t ∈ Set.Icc 0 T) :
    U t = (waveSemigroup a V ha hV).duhamel
      (fun s ↦ wavePair 0 (nemytskiiPower p hp (wavePos (U s)))) U₀ t := h.2.2 t ht

theorem IsSemilinearWaveMild.apply_zero {a V : ℝ → ℝ} {ha : IsBC a} {hV : IsBC V} {p : ℝ}
    {hp : 1 < p} {U₀ : WavePhase} {T : ℝ} {U : ℝ → WavePhase}
    (h : IsSemilinearWaveMild a V ha hV p hp U₀ T U) : U 0 = U₀ := by
  rw [h.eq_duhamel ⟨le_rfl, h.nonneg⟩, (waveSemigroup a V ha hV).duhamel_zero_right]

/-- Global mild Duhamel solution predicate on `[0, ∞)` for the semilinear damped wave equation. -/
def IsGlobalSemilinearWaveMild (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) (p : ℝ) (hp : 1 < p)
    (U₀ : WavePhase) (U : ℝ → WavePhase) : Prop :=
  ContinuousOn U (Set.Ici 0) ∧
    ∀ t : ℝ, 0 ≤ t →
      U t = (waveSemigroup a V ha hV).duhamel
        (fun s ↦ wavePair 0 (nemytskiiPower p hp (wavePos (U s)))) U₀ t

theorem isGlobalSemilinearWaveMild_def (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) (p : ℝ)
    (hp : 1 < p) (U₀ : WavePhase) (U : ℝ → WavePhase) :
    IsGlobalSemilinearWaveMild a V ha hV p hp U₀ U =
      (ContinuousOn U (Set.Ici 0) ∧
        ∀ t : ℝ, 0 ≤ t →
          U t = (waveSemigroup a V ha hV).duhamel
            (fun s ↦ wavePair 0 (nemytskiiPower p hp (wavePos (U s)))) U₀ t) := by
  rw [IsGlobalSemilinearWaveMild]

@[simp, grind =]
theorem isGlobalSemilinearWaveMild_iff (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) (p : ℝ)
    (hp : 1 < p) (U₀ : WavePhase) (U : ℝ → WavePhase) :
    IsGlobalSemilinearWaveMild a V ha hV p hp U₀ U ↔
      ContinuousOn U (Set.Ici 0) ∧
        ∀ t : ℝ, 0 ≤ t →
          U t = (waveSemigroup a V ha hV).duhamel
            (fun s ↦ wavePair 0 (nemytskiiPower p hp (wavePos (U s)))) U₀ t := Iff.rfl

theorem IsGlobalSemilinearWaveMild.isSemilinearWaveMild {a V : ℝ → ℝ} {ha : IsBC a} {hV : IsBC V}
    {p : ℝ} {hp : 1 < p} {U₀ : WavePhase} {U : ℝ → WavePhase}
    (h : IsGlobalSemilinearWaveMild a V ha hV p hp U₀ U) {T : ℝ} (hT : 0 ≤ T) :
    IsSemilinearWaveMild a V ha hV p hp U₀ T U :=
  ⟨hT, h.1.mono Icc_subset_Ici_self, fun _ ht ↦ h.2 _ ht.1⟩

/-- Every global semilinear mild solution is an inhomogeneous mild solution of `waveGenerator` and
hence enjoys `C([0, ∞); H¹(ℝ)) ∩ C¹([0, ∞); L²(ℝ))` regularity with `u_t(t) = v(t)`. -/
theorem IsGlobalSemilinearWaveMild.hasDerivWithinAt_h1ValueL_wavePos {a V : ℝ → ℝ} {ha : IsBC a}
    {hV : IsBC V} {p : ℝ} {hp : 1 < p} {U₀ : WavePhase} {U : ℝ → WavePhase}
    (h : IsGlobalSemilinearWaveMild a V ha hV p hp U₀ U) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s ↦ TauCeti.h1ValueL (wavePos (U s))) (waveVel (U t)) (Set.Ici 0) t := by
  let f : ℝ → Lp ℝ 2 (volume : Measure ℝ) := fun s ↦ nemytskiiPower p hp (wavePos (U s))
  let F : ℝ → WavePhase := fun s ↦ wavePair 0 (f s)
  have hf_cont : ContinuousOn f (Set.Ici 0) :=
    (continuous_nemytskiiPower p hp).comp_continuousOn (wavePos.continuous.comp_continuousOn h.1)
  have hF_cont : ContinuousOn F (Set.Ici 0) :=
    ((WithLp.prodContinuousLinearEquiv 2 ℝ (TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
      (Lp ℝ 2 (volume : Measure ℝ))).symm.continuous.comp_continuousOn
      (continuousOn_const.prodMk hf_cont : ContinuousOn
        (fun s ↦ ((0 : TauCeti.W1p (volume : Measure ℝ) ⊤ 2), f s)) (Set.Ici 0))).congr
      fun _ _ ↦ by dsimp only [F]; rw [wavePair_def]; rfl
  have hm := (waveSemigroup a V ha hV).isInhomogeneousMildSolution_duhamel hF_cont U₀
  rw [waveSemigroup_generator a V ha hV] at hm
  have hmU : TauCeti.Semigroups.IsInhomogeneousMildSolution (waveGenerator a V ha hV) F U₀ U :=
    hm.congr (fun _ _ ↦ rfl) fun s hs ↦ (h.2 s hs).symm
  exact hasDerivWithinAt_h1ValueL_wavePos_of_isInhomogeneousMildSolution a V ha hV hmU ht

private lemma norm_wavePair_zero (v : Lp ℝ 2 (volume : Measure ℝ)) :
    ‖wavePair 0 v‖ = ‖v‖ := by
  have hsq : ‖wavePair 0 v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [norm_sq_wavePair, norm_zero]; ring
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.le |>.antisymm
    ((sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq.ge)

private lemma norm_wavePos_le (U : WavePhase) : ‖wavePos U‖ ≤ ‖U‖ := by
  have hsq : ‖wavePos U‖ ^ 2 ≤ ‖U‖ ^ 2 := by
    conv_rhs => rw [← wavePair_wavePos_waveVel U, norm_sq_wavePair]
    nlinarith [sq_nonneg ‖waveVel U‖]
  exact (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

private lemma continuousOn_wavePair_zero {s : Set ℝ}
    {f : ℝ → Lp ℝ 2 (volume : Measure ℝ)} (hf : ContinuousOn f s) :
    ContinuousOn (fun r ↦ wavePair 0 (f r)) s :=
  ((WithLp.prodContinuousLinearEquiv 2 ℝ (TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (Lp ℝ 2 (volume : Measure ℝ))).symm.continuous.comp_continuousOn
    (continuousOn_const.prodMk hf : ContinuousOn
      (fun r ↦ ((0 : TauCeti.W1p (volume : Measure ℝ) ⊤ 2), f r)) s)).congr
    fun _ _ ↦ by rw [wavePair_def]; rfl

private lemma continuousOn_wavePair_zero_nemytskii {p : ℝ} (hp : 1 < p) {s : Set ℝ}
    {U : ℝ → WavePhase} (hU : ContinuousOn U s) :
    ContinuousOn (fun r ↦ wavePair 0 (nemytskiiPower p hp (wavePos (U r)))) s :=
  continuousOn_wavePair_zero
    ((continuous_nemytskiiPower p hp).comp_continuousOn (wavePos.continuous.comp_continuousOn hU))

/-- **Uniqueness on `[0, T]`**: any two mild Duhamel solutions to the semilinear damped wave
equation with the same initial state `U₀` coincide on `[0, T]`. -/
theorem eqOn_of_isSemilinearWaveMild {a V : ℝ → ℝ} {ha : IsBC a} {hV : IsBC V} {p : ℝ}
    {hp : 1 < p} {U₀ : WavePhase} {T : ℝ} {U₁ U₂ : ℝ → WavePhase}
    (hU₁ : IsSemilinearWaveMild a V ha hV p hp U₀ T U₁)
    (hU₂ : IsSemilinearWaveMild a V ha hV p hp U₀ T U₂) :
    Set.EqOn U₁ U₂ (Set.Icc 0 T) := by
  have hT := hU₁.nonneg
  have hne : (Set.Icc (0 : ℝ) T).Nonempty := ⟨0, ⟨le_rfl, hT⟩⟩
  obtain ⟨R₁, hR₁⟩ := isCompact_Icc.exists_bound_of_continuousOn hU₁.continuousOn
  obtain ⟨R₂, hR₂⟩ := isCompact_Icc.exists_bound_of_continuousOn hU₂.continuousOn
  set R : ℝ := max (max R₁ R₂) 0
  have hR : 0 ≤ R := le_max_right _ _
  have hU₁R : ∀ s ∈ Set.Icc 0 T, ‖U₁ s‖ ≤ R := fun s hs ↦
    (hR₁ s hs).trans ((le_max_left _ _).trans (le_max_left _ _))
  have hU₂R : ∀ s ∈ Set.Icc 0 T, ‖U₂ s‖ ≤ R := fun s hs ↦
    (hR₂ s hs).trans ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨ω, M, hb⟩ := (waveSemigroup a V ha hV).existsGrowthBound
  set M_T : ℝ := M * Real.exp (max ω 0 * T)
  have hMT : 0 ≤ M_T := mul_nonneg (zero_le_one.trans hb.one_le) (Real.exp_nonneg _)
  set L : ℝ := 2 * p * R ^ (p - 1)
  have hL : 0 ≤ L := by positivity
  let d : ℝ → ℝ := fun t ↦ ‖U₁ t - U₂ t‖
  have hd_cont : ContinuousOn d (Set.Icc 0 T) :=
    (hU₁.continuousOn.sub hU₂.continuousOn).norm
  have hd_nn : ∀ t : ℝ, 0 ≤ d t := fun t ↦ norm_nonneg _
  set K : ℝ := M_T * L + 1
  have hK : 0 < K := by positivity
  have hd_bound : ∀ t ∈ Set.Icc 0 T, d t ≤ K * ∫ s in (0 : ℝ)..t, d s := by
    intro t ht
    have heq : U₁ t - U₂ t =
        ∫ s in (0 : ℝ)..t, (waveSemigroup a V ha hV).realOperator (t - s)
          (wavePair 0 (nemytskiiPower p hp (wavePos (U₁ s)) -
            nemytskiiPower p hp (wavePos (U₂ s)))) := by
      rw [hU₁.eq_duhamel ht, hU₂.eq_duhamel ht,
        (waveSemigroup a V ha hV).duhamel_eq_add_intervalIntegral _ U₀ ht.1,
        (waveSemigroup a V ha hV).duhamel_eq_add_intervalIntegral _ U₀ ht.1,
        add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub]
      · refine intervalIntegral.integral_congr fun s _ ↦ ?_
        rw [← map_sub, wavePair_sub, sub_self]
      · exact ((waveSemigroup a V ha hV).continuousOn_realOperator_apply
          (continuousOn_const.sub continuousOn_id)
          ((continuousOn_wavePair_zero_nemytskii hp hU₁.continuousOn).mono
            (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
      · exact ((waveSemigroup a V ha hV).continuousOn_realOperator_apply
          (continuousOn_const.sub continuousOn_id)
          ((continuousOn_wavePair_zero_nemytskii hp hU₂.continuousOn).mono
            (Icc_subset_Icc_right ht.2))).intervalIntegrable_of_Icc ht.1
    have hdiff_cont : ContinuousOn
        (fun s ↦ wavePair 0 (nemytskiiPower p hp (wavePos (U₁ s)) -
          nemytskiiPower p hp (wavePos (U₂ s)))) (Set.Icc 0 T) :=
      continuousOn_wavePair_zero
        (((continuous_nemytskiiPower p hp).comp_continuousOn
          (wavePos.continuous.comp_continuousOn hU₁.continuousOn)).sub
          ((continuous_nemytskiiPower p hp).comp_continuousOn
            (wavePos.continuous.comp_continuousOn hU₂.continuousOn)))
    calc d t
        ≤ ∫ s in (0 : ℝ)..t, ‖(waveSemigroup a V ha hV).realOperator (t - s)
            (wavePair 0 (nemytskiiPower p hp (wavePos (U₁ s)) -
              nemytskiiPower p hp (wavePos (U₂ s))))‖ := by
          dsimp only [d]; rw [heq]; exact intervalIntegral.norm_integral_le_integral_norm ht.1
      _ ≤ ∫ s in (0 : ℝ)..t, (M_T * L) * d s := by
          refine intervalIntegral.integral_mono_on ht.1
            (((waveSemigroup a V ha hV).continuousOn_realOperator_apply
              (continuousOn_const.sub continuousOn_id)
              (hdiff_cont.mono (Icc_subset_Icc_right ht.2))).norm.intervalIntegrable_of_Icc ht.1)
            (((hd_cont.mono (Icc_subset_Icc_right ht.2)).const_mul
              (M_T * L)).intervalIntegrable_of_Icc ht.1)
            fun s hs ↦ ?_
          have hsT : s ∈ Set.Icc 0 T := ⟨hs.1, hs.2.trans ht.2⟩
          have hop : ‖(waveSemigroup a V ha hV).realOperator (t - s)‖ ≤ M_T :=
            hb.norm_le_mul_exp_max_zero_mul_of_le (sub_nonneg.mpr hs.2)
              (by linarith [hs.1, ht.2])
          have hlip : ‖nemytskiiPower p hp (wavePos (U₁ s)) -
              nemytskiiPower p hp (wavePos (U₂ s))‖ ≤ L * d s := by
            refine (norm_nemytskiiPower_sub_le hp hR
              ((norm_wavePos_le (U₁ s)).trans (hU₁R s hsT))
              ((norm_wavePos_le (U₂ s)).trans (hU₂R s hsT))).trans ?_
            rw [← map_sub]
            exact mul_le_mul_of_nonneg_left (norm_wavePos_le (U₁ s - U₂ s)) hL
          calc ‖(waveSemigroup a V ha hV).realOperator (t - s)
                  (wavePair 0 (nemytskiiPower p hp (wavePos (U₁ s)) -
                    nemytskiiPower p hp (wavePos (U₂ s))))‖
              ≤ ‖(waveSemigroup a V ha hV).realOperator (t - s)‖ *
                  ‖wavePair 0 (nemytskiiPower p hp (wavePos (U₁ s)) -
                    nemytskiiPower p hp (wavePos (U₂ s)))‖ :=
                ((waveSemigroup a V ha hV).realOperator (t - s)).le_opNorm _
            _ = ‖(waveSemigroup a V ha hV).realOperator (t - s)‖ *
                  ‖nemytskiiPower p hp (wavePos (U₁ s)) -
                    nemytskiiPower p hp (wavePos (U₂ s))‖ := by rw [norm_wavePair_zero]
            _ ≤ M_T * (L * d s) := mul_le_mul hop hlip (norm_nonneg _) hMT
            _ = (M_T * L) * d s := by ring
      _ = (M_T * L) * ∫ s in (0 : ℝ)..t, d s := intervalIntegral.integral_const_mul _ _
      _ ≤ K * ∫ s in (0 : ℝ)..t, d s := mul_le_mul_of_nonneg_right (by dsimp [K]; linarith)
          (intervalIntegral.integral_nonneg ht.1 fun s _ ↦ hd_nn s)
  let G : ℝ → ℝ := fun t ↦ ∫ s in (0 : ℝ)..t, d s
  let H : ℝ → ℝ := fun t ↦ Real.exp (-K * t) * G t
  have hG_cont : ContinuousOn G (Set.Icc 0 T) :=
    (uIcc_of_le hT).subst (intervalIntegral.continuousOn_primitive_interval' (a := 0)
      (hd_cont.intervalIntegrable_of_Icc hT) (by simp [hT]))
  have hH_anti : AntitoneOn H (Set.Icc 0 T) := by
    refine antitoneOn_of_hasDerivWithinAt_nonpos
      (f' := fun x ↦ -K * Real.exp (-K * x) * G x + Real.exp (-K * x) * d x)
      (convex_Icc 0 T)
      ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hG_cont)
      (fun x hx ↦ ?_) (fun x hx ↦ ?_)
    · rw [interior_Icc] at hx
      have hG_deriv : HasDerivAt G (d x) x := intervalIntegral.integral_hasDerivAt_right
        ((hd_cont.mono (Icc_subset_Icc_right hx.2.le)).intervalIntegrable_of_Icc hx.1.le)
        ((hd_cont.mono Ioo_subset_Icc_self).stronglyMeasurableAtFilter isOpen_Ioo x hx)
        (hd_cont.continuousAt (Icc_mem_nhds hx.1 hx.2))
      have hexp_deriv : HasDerivAt (fun t ↦ Real.exp (-K * t)) (-K * Real.exp (-K * x)) x :=
        (((hasDerivAt_id' x).const_mul (-K)).exp).congr_deriv (by ring)
      exact ((hexp_deriv.mul hG_deriv).hasDerivWithinAt
        (s := interior (Set.Icc 0 T))).congr_deriv (by ring)
    · rw [interior_Icc] at hx
      nlinarith [hd_bound x ⟨hx.1.le, hx.2.le⟩, (Real.exp_pos (-K * x)).le]
  intro t ht
  have hGt_le : G t ≤ 0 := by
    by_contra hgt; push Not at hgt
    have hHt_le : H t ≤ H 0 := hH_anti ⟨le_rfl, hT⟩ ht ht.1
    have hH0 : H 0 = 0 := by simp [H, G]
    have hpos : 0 < H t := mul_pos (Real.exp_pos _) hgt
    linarith
  have hdt0 : d t = 0 :=
    le_antisymm ((hd_bound t ht).trans (mul_nonpos_of_nonneg_of_nonpos hK.le hGt_le)) (hd_nn t)
  exact sub_eq_zero.mp (norm_eq_zero.mp hdt0)

/-- Global uniqueness of semilinear mild solutions on `[0, ∞)` sharing the same initial data. -/
theorem eqOn_of_isGlobalSemilinearWaveMild {a V : ℝ → ℝ} {ha : IsBC a} {hV : IsBC V} {p : ℝ}
    {hp : 1 < p} {U₀ : WavePhase} {U₁ U₂ : ℝ → WavePhase}
    (hU₁ : IsGlobalSemilinearWaveMild a V ha hV p hp U₀ U₁)
    (hU₂ : IsGlobalSemilinearWaveMild a V ha hV p hp U₀ U₂) :
    Set.EqOn U₁ U₂ (Set.Ici 0) := fun _ ht ↦
  eqOn_of_isSemilinearWaveMild (hU₁.isSemilinearWaveMild ht) (hU₂.isSemilinearWaveMild ht)
    ⟨ht, le_rfl⟩

private def localClamp {τ : ℝ} (hτ : 0 ≤ τ) (s : ℝ) : Set.Icc (0 : ℝ) τ :=
  ⟨max 0 (min s τ), ⟨le_max_left _ _, max_le hτ (min_le_right _ _)⟩⟩

private lemma continuous_localClamp {τ : ℝ} (hτ : 0 ≤ τ) : Continuous (localClamp hτ) :=
  (continuous_const.max (continuous_id.min continuous_const)).subtype_mk _

private lemma localClamp_eq {τ : ℝ} (hτ : 0 ≤ τ) {s : ℝ} (hs : s ∈ Set.Icc 0 τ) :
    (localClamp hτ s : ℝ) = s := by
  dsimp only [localClamp]
  rw [min_eq_left hs.2, max_eq_right hs.1]

private def localExtF (p : ℝ) (hp : 1 < p) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : C(Set.Icc (0 : ℝ) τ, WavePhase)) (s : ℝ) : WavePhase :=
  wavePair 0 (nemytskiiPower p hp (wavePos (f (localClamp hτ s))))

private lemma localExtF_def (p : ℝ) (hp : 1 < p) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : C(Set.Icc (0 : ℝ) τ, WavePhase)) (s : ℝ) :
    localExtF p hp hτ f s = wavePair 0 (nemytskiiPower p hp (wavePos (f (localClamp hτ s)))) :=
  rfl

private lemma continuous_localExtF (p : ℝ) (hp : 1 < p) {τ : ℝ} (hτ : 0 ≤ τ)
    (f : C(Set.Icc (0 : ℝ) τ, WavePhase)) : Continuous (localExtF p hp hτ f) := by
  have hcont : Continuous (fun s ↦ nemytskiiPower p hp (wavePos (f (localClamp hτ s)))) :=
    (continuous_nemytskiiPower p hp).comp
      (wavePos.continuous.comp (f.continuous.comp (continuous_localClamp hτ)))
  exact ((WithLp.prodContinuousLinearEquiv 2 ℝ (TauCeti.W1p (volume : Measure ℝ) ⊤ 2)
    (Lp ℝ 2 (volume : Measure ℝ))).symm.continuous.comp
    (continuous_const.prodMk hcont : Continuous
      (fun s ↦ ((0 : TauCeti.W1p (volume : Measure ℝ) ⊤ 2),
        nemytskiiPower p hp (wavePos (f (localClamp hτ s))))))).congr
    fun _ ↦ by rw [localExtF_def, wavePair_def]; rfl

private lemma localExtF_sub (p : ℝ) (hp : 1 < p) {τ : ℝ} (hτ : 0 ≤ τ)
    (f g : C(Set.Icc (0 : ℝ) τ, WavePhase)) (s : ℝ) :
    localExtF p hp hτ f s - localExtF p hp hτ g s =
      wavePair 0 (nemytskiiPower p hp (wavePos (f (localClamp hτ s))) -
        nemytskiiPower p hp (wavePos (g (localClamp hτ s)))) := by
  apply wavePhase_ext
  · simp only [localExtF_def, wavePos.map_sub, wavePos_wavePair, sub_self]
  · simp only [localExtF_def, waveVel.map_sub, waveVel_wavePair]

private def localPhi (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) (p : ℝ) (hp : 1 < p)
    (U₀ : WavePhase) {τ : ℝ} (hτ : 0 ≤ τ) (f : C(Set.Icc (0 : ℝ) τ, WavePhase)) :
    C(Set.Icc (0 : ℝ) τ, WavePhase) :=
  ⟨fun t : Set.Icc (0 : ℝ) τ ↦ (waveSemigroup a V ha hV).duhamel (localExtF p hp hτ f) U₀ t.1,
    ((waveSemigroup a V ha hV).continuousOn_duhamel
      (continuous_localExtF p hp hτ f).continuousOn U₀).comp_continuous
      continuous_subtype_val fun t ↦ t.2.1⟩

private lemma localPhi_apply (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) (p : ℝ) (hp : 1 < p)
    (U₀ : WavePhase) {τ : ℝ} (hτ : 0 ≤ τ) (f : C(Set.Icc (0 : ℝ) τ, WavePhase))
    (t : Set.Icc (0 : ℝ) τ) :
    localPhi a V ha hV p hp U₀ hτ f t =
      (waveSemigroup a V ha hV).duhamel (localExtF p hp hτ f) U₀ t.1 := rfl

private lemma localPhi_mapsTo (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V) {p : ℝ} (hp : 1 < p)
    {ω M : ℝ} (hb : (waveSemigroup a V ha hV).HasGrowthBound ω M)
    {M₀ R₀ R τ : ℝ} (hM₀ : M₀ = M * Real.exp (max ω 0 * 1)) (hM₀_pos : 0 < M₀)
    (hR : R = 2 * (M₀ * R₀ + 1)) (hR_pos : 0 < R) (hτ_pos : 0 < τ) (hτ_one : τ ≤ 1)
    (hτ_ball : τ * (M₀ * R ^ p) ≤ R / 2) {U₀ : WavePhase} (hU₀ : ‖U₀‖ ≤ R₀) :
    MapsTo (localPhi a V ha hV p hp U₀ hτ_pos.le)
      (Metric.closedBall (0 : C(Set.Icc (0 : ℝ) τ, WavePhase)) R)
      (Metric.closedBall (0 : C(Set.Icc (0 : ℝ) τ, WavePhase)) R) := by
  have : CompactSpace (Set.Icc (0 : ℝ) τ) := isCompact_iff_compactSpace.mp isCompact_Icc
  intro f hf
  rw [Metric.mem_closedBall, dist_zero_right] at hf ⊢
  refine (ContinuousMap.norm_le _ hR_pos.le).mpr fun t ↦ ?_
  have ht0 : 0 ≤ t.1 := t.2.1
  have ht1 : t.1 ≤ 1 := t.2.2.trans hτ_one
  have hdu := (waveSemigroup a V ha hV).duhamel_eq_add_intervalIntegral
    (localExtF p hp hτ_pos.le f) U₀ ht0
  have h1 : ‖(waveSemigroup a V ha hV).realOperator t.1 U₀‖ ≤ M₀ * R₀ := by
    refine (((waveSemigroup a V ha hV).realOperator t.1).le_opNorm U₀).trans ?_
    refine mul_le_mul ?_ hU₀ (norm_nonneg _) hM₀_pos.le
    rw [hM₀]
    exact hb.norm_le_mul_exp_max_zero_mul_of_le ht0 ht1
  have hint_norm : ‖∫ s in (0 : ℝ)..t.1,
      (waveSemigroup a V ha hV).realOperator (t.1 - s) (localExtF p hp hτ_pos.le f s)‖ ≤
      t.1 * (M₀ * R ^ p) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t.1)
      (C := M₀ * R ^ p) fun s hs ↦ ?_).trans ?_
    · rw [uIoc_of_le ht0] at hs
      have hop : ‖(waveSemigroup a V ha hV).realOperator (t.1 - s)‖ ≤ M₀ := by
        rw [hM₀]
        exact hb.norm_le_mul_exp_max_zero_mul_of_le (sub_nonneg.mpr hs.2)
          (by linarith [hs.1, ht1])
      have hfs : ‖localExtF p hp hτ_pos.le f s‖ ≤ R ^ p := by
        rw [localExtF_def, norm_wavePair_zero]
        exact (norm_nemytskiiPower_le hp _).trans (Real.rpow_le_rpow (norm_nonneg _)
          ((norm_wavePos_le _).trans ((f.norm_coe_le_norm (localClamp hτ_pos.le s)).trans hf))
          (by linarith))
      exact (((waveSemigroup a V ha hV).realOperator (t.1 - s)).le_opNorm
        (localExtF p hp hτ_pos.le f s)).trans
        (mul_le_mul hop hfs (norm_nonneg _) hM₀_pos.le)
    · rw [sub_zero, abs_of_nonneg ht0, mul_comm]
  have h2 : t.1 * (M₀ * R ^ p) ≤ R / 2 :=
    (mul_le_mul_of_nonneg_right t.2.2 (by positivity)).trans hτ_ball
  rw [localPhi_apply, hdu]
  have hMR₀ : M₀ * R₀ ≤ R / 2 := by rw [hR]; linarith
  linarith [norm_add_le ((waveSemigroup a V ha hV).realOperator t.1 U₀)
    (∫ s in (0 : ℝ)..t.1,
      (waveSemigroup a V ha hV).realOperator (t.1 - s) (localExtF p hp hτ_pos.le f s))]

private lemma localPhi_contractingWith (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    {p : ℝ} (hp : 1 < p) {ω M : ℝ} (hb : (waveSemigroup a V ha hV).HasGrowthBound ω M)
    {M₀ R L τ : ℝ} (hM₀ : M₀ = M * Real.exp (max ω 0 * 1)) (hM₀_pos : 0 < M₀)
    (hR_pos : 0 < R) (hL : L = 2 * p * R ^ (p - 1)) (hL_nn : 0 ≤ L) (hτ_pos : 0 < τ)
    (hτ_one : τ ≤ 1) (hτ_contr : τ * (M₀ * L) ≤ 1 / 2) (U₀ : WavePhase)
    (hmaps : MapsTo (localPhi a V ha hV p hp U₀ hτ_pos.le)
      (Metric.closedBall (0 : C(Set.Icc (0 : ℝ) τ, WavePhase)) R)
      (Metric.closedBall (0 : C(Set.Icc (0 : ℝ) τ, WavePhase)) R)) :
    ContractingWith (2⁻¹ : ℝ≥0)
      (hmaps.restrict (localPhi a V ha hV p hp U₀ hτ_pos.le)
        (Metric.closedBall (0 : C(Set.Icc (0 : ℝ) τ, WavePhase)) R)
        (Metric.closedBall (0 : C(Set.Icc (0 : ℝ) τ, WavePhase)) R)) := by
  have : CompactSpace (Set.Icc (0 : ℝ) τ) := isCompact_iff_compactSpace.mp isCompact_Icc
  refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun ⟨f, hf⟩ ⟨g, hg⟩ ↦ ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right] at hf hg
  change dist (localPhi a V ha hV p hp U₀ hτ_pos.le f)
      (localPhi a V ha hV p hp U₀ hτ_pos.le g) ≤ (2⁻¹ : ℝ≥0) * dist f g
  refine (ContinuousMap.dist_le (by positivity)).mpr fun t ↦ ?_
  have ht0 : 0 ≤ t.1 := t.2.1
  have ht1 : t.1 ≤ 1 := t.2.2.trans hτ_one
  have heq : (localPhi a V ha hV p hp U₀ hτ_pos.le f) t -
      (localPhi a V ha hV p hp U₀ hτ_pos.le g) t =
      ∫ s in (0 : ℝ)..t.1, (waveSemigroup a V ha hV).realOperator (t.1 - s)
        (wavePair 0 (nemytskiiPower p hp (wavePos (f (localClamp hτ_pos.le s))) -
          nemytskiiPower p hp (wavePos (g (localClamp hτ_pos.le s))))) := by
    rw [localPhi_apply, localPhi_apply,
      (waveSemigroup a V ha hV).duhamel_eq_add_intervalIntegral
        (localExtF p hp hτ_pos.le f) U₀ ht0,
      (waveSemigroup a V ha hV).duhamel_eq_add_intervalIntegral
        (localExtF p hp hτ_pos.le g) U₀ ht0,
      add_sub_add_left_eq_sub, ← intervalIntegral.integral_sub]
    · refine intervalIntegral.integral_congr fun s _ ↦ ?_
      rw [← map_sub, localExtF_sub]
    · exact ((waveSemigroup a V ha hV).continuousOn_realOperator_apply
        (continuousOn_const.sub continuousOn_id)
        (continuous_localExtF p hp hτ_pos.le f).continuousOn).intervalIntegrable
    · exact ((waveSemigroup a V ha hV).continuousOn_realOperator_apply
        (continuousOn_const.sub continuousOn_id)
        (continuous_localExtF p hp hτ_pos.le g).continuousOn).intervalIntegrable
  rw [dist_eq_norm, heq]
  have hbound : ‖∫ s in (0 : ℝ)..t.1, (waveSemigroup a V ha hV).realOperator (t.1 - s)
      (wavePair 0 (nemytskiiPower p hp (wavePos (f (localClamp hτ_pos.le s))) -
        nemytskiiPower p hp (wavePos (g (localClamp hτ_pos.le s)))))‖ ≤
      t.1 * (M₀ * L * dist f g) := by
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := t.1)
      (C := M₀ * L * dist f g) fun s hs ↦ ?_).trans ?_
    · rw [uIoc_of_le ht0] at hs
      have hop : ‖(waveSemigroup a V ha hV).realOperator (t.1 - s)‖ ≤ M₀ := by
        rw [hM₀]
        exact hb.norm_le_mul_exp_max_zero_mul_of_le (sub_nonneg.mpr hs.2)
          (by linarith [hs.1, ht1])
      have hlip : ‖nemytskiiPower p hp (wavePos (f (localClamp hτ_pos.le s))) -
          nemytskiiPower p hp (wavePos (g (localClamp hτ_pos.le s)))‖ ≤ L * dist f g := by
        have hf_norm : ‖wavePos (f (localClamp hτ_pos.le s))‖ ≤ R :=
          (norm_wavePos_le (f (localClamp hτ_pos.le s))).trans
            ((f.norm_coe_le_norm (localClamp hτ_pos.le s)).trans hf)
        have hg_norm : ‖wavePos (g (localClamp hτ_pos.le s))‖ ≤ R :=
          (norm_wavePos_le (g (localClamp hτ_pos.le s))).trans
            ((g.norm_coe_le_norm (localClamp hτ_pos.le s)).trans hg)
        have hnp := norm_nemytskiiPower_sub_le hp hR_pos.le hf_norm hg_norm
        rw [← hL, ← map_sub] at hnp
        have hdist : ‖f (localClamp hτ_pos.le s) - g (localClamp hτ_pos.le s)‖ ≤ dist f g := by
          rw [dist_eq_norm, ← ContinuousMap.sub_apply]
          exact (f - g).norm_coe_le_norm (localClamp hτ_pos.le s)
        exact hnp.trans (mul_le_mul_of_nonneg_left
          ((norm_wavePos_le (f (localClamp hτ_pos.le s) - g (localClamp hτ_pos.le s))).trans
            hdist) hL_nn)
      have hop_norm : ‖(waveSemigroup a V ha hV).realOperator (t.1 - s)
          (wavePair 0 (nemytskiiPower p hp (wavePos (f (localClamp hτ_pos.le s))) -
            nemytskiiPower p hp (wavePos (g (localClamp hτ_pos.le s)))))‖ ≤
          ‖(waveSemigroup a V ha hV).realOperator (t.1 - s)‖ *
            ‖nemytskiiPower p hp (wavePos (f (localClamp hτ_pos.le s))) -
              nemytskiiPower p hp (wavePos (g (localClamp hτ_pos.le s)))‖ := by
        have hle := ((waveSemigroup a V ha hV).realOperator (t.1 - s)).le_opNorm
          (wavePair 0 (nemytskiiPower p hp (wavePos (f (localClamp hτ_pos.le s))) -
            nemytskiiPower p hp (wavePos (g (localClamp hτ_pos.le s)))))
        have hnv := norm_wavePair_zero
          (nemytskiiPower p hp (wavePos (f (localClamp hτ_pos.le s))) -
            nemytskiiPower p hp (wavePos (g (localClamp hτ_pos.le s))))
        exact hle.trans_eq (congrArg (‖(waveSemigroup a V ha hV).realOperator (t.1 - s)‖ * ·) hnv)
      exact hop_norm.trans ((mul_le_mul hop hlip (norm_nonneg _) hM₀_pos.le).trans_eq (by ring))
    · rw [sub_zero, abs_of_nonneg ht0, mul_comm]
  refine hbound.trans ?_
  have hmul : t.1 * (M₀ * L) ≤ 2⁻¹ :=
    (mul_le_mul_of_nonneg_right t.2.2 (mul_nonneg hM₀_pos.le hL_nn)).trans
      (by simpa only [one_div] using hτ_contr)
  calc t.1 * (M₀ * L * dist f g)
      = (t.1 * (M₀ * L)) * dist f g := by ring
    _ ≤ (2⁻¹ : ℝ) * dist f g := mul_le_mul_of_nonneg_right hmul dist_nonneg

/-- **Local well-posedness (existence)**: for every `R₀ ≥ 0`, there exists `τ > 0` such that
every initial state `U₀` with `‖U₀‖ ≤ R₀` admits a mild Duhamel solution on `[0, τ]`. -/
theorem exists_local_isSemilinearWaveMild (a V : ℝ → ℝ) (ha : IsBC a) (hV : IsBC V)
    {p : ℝ} (hp : 1 < p) {R₀ : ℝ} (hR₀ : 0 ≤ R₀) :
    ∃ τ : ℝ, 0 < τ ∧ ∀ U₀ : WavePhase, ‖U₀‖ ≤ R₀ →
      ∃ U : ℝ → WavePhase, IsSemilinearWaveMild a V ha hV p hp U₀ τ U := by
  obtain ⟨ω, M, hb⟩ := (waveSemigroup a V ha hV).existsGrowthBound
  set M₀ : ℝ := M * Real.exp (max ω 0 * 1)
  have hM₀_one : 1 ≤ M₀ :=
    one_mul (1 : ℝ) ▸ mul_le_mul hb.one_le (Real.one_le_exp (by positivity)) zero_le_one
      (zero_le_one.trans hb.one_le)
  have hM₀_pos : 0 < M₀ := by linarith
  set R : ℝ := 2 * (M₀ * R₀ + 1)
  have hR_pos : 0 < R := by positivity
  set L : ℝ := 2 * p * R ^ (p - 1)
  have hL_nn : 0 ≤ L := by positivity
  set τ : ℝ := min 1 (min (R / (2 * M₀ * R ^ p + 1)) (1 / (2 * M₀ * L + 1)))
  have hτ_pos : 0 < τ := lt_min zero_lt_one (lt_min (by positivity) (by positivity))
  have hτ_one : τ ≤ 1 := min_le_left _ _
  have hτ_ball : τ * (M₀ * R ^ p) ≤ R / 2 := by
    have h1 : τ ≤ R / (2 * M₀ * R ^ p + 1) := (min_le_right _ _).trans (min_le_left _ _)
    have h2 : τ * (2 * M₀ * R ^ p + 1) ≤ R := (le_div_iff₀ (by positivity)).mp h1
    nlinarith [mul_nonneg hτ_pos.le (by positivity : 0 ≤ M₀ * R ^ p)]
  have hτ_contr : τ * (M₀ * L) ≤ 1 / 2 := by
    have h1 : τ ≤ 1 / (2 * M₀ * L + 1) := (min_le_right _ _).trans (min_le_right _ _)
    have h2 : τ * (2 * M₀ * L + 1) ≤ 1 := (le_div_iff₀ (by positivity)).mp h1
    nlinarith [mul_nonneg hτ_pos.le (mul_nonneg hM₀_pos.le hL_nn)]
  refine ⟨τ, hτ_pos, fun U₀ hU₀ ↦ ?_⟩
  have : CompactSpace (Set.Icc (0 : ℝ) τ) := isCompact_iff_compactSpace.mp isCompact_Icc
  let Φ := localPhi a V ha hV p hp U₀ hτ_pos.le
  let B : Set C(Set.Icc (0 : ℝ) τ, WavePhase) := Metric.closedBall 0 R
  have hB_maps : MapsTo Φ B B :=
    localPhi_mapsTo a V ha hV hp hb rfl hM₀_pos rfl hR_pos hτ_pos hτ_one hτ_ball hU₀
  have hB_contr : ContractingWith (2⁻¹ : ℝ≥0) (hB_maps.restrict Φ B B) :=
    localPhi_contractingWith a V ha hV hp hb rfl hM₀_pos hR_pos rfl hL_nn hτ_pos hτ_one hτ_contr
      U₀ hB_maps
  obtain ⟨f_star, _, hfixed, _⟩ := ContractingWith.exists_fixedPoint'
    Metric.isClosed_closedBall.isComplete hB_maps hB_contr
    (Metric.mem_closedBall_self hR_pos.le) (edist_ne_top 0 (Φ 0))
  have hfixed' : Φ f_star = f_star := hfixed.eq
  let U : ℝ → WavePhase := fun t ↦ f_star (localClamp hτ_pos.le t)
  refine ⟨U, hτ_pos.le, f_star.continuous.comp (continuous_localClamp hτ_pos.le) |>.continuousOn,
    fun t ht ↦ ?_⟩
  have hUt : U t = (Φ f_star) ⟨t, ht⟩ := by
    dsimp only [U]
    rw [hfixed']
    congr 1; exact Subtype.ext (localClamp_eq hτ_pos.le ht)
  rw [hUt, localPhi_apply]; rfl

/-- **Concatenation of mild solutions**: gluing a mild solution `U₁` on `[0, T₁]` with a mild
solution `U₂` on `[0, T₂]` started from `U₁ T₁` produces a mild solution on `[0, T₁ + T₂]`. -/
theorem IsSemilinearWaveMild.concat {a V : ℝ → ℝ} {ha : IsBC a} {hV : IsBC V} {p : ℝ}
    {hp : 1 < p} {U₀ : WavePhase} {T₁ T₂ : ℝ} {U₁ U₂ : ℝ → WavePhase}
    (hU₁ : IsSemilinearWaveMild a V ha hV p hp U₀ T₁ U₁)
    (hU₂ : IsSemilinearWaveMild a V ha hV p hp (U₁ T₁) T₂ U₂) :
    IsSemilinearWaveMild a V ha hV p hp U₀ (T₁ + T₂)
      (fun t ↦ if t ≤ T₁ then U₁ t else U₂ (t - T₁)) := by
  have hT₁ := hU₁.nonneg
  have hT₂ := hU₂.nonneg
  have hT : 0 ≤ T₁ + T₂ := add_nonneg hT₁ hT₂
  let U : ℝ → WavePhase := fun t ↦ if t ≤ T₁ then U₁ t else U₂ (t - T₁)
  have hU_left : Set.EqOn U U₁ (Set.Icc 0 T₁) := fun t ht ↦ by simp [U, ht.2]
  have hU_right : Set.EqOn U (fun t ↦ U₂ (t - T₁)) (Set.Icc T₁ (T₁ + T₂)) := fun t ht ↦ by
    dsimp only [U]
    split_ifs with hle
    · rw [le_antisymm hle ht.1, sub_self, hU₂.apply_zero]
    · rfl
  have hU_cont : ContinuousOn U (Set.Icc 0 (T₁ + T₂)) := by
    have hunion : Set.Icc 0 (T₁ + T₂) = Set.Icc 0 T₁ ∪ Set.Icc T₁ (T₁ + T₂) :=
      (Set.Icc_union_Icc_eq_Icc hT₁ (by linarith)).symm
    rw [hunion]
    exact (hU₁.continuousOn.congr hU_left).union_of_isClosed
      ((hU₂.continuousOn.comp (continuousOn_id.sub continuousOn_const)
        fun (t : ℝ) (ht : t ∈ Set.Icc T₁ (T₁ + T₂)) ↦
          ⟨sub_nonneg.mpr ht.1, by dsimp only [Pi.sub_apply, id_eq]; linarith [ht.2]⟩).congr
        hU_right)
      isClosed_Icc isClosed_Icc
  let q : ℝ → ℝ := fun s ↦ max 0 (min s (T₁ + T₂))
  have hq_cont : Continuous q := continuous_const.max (continuous_id.min continuous_const)
  have hq_mem : ∀ s : ℝ, q s ∈ Set.Icc 0 (T₁ + T₂) := fun s ↦
    ⟨le_max_left _ _, max_le hT (min_le_right _ _)⟩
  have hq_eq : ∀ s ∈ Set.Icc 0 (T₁ + T₂), q s = s := fun s hs ↦ by
    dsimp only [q]; rw [min_eq_left hs.2, max_eq_right hs.1]
  let F : ℝ → WavePhase := fun s ↦ wavePair 0 (nemytskiiPower p hp (wavePos (U (q s))))
  have hF_cont : ContinuousOn F (Set.Ici 0) :=
    (continuousOn_wavePair_zero_nemytskii hp (hU_cont.comp hq_cont.continuousOn
      fun s _ ↦ hq_mem s)).mono (Set.subset_univ _)
  refine ⟨hT, hU_cont, fun t ht ↦ ?_⟩
  change U t = (waveSemigroup a V ha hV).duhamel
    (fun s ↦ wavePair 0 (nemytskiiPower p hp (wavePos (U s)))) U₀ t
  have hdu_t : (waveSemigroup a V ha hV).duhamel
      (fun s ↦ wavePair 0 (nemytskiiPower p hp (wavePos (U s)))) U₀ t =
      (waveSemigroup a V ha hV).duhamel F U₀ t := by
    rw [(waveSemigroup a V ha hV).duhamel_eq_add_intervalIntegral _ U₀ ht.1,
      (waveSemigroup a V ha hV).duhamel_eq_add_intervalIntegral F U₀ ht.1]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    dsimp only [F]; rw [hq_eq s ⟨hs.1, hs.2.trans ht.2⟩]
  rw [hdu_t]
  rcases le_or_gt t T₁ with hle | hgt
  · rw [hU_left ⟨ht.1, hle⟩, hU₁.eq_duhamel ⟨ht.1, hle⟩,
      (waveSemigroup a V ha hV).duhamel_eq_add_intervalIntegral _ U₀ ht.1,
      (waveSemigroup a V ha hV).duhamel_eq_add_intervalIntegral F U₀ ht.1]
    congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le ht.1] at hs
    dsimp only [F]
    rw [hq_eq s ⟨hs.1, (hs.2.trans hle).trans (by linarith)⟩, hU_left ⟨hs.1, hs.2.trans hle⟩]
  · set h := t - T₁
    have hh_pos : 0 < h := sub_pos.mpr hgt
    have hh_le : h ≤ T₂ := by dsimp [h]; linarith [ht.2]
    have ht_eq : t = T₁ + h := by dsimp [h]; ring
    have hT₁_eq : (waveSemigroup a V ha hV).duhamel F U₀ T₁ = U₁ T₁ := by
      rw [hU₁.eq_duhamel ⟨hT₁, le_rfl⟩,
        (waveSemigroup a V ha hV).duhamel_eq_add_intervalIntegral F U₀ hT₁,
        (waveSemigroup a V ha hV).duhamel_eq_add_intervalIntegral
          (fun s ↦ wavePair 0 (nemytskiiPower p hp (wavePos (U₁ s)))) U₀ hT₁]
      congr 1; refine intervalIntegral.integral_congr fun s hs ↦ ?_
      rw [uIcc_of_le hT₁] at hs
      dsimp only [F]
      rw [hq_eq s ⟨hs.1, hs.2.trans (by linarith)⟩, hU_left hs]
    rw [ht_eq, hU_right ⟨by linarith, by linarith [ht.2]⟩]
    dsimp only
    rw [add_sub_cancel_left, hU₂.eq_duhamel ⟨hh_pos.le, hh_le⟩,
      (waveSemigroup a V ha hV).duhamel_add_eq_duhamel_shift hF_cont U₀ hT₁ hh_pos.le,
      hT₁_eq,
      (waveSemigroup a V ha hV).duhamel_eq_add_intervalIntegral
        (fun r ↦ F (T₁ + r)) (U₁ T₁) hh_pos.le,
      (waveSemigroup a V ha hV).duhamel_eq_add_intervalIntegral
        (fun s ↦ wavePair 0 (nemytskiiPower p hp (wavePos (U₂ s)))) (U₁ T₁) hh_pos.le]
    congr 1; refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hh_pos.le] at hr
    dsimp only [F]
    have hTr_mem : T₁ + r ∈ Set.Icc 0 (T₁ + T₂) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
    rw [hq_eq (T₁ + r) hTr_mem, hU_right ⟨by linarith [hr.1], by linarith [hr.2]⟩]
    dsimp only
    rw [add_sub_cancel_left]

/-! ### 4. Finite Speed of Propagation for Semilinear Mild Solutions -/

/-- **Finite speed of propagation for semilinear mild solutions**: if initial data `(u₀, u₁)` is
supported in `[-R, R]`, then every mild solution `U` on `[0, T]` satisfies
`supp u(s, ·) ∪ supp u_t(s, ·) ⊆ [-(R + s), R + s]` for all `s ∈ [0, T]`. -/
theorem isCompactlySupportedData_of_isSemilinearWaveMild {a V : ℝ → ℝ} {ha : IsBC a}
    {hV : IsBC V} {p : ℝ} {hp : 1 < p} {R T : ℝ} {U₀ : WavePhase} {U : ℝ → WavePhase}
    (hU : IsSemilinearWaveMild a V ha hV p hp U₀ T U)
    (hU₀ : IsCompactlySupportedData R (wavePos U₀) (waveVel U₀)) :
    ∀ s ∈ Set.Icc 0 T, IsCompactlySupportedData (R + s) (wavePos (U s)) (waveVel (U s)) := by
  have hT := hU.nonneg
  have hne : (Set.Icc (0 : ℝ) T).Nonempty := ⟨0, ⟨le_rfl, hT⟩⟩
  obtain ⟨M₀, hM₀⟩ := isCompact_Icc.exists_bound_of_continuousOn hU.continuousOn
  set M_U : ℝ := max M₀ 0
  have hMU_nn : 0 ≤ M_U := le_max_right _ _
  set C_N : ℝ := M_U ^ (p - 1)
  have hCN_nn : 0 ≤ C_N := Real.rpow_nonneg hMU_nn _
  have hN_cont : ContinuousOn (fun s ↦ nemytskiiPower p hp (wavePos (U s))) (Set.Icc 0 T) :=
    (continuous_nemytskiiPower p hp).comp_continuousOn
      (wavePos.continuous.comp_continuousOn hU.continuousOn)
  refine isCompactlySupportedData_duhamel_of_tail_bound a V ha hV hT hN_cont hU₀ hU.continuousOn
    (fun t ht ↦ hU.eq_duhamel ht) ⟨C_N, hCN_nn, fun s hs ↦ ?_⟩
  set L_s := indicatorL2CLM {x : ℝ | R + s < |x|} (measurableSet_abs_gt (R + s))
  set w := wavePos (U s)
  have hwM : ‖w‖ ≤ M_U :=
    (norm_wavePos_le (U s)).trans ((hM₀ s hs).trans (le_max_left _ _))
  rw [← sq_le_sq₀ (norm_nonneg _) (mul_nonneg hCN_nn (norm_nonneg _)),
    norm_indicatorL2CLM_sq_eq, mul_pow, norm_indicatorL2CLM_sq_eq, ← integral_const_mul]
  refine setIntegral_mono_ae_restrict (Lp.memLp _).integrable_sq.integrableOn
    ((Lp.memLp _).integrable_sq.const_mul (C_N ^ 2)).integrableOn ?_
  filter_upwards [ae_restrict_of_ae (coeFn_nemytskiiPower_ae p hp w),
    ae_restrict_of_ae (coeFn_h1ToBCF_ae w)] with x hnx hbx
  rw [hnx]
  have hwx : |TauCeti.h1ValueL w x| ≤ M_U := by
    rw [← hbx]
    exact (Real.norm_eq_abs _ ▸ BoundedContinuousFunction.norm_coe_le_norm (h1ToBCF w) x).trans
      ((norm_h1ToBCF_le_norm w).trans hwM)
  have hpt : |TauCeti.h1ValueL w x| ^ p ≤ C_N * |TauCeti.h1ValueL w x| := by
    rcases eq_or_lt_of_le (abs_nonneg (TauCeti.h1ValueL w x)) with hy0 | hypos
    · rw [← hy0, Real.zero_rpow (by linarith), mul_zero]
    · calc |TauCeti.h1ValueL w x| ^ p
          = |TauCeti.h1ValueL w x| ^ ((p - 1) + 1) := by congr 1; ring
        _ = |TauCeti.h1ValueL w x| ^ (p - 1) * |TauCeti.h1ValueL w x| ^ (1 : ℝ) :=
            Real.rpow_add hypos _ _
        _ = |TauCeti.h1ValueL w x| ^ (p - 1) * |TauCeti.h1ValueL w x| := by
            rw [Real.rpow_one]
        _ ≤ C_N * |TauCeti.h1ValueL w x| :=
            mul_le_mul_of_nonneg_right
              (Real.rpow_le_rpow (abs_nonneg _) hwx (by linarith)) (abs_nonneg _)
  have hsq := (sq_le_sq₀ (Real.rpow_nonneg (abs_nonneg _) _)
    (mul_nonneg hCN_nn (abs_nonneg _))).mpr hpt
  simpa only [sq_abs, mul_pow] using hsq

/-- Global finite speed of propagation for semilinear mild solutions on `[0, ∞)`. -/
theorem isCompactlySupportedData_of_isGlobalSemilinearWaveMild {a V : ℝ → ℝ} {ha : IsBC a}
    {hV : IsBC V} {p : ℝ} {hp : 1 < p} {R : ℝ} {U₀ : WavePhase} {U : ℝ → WavePhase}
    (hU : IsGlobalSemilinearWaveMild a V ha hV p hp U₀ U)
    (hU₀ : IsCompactlySupportedData R (wavePos U₀) (waveVel U₀)) {s : ℝ} (hs : 0 ≤ s) :
    IsCompactlySupportedData (R + s) (wavePos (U s)) (waveVel (U s)) :=
  isCompactlySupportedData_of_isSemilinearWaveMild (hU.isSemilinearWaveMild hs) hU₀ s
    ⟨hs, le_rfl⟩


end Papers.arxiv_2302_08114
