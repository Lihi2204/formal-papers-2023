module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David M. Ambrose, Milton C. Lopes Filho,
   Helena J. Nussenzveig Lopes, "Existence and analyticity of solutions of the
   Kuramoto-Sivashinsky equation with singular data", arXiv:2308.08078,
   https://arxiv.org/abs/2308.08078, DOI: https://doi.org/10.1017/prm.2024.106. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_08078.PseudomeasureLinear

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Existence in 1D Pseudomeasure Spaces ($\mathcal{PM}^{-p} \cap \mathcal{X}^{2+p}$)

This module formalizes Section 4.2 of Ambrose--Lopes Filho--Nussenzveig
Lopes (`arXiv:2308.08078`), establishing the weighted bilinear estimate on
`SpaceTimePMX 1 T (-p) (2 + p)` for any admissible `KSWeight` and `p ∈ (0, 1/2)`, weighted
small-data existence and unweighting to mild solutions, and Theorem 6.

## Main declarations

* `ae_summable_ksWeightedNonlinTerm_1D`, `integrableOn_ksWeightedNonlinCoeff_1D`,
  `integrableOn_ksWeightedDuhamelIntegrand_1D`: a.e. convolution summability and integrability
  for the 1D weighted nonlinearity.
* `ksWeightedBilinPMX_1D`, `fourierCoeffDist_ksWeightedBilinPMX_1D`: continuous bilinear
  operator `B_W` on `SpaceTimePMX 1 T (-p) (2 + p)`.
* `normPM_ksWeightedBilinPMX_1D_le`, `normX_ksWeightedBilinPMX_1D_le`,
  `norm_ksWeightedBilinPMX_1D_le`, `opNorm_ksWeightedBilinPMX_1D_le`: bilinear bounds
  \eqref{BFGPM-p} and \eqref{BFGX2andp1}.
* `ksWeightedSolPMX_1D_exists`, `ksWeightedSolPMX_1D_mild`: weighted small-data fixed-point
  existence and unweighting to a full mild solution `IsMildKSSolution`.
* `n1_pseudomeasure_theorem`: Theorem 6.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2308_08078

open Fourier

/-! ### 1. Slice Integrability and Pointwise Bilinear Term Bounds -/

private theorem summable_ofReal_of_tsum_ne_top' {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hne : (∑' i : ι, ENNReal.ofReal (f i)) ≠ ⊤) : Summable f := by
  let g : ι → ℝ≥0 := fun i ↦ Real.toNNReal (f i)
  have hcoe : (∑' i : ι, (g i : ℝ≥0∞)) ≠ ⊤ := by simpa only [g, ENNReal.ofReal] using hne
  exact (NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 hcoe)).congr fun i ↦
    Real.coe_toNNReal (f i) (hf i)

private def sliceSum {n : ℕ} {T : ℝ≥0∞} {m₁ m₂ : ℝ} (F : SpaceTimePMX n T m₁ m₂)
    (s : ℝ) : ℝ≥0∞ :=
  ∑' j : Fin n → ℤ, ENNReal.ofReal (freqWeight m₂ j * ‖fourierCoeffDist (F.toFun s.toNNReal) j‖)

private theorem aemeasurable_sliceTerm {n : ℕ} {T : ℝ≥0∞} {m₁ m₂ : ℝ}
    (F : SpaceTimePMX n T m₁ m₂) (j : Fin n → ℤ) :
    AEMeasurable (fun s : ℝ ↦
      ENNReal.ofReal (freqWeight m₂ j * ‖fourierCoeffDist (F.toFun s.toNNReal) j‖))
      (volume.restrict (timeIoo T)) := by
  have hmF : AEStronglyMeasurable (fun s : ℝ ↦ fourierCoeffDist (F.toFun s.toNNReal) j)
      (volume.restrict (timeIoo T)) := by
    simpa only [SpaceTimePMX.toFun_eq_coe] using F.meas j
  exact (hmF.norm.const_mul (freqWeight m₂ j)).aemeasurable.ennreal_ofReal

private theorem aemeasurable_sliceSum {n : ℕ} {T : ℝ≥0∞} {m₁ m₂ : ℝ}
    (F : SpaceTimePMX n T m₁ m₂) :
    AEMeasurable (sliceSum F) (volume.restrict (timeIoo T)) :=
  AEMeasurable.tsum (aemeasurable_sliceTerm F)

private theorem lintegral_sliceSum {n : ℕ} {T : ℝ≥0∞} {m₁ m₂ : ℝ}
    (F : SpaceTimePMX n T m₁ m₂) :
    (∫⁻ s in timeIoo T, sliceSum F s) = ENNReal.ofReal (normX T m₂ F.toFun) := by
  dsimp only [sliceSum]
  rw [lintegral_tsum (aemeasurable_sliceTerm F)]
  have hmode : ∀ j : Fin n → ℤ,
      (∫⁻ s in timeIoo T,
        ENNReal.ofReal (freqWeight m₂ j * ‖fourierCoeffDist (F.toFun s.toNNReal) j‖)) =
      ENNReal.ofReal
        (freqWeight m₂ j * ∫ s in timeIoo T, ‖fourierCoeffDist (F.toFun s.toNNReal) j‖) := by
    intro j
    have hm_int : IntegrableOn (fun s : ℝ ↦ ‖fourierCoeffDist (F.toFun s.toNNReal) j‖)
        (timeIoo T) volume := ((memX_def T m₂ _).1 F.mem_X).1 j
    have h1 : (fun s : ℝ ↦
        ENNReal.ofReal (freqWeight m₂ j * ‖fourierCoeffDist (F.toFun s.toNNReal) j‖)) =
        fun s : ℝ ↦ ENNReal.ofReal (freqWeight m₂ j) *
          ‖fourierCoeffDist (F.toFun s.toNNReal) j‖ₑ := by
      ext s; rw [ENNReal.ofReal_mul (freqWeight_nonneg m₂ j), ofReal_norm]
    rw [h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ENNReal.ofReal_mul (freqWeight_nonneg m₂ j)]
    congr 1
    rw [ofReal_integral_eq_lintegral_ofReal hm_int (Eventually.of_forall fun _ ↦ norm_nonneg _)]
    congr 1; ext s; rw [ofReal_norm]
  simp_rw [hmode]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun j ↦ mul_nonneg (freqWeight_nonneg m₂ j) (integral_nonneg fun _ ↦ norm_nonneg _))
    ((memX_def T m₂ _).1 F.mem_X).2, normX_def]

private theorem lintegral_slicePair_add {n : ℕ} {T : ℝ≥0∞} {m₁ m₂ : ℝ}
    (F G : SpaceTimePMX n T m₁ m₂) (a b c : ℝ≥0∞) :
    (∫⁻ s in timeIoo T, c * (a * sliceSum F s + b * sliceSum G s)) =
      c * (a * ENNReal.ofReal (normX T m₂ F.toFun) +
        b * ENNReal.ofReal (normX T m₂ G.toFun)) := by
  have hmF := (aemeasurable_sliceSum F).const_mul a
  have hmG := (aemeasurable_sliceSum G).const_mul b
  have hmFG : AEMeasurable (fun s ↦ a * sliceSum F s + b * sliceSum G s)
      (volume.restrict (timeIoo T)) := hmF.add hmG
  rw [lintegral_const_mul'' c hmFG, lintegral_add_left' hmF,
    lintegral_const_mul'' a (aemeasurable_sliceSum F),
    lintegral_const_mul'' b (aemeasurable_sliceSum G),
    lintegral_sliceSum F, lintegral_sliceSum G]

private theorem ae_summable_slice {n : ℕ} {T : ℝ≥0∞} {m₁ m₂ : ℝ}
    (F : SpaceTimePMX n T m₁ m₂) :
    ∀ᵐ s ∂volume.restrict (timeIoo T),
      Summable fun j : Fin n → ℤ ↦
        freqWeight m₂ j * ‖fourierCoeffDist (F.toFun s.toNNReal) j‖ := by
  have hlt : ∀ᵐ s ∂volume.restrict (timeIoo T), sliceSum F s < ⊤ :=
    ae_lt_top' (aemeasurable_sliceSum F) ((lintegral_sliceSum F) ▸ ENNReal.ofReal_lt_top.ne)
  filter_upwards [hlt] with s hs
  exact summable_ofReal_of_tsum_ne_top'
    (fun j ↦ mul_nonneg (freqWeight_nonneg m₂ j) (norm_nonneg _)) hs.ne

private theorem cross_prod_le_norm_mul {n : ℕ} {T : ℝ≥0∞} {m₁ m₂ : ℝ}
    (F G : SpaceTimePMX n T m₁ m₂) :
    normPM m₁ G.toFun * normX T m₂ F.toFun + normPM m₁ F.toFun * normX T m₂ G.toFun ≤
      ‖F‖ * ‖G‖ := by
  rw [SpaceTimePMX.norm_def, SpaceTimePMX.norm_def]
  have := normPM_nonneg m₁ F.toFun; have := normX_nonneg T m₂ F.toFun
  have := normPM_nonneg m₁ G.toFun; have := normX_nonneg T m₂ G.toFun
  nlinarith

private theorem norm_ksWeightedNonlinTerm_young {L : Fin 1 → ℝ} (hL : ∀ j : Fin 1, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) (s : NNReal) (f g : PeriodicDist 1 ℂ) (k j : Fin 1 → ℤ) :
    ‖ksWeightedNonlinTerm W s f g k j‖ ≤
      (1 / 2 : ℝ) * ksScaleMax L *
          (‖intVec (k - j)‖ ^ 2 * ‖fourierCoeffDist f (k - j)‖ * ‖fourierCoeffDist g j‖) +
        (1 / 2 : ℝ) * ksScaleMax L *
          (‖intVec j‖ ^ 2 * ‖fourierCoeffDist f (k - j)‖ * ‖fourierCoeffDist g j‖) := by
  have hsc : 0 ≤ ksScaleMax L := (ksScaleMax_pos hL).le
  have hyoung : ‖intVec (k - j)‖ * ‖intVec j‖ ≤
      (1 / 2 : ℝ) * (‖intVec (k - j)‖ ^ 2 + ‖intVec j‖ ^ 2) := by
    linarith [sq_nonneg (‖intVec (k - j)‖ - ‖intVec j‖)]
  calc
    ‖ksWeightedNonlinTerm W s f g k j‖
      ≤ ksScaleMax L * (‖intVec (k - j)‖ * ‖fourierCoeffDist f (k - j)‖) *
          (‖intVec j‖ * ‖fourierCoeffDist g j‖) :=
        norm_ksWeightedNonlinTerm_le hL W s f g k j
    _ = ksScaleMax L * (‖intVec (k - j)‖ * ‖intVec j‖) *
          (‖fourierCoeffDist f (k - j)‖ * ‖fourierCoeffDist g j‖) := by ring
    _ ≤ ksScaleMax L * ((1 / 2 : ℝ) * (‖intVec (k - j)‖ ^ 2 + ‖intVec j‖ ^ 2)) *
          (‖fourierCoeffDist f (k - j)‖ * ‖fourierCoeffDist g j‖) := by gcongr
    _ = _ := by ring

private theorem rpow_two_add_div {v : Fin 1 → ℤ} (hv : v ≠ 0) (p : ℝ) :
    ‖intVec v‖ ^ (2 + p) / ‖intVec v‖ ^ p = ‖intVec v‖ ^ 2 := by
  rw [← Real.rpow_sub (norm_intVec_pos_of_ne_zero hv), add_sub_cancel_right,
    show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]

private theorem norm_ksWeightedNonlinTerm_pm_le {L : Fin 1 → ℝ} (hL : ∀ j : Fin 1, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) {p : ℝ} (hp0 : 0 < p)
    (F G : SpaceTimePMX 1 T (-p) (2 + p)) (s : NNReal) {k : Fin 1 → ℤ} (hk : k ≠ 0)
    (j : Fin 1 → ℤ) :
    ‖intVec k‖ ^ (-p) * ‖ksWeightedNonlinTerm W s (F s) (G s) k j‖ ≤
      2 ^ (p - 1) * ksScaleMax L *
        (normPM (-p) G.toFun *
            (freqWeight (2 + p) (k - j) * ‖fourierCoeffDist (F s) (k - j)‖) +
          normPM (-p) F.toFun *
            (freqWeight (2 + p) j * ‖fourierCoeffDist (G s) j‖)) := by
  have := (ksScaleMax_pos hL).le
  have := normPM_nonneg (-p) F.toFun; have := normPM_nonneg (-p) G.toFun
  have := freqWeight_nonneg (2 + p) (k - j); have := freqWeight_nonneg (2 + p) j
  by_cases hj : j = 0
  · subst hj; simp only [ksWeightedNonlinTerm_zero_right, norm_zero, mul_zero]; positivity
  by_cases hjk : j = k
  · subst hjk; simp only [ksWeightedNonlinTerm_self, norm_zero, mul_zero]; positivity
  have hkj : k - j ≠ 0 := sub_ne_zero.2 (Ne.symm hjk)
  have hnk := norm_intVec_pos_of_ne_zero hk
  have hnj := norm_intVec_pos_of_ne_zero hj
  have hnkj := norm_intVec_pos_of_ne_zero hkj
  have hk_ne : ‖intVec k‖ ^ p ≠ 0 := (Real.rpow_pos_of_pos hnk p).ne'
  have hj_ne : ‖intVec j‖ ^ p ≠ 0 := (Real.rpow_pos_of_pos hnj p).ne'
  have hkj_ne : ‖intVec (k - j)‖ ^ p ≠ 0 := (Real.rpow_pos_of_pos hnkj p).ne'
  set x : ℝ := ‖fourierCoeffDist (F s) (k - j)‖
  set y : ℝ := ‖fourierCoeffDist (G s) j‖
  have hy := mul_le_mul_of_nonneg_left (norm_ksWeightedNonlinTerm_young hL W s (F s) (G s) k j)
    (Real.rpow_nonneg hnk.le (-p))
  have h1 : ‖intVec k‖ ^ (-p) * ‖intVec (k - j)‖ ^ 2 * x * y ≤
      2 ^ p * (normPM (-p) G.toFun * (freqWeight (2 + p) (k - j) * x)) := by
    have hid : ‖intVec k‖ ^ (-p) * ‖intVec (k - j)‖ ^ 2 * x * y =
        ((‖intVec j‖ ^ p / (‖intVec k‖ ^ p * ‖intVec (k - j)‖ ^ p)) * (‖intVec j‖ ^ (-p) * y)) *
          (‖intVec (k - j)‖ ^ (2 + p) * x) := by
      rw [Real.rpow_neg hnk.le, Real.rpow_neg hnj.le, ← rpow_two_add_div hkj p]
      field_simp [hk_ne, hj_ne, hkj_ne]
    rw [hid, freqWeight_of_ne_zero (2 + p) hkj]
    have hmul := mul_le_mul (elementaryBoundsThreeFactors_right hp0 hk hj (Ne.symm hjk))
      (SpaceTimePMX.rpow_mul_norm_le_normPM G s hj) (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_right hmul (by positivity)).trans_eq (by ring)
  have h2 : ‖intVec k‖ ^ (-p) * ‖intVec j‖ ^ 2 * x * y ≤
      2 ^ p * (normPM (-p) F.toFun * (freqWeight (2 + p) j * y)) := by
    have hid : ‖intVec k‖ ^ (-p) * ‖intVec j‖ ^ 2 * x * y =
        ((‖intVec (k - j)‖ ^ p / (‖intVec k‖ ^ p * ‖intVec j‖ ^ p)) *
          (‖intVec (k - j)‖ ^ (-p) * x)) * (‖intVec j‖ ^ (2 + p) * y) := by
      rw [Real.rpow_neg hnk.le, Real.rpow_neg hnkj.le, ← rpow_two_add_div hj p]
      field_simp [hk_ne, hj_ne, hkj_ne]
    rw [hid, freqWeight_of_ne_zero (2 + p) hj]
    have hmul := mul_le_mul (elementaryBoundsThreeFactors_left hp0 hk hj (Ne.symm hjk))
      (SpaceTimePMX.rpow_mul_norm_le_normPM F s hkj) (by positivity) (by positivity)
    exact (mul_le_mul_of_nonneg_right hmul (by positivity)).trans_eq (by ring)
  have h2sub : (1 / 2 : ℝ) * (2 : ℝ) ^ p = 2 ^ (p - 1) := by
    rw [Real.rpow_sub zero_lt_two, Real.rpow_one]; ring
  calc
    ‖intVec k‖ ^ (-p) * ‖ksWeightedNonlinTerm W s (F s) (G s) k j‖
      ≤ (1 / 2 : ℝ) * ksScaleMax L * (‖intVec k‖ ^ (-p) * ‖intVec (k - j)‖ ^ 2 * x * y) +
          (1 / 2 : ℝ) * ksScaleMax L * (‖intVec k‖ ^ (-p) * ‖intVec j‖ ^ 2 * x * y) :=
        hy.trans_eq (by ring)
    _ ≤ (1 / 2 : ℝ) * ksScaleMax L *
          (2 ^ p * (normPM (-p) G.toFun * (freqWeight (2 + p) (k - j) * x))) +
        (1 / 2 : ℝ) * ksScaleMax L *
          (2 ^ p * (normPM (-p) F.toFun * (freqWeight (2 + p) j * y))) := by gcongr
    _ = _ := by rw [← h2sub]; ring

private theorem norm_ksWeightedNonlinTerm_x_le {L : Fin 1 → ℝ} (hL : ∀ j : Fin 1, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) {p : ℝ} (hp0 : 0 < p)
    (F G : SpaceTimePMX 1 T (-p) (2 + p)) (s : NNReal) {k : Fin 1 → ℤ} (hk : k ≠ 0)
    (j : Fin 1 → ℤ) :
    ‖intVec k‖ ^ (2 + p) * ‖ksWeightedNonlinTerm W s (F s) (G s) k j‖ ≤
      2 ^ (p - 1) * ksScaleMax L * ‖intVec k‖ ^ (2 + 2 * p) *
        (normPM (-p) G.toFun *
            (freqWeight (2 + p) (k - j) * ‖fourierCoeffDist (F s) (k - j)‖) +
          normPM (-p) F.toFun *
            (freqWeight (2 + p) j * ‖fourierCoeffDist (G s) j‖)) := by
  have := (ksScaleMax_pos hL).le
  have hnk := norm_intVec_pos_of_ne_zero hk
  have := normPM_nonneg (-p) F.toFun; have := normPM_nonneg (-p) G.toFun
  have := freqWeight_nonneg (2 + p) (k - j); have := freqWeight_nonneg (2 + p) j
  by_cases hj : j = 0
  · subst hj; simp only [ksWeightedNonlinTerm_zero_right, norm_zero, mul_zero]; positivity
  by_cases hjk : j = k
  · subst hjk; simp only [ksWeightedNonlinTerm_self, norm_zero, mul_zero]; positivity
  have hkj : k - j ≠ 0 := sub_ne_zero.2 (Ne.symm hjk)
  have hnj := norm_intVec_pos_of_ne_zero hj
  have hnkj := norm_intVec_pos_of_ne_zero hkj
  have hj_ne : ‖intVec j‖ ^ p ≠ 0 := (Real.rpow_pos_of_pos hnj p).ne'
  have hkj_ne : ‖intVec (k - j)‖ ^ p ≠ 0 := (Real.rpow_pos_of_pos hnkj p).ne'
  set x : ℝ := ‖fourierCoeffDist (F s) (k - j)‖
  set y : ℝ := ‖fourierCoeffDist (G s) j‖
  have hy := mul_le_mul_of_nonneg_left (norm_ksWeightedNonlinTerm_young hL W s (F s) (G s) k j)
    (Real.rpow_nonneg hnk.le (2 + p))
  have hk_add : ‖intVec k‖ ^ (2 + p) * ‖intVec k‖ ^ p = ‖intVec k‖ ^ (2 + 2 * p) := by
    rw [← Real.rpow_add hnk, show (2 + p) + p = 2 + 2 * p by ring]
  have h1 : ‖intVec k‖ ^ (2 + p) * ‖intVec (k - j)‖ ^ 2 * x * y ≤
      2 ^ p * ‖intVec k‖ ^ (2 + 2 * p) *
        (normPM (-p) G.toFun * (freqWeight (2 + p) (k - j) * x)) := by
    have hid : ‖intVec k‖ ^ (2 + p) * ‖intVec (k - j)‖ ^ 2 * x * y =
        ‖intVec k‖ ^ (2 + p) * ((‖intVec j‖ ^ p / ‖intVec (k - j)‖ ^ p) * (‖intVec j‖ ^ (-p) * y))
          * (‖intVec (k - j)‖ ^ (2 + p) * x) := by
      rw [Real.rpow_neg hnj.le, ← rpow_two_add_div hkj p]; field_simp [hj_ne, hkj_ne]
    rw [hid, freqWeight_of_ne_zero (2 + p) hkj]
    have hmul := mul_le_mul (elementaryEstimateTwoFactors_right hp0 hk (Ne.symm hjk))
      (SpaceTimePMX.rpow_mul_norm_le_normPM G s hj) (by positivity) (by positivity)
    calc
      _ ≤ ‖intVec k‖ ^ (2 + p) * ((2 ^ p * ‖intVec k‖ ^ p) * normPM (-p) G.toFun) *
          (‖intVec (k - j)‖ ^ (2 + p) * x) := by gcongr
      _ = _ := by rw [← hk_add]; ring
  have h2 : ‖intVec k‖ ^ (2 + p) * ‖intVec j‖ ^ 2 * x * y ≤
      2 ^ p * ‖intVec k‖ ^ (2 + 2 * p) *
        (normPM (-p) F.toFun * (freqWeight (2 + p) j * y)) := by
    have hid : ‖intVec k‖ ^ (2 + p) * ‖intVec j‖ ^ 2 * x * y =
        ‖intVec k‖ ^ (2 + p) * ((‖intVec (k - j)‖ ^ p / ‖intVec j‖ ^ p) *
          (‖intVec (k - j)‖ ^ (-p) * x)) * (‖intVec j‖ ^ (2 + p) * y) := by
      rw [Real.rpow_neg hnkj.le, ← rpow_two_add_div hj p]; field_simp [hj_ne, hkj_ne]
    rw [hid, freqWeight_of_ne_zero (2 + p) hj]
    have hmul := mul_le_mul (elementaryEstimateTwoFactors_left hp0 hk hj)
      (SpaceTimePMX.rpow_mul_norm_le_normPM F s hkj) (by positivity) (by positivity)
    calc
      _ ≤ ‖intVec k‖ ^ (2 + p) * ((2 ^ p * ‖intVec k‖ ^ p) * normPM (-p) F.toFun) *
          (‖intVec j‖ ^ (2 + p) * y) := by gcongr
      _ = _ := by rw [← hk_add]; ring
  have h2sub : (1 / 2 : ℝ) * (2 : ℝ) ^ p = 2 ^ (p - 1) := by
    rw [Real.rpow_sub zero_lt_two, Real.rpow_one]; ring
  calc
    ‖intVec k‖ ^ (2 + p) * ‖ksWeightedNonlinTerm W s (F s) (G s) k j‖
      ≤ (1 / 2 : ℝ) * ksScaleMax L * (‖intVec k‖ ^ (2 + p) * ‖intVec (k - j)‖ ^ 2 * x * y) +
          (1 / 2 : ℝ) * ksScaleMax L * (‖intVec k‖ ^ (2 + p) * ‖intVec j‖ ^ 2 * x * y) :=
        hy.trans_eq (by ring)
    _ ≤ (1 / 2 : ℝ) * ksScaleMax L * (2 ^ p * ‖intVec k‖ ^ (2 + 2 * p) *
            (normPM (-p) G.toFun * (freqWeight (2 + p) (k - j) * x))) +
        (1 / 2 : ℝ) * ksScaleMax L * (2 ^ p * ‖intVec k‖ ^ (2 + 2 * p) *
            (normPM (-p) F.toFun * (freqWeight (2 + p) j * y))) := by gcongr
    _ = _ := by rw [← h2sub]; ring

/-! ### 2. A.e. Summability and Integrability of the 1D Weighted Nonlinearity -/

/-- For `F, G : SpaceTimePMX 1 T (-p) (2 + p)` (`p > 0`), the weighted nonlinear convolution
series converges absolutely for a.e. `s ∈ timeIoo T` uniformly in `k ≠ 0`. -/
theorem ae_summable_ksWeightedNonlinTerm_1D {L : Fin 1 → ℝ} (hL : ∀ j : Fin 1, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) {p : ℝ} (hp0 : 0 < p)
    (F G : SpaceTimePMX 1 T (-p) (2 + p)) :
    ∀ᵐ s ∂volume.restrict (timeIoo T), ∀ k : Fin 1 → ℤ, k ≠ 0 →
      Summable fun j : Fin 1 → ℤ ↦
        ksWeightedNonlinTerm W s.toNNReal (F s.toNNReal) (G s.toNNReal) k j := by
  filter_upwards [ae_summable_slice F, ae_summable_slice G] with s hFs hGs k hk
  have hFs' : Summable fun j : Fin 1 → ℤ ↦
      freqWeight (2 + p) (k - j) * ‖fourierCoeffDist (F.toFun s.toNNReal) (k - j)‖ :=
    (Equiv.subLeft k).summable_iff.2 hFs
  have hRHS := ((hFs'.mul_left (normPM (-p) G.toFun)).add
    (hGs.mul_left (normPM (-p) F.toFun))).mul_left (‖intVec k‖ ^ p * (2 ^ (p - 1) * ksScaleMax L))
  refine Summable.of_norm_bounded hRHS fun j ↦ ?_
  have hnk := norm_intVec_pos_of_ne_zero hk
  have hmul := mul_le_mul_of_nonneg_left
    (norm_ksWeightedNonlinTerm_pm_le hL W hp0 F G s.toNNReal hk j) (Real.rpow_nonneg hnk.le p)
  have hpow : ‖intVec k‖ ^ p * ‖intVec k‖ ^ (-p) = 1 := by
    rw [← Real.rpow_add hnk, add_neg_cancel, Real.rpow_zero]
  rw [← mul_assoc, hpow, one_mul] at hmul
  simpa only [SpaceTimePMX.toFun_eq_coe, mul_add, mul_assoc, mul_left_comm] using hmul

private theorem ae_ksWeightedNonlinCoeff_enorm_of_pt {L : Fin 1 → ℝ} {T : ℝ≥0∞}
    (W : KSWeight L T) {p : ℝ} (hp0 : 0 < p) (hL : ∀ j : Fin 1, 0 < L j)
    (F G : SpaceTimePMX 1 T (-p) (2 + p)) {k : Fin 1 → ℤ} (hk : k ≠ 0)
    {w C : ℝ} (hw : 0 ≤ w) (hC : 0 ≤ C)
    (hpt : ∀ (s : NNReal) (j : Fin 1 → ℤ),
      w * ‖ksWeightedNonlinTerm W s (F s) (G s) k j‖ ≤
        C * (normPM (-p) G.toFun *
            (freqWeight (2 + p) (k - j) * ‖fourierCoeffDist (F s) (k - j)‖) +
          normPM (-p) F.toFun *
            (freqWeight (2 + p) j * ‖fourierCoeffDist (G s) j‖))) :
    ∀ᵐ s ∂volume.restrict (timeIoo T),
      ENNReal.ofReal w *
          ‖ksWeightedNonlinCoeff W s.toNNReal (F.toFun s.toNNReal) (G.toFun s.toNNReal) k‖ₑ ≤
        ENNReal.ofReal C *
          (ENNReal.ofReal (normPM (-p) G.toFun) * sliceSum F s +
            ENNReal.ofReal (normPM (-p) F.toFun) * sliceSum G s) := by
  filter_upwards [ae_summable_slice F, ae_summable_slice G,
    ae_summable_ksWeightedNonlinTerm_1D hL W hp0 F G] with s hFs hGs hsum
  have hsum_k := hsum k hk
  have hFs' : Summable fun j ↦
      freqWeight (2 + p) (k - j) * ‖fourierCoeffDist (F.toFun s.toNNReal) (k - j)‖ :=
    (Equiv.subLeft k).summable_iff.2 hFs
  have hRHS := ((hFs'.mul_left (normPM (-p) G.toFun)).add
    (hGs.mul_left (normPM (-p) F.toFun))).mul_left C
  have htsum_eq :
      (∑' j, freqWeight (2 + p) (k - j) * ‖fourierCoeffDist (F.toFun s.toNNReal) (k - j)‖) =
        ∑' j, freqWeight (2 + p) j * ‖fourierCoeffDist (F.toFun s.toNNReal) j‖ :=
    (Equiv.subLeft k).tsum_eq
      (fun j ↦ freqWeight (2 + p) j * ‖fourierCoeffDist (F.toFun s.toNNReal) j‖)
  have hle_real : w *
      ‖ksWeightedNonlinCoeff W s.toNNReal (F.toFun s.toNNReal) (G.toFun s.toNNReal) k‖ ≤
      C * (normPM (-p) G.toFun *
          (∑' j, freqWeight (2 + p) j * ‖fourierCoeffDist (F.toFun s.toNNReal) j‖) +
        normPM (-p) F.toFun *
          (∑' j, freqWeight (2 + p) j * ‖fourierCoeffDist (G.toFun s.toNNReal) j‖)) := by
    calc
      w * ‖ksWeightedNonlinCoeff W s.toNNReal (F.toFun s.toNNReal) (G.toFun s.toNNReal) k‖
        ≤ w * ∑' j, ‖ksWeightedNonlinTerm W s.toNNReal (F s.toNNReal) (G s.toNNReal) k j‖ := by
          rw [ksWeightedNonlinCoeff_def]
          exact mul_le_mul_of_nonneg_left (norm_tsum_le_tsum_norm hsum_k.norm) hw
      _ = ∑' j, w * ‖ksWeightedNonlinTerm W s.toNNReal (F s.toNNReal) (G s.toNNReal) k j‖ :=
          tsum_mul_left.symm
      _ ≤ ∑' j, C * (normPM (-p) G.toFun *
            (freqWeight (2 + p) (k - j) * ‖fourierCoeffDist (F.toFun s.toNNReal) (k - j)‖) +
          normPM (-p) F.toFun *
            (freqWeight (2 + p) j * ‖fourierCoeffDist (G.toFun s.toNNReal) j‖)) :=
          (hsum_k.norm.mul_left w).tsum_le_tsum (fun j ↦ hpt s.toNNReal j) hRHS
      _ = _ := by
          rw [tsum_mul_left, (hFs'.mul_left _).tsum_add (hGs.mul_left _),
            tsum_mul_left, tsum_mul_left, htsum_eq]
  rw [← ofReal_norm, ← ENNReal.ofReal_mul hw]
  refine (ENNReal.ofReal_le_ofReal hle_real).trans_eq ?_
  have hnn : ∀ u, 0 ≤ freqWeight (2 + p) u * ‖fourierCoeffDist (F.toFun s.toNNReal) u‖ := fun _ ↦
    mul_nonneg (freqWeight_nonneg _ _) (norm_nonneg _)
  have hnn' : ∀ u, 0 ≤ freqWeight (2 + p) u * ‖fourierCoeffDist (G.toFun s.toNNReal) u‖ := fun _ ↦
    mul_nonneg (freqWeight_nonneg _ _) (norm_nonneg _)
  have := normPM_nonneg (-p) F.toFun; have := normPM_nonneg (-p) G.toFun
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_add (mul_nonneg (by positivity) (tsum_nonneg hnn))
      (mul_nonneg (by positivity) (tsum_nonneg hnn')),
    ENNReal.ofReal_mul (normPM_nonneg _ _), ENNReal.ofReal_mul (normPM_nonneg _ _),
    ENNReal.ofReal_tsum_of_nonneg hnn hFs, ENNReal.ofReal_tsum_of_nonneg hnn' hGs]
  rfl

private theorem ae_ksWeightedNonlinCoeff_pm_enorm_le {L : Fin 1 → ℝ} (hL : ∀ j : Fin 1, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) {p : ℝ} (hp0 : 0 < p)
    (F G : SpaceTimePMX 1 T (-p) (2 + p)) {k : Fin 1 → ℤ} (hk : k ≠ 0) :
    ∀ᵐ s ∂volume.restrict (timeIoo T),
      ENNReal.ofReal (‖intVec k‖ ^ (-p)) *
          ‖ksWeightedNonlinCoeff W s.toNNReal (F.toFun s.toNNReal) (G.toFun s.toNNReal) k‖ₑ ≤
        ENNReal.ofReal (2 ^ (p - 1) * ksScaleMax L) *
          (ENNReal.ofReal (normPM (-p) G.toFun) * sliceSum F s +
            ENNReal.ofReal (normPM (-p) F.toFun) * sliceSum G s) :=
  ae_ksWeightedNonlinCoeff_enorm_of_pt W hp0 hL F G hk (Real.rpow_nonneg (norm_nonneg _) _)
    (mul_nonneg (Real.rpow_pos_of_pos zero_lt_two _).le (ksScaleMax_pos hL).le)
    (fun s j ↦ norm_ksWeightedNonlinTerm_pm_le hL W hp0 F G s hk j)

private theorem ae_ksWeightedNonlinCoeff_x_enorm_le {L : Fin 1 → ℝ} (hL : ∀ j : Fin 1, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) {p : ℝ} (hp0 : 0 < p)
    (F G : SpaceTimePMX 1 T (-p) (2 + p)) {k : Fin 1 → ℤ} (hk : k ≠ 0) :
    ∀ᵐ s ∂volume.restrict (timeIoo T),
      ENNReal.ofReal (freqWeight (2 + p) k) *
          ‖ksWeightedNonlinCoeff W s.toNNReal (F.toFun s.toNNReal) (G.toFun s.toNNReal) k‖ₑ ≤
        ENNReal.ofReal (2 ^ (p - 1) * ksScaleMax L) * ENNReal.ofReal (‖intVec k‖ ^ (2 + 2 * p)) *
          (ENNReal.ofReal (normPM (-p) G.toFun) * sliceSum F s +
            ENNReal.ofReal (normPM (-p) F.toFun) * sliceSum G s) := by
  have h2p := (Real.rpow_pos_of_pos zero_lt_two (p - 1)).le
  have hsc := (ksScaleMax_pos hL).le
  have h := ae_ksWeightedNonlinCoeff_enorm_of_pt W hp0 hL F G hk (freqWeight_nonneg _ _)
    (mul_nonneg (mul_nonneg h2p hsc) (Real.rpow_nonneg (norm_nonneg _) _))
    (fun s j ↦ by
      rw [freqWeight_of_ne_zero (2 + p) hk]
      exact norm_ksWeightedNonlinTerm_x_le hL W hp0 F G s hk j)
  refine h.mono fun s hs ↦ hs.trans_eq ?_
  rw [ENNReal.ofReal_mul (mul_nonneg h2p hsc)]

private theorem integrableOn_of_ennreal_mul_lt_top {α : Type*} [MeasurableSpace α]
    {μ : Measure α} {S : Set α} {f : α → ℂ} (hmeas : AEStronglyMeasurable f (μ.restrict S))
    {c : ℝ} (hc : 0 < c) (hlt : ENNReal.ofReal c * ∫⁻ x in S, ‖f x‖ₑ ∂μ < ⊤) :
    IntegrableOn f S μ := by
  refine ⟨hmeas, ?_⟩
  by_contra htop
  rw [top_le_iff.1 (not_lt.1 htop), ENNReal.mul_top (ENNReal.ofReal_pos.2 hc).ne'] at hlt
  exact lt_irrefl ⊤ hlt

private theorem aestronglyMeasurable_ksWeightedNonlinCoeff_1D {L : Fin 1 → ℝ}
    (hL : ∀ j : Fin 1, 0 < L j) {T : ℝ≥0∞} (W : KSWeight L T) {p : ℝ} (hp0 : 0 < p)
    (F G : SpaceTimePMX 1 T (-p) (2 + p)) {k : Fin 1 → ℤ} (hk : k ≠ 0) :
    AEStronglyMeasurable (fun s : ℝ ↦
      ksWeightedNonlinCoeff W s.toNNReal (F.toFun s.toNNReal) (G.toFun s.toNNReal) k)
      (volume.restrict (timeIoo T)) := by
  refine aestronglyMeasurable_ksWeightedNonlinCoeff W
    (fun j ↦ by simpa only [SpaceTimePMX.toFun_eq_coe] using F.meas j)
    (fun j ↦ by simpa only [SpaceTimePMX.toFun_eq_coe] using G.meas j) k ?_
  filter_upwards [ae_summable_ksWeightedNonlinTerm_1D hL W hp0 F G] with s hs
  simpa only [SpaceTimePMX.toFun_eq_coe] using hs k hk

/-- For `k ≠ 0`, `s ↦ ksWeightedNonlinCoeff W s (F s) (G s) k` is integrable on `timeIoo T`. -/
theorem integrableOn_ksWeightedNonlinCoeff_1D {L : Fin 1 → ℝ} (hL : ∀ j : Fin 1, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) {p : ℝ} (hp0 : 0 < p)
    (F G : SpaceTimePMX 1 T (-p) (2 + p)) {k : Fin 1 → ℤ} (hk : k ≠ 0) :
    IntegrableOn (fun s : ℝ ↦
      ksWeightedNonlinCoeff W s.toNNReal (F.toFun s.toNNReal) (G.toFun s.toNNReal) k)
      (timeIoo T) volume := by
  refine integrableOn_of_ennreal_mul_lt_top
    (aestronglyMeasurable_ksWeightedNonlinCoeff_1D hL W hp0 F G hk)
    (Real.rpow_pos_of_pos (norm_intVec_pos_of_ne_zero hk) (-p)) ?_
  calc
    ENNReal.ofReal (‖intVec k‖ ^ (-p)) * ∫⁻ s in timeIoo T,
        ‖ksWeightedNonlinCoeff W s.toNNReal (F.toFun s.toNNReal) (G.toFun s.toNNReal) k‖ₑ
      = ∫⁻ s in timeIoo T, ENNReal.ofReal (‖intVec k‖ ^ (-p)) *
          ‖ksWeightedNonlinCoeff W s.toNNReal (F.toFun s.toNNReal) (G.toFun s.toNNReal) k‖ₑ :=
        (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
    _ ≤ ENNReal.ofReal (2 ^ (p - 1) * ksScaleMax L) *
          (ENNReal.ofReal (normPM (-p) G.toFun) * ENNReal.ofReal (normX T (2 + p) F.toFun) +
            ENNReal.ofReal (normPM (-p) F.toFun) * ENNReal.ofReal (normX T (2 + p) G.toFun)) :=
        (lintegral_mono_ae (ae_ksWeightedNonlinCoeff_pm_enorm_le hL W hp0 F G hk)).trans_eq
          (lintegral_slicePair_add F G _ _ _)
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top
        (ENNReal.add_lt_top.2 ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top,
          ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top⟩)

/-- For `t ≤ T` and `k ≠ 0`, the weighted Duhamel integrand `ksWeightedDuhamelIntegrand W F G t k`
is integrable on `(0, t)`. -/
theorem integrableOn_ksWeightedDuhamelIntegrand_1D {L : Fin 1 → ℝ} (hL : ∀ j : Fin 1, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) {p : ℝ} (hp0 : 0 < p)
    (F G : SpaceTimePMX 1 T (-p) (2 + p)) {t : NNReal} (ht : (t : ℝ≥0∞) ≤ T)
    {k : Fin 1 → ℤ} (hk : k ≠ 0) :
    IntegrableOn (ksWeightedDuhamelIntegrand W F.toFun G.toFun t k) (Ioo (0 : ℝ) (t : ℝ))
      volume := by
  have hsub := Ioo_subset_timeIoo ht
  have hint_c := (integrableOn_ksWeightedNonlinCoeff_1D hL W hp0 F G hk).mono_set hsub
  have hmeas_exp : AEStronglyMeasurable (fun s : ℝ ↦
      ((Real.exp (W.w t k - W.w s.toNNReal k - ((t : ℝ) - s) * ksSymbol L k) : ℝ) : ℂ))
      (volume.restrict (Ioo (0 : ℝ) (t : ℝ))) :=
    ((Complex.continuous_ofReal.comp Real.continuous_exp).measurable.comp
      ((measurable_const.sub (W.w_measurable k)).sub
        ((measurable_const.sub measurable_id).mul_const (ksSymbol L k)))).aestronglyMeasurable
  have hmeas := (hmeas_exp.mul
    ((aestronglyMeasurable_ksWeightedNonlinCoeff_1D hL W hp0 F G hk).mono_set hsub)).congr
      (Eventually.of_forall fun s ↦ (ksWeightedDuhamelIntegrand_def W F.toFun G.toFun t k s).symm)
  refine (hint_c.norm.const_mul W.C₁).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hexp := W.exp_bound (Real.toNNReal_le_iff_le_coe.2 hs.2.le) ht k hk
  rw [Real.coe_toNNReal s hs.1.le] at hexp
  rw [ksWeightedDuhamelIntegrand_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right hexp (norm_nonneg _)

/-! ### 3. Weighted Bilinear Estimates in $\mathcal{PM}^{-p}$ and $\mathcal{X}^{2+p}$ -/

private theorem normPM_ksWeightedBilinCoeff_1D_le {L : Fin 1 → ℝ} (hL : ∀ j : Fin 1, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) {p : ℝ} (hp0 : 0 < p)
    (F G : SpaceTimePMX 1 T (-p) (2 + p)) (t : NNReal) {k : Fin 1 → ℤ} (hk : k ≠ 0) :
    ‖intVec k‖ ^ (-p) * ‖ksWeightedBilinCoeff W F.toFun G.toFun t k‖ ≤
      2 ^ (p - 1) * W.C₁ * ksScaleMax L *
        (normPM (-p) G.toFun * normX T (2 + p) F.toFun +
          normPM (-p) F.toFun * normX T (2 + p) G.toFun) := by
  have hsc := (ksScaleMax_pos hL).le
  have h2p := (Real.rpow_pos_of_pos zero_lt_two (p - 1)).le
  have hC1 := W.C₁_pos.le
  have hcross_nn : 0 ≤ normPM (-p) G.toFun * normX T (2 + p) F.toFun +
      normPM (-p) F.toFun * normX T (2 + p) G.toFun :=
    add_nonneg (mul_nonneg (normPM_nonneg _ _) (normX_nonneg _ _ _))
      (mul_nonneg (normPM_nonneg _ _) (normX_nonneg _ _ _))
  by_cases ht : T < (t : ℝ≥0∞)
  · simp only [ksWeightedBilinCoeff_def, hk, ht, or_true, ↓reduceIte, norm_zero, mul_zero]
    positivity
  have htle : (t : ℝ≥0∞) ≤ T := not_lt.1 ht
  have hnk := norm_intVec_pos_of_ne_zero hk
  have hsub := Ioo_subset_timeIoo htle
  have h_ae_int : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) (t : ℝ)),
      ENNReal.ofReal (‖intVec k‖ ^ (-p)) *
          ‖ksWeightedDuhamelIntegrand W F.toFun G.toFun t k s‖ₑ ≤
        ENNReal.ofReal (2 ^ (p - 1) * W.C₁ * ksScaleMax L) *
          (ENNReal.ofReal (normPM (-p) G.toFun) * sliceSum F s +
            ENNReal.ofReal (normPM (-p) F.toFun) * sliceSum G s) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,
      ae_restrict_of_ae_restrict_of_subset hsub
        (ae_ksWeightedNonlinCoeff_pm_enorm_le hL W hp0 F G hk)] with s hs hcoeff
    have hexp := W.exp_bound (Real.toNNReal_le_iff_le_coe.2 hs.2.le) htle k hk
    rw [Real.coe_toNNReal s hs.1.le] at hexp
    have hexp_e : ‖((Real.exp (W.w t k - W.w s.toNNReal k -
        ((t : ℝ) - s) * ksSymbol L k) : ℝ) : ℂ)‖ₑ ≤ ENNReal.ofReal W.C₁ := by
      rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact ENNReal.ofReal_le_ofReal hexp
    calc
      ENNReal.ofReal (‖intVec k‖ ^ (-p)) * ‖ksWeightedDuhamelIntegrand W F.toFun G.toFun t k s‖ₑ
        = ‖((Real.exp (W.w t k - W.w s.toNNReal k - ((t : ℝ) - s) * ksSymbol L k) : ℝ) : ℂ)‖ₑ *
            (ENNReal.ofReal (‖intVec k‖ ^ (-p)) * ‖ksWeightedNonlinCoeff W s.toNNReal
              (F.toFun s.toNNReal) (G.toFun s.toNNReal) k‖ₑ) := by
          rw [ksWeightedDuhamelIntegrand_def, eNorm_mul, mul_left_comm]
      _ ≤ ENNReal.ofReal W.C₁ * (ENNReal.ofReal (2 ^ (p - 1) * ksScaleMax L) *
            (ENNReal.ofReal (normPM (-p) G.toFun) * sliceSum F s +
              ENNReal.ofReal (normPM (-p) F.toFun) * sliceSum G s)) := by gcongr
      _ = _ := by rw [← mul_assoc, ← ENNReal.ofReal_mul hC1]; congr 2; ring
  have hlint_le :
      ENNReal.ofReal (‖intVec k‖ ^ (-p) * ‖ksWeightedBilinCoeff W F.toFun G.toFun t k‖) ≤
        ENNReal.ofReal (2 ^ (p - 1) * W.C₁ * ksScaleMax L *
          (normPM (-p) G.toFun * normX T (2 + p) F.toFun +
            normPM (-p) F.toFun * normX T (2 + p) G.toFun)) := by
    calc
      ENNReal.ofReal (‖intVec k‖ ^ (-p) * ‖ksWeightedBilinCoeff W F.toFun G.toFun t k‖)
        = ENNReal.ofReal (‖intVec k‖ ^ (-p)) * ‖ksWeightedBilinCoeff W F.toFun G.toFun t k‖ₑ := by
          rw [ENNReal.ofReal_mul (Real.rpow_nonneg hnk.le _), ofReal_norm]
      _ ≤ ENNReal.ofReal (‖intVec k‖ ^ (-p)) *
            ∫⁻ s in Ioo (0 : ℝ) (t : ℝ), ‖ksWeightedDuhamelIntegrand W F.toFun G.toFun t k s‖ₑ := by
          rw [ksWeightedBilinCoeff_eq_of_le W F.toFun G.toFun htle hk]
          gcongr; exact eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ s in Ioo (0 : ℝ) (t : ℝ), ENNReal.ofReal (‖intVec k‖ ^ (-p)) *
            ‖ksWeightedDuhamelIntegrand W F.toFun G.toFun t k s‖ₑ :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ s in timeIoo T, ENNReal.ofReal (2 ^ (p - 1) * W.C₁ * ksScaleMax L) *
            (ENNReal.ofReal (normPM (-p) G.toFun) * sliceSum F s +
              ENNReal.ofReal (normPM (-p) F.toFun) * sliceSum G s) :=
          (lintegral_mono_ae h_ae_int).trans (lintegral_mono_set hsub)
      _ = _ := by
          rw [lintegral_slicePair_add F G _ _ _,
            ENNReal.ofReal_mul (mul_nonneg (mul_nonneg h2p hC1) hsc),
            ENNReal.ofReal_add (mul_nonneg (normPM_nonneg _ _) (normX_nonneg _ _ _))
              (mul_nonneg (normPM_nonneg _ _) (normX_nonneg _ _ _)),
            ENNReal.ofReal_mul (normPM_nonneg _ _), ENNReal.ofReal_mul (normPM_nonneg _ _)]
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (mul_nonneg h2p hC1) hsc)
    hcross_nn)).1 hlint_le

private theorem measurable_lintegral_Ioo_ker_mul {ker : ℝ → ℝ → ℝ≥0∞}
    (hker : Measurable (Function.uncurry ker)) {u : ℝ → ℝ≥0∞} (hu : Measurable u) :
    Measurable fun t : ℝ ↦ ∫⁻ s in Ioo (0 : ℝ) t, ker t s * u s := by
  let A : Set (ℝ × ℝ) := {q | 0 < q.2 ∧ q.2 < q.1}
  have hA : MeasurableSet A :=
    (measurableSet_lt measurable_const measurable_snd).inter
      (measurableSet_lt measurable_snd measurable_fst)
  have hlint : Measurable fun t : ℝ ↦
      ∫⁻ s : ℝ, A.indicator (fun q : ℝ × ℝ ↦ ker q.1 q.2 * u q.2) (t, s) :=
    Measurable.lintegral_prod_right' ((hker.mul (hu.comp measurable_snd)).indicator hA)
  have heq : (fun t : ℝ ↦ ∫⁻ s in Ioo (0 : ℝ) t, ker t s * u s) =
      fun t : ℝ ↦ ∫⁻ s : ℝ, A.indicator (fun q : ℝ × ℝ ↦ ker q.1 q.2 * u q.2) (t, s) := by
    ext t
    rw [← lintegral_indicator measurableSet_Ioo]
    refine lintegral_congr fun s ↦ ?_
    by_cases hs : s ∈ Ioo (0 : ℝ) t
    · simp [hs, show (t, s) ∈ A from mem_Ioo.1 hs]
    · simp [hs, show (t, s) ∉ A from fun h ↦ hs (mem_Ioo.2 h)]
  rw [heq]; exact hlint

private theorem measurable_lintegral_timeIoo_ker (T : ℝ≥0∞) {ker : ℝ → ℝ → ℝ≥0∞}
    (hker : Measurable (Function.uncurry ker)) :
    Measurable fun s : ℝ ↦ ∫⁻ t in timeIoo T ∩ Ioi s, ker t s := by
  let B : Set (ℝ × ℝ) := {q | q.2 < q.1}
  have hlint : Measurable fun s : ℝ ↦
      ∫⁻ t, B.indicator (Function.uncurry ker) (t, s) ∂(volume.restrict (timeIoo T)) :=
    Measurable.lintegral_prod_left'
      (hker.indicator (measurableSet_lt measurable_snd measurable_fst))
  have heq : (fun s : ℝ ↦ ∫⁻ t in timeIoo T ∩ Ioi s, ker t s) =
      fun s : ℝ ↦
        ∫⁻ t, B.indicator (Function.uncurry ker) (t, s) ∂(volume.restrict (timeIoo T)) := by
    ext s
    rw [← lintegral_indicator ((measurableSet_timeIoo T).inter measurableSet_Ioi),
      ← lintegral_indicator (measurableSet_timeIoo T)]
    refine lintegral_congr fun t ↦ ?_
    by_cases htT : t ∈ timeIoo T <;> by_cases hst : s < t <;> simp [htT, hst, B]
  rw [heq]; exact hlint

private theorem aestronglyMeasurable_ksWeightedBilinCoeff_1D {L : Fin 1 → ℝ}
    (hL : ∀ j : Fin 1, 0 < L j) {T : ℝ≥0∞} (W : KSWeight L T) {p : ℝ} (hp0 : 0 < p)
    (F G : SpaceTimePMX 1 T (-p) (2 + p)) (k : Fin 1 → ℤ) :
    AEStronglyMeasurable (fun t : ℝ ↦ ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k)
      (volume.restrict (timeIoo T)) := by
  by_cases hk : k = 0
  · subst hk; simpa using (aestronglyMeasurable_const (b := (0 : ℂ)))
  refine aestronglyMeasurable_ksWeightedBilinCoeff W k
    (aestronglyMeasurable_ksWeightedNonlinCoeff_1D hL W hp0 F G hk) fun t ht ↦ ?_
  have ht1 := mem_timeIoo.1 ht
  have hsub : Ioo (0 : ℝ) t ⊆ timeIoo T := by
    simpa [Real.coe_toNNReal t ht1.1.le] using
      Ioo_subset_timeIoo (ht1.2.le : (t.toNNReal : ℝ≥0∞) ≤ T)
  exact (integrableOn_ksWeightedNonlinCoeff_1D hL W hp0 F G hk).mono_set hsub

private theorem ksWeightedBilinCoeff_memX_1D {L : Fin 1 → ℝ} (hL : ∀ j : Fin 1, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (F G : SpaceTimePMX 1 T (-p) (2 + p)) :
    (∀ k : Fin 1 → ℤ,
      IntegrableOn (fun t : ℝ ↦ ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖)
        (timeIoo T) volume) ∧
      (Summable fun k : Fin 1 → ℤ ↦
        freqWeight (2 + p) k *
          ∫ t in timeIoo T, ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖) ∧
      (∑' k : Fin 1 → ℤ,
        freqWeight (2 + p) k *
          ∫ t in timeIoo T, ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖) ≤
        2 ^ (p - 1) * ksScaleMax L * ksKernelSumConst hL W (2 + 2 * p) *
          (normPM (-p) G.toFun * normX T (2 + p) F.toFun +
            normPM (-p) F.toFun * normX T (2 + p) G.toFun) := by
  have hsc := (ksScaleMax_pos hL).le
  have h2p := (Real.rpow_pos_of_pos zero_lt_two (p - 1)).le
  have hα : (2 + 2 * p) - 4 < -((1 : ℕ) : ℝ) := by norm_num; linarith
  have hkerC := (ksKernelSumConst_pos hL W hα).le
  have hcross_nn : 0 ≤ normPM (-p) G.toFun * normX T (2 + p) F.toFun +
      normPM (-p) F.toFun * normX T (2 + p) G.toFun :=
    add_nonneg (mul_nonneg (normPM_nonneg _ _) (normX_nonneg _ _ _))
      (mul_nonneg (normPM_nonneg _ _) (normX_nonneg _ _ _))
  let uF : ℝ → ℝ≥0∞ := (aemeasurable_sliceSum F).mk (sliceSum F)
  let uG : ℝ → ℝ≥0∞ := (aemeasurable_sliceSum G).mk (sliceSum G)
  have huF_meas := (aemeasurable_sliceSum F).measurable_mk
  have huG_meas := (aemeasurable_sliceSum G).measurable_mk
  have huF_ae := (aemeasurable_sliceSum F).ae_eq_mk
  have huG_ae := (aemeasurable_sliceSum G).ae_eq_mk
  have huF_lint : (∫⁻ s in timeIoo T, uF s) = ENNReal.ofReal (normX T (2 + p) F.toFun) := by
    rw [← lintegral_congr_ae huF_ae, lintegral_sliceSum F]
  have huG_lint : (∫⁻ s in timeIoo T, uG s) = ENNReal.ofReal (normX T (2 + p) G.toFun) := by
    rw [← lintegral_congr_ae huG_ae, lintegral_sliceSum G]
  let ker : (Fin 1 → ℤ) → ℝ → ℝ → ℝ≥0∞ := fun k t s ↦
    ENNReal.ofReal (Real.exp (W.w t.toNNReal k - W.w s.toNNReal k - (t - s) * ksSymbol L k))
  have hker_meas : ∀ k, Measurable (Function.uncurry (ker k)) := fun k ↦
    ENNReal.continuous_ofReal.measurable.comp <| Real.continuous_exp.measurable.comp <|
      (((W.w_measurable k).comp measurable_fst).sub
        ((W.w_measurable k).comp measurable_snd)).sub
        ((measurable_fst.sub measurable_snd).mul_const (ksSymbol L k))
  let K : (Fin 1 → ℤ) → ℝ≥0∞ := fun k ↦
    ENNReal.ofReal (if k = 0 then (0 : ℝ) else ‖intVec k‖ ^ (2 + 2 * p))
  let Cp : ℝ≥0∞ := ENNReal.ofReal (2 ^ (p - 1) * ksScaleMax L)
  have hmode_le : ∀ k : Fin 1 → ℤ,
      ENNReal.ofReal (freqWeight (2 + p) k) *
          ∫⁻ t in timeIoo T, ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖ₑ ≤
        Cp * ENNReal.ofReal (normPM (-p) G.toFun) *
            (K k * ∫⁻ t in timeIoo T, ∫⁻ s in Ioo (0 : ℝ) t, ker k t s * uF s) +
          Cp * ENNReal.ofReal (normPM (-p) F.toFun) *
            (K k * ∫⁻ t in timeIoo T, ∫⁻ s in Ioo (0 : ℝ) t, ker k t s * uG s) := by
    intro k
    by_cases hk : k = 0
    · subst hk; simp [K]
    have hK_eq : K k = ENNReal.ofReal (‖intVec k‖ ^ (2 + 2 * p)) := by simp [K, hk]
    have ht_bound : ∀ t ∈ timeIoo T,
        ENNReal.ofReal (freqWeight (2 + p) k) *
            ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖ₑ ≤
          Cp * ENNReal.ofReal (normPM (-p) G.toFun) *
              (K k * ∫⁻ s in Ioo (0 : ℝ) t, ker k t s * uF s) +
            Cp * ENNReal.ofReal (normPM (-p) F.toFun) *
              (K k * ∫⁻ s in Ioo (0 : ℝ) t, ker k t s * uG s) := by
      intro t ht
      have ht1 := mem_timeIoo.1 ht
      have htle : (t.toNNReal : ℝ≥0∞) ≤ T := ht1.2.le
      have hte : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht1.1.le
      have hsub : Ioo (0 : ℝ) t ⊆ timeIoo T := by simpa [hte] using Ioo_subset_timeIoo htle
      have h_ae_s : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) t),
          ENNReal.ofReal (freqWeight (2 + p) k) *
              ‖ksWeightedDuhamelIntegrand W F.toFun G.toFun t.toNNReal k s‖ₑ ≤
            Cp * ENNReal.ofReal (normPM (-p) G.toFun) * (K k * (ker k t s * uF s)) +
              Cp * ENNReal.ofReal (normPM (-p) F.toFun) * (K k * (ker k t s * uG s)) := by
        filter_upwards [ae_restrict_of_ae_restrict_of_subset hsub
            (ae_ksWeightedNonlinCoeff_x_enorm_le hL W hp0 F G hk),
          ae_restrict_of_ae_restrict_of_subset hsub huF_ae,
          ae_restrict_of_ae_restrict_of_subset hsub huG_ae] with s hs huFs huGs
        have hker_eq : ‖((Real.exp (W.w t.toNNReal k - W.w s.toNNReal k -
            ((t.toNNReal : ℝ) - s) * ksSymbol L k) : ℝ) : ℂ)‖ₑ = ker k t s := by
          rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, hte]
        calc
          ENNReal.ofReal (freqWeight (2 + p) k) *
              ‖ksWeightedDuhamelIntegrand W F.toFun G.toFun t.toNNReal k s‖ₑ
            = ker k t s * (ENNReal.ofReal (freqWeight (2 + p) k) *
                ‖ksWeightedNonlinCoeff W s.toNNReal (F.toFun s.toNNReal)
                  (G.toFun s.toNNReal) k‖ₑ) := by
              rw [ksWeightedDuhamelIntegrand_def, eNorm_mul, hker_eq]; ring
          _ ≤ ker k t s * (Cp * ENNReal.ofReal (‖intVec k‖ ^ (2 + 2 * p)) *
                (ENNReal.ofReal (normPM (-p) G.toFun) * sliceSum F s +
                  ENNReal.ofReal (normPM (-p) F.toFun) * sliceSum G s)) := by gcongr
          _ = _ := by rw [huFs, huGs, ← hK_eq]; ring
      have huF_s : Measurable (fun s : ℝ ↦ ker k t s * uF s) :=
        ((hker_meas k).comp (measurable_const.prodMk measurable_id)).mul huF_meas
      have huG_s : Measurable (fun s : ℝ ↦ ker k t s * uG s) :=
        ((hker_meas k).comp (measurable_const.prodMk measurable_id)).mul huG_meas
      calc
        ENNReal.ofReal (freqWeight (2 + p) k) *
            ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖ₑ
          ≤ ∫⁻ s in Ioo (0 : ℝ) t, ENNReal.ofReal (freqWeight (2 + p) k) *
              ‖ksWeightedDuhamelIntegrand W F.toFun G.toFun t.toNNReal k s‖ₑ := by
            rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
              ksWeightedBilinCoeff_eq_of_le W F.toFun G.toFun htle hk, hte]
            gcongr; exact eNorm_integral_le_lintegral_eNorm _
        _ ≤ ∫⁻ s in Ioo (0 : ℝ) t,
              Cp * ENNReal.ofReal (normPM (-p) G.toFun) * (K k * (ker k t s * uF s)) +
                Cp * ENNReal.ofReal (normPM (-p) F.toFun) * (K k * (ker k t s * uG s)) :=
            lintegral_mono_ae h_ae_s
        _ = _ := by
            rw [lintegral_add_left ((huF_s.const_mul _).const_mul _),
              lintegral_const_mul _ (huF_s.const_mul _), lintegral_const_mul _ huF_s,
              lintegral_const_mul _ (huG_s.const_mul _), lintegral_const_mul _ huG_s]
    have hmF := measurable_lintegral_Ioo_ker_mul (hker_meas k) huF_meas
    have hmG := measurable_lintegral_Ioo_ker_mul (hker_meas k) huG_meas
    calc
      ENNReal.ofReal (freqWeight (2 + p) k) *
          ∫⁻ t in timeIoo T, ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖ₑ
        = ∫⁻ t in timeIoo T, ENNReal.ofReal (freqWeight (2 + p) k) *
            ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖ₑ :=
          (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top).symm
      _ ≤ ∫⁻ t in timeIoo T,
            Cp * ENNReal.ofReal (normPM (-p) G.toFun) *
                (K k * ∫⁻ s in Ioo (0 : ℝ) t, ker k t s * uF s) +
              Cp * ENNReal.ofReal (normPM (-p) F.toFun) *
                (K k * ∫⁻ s in Ioo (0 : ℝ) t, ker k t s * uG s) :=
          setLIntegral_mono_ae' (measurableSet_timeIoo T) (Eventually.of_forall ht_bound)
      _ = _ := by
          rw [lintegral_add_left ((hmF.const_mul _).const_mul _),
            lintegral_const_mul _ (hmF.const_mul _), lintegral_const_mul _ hmF,
            lintegral_const_mul _ (hmG.const_mul _), lintegral_const_mul _ hmG]
  have hsum_term : ∀ (u : ℝ → ℝ≥0∞) (hu_meas : Measurable u),
      (∑' k : Fin 1 → ℤ, K k * ∫⁻ t in timeIoo T, ∫⁻ s in Ioo (0 : ℝ) t, ker k t s * u s) ≤
        ENNReal.ofReal (ksKernelSumConst hL W (2 + 2 * p)) * ∫⁻ s in timeIoo T, u s := by
    intro u hu_meas
    have hswap : ∀ k, (K k * ∫⁻ t in timeIoo T, ∫⁻ s in Ioo (0 : ℝ) t, ker k t s * u s) =
        ∫⁻ s in timeIoo T, (K k * ∫⁻ t in timeIoo T ∩ Ioi s, ker k t s) * u s := by
      intro k
      have hku : Measurable (Function.uncurry fun t s ↦ ker k t s * u s) :=
        (hker_meas k).mul (hu_meas.comp measurable_snd)
      rw [lintegral_triangle_swap T hku]
      have hinner : ∀ s, (∫⁻ t in timeIoo T ∩ Ioi s, ker k t s * u s) =
          (∫⁻ t in timeIoo T ∩ Ioi s, ker k t s) * u s := fun s ↦
        lintegral_mul_const (u s) ((hker_meas k).comp (measurable_id.prodMk measurable_const))
      simp_rw [hinner]
      have houter : Measurable fun s ↦ (∫⁻ t in timeIoo T ∩ Ioi s, ker k t s) * u s :=
        (measurable_lintegral_timeIoo_ker T (hker_meas k)).mul hu_meas
      rw [← lintegral_const_mul (K k) houter]
      exact lintegral_congr fun s ↦ by ring
    simp_rw [hswap]
    have hm_term : ∀ k : Fin 1 → ℤ,
        AEMeasurable (fun s : ℝ ↦ (K k * ∫⁻ t in timeIoo T ∩ Ioi s, ker k t s) * u s)
          (volume.restrict (timeIoo T)) := fun k ↦
      (((measurable_lintegral_timeIoo_ker T (hker_meas k)).const_mul (K k)).mul
        hu_meas).aemeasurable
    rw [← lintegral_tsum hm_term]
    simp_rw [ENNReal.tsum_mul_right]
    rw [← lintegral_const_mul'' _ hu_meas.aemeasurable]
    exact setLIntegral_mono_ae' (measurableSet_timeIoo T) (Eventually.of_forall fun s hs ↦
      mul_le_mul_of_nonneg_right (tsum_ksKernel_rpow_le hL hCase W (α := 2 + 2 * p) hα
        (mem_timeIoo.1 hs).1.le) bot_le)
  have htsum_enorm :
      (∑' k : Fin 1 → ℤ, ENNReal.ofReal (freqWeight (2 + p) k) *
          ∫⁻ t in timeIoo T, ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖ₑ) ≤
        ENNReal.ofReal (2 ^ (p - 1) * ksScaleMax L * ksKernelSumConst hL W (2 + 2 * p) *
          (normPM (-p) G.toFun * normX T (2 + p) F.toFun +
            normPM (-p) F.toFun * normX T (2 + p) G.toFun)) := by
    calc
      _ ≤ ∑' k : Fin 1 → ℤ,
            (Cp * ENNReal.ofReal (normPM (-p) G.toFun) *
                (K k * ∫⁻ t in timeIoo T, ∫⁻ s in Ioo (0 : ℝ) t, ker k t s * uF s) +
              Cp * ENNReal.ofReal (normPM (-p) F.toFun) *
                (K k * ∫⁻ t in timeIoo T, ∫⁻ s in Ioo (0 : ℝ) t, ker k t s * uG s)) :=
          tsum_le_tsum hmode_le
      _ = Cp * ENNReal.ofReal (normPM (-p) G.toFun) *
              (∑' k, K k * ∫⁻ t in timeIoo T, ∫⁻ s in Ioo (0 : ℝ) t, ker k t s * uF s) +
            Cp * ENNReal.ofReal (normPM (-p) F.toFun) *
              (∑' k, K k * ∫⁻ t in timeIoo T, ∫⁻ s in Ioo (0 : ℝ) t, ker k t s * uG s) := by
          rw [CompleteLattice.summable.tsum_add CompleteLattice.summable, ENNReal.tsum_mul_left,
            ENNReal.tsum_mul_left]
      _ ≤ Cp * ENNReal.ofReal (normPM (-p) G.toFun) *
              (ENNReal.ofReal (ksKernelSumConst hL W (2 + 2 * p)) * ∫⁻ s in timeIoo T, uF s) +
            Cp * ENNReal.ofReal (normPM (-p) F.toFun) *
              (ENNReal.ofReal (ksKernelSumConst hL W (2 + 2 * p)) * ∫⁻ s in timeIoo T, uG s) := by
          have := hsum_term uF huF_meas; have := hsum_term uG huG_meas; gcongr
      _ = _ := by
          rw [huF_lint, huG_lint, ENNReal.ofReal_mul (mul_nonneg (mul_nonneg h2p hsc) hkerC),
            ENNReal.ofReal_mul (mul_nonneg h2p hsc),
            ENNReal.ofReal_add (mul_nonneg (normPM_nonneg _ _) (normX_nonneg _ _ _))
              (mul_nonneg (normPM_nonneg _ _) (normX_nonneg _ _ _)),
            ENNReal.ofReal_mul (normPM_nonneg _ _), ENNReal.ofReal_mul (normPM_nonneg _ _)]
          dsimp only [Cp]; ring
  have hint_out : ∀ k : Fin 1 → ℤ,
      IntegrableOn (fun t : ℝ ↦ ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖)
        (timeIoo T) volume := fun k ↦
    (integrableOn_of_ennreal_mul_lt_top
      (aestronglyMeasurable_ksWeightedBilinCoeff_1D hL W hp0 F G k)
      (freqWeight_pos (2 + p) k)
      (((CompleteLattice.summable.le_tsum k fun _ _ ↦ zero_le).trans htsum_enorm).trans_lt
        ENNReal.ofReal_lt_top)).norm
  have hmode_enorm_eq : ∀ k : Fin 1 → ℤ,
      ENNReal.ofReal (freqWeight (2 + p) k *
          ∫ t in timeIoo T, ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖) =
        ENNReal.ofReal (freqWeight (2 + p) k) *
          ∫⁻ t in timeIoo T, ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖ₑ := fun k ↦ by
    rw [ENNReal.ofReal_mul (freqWeight_nonneg _ _),
      ofReal_integral_eq_lintegral_ofReal (hint_out k) (Eventually.of_forall fun _ ↦ norm_nonneg _)]
    congr 1; congr 1; ext t; rw [ofReal_norm]
  have htsum_ofReal_le :
      (∑' k : Fin 1 → ℤ, ENNReal.ofReal (freqWeight (2 + p) k *
          ∫ t in timeIoo T, ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖)) ≤
        ENNReal.ofReal (2 ^ (p - 1) * ksScaleMax L * ksKernelSumConst hL W (2 + 2 * p) *
          (normPM (-p) G.toFun * normX T (2 + p) F.toFun +
            normPM (-p) F.toFun * normX T (2 + p) G.toFun)) := by
    simpa only [hmode_enorm_eq] using htsum_enorm
  have hsum_out : Summable fun k : Fin 1 → ℤ ↦
      freqWeight (2 + p) k *
        ∫ t in timeIoo T, ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖ :=
    summable_ofReal_of_tsum_ne_top'
      (fun k ↦ mul_nonneg (freqWeight_nonneg _ _) (integral_nonneg fun _ ↦ norm_nonneg _))
      (htsum_ofReal_le.trans_lt ENNReal.ofReal_lt_top).ne
  have hle_real :
      (∑' k : Fin 1 → ℤ, freqWeight (2 + p) k *
          ∫ t in timeIoo T, ‖ksWeightedBilinCoeff W F.toFun G.toFun t.toNNReal k‖) ≤
        2 ^ (p - 1) * ksScaleMax L * ksKernelSumConst hL W (2 + 2 * p) *
          (normPM (-p) G.toFun * normX T (2 + p) F.toFun +
            normPM (-p) F.toFun * normX T (2 + p) G.toFun) := by
    rw [← ENNReal.ofReal_le_ofReal_iff
      (mul_nonneg (mul_nonneg (mul_nonneg h2p hsc) hkerC) hcross_nn),
      ENNReal.ofReal_tsum_of_nonneg
        (fun k ↦ mul_nonneg (freqWeight_nonneg _ _) (integral_nonneg fun _ ↦ norm_nonneg _))
        hsum_out]
    exact htsum_ofReal_le
  exact ⟨hint_out, hsum_out, hle_real⟩

/-! ### 4. Construction and Operator-Norm Bounds of `ksWeightedBilinPMX_1D` -/

private def ksWeightedBilinFun_1D {L : Fin 1 → ℝ} (hL : ∀ j : Fin 1, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (F G : SpaceTimePMX 1 T (-p) (2 + p)) : SpaceTimePMX 1 T (-p) (2 + p) :=
  SpaceTimePMX.ofModeTraj (fun t k ↦ ksWeightedBilinCoeff W F.toFun G.toFun t k)
    (fun t ↦ ksWeightedBilinCoeff_zero_mode W F.toFun G.toFun t)
    (fun t ht k ↦ by simp [ksWeightedBilinCoeff_def, ht])
    (fun k ↦ aestronglyMeasurable_ksWeightedBilinCoeff_1D hL W hp0 F G k)
    (M := 2 ^ (p - 1) * W.C₁ * ksScaleMax L *
      (normPM (-p) G.toFun * normX T (2 + p) F.toFun +
        normPM (-p) F.toFun * normX T (2 + p) G.toFun))
    (fun t k hk ↦ normPM_ksWeightedBilinCoeff_1D_le hL W hp0 F G t hk)
    (ksWeightedBilinCoeff_memX_1D hL hCase W hp0 hp1 F G).1
    (ksWeightedBilinCoeff_memX_1D hL hCase W hp0 hp1 F G).2.1

private theorem normPM_ksWeightedBilinFun_1D_le {L : Fin 1 → ℝ} (hL : ∀ j : Fin 1, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (F G : SpaceTimePMX 1 T (-p) (2 + p)) :
    normPM (-p) (ksWeightedBilinFun_1D hL hCase W hp0 hp1 F G).toFun ≤
      2 ^ (p - 1) * W.C₁ * ksScaleMax L * ‖F‖ * ‖G‖ := by
  have := (ksScaleMax_pos hL).le; have := W.C₁_pos.le
  refine normPM_le (by positivity) fun t k hk ↦ ?_
  rw [SpaceTimePMX.toFun_eq_coe]
  dsimp only [ksWeightedBilinFun_1D]
  rw [SpaceTimePMX.fourierCoeffDist_ofModeTraj]
  have hcross := cross_prod_le_norm_mul F G
  refine (normPM_ksWeightedBilinCoeff_1D_le hL W hp0 F G t hk).trans ?_
  exact (mul_le_mul_of_nonneg_left hcross (by positivity)).trans_eq (by ring)

private theorem normX_ksWeightedBilinFun_1D_le {L : Fin 1 → ℝ} (hL : ∀ j : Fin 1, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (F G : SpaceTimePMX 1 T (-p) (2 + p)) :
    normX T (2 + p) (ksWeightedBilinFun_1D hL hCase W hp0 hp1 F G).toFun ≤
      2 ^ (p - 1) * ksScaleMax L * ksKernelSumConst hL W (2 + 2 * p) * ‖F‖ * ‖G‖ := by
  have := (ksScaleMax_pos hL).le
  have hkerC := (ksKernelSumConst_pos hL W (by norm_num; linarith :
    (2 + 2 * p) - 4 < -((1 : ℕ) : ℝ))).le
  rw [normX_def]
  simp only [ksWeightedBilinFun_1D, SpaceTimePMX.toFun_eq_coe,
    SpaceTimePMX.fourierCoeffDist_ofModeTraj]
  have hcross := cross_prod_le_norm_mul F G
  refine (ksWeightedBilinCoeff_memX_1D hL hCase W hp0 hp1 F G).2.2.trans ?_
  exact (mul_le_mul_of_nonneg_left hcross (by positivity)).trans_eq (by ring)

private theorem norm_ksWeightedBilinFun_1D_le {L : Fin 1 → ℝ} (hL : ∀ j : Fin 1, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (F G : SpaceTimePMX 1 T (-p) (2 + p)) :
    ‖ksWeightedBilinFun_1D hL hCase W hp0 hp1 F G‖ ≤
      (2 ^ (p - 1) * ksScaleMax L * (W.C₁ + ksKernelSumConst hL W (2 + 2 * p))) *
        ‖F‖ * ‖G‖ := by
  rw [SpaceTimePMX.norm_def]
  linarith [normPM_ksWeightedBilinFun_1D_le hL hCase W hp0 hp1 F G,
    normX_ksWeightedBilinFun_1D_le hL hCase W hp0 hp1 F G]

private theorem ksWeightedBilinCoeff_add_left {L : Fin 1 → ℝ} (hL : ∀ j : Fin 1, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) {p : ℝ} (hp0 : 0 < p)
    (F₁ F₂ G : SpaceTimePMX 1 T (-p) (2 + p)) (t : NNReal) (k : Fin 1 → ℤ) :
    ksWeightedBilinCoeff W (F₁ + F₂).toFun G.toFun t k =
      ksWeightedBilinCoeff W F₁.toFun G.toFun t k +
        ksWeightedBilinCoeff W F₂.toFun G.toFun t k := by
  by_cases hkt : k = 0 ∨ T < (t : ℝ≥0∞)
  · simp [ksWeightedBilinCoeff_def, hkt]
  push Not at hkt; rcases hkt with ⟨hk, htle⟩
  rw [ksWeightedBilinCoeff_eq_of_le W _ _ htle hk, ksWeightedBilinCoeff_eq_of_le W _ _ htle hk,
    ksWeightedBilinCoeff_eq_of_le W _ _ htle hk]
  have hae : ksWeightedDuhamelIntegrand W (F₁ + F₂).toFun G.toFun t k =ᵐ[
      volume.restrict (Ioo 0 (t : ℝ))] fun s ↦
      ksWeightedDuhamelIntegrand W F₁.toFun G.toFun t k s +
        ksWeightedDuhamelIntegrand W F₂.toFun G.toFun t k s := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_timeIoo htle)
        (ae_summable_ksWeightedNonlinTerm_1D hL W hp0 F₁ G),
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_timeIoo htle)
        (ae_summable_ksWeightedNonlinTerm_1D hL W hp0 F₂ G)] with s hs1 hs2
    have hc : ksWeightedNonlinCoeff W s.toNNReal ((F₁ + F₂).toFun s.toNNReal)
          (G.toFun s.toNNReal) k =
        ksWeightedNonlinCoeff W s.toNNReal (F₁.toFun s.toNNReal) (G.toFun s.toNNReal) k +
          ksWeightedNonlinCoeff W s.toNNReal (F₂.toFun s.toNNReal) (G.toFun s.toNNReal) k := by
      simp only [ksWeightedNonlinCoeff_def, SpaceTimePMX.toFun_eq_coe, SpaceTimePMX.add_apply,
        ksWeightedNonlinTerm_add_left]
      exact (hs1 k hk).tsum_add (hs2 k hk)
    simp only [ksWeightedDuhamelIntegrand_def, hc, mul_add]
  rw [integral_congr_ae hae, integral_add
    (integrableOn_ksWeightedDuhamelIntegrand_1D hL W hp0 F₁ G htle hk)
    (integrableOn_ksWeightedDuhamelIntegrand_1D hL W hp0 F₂ G htle hk)]

private theorem ksWeightedBilinCoeff_add_right {L : Fin 1 → ℝ} (hL : ∀ j : Fin 1, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) {p : ℝ} (hp0 : 0 < p)
    (F G₁ G₂ : SpaceTimePMX 1 T (-p) (2 + p)) (t : NNReal) (k : Fin 1 → ℤ) :
    ksWeightedBilinCoeff W F.toFun (G₁ + G₂).toFun t k =
      ksWeightedBilinCoeff W F.toFun G₁.toFun t k +
        ksWeightedBilinCoeff W F.toFun G₂.toFun t k := by
  by_cases hkt : k = 0 ∨ T < (t : ℝ≥0∞)
  · simp [ksWeightedBilinCoeff_def, hkt]
  push Not at hkt; rcases hkt with ⟨hk, htle⟩
  rw [ksWeightedBilinCoeff_eq_of_le W _ _ htle hk, ksWeightedBilinCoeff_eq_of_le W _ _ htle hk,
    ksWeightedBilinCoeff_eq_of_le W _ _ htle hk]
  have hae : ksWeightedDuhamelIntegrand W F.toFun (G₁ + G₂).toFun t k =ᵐ[
      volume.restrict (Ioo 0 (t : ℝ))] fun s ↦
      ksWeightedDuhamelIntegrand W F.toFun G₁.toFun t k s +
        ksWeightedDuhamelIntegrand W F.toFun G₂.toFun t k s := by
    filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_timeIoo htle)
        (ae_summable_ksWeightedNonlinTerm_1D hL W hp0 F G₁),
      ae_restrict_of_ae_restrict_of_subset (Ioo_subset_timeIoo htle)
        (ae_summable_ksWeightedNonlinTerm_1D hL W hp0 F G₂)] with s hs1 hs2
    have hc : ksWeightedNonlinCoeff W s.toNNReal (F.toFun s.toNNReal)
          ((G₁ + G₂).toFun s.toNNReal) k =
        ksWeightedNonlinCoeff W s.toNNReal (F.toFun s.toNNReal) (G₁.toFun s.toNNReal) k +
          ksWeightedNonlinCoeff W s.toNNReal (F.toFun s.toNNReal) (G₂.toFun s.toNNReal) k := by
      simp only [ksWeightedNonlinCoeff_def, SpaceTimePMX.toFun_eq_coe, SpaceTimePMX.add_apply,
        ksWeightedNonlinTerm_add_right]
      exact (hs1 k hk).tsum_add (hs2 k hk)
    simp only [ksWeightedDuhamelIntegrand_def, hc, mul_add]
  rw [integral_congr_ae hae, integral_add
    (integrableOn_ksWeightedDuhamelIntegrand_1D hL W hp0 F G₁ htle hk)
    (integrableOn_ksWeightedDuhamelIntegrand_1D hL W hp0 F G₂ htle hk)]

private theorem ksWeightedBilinCoeff_smul_left {L : Fin 1 → ℝ} {T : ℝ≥0∞} (W : KSWeight L T)
    {p : ℝ} (c : ℂ) (F G : SpaceTimePMX 1 T (-p) (2 + p)) (t : NNReal) (k : Fin 1 → ℤ) :
    ksWeightedBilinCoeff W (c • F).toFun G.toFun t k =
      c * ksWeightedBilinCoeff W F.toFun G.toFun t k := by
  by_cases hkt : k = 0 ∨ T < (t : ℝ≥0∞)
  · simp [ksWeightedBilinCoeff_def, hkt]
  push Not at hkt; rcases hkt with ⟨hk, htle⟩
  rw [ksWeightedBilinCoeff_eq_of_le W _ _ htle hk, ksWeightedBilinCoeff_eq_of_le W _ _ htle hk]
  have hint_eq : ∀ s : ℝ, ksWeightedDuhamelIntegrand W (c • F).toFun G.toFun t k s =
      c * ksWeightedDuhamelIntegrand W F.toFun G.toFun t k s := fun s ↦ by
    simp only [ksWeightedDuhamelIntegrand_def, ksWeightedNonlinCoeff_def,
      SpaceTimePMX.toFun_eq_coe, SpaceTimePMX.smul_apply, ksWeightedNonlinTerm_smul_left,
      tsum_mul_left]
    ring
  simp_rw [hint_eq]; exact integral_const_mul c _

private theorem ksWeightedBilinCoeff_smul_right {L : Fin 1 → ℝ} {T : ℝ≥0∞} (W : KSWeight L T)
    {p : ℝ} (c : ℂ) (F G : SpaceTimePMX 1 T (-p) (2 + p)) (t : NNReal) (k : Fin 1 → ℤ) :
    ksWeightedBilinCoeff W F.toFun (c • G).toFun t k =
      c * ksWeightedBilinCoeff W F.toFun G.toFun t k := by
  by_cases hkt : k = 0 ∨ T < (t : ℝ≥0∞)
  · simp [ksWeightedBilinCoeff_def, hkt]
  push Not at hkt; rcases hkt with ⟨hk, htle⟩
  rw [ksWeightedBilinCoeff_eq_of_le W _ _ htle hk, ksWeightedBilinCoeff_eq_of_le W _ _ htle hk]
  have hint_eq : ∀ s : ℝ, ksWeightedDuhamelIntegrand W F.toFun (c • G).toFun t k s =
      c * ksWeightedDuhamelIntegrand W F.toFun G.toFun t k s := fun s ↦ by
    simp only [ksWeightedDuhamelIntegrand_def, ksWeightedNonlinCoeff_def,
      SpaceTimePMX.toFun_eq_coe, SpaceTimePMX.smul_apply, ksWeightedNonlinTerm_smul_right,
      tsum_mul_left]
    ring
  simp_rw [hint_eq]; exact integral_const_mul c _

private def ksWeightedBilinLinear_1D {L : Fin 1 → ℝ} (hL : ∀ j : Fin 1, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    SpaceTimePMX 1 T (-p) (2 + p) →ₗ[ℂ] SpaceTimePMX 1 T (-p) (2 + p) →ₗ[ℂ]
      SpaceTimePMX 1 T (-p) (2 + p) where
  toFun F :=
    { toFun := fun G ↦ ksWeightedBilinFun_1D hL hCase W hp0 hp1 F G
      map_add' := fun G₁ G₂ ↦ by
        ext1; funext t; apply PeriodicDist.ext_fourierCoeff; intro k
        simp only [ksWeightedBilinFun_1D, SpaceTimePMX.toFun_eq_coe, SpaceTimePMX.add_apply,
          fourierCoeffDist_add, SpaceTimePMX.fourierCoeffDist_ofModeTraj]
        exact ksWeightedBilinCoeff_add_right hL W hp0 F G₁ G₂ t k
      map_smul' := fun c G ↦ by
        ext1; funext t; apply PeriodicDist.ext_fourierCoeff; intro k
        simp only [ksWeightedBilinFun_1D, SpaceTimePMX.toFun_eq_coe, SpaceTimePMX.smul_apply,
          fourierCoeffDist_smul, RingHom.id_apply, smul_eq_mul,
          SpaceTimePMX.fourierCoeffDist_ofModeTraj]
        exact ksWeightedBilinCoeff_smul_right W c F G t k }
  map_add' F₁ F₂ := by
    ext1 G; ext1; funext t; apply PeriodicDist.ext_fourierCoeff; intro k
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, ksWeightedBilinFun_1D,
      SpaceTimePMX.toFun_eq_coe, SpaceTimePMX.add_apply, fourierCoeffDist_add,
      SpaceTimePMX.fourierCoeffDist_ofModeTraj]
    exact ksWeightedBilinCoeff_add_left hL W hp0 F₁ F₂ G t k
  map_smul' c F := by
    ext1 G; ext1; funext t; apply PeriodicDist.ext_fourierCoeff; intro k
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, RingHom.id_apply,
      ksWeightedBilinFun_1D, SpaceTimePMX.toFun_eq_coe, SpaceTimePMX.smul_apply,
      fourierCoeffDist_smul, smul_eq_mul, SpaceTimePMX.fourierCoeffDist_ofModeTraj]
    exact ksWeightedBilinCoeff_smul_left W c F G t k

/-- Continuous bilinear weighted Duhamel operator
`B_W : SpaceTimePMX 1 T (-p) (2 + p) →L[ℂ] SpaceTimePMX 1 T (-p) (2 + p) →L[ℂ]
SpaceTimePMX 1 T (-p) (2 + p)` for any `W : KSWeight L T` and `p ∈ (0, 1/2)`. -/
def ksWeightedBilinPMX_1D {L : Fin 1 → ℝ} (hL : ∀ j : Fin 1, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    SpaceTimePMX 1 T (-p) (2 + p) →L[ℂ] SpaceTimePMX 1 T (-p) (2 + p) →L[ℂ]
      SpaceTimePMX 1 T (-p) (2 + p) :=
  (ksWeightedBilinLinear_1D hL hCase W hp0 hp1).mkContinuous₂
    (2 ^ (p - 1) * ksScaleMax L * (W.C₁ + ksKernelSumConst hL W (2 + 2 * p)))
    (fun F G ↦ norm_ksWeightedBilinFun_1D_le hL hCase W hp0 hp1 F G)

/-- Fourier coefficients of `ksWeightedBilinPMX_1D hL hCase W hp0 hp1 F G t` equal
`ksWeightedBilinCoeff W F.toFun G.toFun t`. -/
@[simp] theorem fourierCoeffDist_ksWeightedBilinPMX_1D {L : Fin 1 → ℝ}
    (hL : ∀ j : Fin 1, 0 < L j) {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (F G : SpaceTimePMX 1 T (-p) (2 + p))
    (t : NNReal) (k : Fin 1 → ℤ) :
    fourierCoeffDist (ksWeightedBilinPMX_1D hL hCase W hp0 hp1 F G t) k =
      ksWeightedBilinCoeff W F.toFun G.toFun t k := by
  change fourierCoeffDist (ksWeightedBilinFun_1D hL hCase W hp0 hp1 F G t) k = _
  simp [ksWeightedBilinFun_1D]

/-- The `\mathcal{PM}^{-p}` bilinear bound \eqref{BFGPM-p} on `ksWeightedBilinPMX_1D`. -/
theorem normPM_ksWeightedBilinPMX_1D_le {L : Fin 1 → ℝ} (hL : ∀ j : Fin 1, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (F G : SpaceTimePMX 1 T (-p) (2 + p)) :
    normPM (-p) (ksWeightedBilinPMX_1D hL hCase W hp0 hp1 F G).toFun ≤
      2 ^ (p - 1) * W.C₁ * ksScaleMax L * ‖F‖ * ‖G‖ :=
  normPM_ksWeightedBilinFun_1D_le hL hCase W hp0 hp1 F G

/-- The `\mathcal{X}^{2+p}` bilinear bound \eqref{BFGX2andp1} on `ksWeightedBilinPMX_1D`. -/
theorem normX_ksWeightedBilinPMX_1D_le {L : Fin 1 → ℝ} (hL : ∀ j : Fin 1, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (F G : SpaceTimePMX 1 T (-p) (2 + p)) :
    normX T (2 + p) (ksWeightedBilinPMX_1D hL hCase W hp0 hp1 F G).toFun ≤
      2 ^ (p - 1) * ksScaleMax L * ksKernelSumConst hL W (2 + 2 * p) * ‖F‖ * ‖G‖ :=
  normX_ksWeightedBilinFun_1D_le hL hCase W hp0 hp1 F G

/-- Full `SpaceTimePMX` bilinear bound on `ksWeightedBilinPMX_1D`. -/
theorem norm_ksWeightedBilinPMX_1D_le {L : Fin 1 → ℝ} (hL : ∀ j : Fin 1, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (F G : SpaceTimePMX 1 T (-p) (2 + p)) :
    ‖ksWeightedBilinPMX_1D hL hCase W hp0 hp1 F G‖ ≤
      (2 ^ (p - 1) * ksScaleMax L * (W.C₁ + ksKernelSumConst hL W (2 + 2 * p))) *
        ‖F‖ * ‖G‖ :=
  norm_ksWeightedBilinFun_1D_le hL hCase W hp0 hp1 F G

/-- Operator-norm bound on `ksWeightedBilinPMX_1D`. -/
theorem opNorm_ksWeightedBilinPMX_1D_le {L : Fin 1 → ℝ} (hL : ∀ j : Fin 1, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ‖ksWeightedBilinPMX_1D hL hCase W hp0 hp1‖ ≤
      2 ^ (p - 1) * ksScaleMax L * (W.C₁ + ksKernelSumConst hL W (2 + 2 * p)) := by
  refine ContinuousLinearMap.opNorm_le_of_bilinear_bound _ ?_
    (norm_ksWeightedBilinPMX_1D_le hL hCase W hp0 hp1)
  have := (ksScaleMax_pos hL).le; have := W.C₁_pos.le
  have := (ksKernelSumConst_pos hL W (by norm_num; linarith :
    (2 + 2 * p) - 4 < -((1 : ℕ) : ℝ))).le
  positivity

/-! ### 5. Weighted Existence, Unweighting, and Theorem 6 -/

/-- Weighted small-data fixed-point existence in `SpaceTimePMX 1 T (-p) (2 + p)` for any
admissible `KSWeight L T`. -/
theorem ksWeightedSolPMX_1D_exists {L : Fin 1 → ℝ} (hL : ∀ j : Fin 1, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ ψ₀ : ZeroMeanPM 1 ℂ (-p), ‖ψ₀‖ < ε →
      ∃ V : SpaceTimePMX 1 T (-p) (2 + p),
        V = ksWeightedSemigroupPMX hL hCase W
            (by norm_num; linarith : (2 + p) - (-p) - 4 < -((1 : ℕ) : ℝ)) ψ₀ -
          (2 : ℂ)⁻¹ • ksWeightedBilinPMX_1D hL hCase W hp0 hp1 V V ∧
        ‖V‖ ≤ 2 * ‖ksWeightedSemigroupPMX hL hCase W
            (by norm_num; linarith : (2 + p) - (-p) - 4 < -((1 : ℕ) : ℝ)) ψ₀‖ := by
  have hm : (2 + p) - (-p) - 4 < -((1 : ℕ) : ℝ) := by norm_num; linarith
  have hα : (2 + 2 * p) - 4 < -((1 : ℕ) : ℝ) := by norm_num; linarith
  have := ksScaleMax_pos hL; have := W.C₁_pos; have := ksKernelSumConst_pos hL W hα
  set C_lin : ℝ := W.C₁ + ksKernelSumConst hL W (2 + 2 * p)
  set B := (-(2 : ℂ)⁻¹) • ksWeightedBilinPMX_1D hL hCase W hp0 hp1
  set η : ℝ := (1 / 2 : ℝ) * (2 ^ (p - 1) * ksScaleMax L * C_lin)
  have hη : 0 < η := by positivity
  have hB : ‖B‖ ≤ η := by
    rw [show B = (-(2 : ℂ)⁻¹) • ksWeightedBilinPMX_1D hL hCase W hp0 hp1 from rfl, norm_smul,
      norm_neg, norm_inv, Complex.norm_ofNat]
    simpa only [η, one_div] using mul_le_mul_of_nonneg_left
      (opNorm_ksWeightedBilinPMX_1D_le hL hCase W hp0 hp1) (by norm_num)
  refine ⟨1 / (4 * η * C_lin), by positivity, fun ψ₀ hψ₀ ↦ ?_⟩
  set x₀ := ksWeightedSemigroupPMX hL hCase W hm ψ₀
  have hx₀_le : ‖x₀‖ ≤ C_lin * ‖ψ₀‖ := by
    simpa [C_lin, show (2 + p) - (-p) = 2 + 2 * p by ring] using
      norm_ksWeightedSemigroupPMX_le hL hCase W hm ψ₀
  have hx₀ : 4 * η * ‖x₀‖ < 1 := calc
    4 * η * ‖x₀‖ ≤ 4 * η * (C_lin * ‖ψ₀‖) := by gcongr
    _ = (4 * η * C_lin) * ‖ψ₀‖ := by ring
    _ < (4 * η * C_lin) * (1 / (4 * η * C_lin)) := by gcongr
    _ = 1 := mul_one_div_cancel (by positivity)
  obtain ⟨_, V, hV_fix, _, hV_le⟩ := bilinear_fixed_point B hη hB x₀ hx₀
  refine ⟨V, ?_, hV_le⟩
  calc
    V = x₀ + B V V := hV_fix
    _ = x₀ - (2 : ℂ)⁻¹ • ksWeightedBilinPMX_1D hL hCase W hp0 hp1 V V := by
        simp [B, neg_smul, sub_eq_add_neg]

/-- Unweighting and zero-mode lifting: any fixed point `V` of the weighted 1D equation unweights
via `unweightPMX W V` and lifts via `liftZeroMeanTraj` to a full mild solution
`IsMildKSSolution L T φ₀`. -/
theorem ksWeightedSolPMX_1D_mild {L : Fin 1 → ℝ} (hL : ∀ j : Fin 1, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (φ₀ : PeriodicDist 1 ℂ) (ψ₀ : ZeroMeanPM 1 ℂ (-p))
    (hφ₀ : ∀ k : Fin 1 → ℤ, k ≠ 0 → fourierCoeffDist φ₀ k = fourierCoeffDist ψ₀.toDist k)
    {V : SpaceTimePMX 1 T (-p) (2 + p)}
    (hV : V = ksWeightedSemigroupPMX hL hCase W
        (by norm_num; linarith : (2 + p) - (-p) - 4 < -((1 : ℕ) : ℝ)) ψ₀ -
      (2 : ℂ)⁻¹ • ksWeightedBilinPMX_1D hL hCase W hp0 hp1 V V) :
    IsMildKSSolution L T φ₀ (liftZeroMeanTraj L T φ₀ (unweightPMX W V).toFun) := by
  let ψ : SpaceTimePMX 1 T (-p) (2 + p) := unweightPMX W V
  have hunw : ∀ s : NNReal, unweightDist W s (V s) = (unweightPMX W V) s := fun s ↦ by
    apply PeriodicDist.ext_fourierCoeff; intro k
    rw [fourierCoeffDist_unweightPMX, fourierCoeffDist_unweightDist]
  refine isMildKSSolution_liftZeroMeanTraj L T φ₀ (fun t ↦ ψ.mean_zero t) ?_ ?_
  · intro t ht k hk
    have hsumV : ∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) (t : ℝ)),
        Summable fun j : Fin 1 → ℤ ↦
          ksWeightedNonlinTerm W s.toNNReal (V.toFun s.toNNReal) (V.toFun s.toNNReal) k j := by
      filter_upwards [ae_restrict_of_ae_restrict_of_subset (Ioo_subset_timeIoo ht)
        (ae_summable_ksWeightedNonlinTerm_1D hL W hp0 V V)] with s hs
      simpa only [SpaceTimePMX.toFun_eq_coe] using hs k hk
    have heqV : fourierCoeffDist (V.toFun t) k =
        ksWeightedLinCoeff W φ₀ t k - (2 : ℂ)⁻¹ * ksWeightedBilinCoeff W V.toFun V.toFun t k := by
      have hcongr :=
        congrArg (fun F : SpaceTimePMX 1 T (-p) (2 + p) ↦ fourierCoeffDist (F t) k) hV
      simp only [SpaceTimePMX.sub_apply, SpaceTimePMX.smul_apply, fourierCoeffDist_sub,
        fourierCoeffDist_smul, smul_eq_mul, fourierCoeffDist_ksWeightedSemigroupPMX,
        fourierCoeffDist_ksWeightedBilinPMX_1D] at hcongr
      rw [ksWeightedLinCoeff_eq_of_le W ψ₀.toDist ht hk, ← hφ₀ k hk,
        ← ksWeightedLinCoeff_eq_of_le W φ₀ ht hk] at hcongr
      simpa only [SpaceTimePMX.toFun_eq_coe] using hcongr
    have hmild := unweight_mild_eq W φ₀ V.toFun ht hk hsumV
      (integrableOn_ksWeightedDuhamelIntegrand_1D hL W hp0 V V ht hk) heqV
    simpa only [SpaceTimePMX.toFun_eq_coe, hunw] using hmild
  · intro t ht
    exact ksNonlin_zero_mode_PMX L (by linarith : 2 ≤ (-p) + (2 + p)) ψ ht

/-- **Theorem 6** (`\label{n=1PseudomeasureTheorem}` in `arXiv:2308.08078`):
in dimension `n = 1`, for any `p ∈ (0, 1/2)` and time horizon `T` (`IsCaseA L ∨ T < ⊤`),
there exists `ε > 0` such that for any initial distribution `φ₀` with `meanZeroProj φ₀ ∈ PM^{-p}`
and `‖meanZeroProj φ₀‖_{PM^{-p}} < ε`, there exists a mild solution `φ` to
\eqref{KSEquationOriginal}, \eqref{data} satisfying
`meanZeroProj ∘ φ ∈ \mathcal{PM}^{-p} ∩ \mathcal{X}^{2+p}`. -/
theorem n1_pseudomeasure_theorem {L : Fin 1 → ℝ} (hL : ∀ j : Fin 1, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (φ₀ : PeriodicDist 1 ℂ)
      (hφ₀ : MemPseudomeasure (-p) (meanZeroProj φ₀)),
      ‖(⟨meanZeroProj φ₀, fourierCoeffDist_meanZeroProj_zero φ₀, hφ₀⟩ :
          ZeroMeanPM 1 ℂ (-p))‖ < ε →
      ∃ φ : NNReal → PeriodicDist 1 ℂ,
        MemPM (-p) (fun t ↦ meanZeroProj (φ t)) ∧
        MemX T (2 + p) (fun t ↦ meanZeroProj (φ t)) ∧
        IsMildKSSolution L T φ₀ φ := by
  obtain ⟨M₁, hM₁_ge, hM₁⟩ := exists_M1 hL hCase.symm
  obtain ⟨M₂, hM₂_pos, hM₂⟩ := exists_M2 hL
  let W : KSWeight L T := KSWeight.unweighted (zero_lt_one.trans_le hM₁_ge) hM₁ hM₂_pos hM₂
  obtain ⟨ε, hε, hEx⟩ := ksWeightedSolPMX_1D_exists hL hCase W hp0 hp1
  refine ⟨ε, hε, fun φ₀ hφ₀ hnorm ↦ ?_⟩
  let ψ₀ : ZeroMeanPM 1 ℂ (-p) := ⟨meanZeroProj φ₀, fourierCoeffDist_meanZeroProj_zero φ₀, hφ₀⟩
  obtain ⟨V, hV, _⟩ := hEx ψ₀ hnorm
  let ψ : SpaceTimePMX 1 T (-p) (2 + p) := unweightPMX W V
  let φ : NNReal → PeriodicDist 1 ℂ := liftZeroMeanTraj L T φ₀ ψ.toFun
  have hproj : (fun t ↦ meanZeroProj (φ t)) = ψ.toFun :=
    funext fun t ↦ meanZeroProj_liftZeroMeanTraj L T φ₀ ψ.mean_zero t
  refine ⟨φ, ?_, ?_, ?_⟩
  · rw [hproj]; exact ψ.mem_PM
  · rw [hproj]; exact ψ.mem_X
  · exact ksWeightedSolPMX_1D_mild hL hCase W hp0 hp1 φ₀ ψ₀
      (fun k hk ↦ (fourierCoeffDist_meanZeroProj_of_ne φ₀ hk).symm) hV

end Papers.arxiv_2308_08078
