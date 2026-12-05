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

public import Papers.arxiv_2308_08078.WienerLinear

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Bilinear Convolution Summability and Column Estimates (`Y^{-1}` / `X^3`)

This module establishes the space-time summability, measurability, Tonelli, and columnwise
`ℝ≥0∞` estimates for the weighted Kuramoto-Sivashinsky Duhamel bilinear term on
`SpaceTimeYX n T (-1) 3`, for arbitrary `KSWeight L T`.

## Main declarations

* `summable_ofReal_of_tsum_ne_top_yx`: summability of nonnegative real series with finite `ℝ≥0∞`
  `ofReal` sum.
* `lintegral_tsum_freqWeight3_eq`, `ae_summable_freqWeight3`,
  `ae_summable_ksWeightedNonlinTerm_YX`: a.e. convolution summability in `SpaceTimeYX n T (-1) 3`.
* `tsum_tsum_lintegral_wienerMajorant`: double sum of the time-integrated Wiener majorant.
* `integrableOn_ksWeightedNonlinCoeff_YX`, `integrableOn_ksWeightedDuhamelIntegrand_YX`:
  integrability of the weighted nonlinear coefficient and Duhamel integrand.
* `normY_ksWeightedBilinCoeff_col_le`, `lintegral_normX_ksWeightedBilinCoeff_col_le`:
  columnwise `Y^{-1}` and `X^3` `ℝ≥0∞` bounds on `ksWeightedBilinCoeff`.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2308_08078

open Fourier

/-- Summability of a nonnegative real family whose `ENNReal.ofReal` sum is finite. -/
theorem summable_ofReal_of_tsum_ne_top_yx {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hne : (∑' i : ι, ENNReal.ofReal (f i)) ≠ ⊤) : Summable f := by
  let g : ι → ℝ≥0 := fun i ↦ Real.toNNReal (f i)
  have hcoe : (∑' i : ι, (g i : ℝ≥0∞)) ≠ ⊤ := by simpa only [g, ENNReal.ofReal] using hne
  exact (NNReal.summable_coe.2 (ENNReal.tsum_coe_ne_top_iff_summable.1 hcoe)).congr fun i ↦
    Real.coe_toNNReal (f i) (hf i)

/-- Integral over `timeIoo T` of the modewise `X^3` density equals
`ENNReal.ofReal (normX T 3 F)`. -/
theorem lintegral_tsum_freqWeight3_eq {n : ℕ} {T : ℝ≥0∞} (F : SpaceTimeYX n T (-1) 3) :
    (∫⁻ s in timeIoo T, ∑' m : Fin n → ℤ,
        ENNReal.ofReal (freqWeight 3 m * ‖fourierCoeffDist (F s.toNNReal) m‖)) =
      ENNReal.ofReal (normX T 3 F.toFun) := by
  let μ := volume.restrict (timeIoo T)
  have hu_meas : ∀ m : Fin n → ℤ, AEMeasurable (fun s : ℝ ↦
      ENNReal.ofReal (freqWeight 3 m * ‖fourierCoeffDist (F s.toNNReal) m‖)) μ := fun m ↦ by
    have hmF : AEStronglyMeasurable (fun s : ℝ ↦ fourierCoeffDist (F s.toNNReal) m) μ := by
      simpa only [SpaceTimeYX.toFun_eq_coe] using F.meas m
    exact (hmF.norm.const_mul (freqWeight 3 m)).aemeasurable.ennreal_ofReal
  rw [lintegral_tsum hu_meas]
  have hmode : ∀ m : Fin n → ℤ,
      (∫⁻ s, ENNReal.ofReal (freqWeight 3 m * ‖fourierCoeffDist (F s.toNNReal) m‖) ∂μ) =
        ENNReal.ofReal (freqWeight 3 m * ∫ s in timeIoo T, ‖fourierCoeffDist (F s.toNNReal) m‖) :=
    fun m ↦ by
      have hm_int : IntegrableOn (fun s : ℝ ↦ ‖fourierCoeffDist (F s.toNNReal) m‖)
          (timeIoo T) volume := by
        simpa only [SpaceTimeYX.toFun_eq_coe] using ((memX_def T 3 _).1 F.mem_X).1 m
      have h1 : (fun s : ℝ ↦
          ENNReal.ofReal (freqWeight 3 m * ‖fourierCoeffDist (F s.toNNReal) m‖)) =
          fun s : ℝ ↦ ENNReal.ofReal (freqWeight 3 m) * ‖fourierCoeffDist (F s.toNNReal) m‖ₑ := by
        ext s; rw [ENNReal.ofReal_mul (freqWeight_nonneg 3 m), ofReal_norm]
      rw [h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ENNReal.ofReal_mul (freqWeight_nonneg 3 m)]
      congr 1
      rw [ofReal_integral_eq_lintegral_ofReal hm_int (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      congr 1; ext s; rw [ofReal_norm]
  simp_rw [hmode]
  have hXsum : Summable fun m : Fin n → ℤ ↦
      freqWeight 3 m * ∫ s in timeIoo T, ‖fourierCoeffDist (F s.toNNReal) m‖ := by
    simpa only [SpaceTimeYX.toFun_eq_coe] using ((memX_def T 3 _).1 F.mem_X).2
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun m ↦ mul_nonneg (freqWeight_nonneg 3 m) (integral_nonneg fun _ ↦ norm_nonneg _)) hXsum,
    normX_def]
  simp [SpaceTimeYX.toFun_eq_coe]

/-- For `F : SpaceTimeYX n T (-1) 3`, the `X^3` weight series `∑_m freqWeight 3 m * ‖F̂(s, m)‖`
is summable for a.e. `s ∈ timeIoo T`. -/
theorem ae_summable_freqWeight3 {n : ℕ} {T : ℝ≥0∞} (F : SpaceTimeYX n T (-1) 3) :
    ∀ᵐ s ∂volume.restrict (timeIoo T),
      Summable fun m : Fin n → ℤ ↦ freqWeight 3 m * ‖fourierCoeffDist (F s.toNNReal) m‖ := by
  let μ := volume.restrict (timeIoo T)
  have hu_meas : ∀ m : Fin n → ℤ, AEMeasurable (fun s : ℝ ↦
      ENNReal.ofReal (freqWeight 3 m * ‖fourierCoeffDist (F s.toNNReal) m‖)) μ := fun m ↦ by
    have hmF : AEStronglyMeasurable (fun s : ℝ ↦ fourierCoeffDist (F s.toNNReal) m) μ := by
      simpa only [SpaceTimeYX.toFun_eq_coe] using F.meas m
    exact (hmF.norm.const_mul (freqWeight 3 m)).aemeasurable.ennreal_ofReal
  have hlt : ∀ᵐ s ∂μ, (∑' m : Fin n → ℤ,
      ENNReal.ofReal (freqWeight 3 m * ‖fourierCoeffDist (F s.toNNReal) m‖)) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum hu_meas)
      ((lintegral_tsum_freqWeight3_eq F) ▸ ENNReal.ofReal_lt_top.ne)
  filter_upwards [hlt] with s hs
  exact summable_ofReal_of_tsum_ne_top_yx
    (fun m ↦ mul_nonneg (freqWeight_nonneg 3 m) (norm_nonneg _)) hs.ne

/-- For `F, G : SpaceTimeYX n T (-1) 3`, the weighted quadratic Fourier convolution converges
absolutely for a.e. `s ∈ timeIoo T` simultaneously for all nonzero frequencies `k ≠ 0`. -/
theorem ae_summable_ksWeightedNonlinTerm_YX {n : ℕ} [NeZero n] {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) (F G : SpaceTimeYX n T (-1) 3) :
    ∀ᵐ s ∂volume.restrict (timeIoo T), ∀ k : Fin n → ℤ, k ≠ 0 →
      Summable fun j : Fin n → ℤ ↦
        ksWeightedNonlinTerm W s.toNNReal (F s.toNNReal) (G s.toNNReal) k j := by
  filter_upwards [ae_summable_freqWeight3 F, ae_summable_freqWeight3 G] with s hsF hsG k hk
  have hsum_maj : Summable fun j : Fin n → ℤ ↦
      2 * ksScaleMax L * ‖intVec k‖ * wienerMajorant F G s k j := by
    have h1 : Summable fun j : Fin n → ℤ ↦
        (freqWeight 3 (k - j) * ‖fourierCoeffDist (F s.toNNReal) (k - j)‖) *
          normY (-1) G.toFun :=
      (hsF.comp_injective (Equiv.subLeft k).injective).mul_right _
    have h2 : Summable fun j : Fin n → ℤ ↦
        normY (-1) F.toFun * (freqWeight 3 j * ‖fourierCoeffDist (G s.toNNReal) j‖) :=
      hsG.mul_left _
    refine ((h1.add h2).mul_left (2 * ksScaleMax L * ‖intVec k‖)).of_nonneg_of_le
      (fun j ↦ mul_nonneg (by have := ksScaleMax_pos hL; positivity)
        (wienerMajorant_nonneg F G s k j)) fun j ↦ ?_
    rw [wienerMajorant_def]
    refine mul_le_mul_of_nonneg_left ?_ (by have := ksScaleMax_pos hL; positivity)
    refine add_le_add ?_ ?_
    · exact mul_le_mul_of_nonneg_left (SpaceTimeYX.freqWeight_mul_modeSup_le_normY G j)
        (mul_nonneg (freqWeight_nonneg _ _) (norm_nonneg _))
    · exact mul_le_mul_of_nonneg_right (SpaceTimeYX.freqWeight_mul_modeSup_le_normY F (k - j))
        (mul_nonneg (freqWeight_nonneg _ _) (norm_nonneg _))
  refine Summable.of_norm_bounded hsum_maj fun j ↦ ?_
  have hk_pos : 0 < ‖intVec k‖ := norm_intVec_pos_of_ne_zero hk
  have hle := freqWeight_neg_one_mul_ksWeightedNonlinTerm_le_all hL W s F G hk j
  rw [freqWeight_of_ne_zero (-1) hk, Real.rpow_neg_one] at hle
  have hmul := mul_le_mul_of_nonneg_left hle hk_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hk_pos.ne', one_mul] at hmul
  exact hmul.trans_eq (by ring)

private theorem aemeasurable_wienerMajorant {n : ℕ} {T : ℝ≥0∞}
    (F G : SpaceTimeYX n T (-1) 3) (k j : Fin n → ℤ) :
    AEMeasurable (fun s : ℝ ↦ ENNReal.ofReal (wienerMajorant F G s k j))
      (volume.restrict (timeIoo T)) := by
  have hmF : AEStronglyMeasurable (fun s : ℝ ↦ fourierCoeffDist (F s.toNNReal) (k - j))
      (volume.restrict (timeIoo T)) := by
    simpa only [SpaceTimeYX.toFun_eq_coe] using F.meas (k - j)
  have hmG : AEStronglyMeasurable (fun s : ℝ ↦ fourierCoeffDist (G s.toNNReal) j)
      (volume.restrict (timeIoo T)) := by
    simpa only [SpaceTimeYX.toFun_eq_coe] using G.meas j
  have h1 : AEStronglyMeasurable (fun s : ℝ ↦
      (freqWeight 3 (k - j) * ‖fourierCoeffDist (F s.toNNReal) (k - j)‖) *
        (freqWeight (-1) j * modeSup G.toFun j)) (volume.restrict (timeIoo T)) :=
    (hmF.norm.const_mul (freqWeight 3 (k - j))).mul_const _
  have h2 : AEStronglyMeasurable (fun s : ℝ ↦
      (freqWeight (-1) (k - j) * modeSup F.toFun (k - j)) *
        (freqWeight 3 j * ‖fourierCoeffDist (G s.toNNReal) j‖)) (volume.restrict (timeIoo T)) :=
    (hmG.norm.const_mul (freqWeight 3 j)).const_mul _
  exact ((h1.add h2).congr (Eventually.of_forall fun s ↦
    (wienerMajorant_def F G s k j).symm)).aemeasurable.ennreal_ofReal

private theorem lintegral_wienerMajorant_eq {n : ℕ} {T : ℝ≥0∞}
    (F G : SpaceTimeYX n T (-1) 3) (k j : Fin n → ℤ) :
    (∫⁻ s in timeIoo T, ENNReal.ofReal (wienerMajorant F G s k j)) =
      ENNReal.ofReal (freqWeight 3 (k - j) * ∫ s in timeIoo T,
          ‖fourierCoeffDist (F s.toNNReal) (k - j)‖) *
        ENNReal.ofReal (freqWeight (-1) j * modeSup G.toFun j) +
      ENNReal.ofReal (freqWeight (-1) (k - j) * modeSup F.toFun (k - j)) *
        ENNReal.ofReal (freqWeight 3 j *
          ∫ s in timeIoo T, ‖fourierCoeffDist (G s.toNNReal) j‖) := by
  let μ := volume.restrict (timeIoo T)
  have hmF : AEStronglyMeasurable (fun s : ℝ ↦ fourierCoeffDist (F s.toNNReal) (k - j)) μ := by
    simpa only [SpaceTimeYX.toFun_eq_coe] using F.meas (k - j)
  have hmG : AEStronglyMeasurable (fun s : ℝ ↦ fourierCoeffDist (G s.toNNReal) j) μ := by
    simpa only [SpaceTimeYX.toFun_eq_coe] using G.meas j
  have hiF : IntegrableOn (fun s : ℝ ↦ ‖fourierCoeffDist (F s.toNNReal) (k - j)‖)
      (timeIoo T) volume := by
    simpa only [SpaceTimeYX.toFun_eq_coe] using ((memX_def T 3 _).1 F.mem_X).1 (k - j)
  have hiG : IntegrableOn (fun s : ℝ ↦ ‖fourierCoeffDist (G s.toNNReal) j‖)
      (timeIoo T) volume := by
    simpa only [SpaceTimeYX.toFun_eq_coe] using ((memX_def T 3 _).1 G.mem_X).1 j
  have hae1 : AEMeasurable (fun s : ℝ ↦
      ENNReal.ofReal ((freqWeight 3 (k - j) * ‖fourierCoeffDist (F s.toNNReal) (k - j)‖) *
        (freqWeight (-1) j * modeSup G.toFun j))) μ :=
    ((hmF.norm.const_mul _).mul_const _).aemeasurable.ennreal_ofReal
  have hae2 : AEMeasurable (fun s : ℝ ↦
      ENNReal.ofReal ((freqWeight (-1) (k - j) * modeSup F.toFun (k - j)) *
        (freqWeight 3 j * ‖fourierCoeffDist (G s.toNNReal) j‖))) μ :=
    ((hmG.norm.const_mul _).const_mul _).aemeasurable.ennreal_ofReal
  have hsplit : (fun s : ℝ ↦ ENNReal.ofReal (wienerMajorant F G s k j)) =
      fun s : ℝ ↦
        ENNReal.ofReal ((freqWeight 3 (k - j) * ‖fourierCoeffDist (F s.toNNReal) (k - j)‖) *
          (freqWeight (-1) j * modeSup G.toFun j)) +
        ENNReal.ofReal ((freqWeight (-1) (k - j) * modeSup F.toFun (k - j)) *
          (freqWeight 3 j * ‖fourierCoeffDist (G s.toNNReal) j‖)) := by
    ext s
    rw [wienerMajorant_def]
    exact ENNReal.ofReal_add (mul_nonneg (mul_nonneg (freqWeight_nonneg _ _) (norm_nonneg _))
      (mul_nonneg (freqWeight_nonneg _ _) (modeSup_nonneg _ _)))
      (mul_nonneg (mul_nonneg (freqWeight_nonneg _ _) (modeSup_nonneg _ _))
        (mul_nonneg (freqWeight_nonneg _ _) (norm_nonneg _)))
  rw [hsplit, lintegral_add_left' hae1]
  congr 1
  · have heq : (fun s : ℝ ↦
        ENNReal.ofReal ((freqWeight 3 (k - j) * ‖fourierCoeffDist (F s.toNNReal) (k - j)‖) *
          (freqWeight (-1) j * modeSup G.toFun j))) =
        fun s : ℝ ↦
          ENNReal.ofReal (freqWeight 3 (k - j) * (freqWeight (-1) j * modeSup G.toFun j)) *
          ‖fourierCoeffDist (F s.toNNReal) (k - j)‖ₑ := by
      ext s
      rw [show (freqWeight 3 (k - j) * ‖fourierCoeffDist (F s.toNNReal) (k - j)‖) *
          (freqWeight (-1) j * modeSup G.toFun j) =
          (freqWeight 3 (k - j) * (freqWeight (-1) j * modeSup G.toFun j)) *
            ‖fourierCoeffDist (F s.toNNReal) (k - j)‖ by ring,
        ENNReal.ofReal_mul (mul_nonneg (freqWeight_nonneg _ _)
          (mul_nonneg (freqWeight_nonneg _ _) (modeSup_nonneg _ _))), ofReal_norm]
    have hhi : (∫⁻ a in timeIoo T, ‖fourierCoeffDist (F a.toNNReal) (k - j)‖ₑ) =
        ENNReal.ofReal (∫ s in timeIoo T, ‖fourierCoeffDist (F s.toNNReal) (k - j)‖) := by
      rw [ofReal_integral_eq_lintegral_ofReal hiF (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      congr 1; ext s; rw [ofReal_norm]
    rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hhi,
      ← ENNReal.ofReal_mul (mul_nonneg (freqWeight_nonneg _ _)
        (mul_nonneg (freqWeight_nonneg _ _) (modeSup_nonneg _ _))),
      ← ENNReal.ofReal_mul (mul_nonneg (freqWeight_nonneg _ _)
        (integral_nonneg fun _ ↦ norm_nonneg _))]
    congr 1; ring
  · have heq : (fun s : ℝ ↦
        ENNReal.ofReal ((freqWeight (-1) (k - j) * modeSup F.toFun (k - j)) *
          (freqWeight 3 j * ‖fourierCoeffDist (G s.toNNReal) j‖))) =
        fun s : ℝ ↦ ENNReal.ofReal (freqWeight (-1) (k - j) * modeSup F.toFun (k - j) *
            freqWeight 3 j) *
          ‖fourierCoeffDist (G s.toNNReal) j‖ₑ := by
      ext s
      rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (freqWeight_nonneg _ _)
          (modeSup_nonneg _ _)) (freqWeight_nonneg _ _)), ofReal_norm]
    have hhi : (∫⁻ a in timeIoo T, ‖fourierCoeffDist (G a.toNNReal) j‖ₑ) =
        ENNReal.ofReal (∫ s in timeIoo T, ‖fourierCoeffDist (G s.toNNReal) j‖) := by
      rw [ofReal_integral_eq_lintegral_ofReal hiG (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      congr 1; ext s; rw [ofReal_norm]
    rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hhi,
      ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (freqWeight_nonneg _ _)
        (modeSup_nonneg _ _)) (freqWeight_nonneg _ _)),
      ← ENNReal.ofReal_mul (mul_nonneg (freqWeight_nonneg _ _) (modeSup_nonneg _ _))]
    congr 1; ring

/-- Double series of the `timeIoo T`-integrated `wienerMajorant` equals
`normX T 3 F * normY (-1) G + normY (-1) F * normX T 3 G`. -/
theorem tsum_tsum_lintegral_wienerMajorant {n : ℕ} {T : ℝ≥0∞}
    (F G : SpaceTimeYX n T (-1) 3) :
    (∑' k : Fin n → ℤ, ∑' j : Fin n → ℤ,
        ∫⁻ s in timeIoo T, ENNReal.ofReal (wienerMajorant F G s k j)) =
      ENNReal.ofReal (normX T 3 F.toFun * normY (-1) G.toFun +
        normY (-1) F.toFun * normX T 3 G.toFun) := by
  let xF : (Fin n → ℤ) → ℝ≥0∞ := fun m ↦ ENNReal.ofReal
    (freqWeight 3 m * ∫ s in timeIoo T, ‖fourierCoeffDist (F s.toNNReal) m‖)
  let yG : (Fin n → ℤ) → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (freqWeight (-1) m * modeSup G.toFun m)
  let yF : (Fin n → ℤ) → ℝ≥0∞ := fun m ↦ ENNReal.ofReal (freqWeight (-1) m * modeSup F.toFun m)
  let xG : (Fin n → ℤ) → ℝ≥0∞ := fun m ↦ ENNReal.ofReal
    (freqWeight 3 m * ∫ s in timeIoo T, ‖fourierCoeffDist (G s.toNNReal) m‖)
  simp_rw [lintegral_wienerMajorant_eq F G, tsum_add]
  have hsum1 : (∑' k : Fin n → ℤ, ∑' j : Fin n → ℤ, xF (k - j) * yG j) =
      ENNReal.ofReal (normX T 3 F.toFun * normY (-1) G.toFun) := by
    rw [tsum_comm]
    have hinner : ∀ j : Fin n → ℤ, (∑' k : Fin n → ℤ, xF (k - j) * yG j) =
        ENNReal.ofReal (normX T 3 F.toFun) * yG j := fun j ↦ by
      rw [ENNReal.tsum_mul_right]
      have hshift : (∑' k : Fin n → ℤ, xF (k - j)) = ∑' m : Fin n → ℤ, xF m :=
        (Equiv.subRight j).tsum_eq xF
      rw [hshift]
      have hXsum : Summable fun m : Fin n → ℤ ↦
          freqWeight 3 m * ∫ s in timeIoo T, ‖fourierCoeffDist (F s.toNNReal) m‖ := by
        simpa only [SpaceTimeYX.toFun_eq_coe] using ((memX_def T 3 _).1 F.mem_X).2
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (freqWeight_nonneg _ _)
        (integral_nonneg fun _ ↦ norm_nonneg _)) hXsum, normX_def]
      simp [SpaceTimeYX.toFun_eq_coe]
    simp_rw [hinner, ENNReal.tsum_mul_left]
    have hYsum : Summable fun m : Fin n → ℤ ↦ freqWeight (-1) m * modeSup G.toFun m :=
      ((memY_def (-1) _).1 G.mem_Y).2
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (freqWeight_nonneg _ _)
      (modeSup_nonneg _ _)) hYsum, normY_def,
      ENNReal.ofReal_mul (normX_nonneg _ _ _)]
  have hsum2 : (∑' k : Fin n → ℤ, ∑' j : Fin n → ℤ, yF (k - j) * xG j) =
      ENNReal.ofReal (normY (-1) F.toFun * normX T 3 G.toFun) := by
    rw [tsum_comm]
    have hinner : ∀ j : Fin n → ℤ, (∑' k : Fin n → ℤ, yF (k - j) * xG j) =
        ENNReal.ofReal (normY (-1) F.toFun) * xG j := fun j ↦ by
      rw [ENNReal.tsum_mul_right]
      have hshift : (∑' k : Fin n → ℤ, yF (k - j)) = ∑' m : Fin n → ℤ, yF m :=
        (Equiv.subRight j).tsum_eq yF
      rw [hshift]
      have hYsum : Summable fun m : Fin n → ℤ ↦ freqWeight (-1) m * modeSup F.toFun m :=
        ((memY_def (-1) _).1 F.mem_Y).2
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (freqWeight_nonneg _ _)
        (modeSup_nonneg _ _)) hYsum, normY_def]
    simp_rw [hinner, ENNReal.tsum_mul_left]
    have hXsum : Summable fun m : Fin n → ℤ ↦
        freqWeight 3 m * ∫ s in timeIoo T, ‖fourierCoeffDist (G s.toNNReal) m‖ := by
      simpa only [SpaceTimeYX.toFun_eq_coe] using ((memX_def T 3 _).1 G.mem_X).2
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m ↦ mul_nonneg (freqWeight_nonneg _ _)
      (integral_nonneg fun _ ↦ norm_nonneg _)) hXsum, normX_def,
      ENNReal.ofReal_mul (normY_nonneg _ _)]
    simp [SpaceTimeYX.toFun_eq_coe]
  rw [hsum1, hsum2, ENNReal.ofReal_add (mul_nonneg (normX_nonneg _ _ _) (normY_nonneg _ _))
    (mul_nonneg (normY_nonneg _ _) (normX_nonneg _ _ _))]

private theorem lintegral_freqWeight_neg_one_ksWeightedNonlinCoeff_le {n : ℕ} [NeZero n]
    {L : Fin n → ℝ} (hL : ∀ j, 0 < L j) {T : ℝ≥0∞} (W : KSWeight L T)
    (F G : SpaceTimeYX n T (-1) 3) {k : Fin n → ℤ} (hk : k ≠ 0) :
    (∫⁻ s in timeIoo T, ENNReal.ofReal (freqWeight (-1) k *
        ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖)) ≤
      ENNReal.ofReal (2 * ksScaleMax L) *
        ∑' j : Fin n → ℤ, ∫⁻ s in timeIoo T, ENNReal.ofReal (wienerMajorant F G s k j) := by
  have hsum : ∀ᵐ s ∂volume.restrict (timeIoo T),
      Summable fun j : Fin n → ℤ ↦
        ksWeightedNonlinTerm W s.toNNReal (F s.toNNReal) (G s.toNNReal) k j :=
    (ae_summable_ksWeightedNonlinTerm_YX hL W F G).mono fun s hs ↦ hs k hk
  have hle_ae : ∀ᵐ s ∂volume.restrict (timeIoo T),
      ENNReal.ofReal (freqWeight (-1) k *
          ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖) ≤
        ENNReal.ofReal (2 * ksScaleMax L) *
          ∑' j : Fin n → ℤ, ENNReal.ofReal (wienerMajorant F G s k j) := by
    filter_upwards [hsum] with s hs
    have hnorm : freqWeight (-1) k *
        ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖ ≤
        ∑' j : Fin n → ℤ, freqWeight (-1) k *
          ‖ksWeightedNonlinTerm W s.toNNReal (F s.toNNReal) (G s.toNNReal) k j‖ := by
      have h1 : ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖ ≤
          ∑' j : Fin n → ℤ,
            ‖ksWeightedNonlinTerm W s.toNNReal (F s.toNNReal) (G s.toNNReal) k j‖ := by
        rw [ksWeightedNonlinCoeff_def]; exact norm_tsum_le_tsum_norm hs.norm
      exact (mul_le_mul_of_nonneg_left h1 (freqWeight_nonneg _ _)).trans_eq tsum_mul_left.symm
    have hsum_fw : Summable fun j : Fin n → ℤ ↦
        freqWeight (-1) k *
          ‖ksWeightedNonlinTerm W s.toNNReal (F s.toNNReal) (G s.toNNReal) k j‖ :=
      hs.norm.mul_left _
    calc
      ENNReal.ofReal (freqWeight (-1) k *
          ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖)
        ≤ ENNReal.ofReal (∑' j : Fin n → ℤ, freqWeight (-1) k *
            ‖ksWeightedNonlinTerm W s.toNNReal (F s.toNNReal) (G s.toNNReal) k j‖) :=
          ENNReal.ofReal_le_ofReal hnorm
      _ = ∑' j : Fin n → ℤ, ENNReal.ofReal (freqWeight (-1) k *
            ‖ksWeightedNonlinTerm W s.toNNReal (F s.toNNReal) (G s.toNNReal) k j‖) :=
          ENNReal.ofReal_tsum_of_nonneg
            (fun j ↦ mul_nonneg (freqWeight_nonneg _ _) (norm_nonneg _)) hsum_fw
      _ ≤ ∑' j : Fin n → ℤ, ENNReal.ofReal (2 * ksScaleMax L * wienerMajorant F G s k j) :=
          tsum_le_tsum fun j ↦ ENNReal.ofReal_le_ofReal
            (freqWeight_neg_one_mul_ksWeightedNonlinTerm_le_all hL W s F G hk j)
      _ = ∑' j : Fin n → ℤ,
            ENNReal.ofReal (2 * ksScaleMax L) * ENNReal.ofReal (wienerMajorant F G s k j) :=
          tsum_congr fun j ↦ ENNReal.ofReal_mul (mul_nonneg zero_le_two (ksScaleMax_pos hL).le)
      _ = ENNReal.ofReal (2 * ksScaleMax L) *
            ∑' j : Fin n → ℤ, ENNReal.ofReal (wienerMajorant F G s k j) :=
          ENNReal.tsum_mul_left
  calc
    (∫⁻ s in timeIoo T, ENNReal.ofReal (freqWeight (-1) k *
        ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖))
      ≤ ∫⁻ s in timeIoo T, ENNReal.ofReal (2 * ksScaleMax L) *
          ∑' j : Fin n → ℤ, ENNReal.ofReal (wienerMajorant F G s k j) :=
        lintegral_mono_ae hle_ae
    _ = ENNReal.ofReal (2 * ksScaleMax L) *
          ∫⁻ s in timeIoo T, ∑' j : Fin n → ℤ, ENNReal.ofReal (wienerMajorant F G s k j) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (2 * ksScaleMax L) *
          ∑' j : Fin n → ℤ, ∫⁻ s in timeIoo T, ENNReal.ofReal (wienerMajorant F G s k j) := by
        rw [lintegral_tsum (aemeasurable_wienerMajorant F G k)]

private theorem lintegral_freqWeight_three_ksWeightedNonlinCoeff_omegaF_le {n : ℕ} [NeZero n]
    {L : Fin n → ℝ} (hL : ∀ j, 0 < L j) {T : ℝ≥0∞} (W : KSWeight L T)
    (F G : SpaceTimeYX n T (-1) 3) {M₃ : ℝ} (hM₃ : ∀ m ∈ omegaF L, ‖intVec m‖ ≤ M₃)
    {k : Fin n → ℤ} (hk : k ∈ omegaF L) :
    (∫⁻ s in timeIoo T, ENNReal.ofReal (freqWeight 3 k *
        ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖)) ≤
      ENNReal.ofReal (ksScaleMax L * M₃ ^ 3 * (M₃ + 1)) *
        ∑' j : Fin n → ℤ, ∫⁻ s in timeIoo T, ENNReal.ofReal (wienerMajorant F G s k j) := by
  have hk0 : k ≠ 0 := (mem_omegaF.1 hk).1
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg (intVec k)).trans (hM₃ k hk)
  have hsc : 0 ≤ ksScaleMax L := (ksScaleMax_pos hL).le
  have hsum : ∀ᵐ s ∂volume.restrict (timeIoo T),
      Summable fun j : Fin n → ℤ ↦
        ksWeightedNonlinTerm W s.toNNReal (F s.toNNReal) (G s.toNNReal) k j :=
    (ae_summable_ksWeightedNonlinTerm_YX hL W F G).mono fun s hs ↦ hs k hk0
  have hle_ae : ∀ᵐ s ∂volume.restrict (timeIoo T),
      ENNReal.ofReal (freqWeight 3 k *
          ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖) ≤
        ENNReal.ofReal (ksScaleMax L * M₃ ^ 3 * (M₃ + 1)) *
          ∑' j : Fin n → ℤ, ENNReal.ofReal (wienerMajorant F G s k j) := by
    filter_upwards [hsum] with s hs
    have hnorm : freqWeight 3 k *
        ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖ ≤
        ∑' j : Fin n → ℤ, freqWeight 3 k *
          ‖ksWeightedNonlinTerm W s.toNNReal (F s.toNNReal) (G s.toNNReal) k j‖ := by
      have h1 : ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖ ≤
          ∑' j : Fin n → ℤ,
            ‖ksWeightedNonlinTerm W s.toNNReal (F s.toNNReal) (G s.toNNReal) k j‖ := by
        rw [ksWeightedNonlinCoeff_def]; exact norm_tsum_le_tsum_norm hs.norm
      exact (mul_le_mul_of_nonneg_left h1 (freqWeight_nonneg _ _)).trans_eq tsum_mul_left.symm
    have hsum_fw : Summable fun j : Fin n → ℤ ↦
        freqWeight 3 k *
          ‖ksWeightedNonlinTerm W s.toNNReal (F s.toNNReal) (G s.toNNReal) k j‖ :=
      hs.norm.mul_left _
    calc
      ENNReal.ofReal (freqWeight 3 k *
          ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖)
        ≤ ENNReal.ofReal (∑' j : Fin n → ℤ, freqWeight 3 k *
            ‖ksWeightedNonlinTerm W s.toNNReal (F s.toNNReal) (G s.toNNReal) k j‖) :=
          ENNReal.ofReal_le_ofReal hnorm
      _ = ∑' j : Fin n → ℤ, ENNReal.ofReal (freqWeight 3 k *
            ‖ksWeightedNonlinTerm W s.toNNReal (F s.toNNReal) (G s.toNNReal) k j‖) :=
          ENNReal.ofReal_tsum_of_nonneg
            (fun j ↦ mul_nonneg (freqWeight_nonneg _ _) (norm_nonneg _)) hsum_fw
      _ ≤ ∑' j : Fin n → ℤ,
            ENNReal.ofReal (ksScaleMax L * M₃ ^ 3 * (M₃ + 1) * wienerMajorant F G s k j) :=
          tsum_le_tsum fun j ↦ ENNReal.ofReal_le_ofReal
            (freqWeight_three_mul_ksWeightedNonlinTerm_omegaF_le hL W s F G hM₃ hk j)
      _ = ∑' j : Fin n → ℤ, ENNReal.ofReal (ksScaleMax L * M₃ ^ 3 * (M₃ + 1)) *
            ENNReal.ofReal (wienerMajorant F G s k j) :=
          tsum_congr fun j ↦ ENNReal.ofReal_mul (by positivity)
      _ = ENNReal.ofReal (ksScaleMax L * M₃ ^ 3 * (M₃ + 1)) *
            ∑' j : Fin n → ℤ, ENNReal.ofReal (wienerMajorant F G s k j) :=
          ENNReal.tsum_mul_left
  calc
    (∫⁻ s in timeIoo T, ENNReal.ofReal (freqWeight 3 k *
        ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖))
      ≤ ∫⁻ s in timeIoo T, ENNReal.ofReal (ksScaleMax L * M₃ ^ 3 * (M₃ + 1)) *
          ∑' j : Fin n → ℤ, ENNReal.ofReal (wienerMajorant F G s k j) :=
        lintegral_mono_ae hle_ae
    _ = ENNReal.ofReal (ksScaleMax L * M₃ ^ 3 * (M₃ + 1)) *
          ∫⁻ s in timeIoo T, ∑' j : Fin n → ℤ, ENNReal.ofReal (wienerMajorant F G s k j) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ = ENNReal.ofReal (ksScaleMax L * M₃ ^ 3 * (M₃ + 1)) *
          ∑' j : Fin n → ℤ, ∫⁻ s in timeIoo T, ENNReal.ofReal (wienerMajorant F G s k j) := by
        rw [lintegral_tsum (aemeasurable_wienerMajorant F G k)]

/-- For `F, G : SpaceTimeYX n T (-1) 3` and `k ≠ 0`, `s ↦ ksWeightedNonlinCoeff W s (F s) (G s) k`
is strongly measurable and integrable on `timeIoo T`. -/
theorem integrableOn_ksWeightedNonlinCoeff_YX {n : ℕ} [NeZero n] {L : Fin n → ℝ}
    (hL : ∀ j, 0 < L j) {T : ℝ≥0∞} (W : KSWeight L T) (F G : SpaceTimeYX n T (-1) 3)
    {k : Fin n → ℤ} (hk : k ≠ 0) :
    AEStronglyMeasurable (fun s : ℝ ↦
        ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k)
      (volume.restrict (timeIoo T)) ∧
    IntegrableOn (fun s : ℝ ↦
        ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k)
      (timeIoo T) volume := by
  have hsum : ∀ᵐ s ∂volume.restrict (timeIoo T),
      Summable fun j : Fin n → ℤ ↦
        ksWeightedNonlinTerm W s.toNNReal (F s.toNNReal) (G s.toNNReal) k j :=
    (ae_summable_ksWeightedNonlinTerm_YX hL W F G).mono fun s hs ↦ hs k hk
  have hmeas : AEStronglyMeasurable (fun s : ℝ ↦
      ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k)
      (volume.restrict (timeIoo T)) :=
    aestronglyMeasurable_ksWeightedNonlinCoeff W
      (fun m ↦ by simpa only [SpaceTimeYX.toFun_eq_coe] using F.meas m)
      (fun m ↦ by simpa only [SpaceTimeYX.toFun_eq_coe] using G.meas m) k hsum
  have hcol_lt : (∑' j : Fin n → ℤ,
      ∫⁻ s in timeIoo T, ENNReal.ofReal (wienerMajorant F G s k j)) < ⊤ :=
    (le_tsum _ k).trans_lt
      ((tsum_tsum_lintegral_wienerMajorant F G) ▸ ENNReal.ofReal_lt_top)
  have hfw_lt : (∫⁻ s in timeIoo T, ENNReal.ofReal (freqWeight (-1) k *
      ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖)) < ⊤ :=
    (lintegral_freqWeight_neg_one_ksWeightedNonlinCoeff_le hL W F G hk).trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hcol_lt)
  have hfw_pos : 0 < freqWeight (-1) k := freqWeight_pos (-1) k
  have hmul_eq : (∫⁻ s in timeIoo T, ENNReal.ofReal (freqWeight (-1) k *
        ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖)) =
      ENNReal.ofReal (freqWeight (-1) k) *
        ∫⁻ s in timeIoo T,
          ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖ₑ := by
    have heq : (fun s : ℝ ↦ ENNReal.ofReal (freqWeight (-1) k *
          ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖)) =
        fun s : ℝ ↦ ENNReal.ofReal (freqWeight (-1) k) *
          ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖ₑ := by
      ext s; rw [ENNReal.ofReal_mul hfw_pos.le, ofReal_norm]
    rw [heq, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hlt : (∫⁻ s in timeIoo T,
      ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖ₑ) < ⊤ := by
    rw [hmul_eq] at hfw_lt
    rcases ENNReal.mul_lt_top_iff.1 hfw_lt with ⟨_, hlt⟩ | h0 | h0
    · exact hlt
    · exact absurd h0 (ENNReal.ofReal_pos.2 hfw_pos).ne'
    · simp [h0]
  exact ⟨hmeas, ⟨hmeas, hlt⟩⟩

/-- For `F, G : SpaceTimeYX n T (-1) 3`, `t ≤ T`, and `k ≠ 0`, the weighted Duhamel integrand
`ksWeightedDuhamelIntegrand W F G t k` is integrable on `Ioo 0 t`. -/
theorem integrableOn_ksWeightedDuhamelIntegrand_YX {n : ℕ} [NeZero n] {L : Fin n → ℝ}
    (hL : ∀ j, 0 < L j) {T : ℝ≥0∞} (W : KSWeight L T) (F G : SpaceTimeYX n T (-1) 3)
    {t : NNReal} (ht : (t : ℝ≥0∞) ≤ T) {k : Fin n → ℤ} (hk : k ≠ 0) :
    IntegrableOn (ksWeightedDuhamelIntegrand W F G t k) (Ioo 0 (t : ℝ)) volume := by
  obtain ⟨hmeas_c, hint_c⟩ := integrableOn_ksWeightedNonlinCoeff_YX hL W F G hk
  have hsub : Ioo (0 : ℝ) (t : ℝ) ⊆ timeIoo T := Ioo_subset_timeIoo ht
  have hmeas_exp : AEStronglyMeasurable (fun s : ℝ ↦
      ((Real.exp (W.w t k - W.w s.toNNReal k - ((t : ℝ) - s) * ksSymbol L k) : ℝ) : ℂ))
      (volume.restrict (Ioo 0 (t : ℝ))) :=
    ((Complex.continuous_ofReal.comp Real.continuous_exp).measurable.comp
      ((measurable_const.sub (W.w_measurable k)).sub
        ((measurable_const.sub measurable_id).mul_const (ksSymbol L k)))).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (ksWeightedDuhamelIntegrand W F G t k)
      (volume.restrict (Ioo 0 (t : ℝ))) :=
    (hmeas_exp.mul (hmeas_c.mono_set hsub)).congr
      (Eventually.of_forall fun s ↦ (ksWeightedDuhamelIntegrand_def W F G t k s).symm)
  refine ((hint_c.mono_set hsub).norm.const_mul W.C₁).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
  have hst : s.toNNReal ≤ t := by simpa using Real.toNNReal_le_toNNReal hs.2.le
  have hsr : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
  have hexp := W.exp_bound hst ht k hk
  rw [hsr] at hexp
  rw [ksWeightedDuhamelIntegrand_def, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (Real.exp_pos _).le]
  exact mul_le_mul_of_nonneg_right hexp (norm_nonneg _)

/-- Columnwise `Y^{-1}` `ℝ≥0∞` bound for `ksWeightedBilinCoeff W F G t k` in terms of
`wienerBilinYConst L W` and `∑' j, ∫⁻ s, wienerMajorant F G s k j`. -/
theorem normY_ksWeightedBilinCoeff_col_le {n : ℕ} [NeZero n] {L : Fin n → ℝ}
    (hL : ∀ j, 0 < L j) {T : ℝ≥0∞} (W : KSWeight L T) (F G : SpaceTimeYX n T (-1) 3)
    (t : NNReal) (k : Fin n → ℤ) :
    ENNReal.ofReal (freqWeight (-1) k * ‖ksWeightedBilinCoeff W F G t k‖) ≤
      ENNReal.ofReal (wienerBilinYConst L W) *
        ∑' j : Fin n → ℤ, ∫⁻ s in timeIoo T, ENNReal.ofReal (wienerMajorant F G s k j) := by
  by_cases h : k = 0 ∨ T < (t : ℝ≥0∞)
  · simp only [ksWeightedBilinCoeff_def, h, ↓reduceIte, norm_zero, mul_zero, ENNReal.ofReal_zero]
    exact bot_le
  push Not at h
  obtain ⟨hk, ht⟩ := h
  rw [ksWeightedBilinCoeff_eq_of_le W F G ht hk]
  have hsub : Ioo (0 : ℝ) (t : ℝ) ⊆ timeIoo T := Ioo_subset_timeIoo ht
  have hint := integrableOn_ksWeightedDuhamelIntegrand_YX hL W F G ht hk
  have hnorm_le : freqWeight (-1) k *
      ‖∫ s in Ioo (0 : ℝ) (t : ℝ), ksWeightedDuhamelIntegrand W F G t k s‖ ≤
      freqWeight (-1) k * ∫ s in Ioo (0 : ℝ) (t : ℝ),
        ‖ksWeightedDuhamelIntegrand W F G t k s‖ :=
    mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (freqWeight_nonneg _ _)
  have heq_lint : ENNReal.ofReal (freqWeight (-1) k * ∫ s in Ioo (0 : ℝ) (t : ℝ),
        ‖ksWeightedDuhamelIntegrand W F G t k s‖) =
      ∫⁻ s in Ioo (0 : ℝ) (t : ℝ),
        ENNReal.ofReal (freqWeight (-1) k * ‖ksWeightedDuhamelIntegrand W F G t k s‖) := by
    rw [ENNReal.ofReal_mul (freqWeight_nonneg _ _),
      ofReal_integral_eq_lintegral_ofReal hint.norm (Eventually.of_forall fun _ ↦ norm_nonneg _),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    congr 1; ext s; rw [ENNReal.ofReal_mul (freqWeight_nonneg _ _), ofReal_norm]
  have hpt : ∀ s ∈ Ioo (0 : ℝ) (t : ℝ),
      ENNReal.ofReal (freqWeight (-1) k * ‖ksWeightedDuhamelIntegrand W F G t k s‖) ≤
        ENNReal.ofReal W.C₁ * ENNReal.ofReal (freqWeight (-1) k *
          ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖) := by
    intro s hs
    have hst : s.toNNReal ≤ t := by simpa using Real.toNNReal_le_toNNReal hs.2.le
    have hsr : (s.toNNReal : ℝ) = s := Real.coe_toNNReal s hs.1.le
    have hexp := W.exp_bound hst ht k hk
    rw [hsr] at hexp
    rw [← ENNReal.ofReal_mul W.C₁_pos.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [ksWeightedDuhamelIntegrand_def, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      freqWeight (-1) k *
          (Real.exp (W.w t k - W.w s.toNNReal k - ((t : ℝ) - s) * ksSymbol L k) *
            ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖)
        = Real.exp (W.w t k - W.w s.toNNReal k - ((t : ℝ) - s) * ksSymbol L k) *
            (freqWeight (-1) k *
              ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hexp (mul_nonneg (freqWeight_nonneg _ _) (norm_nonneg _))
  calc
    ENNReal.ofReal (freqWeight (-1) k *
        ‖∫ s in Ioo (0 : ℝ) (t : ℝ), ksWeightedDuhamelIntegrand W F G t k s‖)
      ≤ ENNReal.ofReal (freqWeight (-1) k * ∫ s in Ioo (0 : ℝ) (t : ℝ),
          ‖ksWeightedDuhamelIntegrand W F G t k s‖) := ENNReal.ofReal_le_ofReal hnorm_le
    _ = ∫⁻ s in Ioo (0 : ℝ) (t : ℝ),
          ENNReal.ofReal (freqWeight (-1) k * ‖ksWeightedDuhamelIntegrand W F G t k s‖) :=
        heq_lint
    _ ≤ ∫⁻ s in Ioo (0 : ℝ) (t : ℝ),
          ENNReal.ofReal W.C₁ * ENNReal.ofReal (freqWeight (-1) k *
            ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖) :=
        setLIntegral_mono_ae' measurableSet_Ioo (Eventually.of_forall hpt)
    _ ≤ ∫⁻ s in timeIoo T,
          ENNReal.ofReal W.C₁ * ENNReal.ofReal (freqWeight (-1) k *
            ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖) :=
        lintegral_mono_set hsub
    _ = ENNReal.ofReal W.C₁ *
          ∫⁻ s in timeIoo T, ENNReal.ofReal (freqWeight (-1) k *
            ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖) :=
        lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    _ ≤ ENNReal.ofReal W.C₁ * (ENNReal.ofReal (2 * ksScaleMax L) *
          ∑' j : Fin n → ℤ, ∫⁻ s in timeIoo T, ENNReal.ofReal (wienerMajorant F G s k j)) :=
        mul_le_mul_of_nonneg_left
          (lintegral_freqWeight_neg_one_ksWeightedNonlinCoeff_le hL W F G hk) bot_le
    _ = ENNReal.ofReal (wienerBilinYConst L W) *
          ∑' j : Fin n → ℤ, ∫⁻ s in timeIoo T, ENNReal.ofReal (wienerMajorant F G s k j) := by
        rw [← mul_assoc, ← ENNReal.ofReal_mul W.C₁_pos.le, wienerBilinYConst_def,
          show W.C₁ * (2 * ksScaleMax L) = 2 * W.C₁ * ksScaleMax L by ring]

/-- Columnwise `X^3` `ℝ≥0∞` bound for `ksWeightedBilinCoeff W F G t.toNNReal k` in terms of
`wienerBilinXConst hL W` and `∑' j, ∫⁻ s, wienerMajorant F G s k j`. -/
theorem lintegral_normX_ksWeightedBilinCoeff_col_le {n : ℕ} [NeZero n] {L : Fin n → ℝ}
    (hL : ∀ j, 0 < L j) {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    (F G : SpaceTimeYX n T (-1) 3) (k : Fin n → ℤ) :
    (∫⁻ t in timeIoo T, ENNReal.ofReal (freqWeight 3 k *
        ‖ksWeightedBilinCoeff W F G t.toNNReal k‖)) ≤
      ENNReal.ofReal (wienerBilinXConst hL W) *
        ∑' j : Fin n → ℤ, ∫⁻ s in timeIoo T, ENNReal.ofReal (wienerMajorant F G s k j) := by
  by_cases hk : k = 0
  · subst hk
    simp only [ksWeightedBilinCoeff_zero_mode, norm_zero, mul_zero, ENNReal.ofReal_zero,
      lintegral_zero]
    exact bot_le
  obtain ⟨hmeas_c, _⟩ := integrableOn_ksWeightedNonlinCoeff_YX hL W F G hk
  let nk : ℝ → ℝ≥0∞ := (hmeas_c.eNorm).mk
    (fun s ↦ ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖ₑ)
  have hnk_meas : Measurable nk := hmeas_c.eNorm.measurable_mk
  have hnk_ae : nk =ᵐ[volume.restrict (timeIoo T)]
      fun s ↦ ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖ₑ :=
    hmeas_c.eNorm.ae_eq_mk.symm
  let ker : ℝ → ℝ → ℝ≥0∞ := fun t s ↦
    ENNReal.ofReal (Real.exp (W.w t.toNNReal k - W.w s.toNNReal k - (t - s) * ksSymbol L k))
  have hker_meas : Measurable (Function.uncurry ker) := by
    have hw1 : Measurable fun p : ℝ × ℝ ↦ W.w p.1.toNNReal k :=
      (W.w_measurable k).comp measurable_fst
    have hw2 : Measurable fun p : ℝ × ℝ ↦ W.w p.2.toNNReal k :=
      (W.w_measurable k).comp measurable_snd
    have hlin : Measurable fun p : ℝ × ℝ ↦ (p.1 - p.2) * ksSymbol L k :=
      (measurable_fst.sub measurable_snd).mul_const (ksSymbol L k)
    exact ENNReal.continuous_ofReal.measurable.comp
      (Real.continuous_exp.measurable.comp ((hw1.sub hw2).sub hlin))
  have hg_meas : Measurable (Function.uncurry fun t s ↦ ker t s * nk s) :=
    hker_meas.mul (hnk_meas.comp measurable_snd)
  have ht_step : ∀ t ∈ timeIoo T,
      ENNReal.ofReal (freqWeight 3 k * ‖ksWeightedBilinCoeff W F G t.toNNReal k‖) ≤
        ENNReal.ofReal (freqWeight 3 k) * ∫⁻ s in Ioo (0 : ℝ) t, ker t s * nk s := by
    intro t ht
    have ht1 := mem_timeIoo.1 ht
    have htle : (t.toNNReal : ℝ≥0∞) ≤ T := ht1.2.le
    have htr : (t.toNNReal : ℝ) = t := Real.coe_toNNReal t ht1.1.le
    rw [ksWeightedBilinCoeff_eq_of_le W F G htle hk, htr]
    have hint := integrableOn_ksWeightedDuhamelIntegrand_YX hL W F G htle hk
    rw [htr] at hint
    have hsub : Ioo (0 : ℝ) t ⊆ timeIoo T := by
      simpa [htr] using Ioo_subset_timeIoo htle
    have hae_sub : nk =ᵐ[volume.restrict (Ioo (0 : ℝ) t)]
        fun s ↦ ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖ₑ :=
      ae_mono (Measure.restrict_mono hsub le_rfl) hnk_ae
    have heq_s : (∫⁻ s in Ioo (0 : ℝ) t,
          ‖ksWeightedDuhamelIntegrand W F G t.toNNReal k s‖ₑ) =
        ∫⁻ s in Ioo (0 : ℝ) t, ker t s * nk s := by
      refine lintegral_congr_ae ?_
      filter_upwards [hae_sub] with s hs
      rw [ksWeightedDuhamelIntegrand_def, eNorm_mul, ← hs, htr, ← ofReal_norm,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      ENNReal.ofReal (freqWeight 3 k *
          ‖∫ s in Ioo (0 : ℝ) t, ksWeightedDuhamelIntegrand W F G t.toNNReal k s‖)
        ≤ ENNReal.ofReal (freqWeight 3 k * ∫ s in Ioo (0 : ℝ) t,
            ‖ksWeightedDuhamelIntegrand W F G t.toNNReal k s‖) :=
          ENNReal.ofReal_le_ofReal
            (mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (freqWeight_nonneg _ _))
      _ = ENNReal.ofReal (freqWeight 3 k) *
            ∫⁻ s in Ioo (0 : ℝ) t, ‖ksWeightedDuhamelIntegrand W F G t.toNNReal k s‖ₑ := by
          rw [ENNReal.ofReal_mul (freqWeight_nonneg _ _),
            ofReal_integral_eq_lintegral_ofReal hint.norm
              (Eventually.of_forall fun _ ↦ norm_nonneg _)]
          congr 1; refine lintegral_congr fun s ↦ by rw [ofReal_norm]
      _ = ENNReal.ofReal (freqWeight 3 k) * ∫⁻ s in Ioo (0 : ℝ) t, ker t s * nk s := by
          rw [heq_s]
  have hswap_lhs : (∫⁻ t in timeIoo T,
        ENNReal.ofReal (freqWeight 3 k * ‖ksWeightedBilinCoeff W F G t.toNNReal k‖)) ≤
      ENNReal.ofReal (freqWeight 3 k) *
        ∫⁻ s in timeIoo T, (∫⁻ t in timeIoo T ∩ Ioi s, ker t s) * nk s := by
    have h1 : (∫⁻ t in timeIoo T,
          ENNReal.ofReal (freqWeight 3 k * ‖ksWeightedBilinCoeff W F G t.toNNReal k‖)) ≤
        ∫⁻ t in timeIoo T, ENNReal.ofReal (freqWeight 3 k) *
          ∫⁻ s in Ioo (0 : ℝ) t, ker t s * nk s :=
      setLIntegral_mono_ae' (measurableSet_timeIoo T) (Eventually.of_forall ht_step)
    have h2 : (∫⁻ t in timeIoo T, ENNReal.ofReal (freqWeight 3 k) *
          ∫⁻ s in Ioo (0 : ℝ) t, ker t s * nk s) =
        ENNReal.ofReal (freqWeight 3 k) *
          ∫⁻ t in timeIoo T, ∫⁻ s in Ioo (0 : ℝ) t, ker t s * nk s :=
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have h3 : (∫⁻ t in timeIoo T, ∫⁻ s in Ioo (0 : ℝ) t, ker t s * nk s) =
        ∫⁻ s in timeIoo T, ∫⁻ t in timeIoo T ∩ Ioi s, ker t s * nk s :=
      lintegral_triangle_swap T hg_meas
    have h4 : (∫⁻ s in timeIoo T, ∫⁻ t in timeIoo T ∩ Ioi s, ker t s * nk s) =
        ∫⁻ s in timeIoo T, (∫⁻ t in timeIoo T ∩ Ioi s, ker t s) * nk s := by
      refine lintegral_congr fun s ↦ ?_
      exact lintegral_mul_const _ (hker_meas.comp (measurable_id.prodMk measurable_const))
    exact h1.trans (by rw [h2, h3, h4])
  have hswap_ae : (∫⁻ s in timeIoo T, (∫⁻ t in timeIoo T ∩ Ioi s, ker t s) * nk s) =
      ∫⁻ s in timeIoo T, (∫⁻ t in timeIoo T ∩ Ioi s, ker t s) *
        ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖ₑ := by
    refine lintegral_congr_ae ?_
    filter_upwards [hnk_ae] with s hs
    rw [hs]
  rw [hswap_ae] at hswap_lhs
  by_cases hkF : k ∈ omegaF L
  · have hkFin : k ∈ (omegaF_finite hL).toFinset := (omegaF_finite hL).mem_toFinset.2 hkF
    have hne : (omegaF_finite hL).toFinset.Nonempty := ⟨k, hkFin⟩
    let M₃ := (omegaF_finite hL).toFinset.sup' hne fun m ↦ ‖intVec m‖
    have hM₃ : ∀ m ∈ omegaF L, ‖intVec m‖ ≤ M₃ := fun m hm ↦
      Finset.le_sup' (fun m ↦ ‖intVec m‖) ((omegaF_finite hL).mem_toFinset.2 hm)
    have hM₃_nn : 0 ≤ M₃ := (norm_nonneg (intVec k)).trans (hM₃ k hkF)
    have hker_bound : (∫⁻ s in timeIoo T, (∫⁻ t in timeIoo T ∩ Ioi s, ker t s) *
          ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖ₑ) ≤
        ENNReal.ofReal (W.C₁ * T.toReal) * ∫⁻ s in timeIoo T,
          ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖ₑ := by
      calc
        (∫⁻ s in timeIoo T, (∫⁻ t in timeIoo T ∩ Ioi s, ker t s) *
            ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖ₑ)
          ≤ ∫⁻ s in timeIoo T, ENNReal.ofReal (W.C₁ * T.toReal) *
              ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖ₑ := by
            refine setLIntegral_mono_ae' (measurableSet_timeIoo T)
              (Eventually.of_forall fun s hs ↦ ?_)
            exact mul_le_mul_of_nonneg_right
              (lintegral_weight_kernel_omegaF_le hL W hCase hkF (mem_timeIoo.1 hs).1.le) bot_le
        _ = ENNReal.ofReal (W.C₁ * T.toReal) * ∫⁻ s in timeIoo T,
              ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖ₑ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have hcol := lintegral_freqWeight_three_ksWeightedNonlinCoeff_omegaF_le hL W F G hM₃ hkF
    have hfw3 : ENNReal.ofReal (freqWeight 3 k) * ∫⁻ s in timeIoo T,
          ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖ₑ =
        ∫⁻ s in timeIoo T, ENNReal.ofReal (freqWeight 3 k *
          ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1; ext s; rw [ENNReal.ofReal_mul (freqWeight_nonneg _ _), ofReal_norm]
    have hconst_le : W.C₁ * T.toReal * (ksScaleMax L * M₃ ^ 3 * (M₃ + 1)) ≤
        wienerBilinXConst hL W := by
      rw [wienerBilinXConst_def, dite_eq_left hne]
      have hI : 0 ≤ 2 * (Real.exp W.C₂ / W.δ) * ksScaleMax L := by
        have := W.δ_pos; have := ksScaleMax_pos hL; positivity
      linarith [show W.C₁ * T.toReal * (ksScaleMax L * M₃ ^ 3 * (M₃ + 1)) =
        W.C₁ * T.toReal * ksScaleMax L * M₃ ^ 3 * (M₃ + 1) by ring]
    calc
      (∫⁻ t in timeIoo T, ENNReal.ofReal (freqWeight 3 k *
          ‖ksWeightedBilinCoeff W F G t.toNNReal k‖))
        ≤ ENNReal.ofReal (freqWeight 3 k) *
            (ENNReal.ofReal (W.C₁ * T.toReal) * ∫⁻ s in timeIoo T,
              ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖ₑ) :=
          hswap_lhs.trans (mul_le_mul_of_nonneg_left hker_bound bot_le)
      _ = ENNReal.ofReal (W.C₁ * T.toReal) *
            (ENNReal.ofReal (freqWeight 3 k) * ∫⁻ s in timeIoo T,
              ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖ₑ) := by ring
      _ = ENNReal.ofReal (W.C₁ * T.toReal) *
            ∫⁻ s in timeIoo T, ENNReal.ofReal (freqWeight 3 k *
              ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖) := by
          rw [hfw3]
      _ ≤ ENNReal.ofReal (W.C₁ * T.toReal) *
            (ENNReal.ofReal (ksScaleMax L * M₃ ^ 3 * (M₃ + 1)) *
              ∑' j : Fin n → ℤ, ∫⁻ s in timeIoo T, ENNReal.ofReal (wienerMajorant F G s k j)) :=
          mul_le_mul_of_nonneg_left hcol bot_le
      _ = ENNReal.ofReal (W.C₁ * T.toReal * (ksScaleMax L * M₃ ^ 3 * (M₃ + 1))) *
            ∑' j : Fin n → ℤ, ∫⁻ s in timeIoo T, ENNReal.ofReal (wienerMajorant F G s k j) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (mul_nonneg W.C₁_pos.le ENNReal.toReal_nonneg)]
      _ ≤ ENNReal.ofReal (wienerBilinXConst hL W) *
            ∑' j : Fin n → ℤ, ∫⁻ s in timeIoo T, ENNReal.ofReal (wienerMajorant F G s k j) :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hconst_le) bot_le
  · have hkI : k ∈ omegaI L :=
      mem_omegaI.2 ⟨hk, not_le.1 fun hle ↦ hkF (mem_omegaF.2 ⟨hk, hle⟩)⟩
    have hker_bound : (∫⁻ s in timeIoo T, (∫⁻ t in timeIoo T ∩ Ioi s, ker t s) *
          ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖ₑ) ≤
        ENNReal.ofReal (Real.exp W.C₂ / (W.δ * ‖intVec k‖ ^ 4)) * ∫⁻ s in timeIoo T,
          ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖ₑ := by
      calc
        (∫⁻ s in timeIoo T, (∫⁻ t in timeIoo T ∩ Ioi s, ker t s) *
            ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖ₑ)
          ≤ ∫⁻ s in timeIoo T, ENNReal.ofReal (Real.exp W.C₂ / (W.δ * ‖intVec k‖ ^ 4)) *
              ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖ₑ := by
            refine setLIntegral_mono_ae' (measurableSet_timeIoo T)
              (Eventually.of_forall fun s hs ↦ ?_)
            exact mul_le_mul_of_nonneg_right
              (lintegral_weight_kernel_omegaI_le W hkI (mem_timeIoo.1 hs).1.le) bot_le
        _ = ENNReal.ofReal (Real.exp W.C₂ / (W.δ * ‖intVec k‖ ^ 4)) * ∫⁻ s in timeIoo T,
              ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖ₑ :=
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
    have hnorm_pos := norm_intVec_pos_of_ne_zero hk
    have hpow_mul : freqWeight 3 k * (Real.exp W.C₂ / (W.δ * ‖intVec k‖ ^ 4)) =
        (Real.exp W.C₂ / W.δ) * freqWeight (-1) k := by
      rw [freqWeight_of_ne_zero 3 hk, freqWeight_of_ne_zero (-1) hk, Real.rpow_neg_one,
        show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      field_simp
    have hfw_neg : ENNReal.ofReal (freqWeight (-1) k) * ∫⁻ s in timeIoo T,
          ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖ₑ =
        ∫⁻ s in timeIoo T, ENNReal.ofReal (freqWeight (-1) k *
          ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      congr 1; ext s; rw [ENNReal.ofReal_mul (freqWeight_nonneg _ _), ofReal_norm]
    have hcol := lintegral_freqWeight_neg_one_ksWeightedNonlinCoeff_le hL W F G hk
    have hconst_le : (Real.exp W.C₂ / W.δ) * (2 * ksScaleMax L) ≤ wienerBilinXConst hL W := by
      rw [wienerBilinXConst_def]
      have hF : 0 ≤ if h : (omegaF_finite hL).toFinset.Nonempty then
          let M₃ := (omegaF_finite hL).toFinset.sup' h fun m ↦ ‖intVec m‖
          W.C₁ * T.toReal * ksScaleMax L * M₃ ^ 3 * (M₃ + 1) else 0 := by
        split_ifs with h
        · have hM₃ : 0 ≤ (omegaF_finite hL).toFinset.sup' h fun m ↦ ‖intVec m‖ := by
            obtain ⟨k₀, hk₀⟩ := h
            exact (norm_nonneg _).trans (Finset.le_sup' (fun m ↦ ‖intVec m‖) hk₀)
          have := W.C₁_pos; have := ksScaleMax_pos hL; positivity
        · exact le_rfl
      linarith [show (Real.exp W.C₂ / W.δ) * (2 * ksScaleMax L) =
        2 * (Real.exp W.C₂ / W.δ) * ksScaleMax L by ring]
    calc
      (∫⁻ t in timeIoo T, ENNReal.ofReal (freqWeight 3 k *
          ‖ksWeightedBilinCoeff W F G t.toNNReal k‖))
        ≤ ENNReal.ofReal (freqWeight 3 k) *
            (ENNReal.ofReal (Real.exp W.C₂ / (W.δ * ‖intVec k‖ ^ 4)) * ∫⁻ s in timeIoo T,
              ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖ₑ) :=
          hswap_lhs.trans (mul_le_mul_of_nonneg_left hker_bound bot_le)
      _ = ENNReal.ofReal (Real.exp W.C₂ / W.δ) *
            (ENNReal.ofReal (freqWeight (-1) k) * ∫⁻ s in timeIoo T,
              ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖ₑ) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (freqWeight_nonneg _ _), hpow_mul,
            ENNReal.ofReal_mul (by have := W.δ_pos; positivity), mul_assoc]
      _ = ENNReal.ofReal (Real.exp W.C₂ / W.δ) *
            ∫⁻ s in timeIoo T, ENNReal.ofReal (freqWeight (-1) k *
              ‖ksWeightedNonlinCoeff W s.toNNReal (F s.toNNReal) (G s.toNNReal) k‖) := by
          rw [hfw_neg]
      _ ≤ ENNReal.ofReal (Real.exp W.C₂ / W.δ) *
            (ENNReal.ofReal (2 * ksScaleMax L) *
              ∑' j : Fin n → ℤ, ∫⁻ s in timeIoo T, ENNReal.ofReal (wienerMajorant F G s k j)) :=
          mul_le_mul_of_nonneg_left hcol bot_le
      _ = ENNReal.ofReal ((Real.exp W.C₂ / W.δ) * (2 * ksScaleMax L)) *
            ∑' j : Fin n → ℤ, ∫⁻ s in timeIoo T, ENNReal.ofReal (wienerMajorant F G s k j) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by have := W.δ_pos; positivity)]
      _ ≤ ENNReal.ofReal (wienerBilinXConst hL W) *
            ∑' j : Fin n → ℤ, ∫⁻ s in timeIoo T, ENNReal.ofReal (wienerMajorant F G s k j) :=
          mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hconst_le) bot_le

end Papers.arxiv_2308_08078
