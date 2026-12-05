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

public import Papers.arxiv_2308_08078.MildOps

import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

/-!
# Wiener Frequency Inequalities, Constants, and Semigroup Operator (`Y^{-1}`)

This module formalizes the linear semigroup and frequency-inequality foundations of Section 3 of
Ambrose--Lopes Filho--Nussenzveig Lopes
(`arXiv:2308.08078`), generalized to arbitrary `KSWeight L T`.

## Main declarations

* `one_le_intVec_ratio_add`, `intVec_mul_le_sq_add_sq`, `intVec_right_div_mul_le_two`,
  `intVec_sub_div_mul_le_two`, `intVec_div_sub_le_add_one`, `intVec_sub_div_le_add_one`,
  `freqWeight_neg_one_mul_ksWeightedNonlinTerm_le`: elementary Wiener frequency inequalities.
* `wienerMajorant`, `wienerMajorant_nonneg`: nonnegative space-time convolution majorant.
* `wienerLinXConst`, `wienerBilinYConst`, `wienerBilinXConst`: explicit semigroup and bilinear
  constants handling both finite `T < ⊤` and Case A with `T = ⊤` (where `Ω_F = ∅`).
* `ksWeightedSemigroupYX`, `fourierCoeffDist_ksWeightedSemigroupYX`,
  `normY_ksWeightedSemigroupYX_le`, `normX_ksWeightedSemigroupYX_le`,
  `norm_ksWeightedSemigroupYX_le`, `opNorm_ksWeightedSemigroupYX_le`: continuous linear weighted
  semigroup operator `ZeroMeanWiener n (-1) →L[ℂ] SpaceTimeYX n T (-1) 3`.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2308_08078

open Fourier

/-! ### 1. Elementary Wiener Frequency Inequalities and Majorant -/

/-- Reciprocal frequency-ratio inequality `1 ≤ |k - j| / |j| + |j| / |k - j|` for
nonzero `j` and `k ≠ j`. -/
theorem one_le_intVec_ratio_add {n : ℕ} {k j : Fin n → ℤ} (hj : j ≠ 0) (hkj : k ≠ j) :
    1 ≤ ‖intVec (k - j)‖ / ‖intVec j‖ + ‖intVec j‖ / ‖intVec (k - j)‖ := by
  have ha : 0 < ‖intVec (k - j)‖ := norm_intVec_pos_of_ne_zero (sub_ne_zero.2 hkj)
  have hb : 0 < ‖intVec j‖ := norm_intVec_pos_of_ne_zero hj
  rw [div_add_div _ _ hb.ne' ha.ne', one_le_div (mul_pos hb ha)]
  nlinarith [sq_nonneg (‖intVec (k - j)‖ - ‖intVec j‖)]

/-- Product-to-squares bound `|k - j| * |j| ≤ |k - j|^2 + |j|^2` for integer frequencies. -/
theorem intVec_mul_le_sq_add_sq {n : ℕ} (k j : Fin n → ℤ) :
    ‖intVec (k - j)‖ * ‖intVec j‖ ≤ ‖intVec (k - j)‖ ^ 2 + ‖intVec j‖ ^ 2 := by
  nlinarith [sq_nonneg (‖intVec (k - j)‖ - ‖intVec j‖)]

/-- Three-factor frequency bound `|j| / (|k| * |k - j|) ≤ 2` for `k ≠ 0` and `k ≠ j`. -/
theorem intVec_right_div_mul_le_two {n : ℕ} {k j : Fin n → ℤ} (hk : k ≠ 0) (hkj : k ≠ j) :
    ‖intVec j‖ / (‖intVec k‖ * ‖intVec (k - j)‖) ≤ 2 := by
  have hk1 : 1 ≤ ‖intVec k‖ := one_le_norm_intVec_of_ne_zero hk
  have hkj1 : 1 ≤ ‖intVec (k - j)‖ := one_le_norm_intVec_of_ne_zero (sub_ne_zero.2 hkj)
  have hden : 0 < ‖intVec k‖ * ‖intVec (k - j)‖ := by positivity
  have htri : ‖intVec j‖ ≤ ‖intVec k‖ + ‖intVec (k - j)‖ := by
    have heq : intVec j = intVec k - intVec (k - j) := by
      rw [← intVec_sub, sub_sub_cancel]
    exact heq ▸ norm_sub_le (intVec k) (intVec (k - j))
  have h1 : ‖intVec k‖ ≤ ‖intVec k‖ * ‖intVec (k - j)‖ :=
    le_mul_of_one_le_right (by positivity) hkj1
  have h2 : ‖intVec (k - j)‖ ≤ ‖intVec k‖ * ‖intVec (k - j)‖ :=
    le_mul_of_one_le_left (by positivity) hk1
  exact (div_le_iff₀ hden).2 (by linarith)

/-- Three-factor frequency bound `|k - j| / (|k| * |j|) ≤ 2` for nonzero `k` and `j`. -/
theorem intVec_sub_div_mul_le_two {n : ℕ} {k j : Fin n → ℤ} (hk : k ≠ 0) (hj : j ≠ 0) :
    ‖intVec (k - j)‖ / (‖intVec k‖ * ‖intVec j‖) ≤ 2 := by
  have hne : k ≠ k - j := fun h ↦ hj (by rw [eq_sub_iff_add_eq] at h; simpa using h.symm)
  simpa only [sub_sub_cancel] using intVec_right_div_mul_le_two hk hne

/-- Unstable-mode ratio bound `|j| / |k - j| ≤ M₃ + 1` for `k ∈ Ω_F` and `k ≠ j`. -/
theorem intVec_div_sub_le_add_one {n : ℕ} {L : Fin n → ℝ} {M₃ : ℝ}
    (hM₃ : ∀ m ∈ omegaF L, ‖intVec m‖ ≤ M₃) {k j : Fin n → ℤ}
    (hk : k ∈ omegaF L) (hkj : k ≠ j) :
    ‖intVec j‖ / ‖intVec (k - j)‖ ≤ M₃ + 1 := by
  have hkj1 : 1 ≤ ‖intVec (k - j)‖ := one_le_norm_intVec_of_ne_zero (sub_ne_zero.2 hkj)
  have hkj_pos : 0 < ‖intVec (k - j)‖ := zero_lt_one.trans_le hkj1
  have hk_le : ‖intVec k‖ ≤ M₃ := hM₃ k hk
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg (intVec k)).trans hk_le
  have htri : ‖intVec j‖ ≤ ‖intVec k‖ + ‖intVec (k - j)‖ := by
    have heq : intVec j = intVec k - intVec (k - j) := by
      rw [← intVec_sub, sub_sub_cancel]
    exact heq ▸ norm_sub_le (intVec k) (intVec (k - j))
  have hmul : M₃ ≤ M₃ * ‖intVec (k - j)‖ := le_mul_of_one_le_right hM₃_nn hkj1
  exact (div_le_iff₀ hkj_pos).2 (by linarith)

/-- Unstable-mode ratio bound `|k - j| / |j| ≤ M₃ + 1` for `k ∈ Ω_F` and `j ≠ 0`. -/
theorem intVec_sub_div_le_add_one {n : ℕ} {L : Fin n → ℝ} {M₃ : ℝ}
    (hM₃ : ∀ m ∈ omegaF L, ‖intVec m‖ ≤ M₃) {k j : Fin n → ℤ}
    (hk : k ∈ omegaF L) (hj : j ≠ 0) :
    ‖intVec (k - j)‖ / ‖intVec j‖ ≤ M₃ + 1 := by
  have hj1 : 1 ≤ ‖intVec j‖ := one_le_norm_intVec_of_ne_zero hj
  have hj_pos : 0 < ‖intVec j‖ := zero_lt_one.trans_le hj1
  have hk_le : ‖intVec k‖ ≤ M₃ := hM₃ k hk
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg (intVec k)).trans hk_le
  have htri : ‖intVec (k - j)‖ ≤ ‖intVec k‖ + ‖intVec j‖ := by
    rw [intVec_sub]; exact norm_sub_le (intVec k) (intVec j)
  have hmul : M₃ ≤ M₃ * ‖intVec j‖ := le_mul_of_one_le_right hM₃_nn hj1
  exact (div_le_iff₀ hj_pos).2 (by linarith)

/-- Pointwise Wiener majorant bounding the `Y^{-1}` and `X^3` nonlinear convolution terms. -/
def wienerMajorant {n : ℕ} {T : ℝ≥0∞}
    (F G : SpaceTimeYX n T (-1) 3) (s : ℝ) (k j : Fin n → ℤ) : ℝ :=
  (freqWeight 3 (k - j) * ‖fourierCoeffDist (F s.toNNReal) (k - j)‖) *
      (freqWeight (-1) j * modeSup G.toFun j) +
    (freqWeight (-1) (k - j) * modeSup F.toFun (k - j)) *
      (freqWeight 3 j * ‖fourierCoeffDist (G s.toNNReal) j‖)

/-- Definitional unfolding of `wienerMajorant`. -/
theorem wienerMajorant_def {n : ℕ} {T : ℝ≥0∞}
    (F G : SpaceTimeYX n T (-1) 3) (s : ℝ) (k j : Fin n → ℤ) :
    wienerMajorant F G s k j =
      (freqWeight 3 (k - j) * ‖fourierCoeffDist (F s.toNNReal) (k - j)‖) *
          (freqWeight (-1) j * modeSup G.toFun j) +
        (freqWeight (-1) (k - j) * modeSup F.toFun (k - j)) *
          (freqWeight 3 j * ‖fourierCoeffDist (G s.toNNReal) j‖) := by
  rfl

/-- Nonnegativity of `wienerMajorant`. -/
theorem wienerMajorant_nonneg {n : ℕ} {T : ℝ≥0∞}
    (F G : SpaceTimeYX n T (-1) 3) (s : ℝ) (k j : Fin n → ℤ) :
    0 ≤ wienerMajorant F G s k j := by
  dsimp only [wienerMajorant]
  refine add_nonneg (mul_nonneg (mul_nonneg (freqWeight_nonneg _ _) (norm_nonneg _))
    (mul_nonneg (freqWeight_nonneg _ _) (modeSup_nonneg _ _)))
    (mul_nonneg (mul_nonneg (freqWeight_nonneg _ _) (modeSup_nonneg _ _))
      (mul_nonneg (freqWeight_nonneg _ _) (norm_nonneg _)))

/-- Combined pointwise frequency bound on the `Y^{-1}`-weighted nonlinear term for
`k ≠ 0, j ≠ 0, k ≠ j`. -/
theorem freqWeight_neg_one_mul_ksWeightedNonlinTerm_le {n : ℕ} [NeZero n] {L : Fin n → ℝ}
    (hL : ∀ j, 0 < L j) {T : ℝ≥0∞} (W : KSWeight L T) (s : NNReal)
    (F G : SpaceTimeYX n T (-1) 3) {k j : Fin n → ℤ} (hk : k ≠ 0) (hj : j ≠ 0) (hkj : k ≠ j) :
    ‖intVec k‖⁻¹ * ‖ksWeightedNonlinTerm W s (F s) (G s) k j‖ ≤
      2 * ksScaleMax L *
        ((freqWeight 3 (k - j) * ‖fourierCoeffDist (F s) (k - j)‖) *
            (freqWeight (-1) j * modeSup G.toFun j) +
          (freqWeight (-1) (k - j) * modeSup F.toFun (k - j)) *
            (freqWeight 3 j * ‖fourierCoeffDist (G s) j‖)) := by
  have hsc : 0 ≤ ksScaleMax L := (ksScaleMax_pos hL).le
  have hkj0 : k - j ≠ 0 := sub_ne_zero.2 hkj
  have hk_pos : 0 < ‖intVec k‖ := norm_intVec_pos_of_ne_zero hk
  have hj_pos : 0 < ‖intVec j‖ := norm_intVec_pos_of_ne_zero hj
  have hkj_pos : 0 < ‖intVec (k - j)‖ := norm_intVec_pos_of_ne_zero hkj0
  have hterm := norm_ksWeightedNonlinTerm_le hL W s (F s) (G s) k j
  have hFY := (memY_def (-1) F.toFun).1 F.mem_Y
  have hGY := (memY_def (-1) G.toFun).1 G.mem_Y
  have hF_sup : ‖fourierCoeffDist (F s) (k - j)‖ ≤ modeSup F.toFun (k - j) :=
    norm_fourierCoeff_le_modeSup (hFY.1 (k - j)) s
  have hG_sup : ‖fourierCoeffDist (G s) j‖ ≤ modeSup G.toFun j :=
    norm_fourierCoeff_le_modeSup (hGY.1 j) s
  have hr1 : ‖intVec j‖ / (‖intVec k‖ * ‖intVec (k - j)‖) ≤ 2 :=
    intVec_right_div_mul_le_two hk hkj
  have hr2 : ‖intVec (k - j)‖ / (‖intVec k‖ * ‖intVec j‖) ≤ 2 :=
    intVec_sub_div_mul_le_two hk hj
  have hpow3_kj : ‖intVec (k - j)‖ ^ (3 : ℝ) = ‖intVec (k - j)‖ ^ (3 : ℕ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hpow3_j : ‖intVec j‖ ^ (3 : ℝ) = ‖intVec j‖ ^ (3 : ℕ) := by
    rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [freqWeight_of_ne_zero 3 hkj0, freqWeight_of_ne_zero (-1) hj,
    freqWeight_of_ne_zero (-1) hkj0, freqWeight_of_ne_zero 3 hj,
    Real.rpow_neg_one, Real.rpow_neg_one, hpow3_kj, hpow3_j]
  have hp1 : (‖intVec (k - j)‖ ^ 2 / ‖intVec k‖) * ‖fourierCoeffDist (F s) (k - j)‖ *
      ‖fourierCoeffDist (G s) j‖ ≤
      2 * ((‖intVec (k - j)‖ ^ (3 : ℕ) * ‖fourierCoeffDist (F s) (k - j)‖) *
        (‖intVec j‖⁻¹ * modeSup G.toFun j)) := by
    have heq : (‖intVec (k - j)‖ ^ 2 / ‖intVec k‖) * ‖fourierCoeffDist (F s) (k - j)‖ *
        ‖fourierCoeffDist (G s) j‖ =
        (‖intVec j‖ / (‖intVec k‖ * ‖intVec (k - j)‖)) *
          ((‖intVec (k - j)‖ ^ (3 : ℕ) * ‖fourierCoeffDist (F s) (k - j)‖) *
            (‖intVec j‖⁻¹ * ‖fourierCoeffDist (G s) j‖)) := by
      field_simp
    rw [heq]
    refine mul_le_mul hr1 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG_sup
      (by positivity)) (by positivity)) (by positivity) (by positivity)
  have hp2 : (‖intVec j‖ ^ 2 / ‖intVec k‖) * ‖fourierCoeffDist (F s) (k - j)‖ *
      ‖fourierCoeffDist (G s) j‖ ≤
      2 * ((‖intVec (k - j)‖⁻¹ * modeSup F.toFun (k - j)) *
        (‖intVec j‖ ^ (3 : ℕ) * ‖fourierCoeffDist (G s) j‖)) := by
    have heq : (‖intVec j‖ ^ 2 / ‖intVec k‖) * ‖fourierCoeffDist (F s) (k - j)‖ *
        ‖fourierCoeffDist (G s) j‖ =
        (‖intVec (k - j)‖ / (‖intVec k‖ * ‖intVec j‖)) *
          ((‖intVec (k - j)‖⁻¹ * ‖fourierCoeffDist (F s) (k - j)‖) *
            (‖intVec j‖ ^ (3 : ℕ) * ‖fourierCoeffDist (G s) j‖)) := by
      field_simp
    rw [heq]
    refine mul_le_mul hr2 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF_sup
      (by positivity)) (by positivity)) (by positivity) (by positivity)
  have hmul_div : ‖intVec k‖⁻¹ *
      (ksScaleMax L * (‖intVec (k - j)‖ * ‖fourierCoeffDist (F s) (k - j)‖) *
        (‖intVec j‖ * ‖fourierCoeffDist (G s) j‖)) ≤
      ksScaleMax L * ((‖intVec (k - j)‖ ^ 2 / ‖intVec k‖ + ‖intVec j‖ ^ 2 / ‖intVec k‖) *
        ‖fourierCoeffDist (F s) (k - j)‖ * ‖fourierCoeffDist (G s) j‖) := by
    have hsq := div_le_div_of_nonneg_right (intVec_mul_le_sq_add_sq k j) hk_pos.le
    rw [add_div] at hsq
    calc
      ‖intVec k‖⁻¹ * (ksScaleMax L * (‖intVec (k - j)‖ * ‖fourierCoeffDist (F s) (k - j)‖) *
          (‖intVec j‖ * ‖fourierCoeffDist (G s) j‖))
        = ksScaleMax L * ((‖intVec (k - j)‖ * ‖intVec j‖ / ‖intVec k‖) *
            ‖fourierCoeffDist (F s) (k - j)‖ * ‖fourierCoeffDist (G s) j‖) := by
          rw [div_eq_mul_inv]; ring
      _ ≤ ksScaleMax L * ((‖intVec (k - j)‖ ^ 2 / ‖intVec k‖ + ‖intVec j‖ ^ 2 / ‖intVec k‖) *
            ‖fourierCoeffDist (F s) (k - j)‖ * ‖fourierCoeffDist (G s) j‖) := by
          gcongr
  have hsum_terms : (‖intVec (k - j)‖ ^ 2 / ‖intVec k‖ + ‖intVec j‖ ^ 2 / ‖intVec k‖) *
      ‖fourierCoeffDist (F s) (k - j)‖ * ‖fourierCoeffDist (G s) j‖ ≤
      2 * ((‖intVec (k - j)‖ ^ (3 : ℕ) * ‖fourierCoeffDist (F s) (k - j)‖) *
          (‖intVec j‖⁻¹ * modeSup G.toFun j) +
        (‖intVec (k - j)‖⁻¹ * modeSup F.toFun (k - j)) *
          (‖intVec j‖ ^ (3 : ℕ) * ‖fourierCoeffDist (G s) j‖)) := by
    have hsplit : (‖intVec (k - j)‖ ^ 2 / ‖intVec k‖ + ‖intVec j‖ ^ 2 / ‖intVec k‖) *
        ‖fourierCoeffDist (F s) (k - j)‖ * ‖fourierCoeffDist (G s) j‖ =
        (‖intVec (k - j)‖ ^ 2 / ‖intVec k‖) * ‖fourierCoeffDist (F s) (k - j)‖ *
            ‖fourierCoeffDist (G s) j‖ +
          (‖intVec j‖ ^ 2 / ‖intVec k‖) * ‖fourierCoeffDist (F s) (k - j)‖ *
            ‖fourierCoeffDist (G s) j‖ := by ring
    rw [hsplit]
    linarith
  calc
    ‖intVec k‖⁻¹ * ‖ksWeightedNonlinTerm W s (F s) (G s) k j‖
      ≤ ‖intVec k‖⁻¹ * (ksScaleMax L * (‖intVec (k - j)‖ * ‖fourierCoeffDist (F s) (k - j)‖) *
          (‖intVec j‖ * ‖fourierCoeffDist (G s) j‖)) :=
        mul_le_mul_of_nonneg_left hterm (inv_nonneg.2 hk_pos.le)
    _ ≤ ksScaleMax L * ((‖intVec (k - j)‖ ^ 2 / ‖intVec k‖ + ‖intVec j‖ ^ 2 / ‖intVec k‖) *
          ‖fourierCoeffDist (F s) (k - j)‖ * ‖fourierCoeffDist (G s) j‖) := hmul_div
    _ ≤ ksScaleMax L * (2 * ((‖intVec (k - j)‖ ^ (3 : ℕ) * ‖fourierCoeffDist (F s) (k - j)‖) *
            (‖intVec j‖⁻¹ * modeSup G.toFun j) +
          (‖intVec (k - j)‖⁻¹ * modeSup F.toFun (k - j)) *
            (‖intVec j‖ ^ (3 : ℕ) * ‖fourierCoeffDist (G s) j‖))) :=
        mul_le_mul_of_nonneg_left hsum_terms hsc
    _ = _ := by ring

/-- Pointwise `Y^{-1}` bound on `ksWeightedNonlinTerm` for any `k ≠ 0` and any `j`
(including `j = 0` and `j = k`). -/
theorem freqWeight_neg_one_mul_ksWeightedNonlinTerm_le_all {n : ℕ} [NeZero n]
    {L : Fin n → ℝ} (hL : ∀ j, 0 < L j) {T : ℝ≥0∞} (W : KSWeight L T) (s : ℝ)
    (F G : SpaceTimeYX n T (-1) 3) {k : Fin n → ℤ} (hk : k ≠ 0) (j : Fin n → ℤ) :
    freqWeight (-1) k *
        ‖ksWeightedNonlinTerm W s.toNNReal (F s.toNNReal) (G s.toNNReal) k j‖ ≤
      2 * ksScaleMax L * wienerMajorant F G s k j := by
  by_cases hj : j = 0
  · subst hj
    simp only [ksWeightedNonlinTerm_zero_right, norm_zero, mul_zero]
    exact mul_nonneg (mul_nonneg zero_le_two (ksScaleMax_pos hL).le)
      (wienerMajorant_nonneg F G s k 0)
  by_cases hkj : k = j
  · subst hkj
    simp only [ksWeightedNonlinTerm_self, norm_zero, mul_zero]
    exact mul_nonneg (mul_nonneg zero_le_two (ksScaleMax_pos hL).le)
      (wienerMajorant_nonneg F G s k k)
  rw [freqWeight_of_ne_zero (-1) hk, Real.rpow_neg_one]
  simpa [wienerMajorant, SpaceTimeYX.toFun_eq_coe] using
    freqWeight_neg_one_mul_ksWeightedNonlinTerm_le hL W s.toNNReal F G hk hj hkj

/-- Pointwise `X^3` bound on `ksWeightedNonlinTerm` for unstable modes `k ∈ Ω_F`. -/
theorem freqWeight_three_mul_ksWeightedNonlinTerm_omegaF_le {n : ℕ} [NeZero n]
    {L : Fin n → ℝ} (hL : ∀ j, 0 < L j) {T : ℝ≥0∞} (W : KSWeight L T) (s : ℝ)
    (F G : SpaceTimeYX n T (-1) 3) {M₃ : ℝ} (hM₃ : ∀ m ∈ omegaF L, ‖intVec m‖ ≤ M₃)
    {k : Fin n → ℤ} (hk : k ∈ omegaF L) (j : Fin n → ℤ) :
    freqWeight 3 k *
        ‖ksWeightedNonlinTerm W s.toNNReal (F s.toNNReal) (G s.toNNReal) k j‖ ≤
      ksScaleMax L * M₃ ^ 3 * (M₃ + 1) * wienerMajorant F G s k j := by
  have hk0 : k ≠ 0 := (mem_omegaF.1 hk).1
  have hM₃_nn : 0 ≤ M₃ := (norm_nonneg (intVec k)).trans (hM₃ k hk)
  have hsc : 0 ≤ ksScaleMax L := (ksScaleMax_pos hL).le
  by_cases hj : j = 0
  · subst hj
    simp only [ksWeightedNonlinTerm_zero_right, norm_zero, mul_zero]
    exact mul_nonneg (by positivity) (wienerMajorant_nonneg F G s k 0)
  by_cases hkj : k = j
  · subst hkj
    simp only [ksWeightedNonlinTerm_self, norm_zero, mul_zero]
    exact mul_nonneg (by positivity) (wienerMajorant_nonneg F G s k k)
  have hkj0 : k - j ≠ 0 := sub_ne_zero.2 hkj
  have hj_pos : 0 < ‖intVec j‖ := norm_intVec_pos_of_ne_zero hj
  have hkj_pos : 0 < ‖intVec (k - j)‖ := norm_intVec_pos_of_ne_zero hkj0
  have hFY := (memY_def (-1) F.toFun).1 F.mem_Y
  have hGY := (memY_def (-1) G.toFun).1 G.mem_Y
  have hF_sup : ‖fourierCoeffDist (F s.toNNReal) (k - j)‖ ≤ modeSup F.toFun (k - j) :=
    norm_fourierCoeff_le_modeSup (hFY.1 (k - j)) s.toNNReal
  have hG_sup : ‖fourierCoeffDist (G s.toNNReal) j‖ ≤ modeSup G.toFun j :=
    norm_fourierCoeff_le_modeSup (hGY.1 j) s.toNNReal
  have hr1 : ‖intVec j‖ / ‖intVec (k - j)‖ ≤ M₃ + 1 := intVec_div_sub_le_add_one hM₃ hk hkj
  have hr2 : ‖intVec (k - j)‖ / ‖intVec j‖ ≤ M₃ + 1 := intVec_sub_div_le_add_one hM₃ hk hj
  have hpow3_k : freqWeight 3 k = ‖intVec k‖ ^ (3 : ℕ) := by
    rw [freqWeight_of_ne_zero 3 hk0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hpow3_kj : freqWeight 3 (k - j) = ‖intVec (k - j)‖ ^ (3 : ℕ) := by
    rw [freqWeight_of_ne_zero 3 hkj0, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hpow3_j : freqWeight 3 j = ‖intVec j‖ ^ (3 : ℕ) := by
    rw [freqWeight_of_ne_zero 3 hj, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hk3 : ‖intVec k‖ ^ (3 : ℕ) ≤ M₃ ^ (3 : ℕ) :=
    pow_le_pow_left₀ (norm_nonneg _) (hM₃ k hk) 3
  have hterm := norm_ksWeightedNonlinTerm_le hL W s.toNNReal (F s.toNNReal) (G s.toNNReal) k j
  have hmul1 : (‖intVec (k - j)‖ * ‖intVec j‖) *
      ‖fourierCoeffDist (F s.toNNReal) (k - j)‖ * ‖fourierCoeffDist (G s.toNNReal) j‖ ≤
      (M₃ + 1) * wienerMajorant F G s k j := by
    have hsq : ‖intVec (k - j)‖ * ‖intVec j‖ ≤ ‖intVec (k - j)‖ ^ 2 + ‖intVec j‖ ^ 2 :=
      intVec_mul_le_sq_add_sq k j
    have hp1 : ‖intVec (k - j)‖ ^ 2 * ‖fourierCoeffDist (F s.toNNReal) (k - j)‖ *
        ‖fourierCoeffDist (G s.toNNReal) j‖ ≤
        (M₃ + 1) * ((freqWeight 3 (k - j) * ‖fourierCoeffDist (F s.toNNReal) (k - j)‖) *
          (freqWeight (-1) j * modeSup G.toFun j)) := by
      rw [hpow3_kj, freqWeight_of_ne_zero (-1) hj, Real.rpow_neg_one]
      have heq : ‖intVec (k - j)‖ ^ 2 * ‖fourierCoeffDist (F s.toNNReal) (k - j)‖ *
          ‖fourierCoeffDist (G s.toNNReal) j‖ =
          (‖intVec j‖ / ‖intVec (k - j)‖) *
            ((‖intVec (k - j)‖ ^ (3 : ℕ) * ‖fourierCoeffDist (F s.toNNReal) (k - j)‖) *
              (‖intVec j‖⁻¹ * ‖fourierCoeffDist (G s.toNNReal) j‖)) := by
        field_simp
      rw [heq]
      exact mul_le_mul hr1 (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hG_sup
        (by positivity)) (by positivity)) (by positivity) (by positivity)
    have hp2 : ‖intVec j‖ ^ 2 * ‖fourierCoeffDist (F s.toNNReal) (k - j)‖ *
        ‖fourierCoeffDist (G s.toNNReal) j‖ ≤
        (M₃ + 1) * ((freqWeight (-1) (k - j) * modeSup F.toFun (k - j)) *
          (freqWeight 3 j * ‖fourierCoeffDist (G s.toNNReal) j‖)) := by
      rw [hpow3_j, freqWeight_of_ne_zero (-1) hkj0, Real.rpow_neg_one]
      have heq : ‖intVec j‖ ^ 2 * ‖fourierCoeffDist (F s.toNNReal) (k - j)‖ *
          ‖fourierCoeffDist (G s.toNNReal) j‖ =
          (‖intVec (k - j)‖ / ‖intVec j‖) *
            ((‖intVec (k - j)‖⁻¹ * ‖fourierCoeffDist (F s.toNNReal) (k - j)‖) *
              (‖intVec j‖ ^ (3 : ℕ) * ‖fourierCoeffDist (G s.toNNReal) j‖)) := by
        field_simp
      rw [heq]
      exact mul_le_mul hr2 (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hF_sup
        (by positivity)) (by positivity)) (by positivity) (by positivity)
    have h1 : (‖intVec (k - j)‖ * ‖intVec j‖) *
        ‖fourierCoeffDist (F s.toNNReal) (k - j)‖ * ‖fourierCoeffDist (G s.toNNReal) j‖ ≤
        ‖intVec (k - j)‖ ^ 2 * ‖fourierCoeffDist (F s.toNNReal) (k - j)‖ *
            ‖fourierCoeffDist (G s.toNNReal) j‖ +
          ‖intVec j‖ ^ 2 * ‖fourierCoeffDist (F s.toNNReal) (k - j)‖ *
            ‖fourierCoeffDist (G s.toNNReal) j‖ := by
      have h2 := mul_le_mul_of_nonneg_right hsq
        (mul_nonneg (norm_nonneg (fourierCoeffDist (F s.toNNReal) (k - j)))
          (norm_nonneg (fourierCoeffDist (G s.toNNReal) j)))
      linarith
    dsimp only [wienerMajorant]
    linarith
  rw [hpow3_k]
  calc
    ‖intVec k‖ ^ (3 : ℕ) *
        ‖ksWeightedNonlinTerm W s.toNNReal (F s.toNNReal) (G s.toNNReal) k j‖
      ≤ M₃ ^ (3 : ℕ) * (ksScaleMax L * (‖intVec (k - j)‖ *
            ‖fourierCoeffDist (F s.toNNReal) (k - j)‖) *
          (‖intVec j‖ * ‖fourierCoeffDist (G s.toNNReal) j‖)) :=
        mul_le_mul hk3 hterm (norm_nonneg _) (by positivity)
    _ = ksScaleMax L * M₃ ^ (3 : ℕ) *
          ((‖intVec (k - j)‖ * ‖intVec j‖) *
            ‖fourierCoeffDist (F s.toNNReal) (k - j)‖ * ‖fourierCoeffDist (G s.toNNReal) j‖) := by
        ring
    _ ≤ ksScaleMax L * M₃ ^ (3 : ℕ) * ((M₃ + 1) * wienerMajorant F G s k j) :=
        mul_le_mul_of_nonneg_left hmul1 (by positivity)
    _ = ksScaleMax L * M₃ ^ 3 * (M₃ + 1) * wienerMajorant F G s k j := by ring

/-! ### 2. Explicit Semigroup and Bilinear Constants -/

/-- Explicit `X^3` bound constant for the weighted linear semigroup `ZeroMeanWiener n (-1) →L[ℂ]
SpaceTimeYX n T (-1) 3`. When `Ω_F = ∅` (for example in Case A with `T = ⊤`), the `Ω_F`
contribution vanishes and the constant reduces to `exp(W.C₂) / W.δ`. -/
def wienerLinXConst {n : ℕ} {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) : ℝ :=
  (if h : (omegaF_finite hL).toFinset.Nonempty then
      W.C₁ * T.toReal * ((omegaF_finite hL).toFinset.sup' h fun k ↦ ‖intVec k‖) ^ 4
    else 0) +
    Real.exp W.C₂ / W.δ

/-- Definitional unfolding of `wienerLinXConst`. -/
theorem wienerLinXConst_def {n : ℕ} {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) :
    wienerLinXConst hL W =
      (if h : (omegaF_finite hL).toFinset.Nonempty then
          W.C₁ * T.toReal * ((omegaF_finite hL).toFinset.sup' h fun k ↦ ‖intVec k‖) ^ 4
        else 0) +
        Real.exp W.C₂ / W.δ := by
  rfl

/-- Positivity of `wienerLinXConst`. -/
theorem wienerLinXConst_pos {n : ℕ} {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) : 0 < wienerLinXConst hL W := by
  rw [wienerLinXConst_def]
  have hF : 0 ≤ if h : (omegaF_finite hL).toFinset.Nonempty then
      W.C₁ * T.toReal * ((omegaF_finite hL).toFinset.sup' h fun k ↦ ‖intVec k‖) ^ 4 else 0 := by
    split_ifs <;> first | exact le_rfl | have := W.C₁_pos; positivity
  have hI : 0 < Real.exp W.C₂ / W.δ := div_pos (Real.exp_pos _) W.δ_pos
  linarith

/-- Explicit `Y^{-1}` bound constant `2 * W.C₁ * ksScaleMax L` for the weighted bilinear operator
on `SpaceTimeYX n T (-1) 3`. -/
def wienerBilinYConst {n : ℕ} [NeZero n] (L : Fin n → ℝ) {T : ℝ≥0∞} (W : KSWeight L T) : ℝ :=
  2 * W.C₁ * ksScaleMax L

/-- Definitional unfolding of `wienerBilinYConst`. -/
theorem wienerBilinYConst_def {n : ℕ} [NeZero n] (L : Fin n → ℝ) {T : ℝ≥0∞}
    (W : KSWeight L T) : wienerBilinYConst L W = 2 * W.C₁ * ksScaleMax L := by rfl

/-- Positivity of `wienerBilinYConst`. -/
theorem wienerBilinYConst_pos {n : ℕ} [NeZero n] {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) : 0 < wienerBilinYConst L W := by
  rw [wienerBilinYConst_def]
  have := W.C₁_pos
  have := ksScaleMax_pos hL
  positivity

/-- Explicit `X^3` bound constant for the weighted bilinear operator on `SpaceTimeYX n T (-1) 3`.
When `Ω_F = ∅` (for example in Case A with `T = ⊤`), the `Ω_F` contribution is `0`. -/
def wienerBilinXConst {n : ℕ} [NeZero n] {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) : ℝ :=
  (if h : (omegaF_finite hL).toFinset.Nonempty then
      let M₃ := (omegaF_finite hL).toFinset.sup' h fun k ↦ ‖intVec k‖
      W.C₁ * T.toReal * ksScaleMax L * M₃ ^ 3 * (M₃ + 1)
    else 0) +
    2 * (Real.exp W.C₂ / W.δ) * ksScaleMax L

/-- Definitional unfolding of `wienerBilinXConst`. -/
theorem wienerBilinXConst_def {n : ℕ} [NeZero n] {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) :
    wienerBilinXConst hL W =
      (if h : (omegaF_finite hL).toFinset.Nonempty then
          let M₃ := (omegaF_finite hL).toFinset.sup' h fun k ↦ ‖intVec k‖
          W.C₁ * T.toReal * ksScaleMax L * M₃ ^ 3 * (M₃ + 1)
        else 0) +
        2 * (Real.exp W.C₂ / W.δ) * ksScaleMax L := by
  rfl

/-- Positivity of `wienerBilinXConst`. -/
theorem wienerBilinXConst_pos {n : ℕ} [NeZero n] {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) : 0 < wienerBilinXConst hL W := by
  rw [wienerBilinXConst_def]
  have hsc := ksScaleMax_pos hL
  have hF : 0 ≤ if h : (omegaF_finite hL).toFinset.Nonempty then
      let M₃ := (omegaF_finite hL).toFinset.sup' h fun k ↦ ‖intVec k‖
      W.C₁ * T.toReal * ksScaleMax L * M₃ ^ 3 * (M₃ + 1) else 0 := by
    split_ifs with h
    · have hM₃ : 0 ≤ (omegaF_finite hL).toFinset.sup' h fun k ↦ ‖intVec k‖ := by
        obtain ⟨k₀, hk₀⟩ := h
        exact (norm_nonneg _).trans (Finset.le_sup' (fun k ↦ ‖intVec k‖) hk₀)
      have := W.C₁_pos
      positivity
    · exact le_rfl
  have hI : 0 < 2 * (Real.exp W.C₂ / W.δ) * ksScaleMax L := by
    have := W.δ_pos
    positivity
  linarith

/-! ### 3. Weighted Semigroup CLM `ZeroMeanWiener n (-1) →L[ℂ] SpaceTimeYX n T (-1) 3` -/

private theorem ksWeightedLinCoeff_norm_le {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞} (W : KSWeight L T)
    (ψ₀ : ZeroMeanWiener n (-1)) (t : NNReal) (k : Fin n → ℤ) :
    ‖ksWeightedLinCoeff W ψ₀.toDist t k‖ ≤ W.C₁ * ‖fourierCoeffDist ψ₀.toDist k‖ := by
  by_cases h : k = 0 ∨ T < (t : ℝ≥0∞)
  · simp only [ksWeightedLinCoeff_def, h, ↓reduceIte, norm_zero]
    exact mul_nonneg W.C₁_pos.le (norm_nonneg _)
  · push Not at h
    rw [ksWeightedLinCoeff_eq_of_le W ψ₀.toDist h.2 h.1, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    exact mul_le_mul_of_nonneg_right (W.exp_lin_bound h.2 h.1) (norm_nonneg _)

private theorem ksWeightedLinCoeff_integrableOn_YX {n : ℕ} {L : Fin n → ℝ}
    (hL : ∀ j, 0 < L j) {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    (ψ₀ : ZeroMeanWiener n (-1)) (k : Fin n → ℤ) :
    IntegrableOn (fun t : ℝ ↦ ‖ksWeightedLinCoeff W ψ₀.toDist t.toNNReal k‖)
      (timeIoo T) volume ∧
      freqWeight 3 k * ∫ t in timeIoo T, ‖ksWeightedLinCoeff W ψ₀.toDist t.toNNReal k‖ ≤
        wienerLinXConst hL W * (freqWeight (-1) k * ‖fourierCoeffDist ψ₀.toDist k‖) := by
  by_cases hk : k = 0
  · subst hk
    have h0 : (fun t : ℝ ↦ ‖ksWeightedLinCoeff W ψ₀.toDist t.toNNReal 0‖) = fun _ ↦ 0 := by
      ext t; simp
    rw [h0]
    refine ⟨integrableOn_zero, ?_⟩
    simp only [integral_zero, mul_zero]
    exact mul_nonneg (wienerLinXConst_pos hL W).le
      (mul_nonneg (freqWeight_nonneg _ _) (norm_nonneg _))
  have hmeas : AEStronglyMeasurable (fun t : ℝ ↦ ‖ksWeightedLinCoeff W ψ₀.toDist t.toNNReal k‖)
      (volume.restrict (timeIoo T)) :=
    (aestronglyMeasurable_ksWeightedLinCoeff W ψ₀.toDist k).norm
  have h_ae_enorm : ∀ᵐ t ∂(volume.restrict (timeIoo T)),
      ‖‖ksWeightedLinCoeff W ψ₀.toDist t.toNNReal k‖‖ₑ ≤
        ENNReal.ofReal (Real.exp (W.w t.toNNReal k - W.w (0 : ℝ).toNNReal k -
          (t - 0) * ksSymbol L k)) * ENNReal.ofReal ‖fourierCoeffDist ψ₀.toDist k‖ := by
    filter_upwards [ae_restrict_mem (measurableSet_timeIoo T)] with t ht
    have ht1 := mem_timeIoo.1 ht
    have htle : (t.toNNReal : ℝ≥0∞) ≤ T := ht1.2.le
    rw [eNorm_norm, ksWeightedLinCoeff_eq_of_le W ψ₀.toDist htle hk, ← ofReal_norm, norm_mul,
      Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
      ENNReal.ofReal_mul (Real.exp_pos _).le]
    have h0 : (0 : ℝ).toNNReal = 0 := by simp
    rw [h0, W.w_zero k, sub_zero, sub_zero, Real.coe_toNNReal t ht1.1.le]
  have hinter : timeIoo T ∩ Ioi (0 : ℝ) = timeIoo T :=
    inter_eq_left.2 (timeIoo_subset_Ioi T)
  have hker_lt_top :
      (∫⁻ t in timeIoo T,
        ENNReal.ofReal (Real.exp (W.w t.toNNReal k - W.w (0 : ℝ).toNNReal k -
          (t - 0) * ksSymbol L k))) ≤
        ENNReal.ofReal (if k ∈ (omegaF_finite hL).toFinset then W.C₁ * T.toReal
          else Real.exp W.C₂ / (W.δ * ‖intVec k‖ ^ 4)) := by
    rw [← hinter]
    by_cases hkF : k ∈ omegaF L
    · have hkFin : k ∈ (omegaF_finite hL).toFinset := (omegaF_finite hL).mem_toFinset.2 hkF
      simpa [hkFin] using lintegral_weight_kernel_omegaF_le hL W hCase hkF le_rfl
    · have hkFin : k ∉ (omegaF_finite hL).toFinset :=
        fun h ↦ hkF ((omegaF_finite hL).mem_toFinset.1 h)
      have hkI : k ∈ omegaI L :=
        mem_omegaI.2 ⟨hk, not_le.1 fun hle ↦ hkF (mem_omegaF.2 ⟨hk, hle⟩)⟩
      simpa [hkFin] using lintegral_weight_kernel_omegaI_le W hkI le_rfl
  have hlint_le :
      (∫⁻ t in timeIoo T, ‖‖ksWeightedLinCoeff W ψ₀.toDist t.toNNReal k‖‖ₑ) ≤
        ENNReal.ofReal (if k ∈ (omegaF_finite hL).toFinset then W.C₁ * T.toReal
          else Real.exp W.C₂ / (W.δ * ‖intVec k‖ ^ 4)) *
          ENNReal.ofReal ‖fourierCoeffDist ψ₀.toDist k‖ := by
    calc
      (∫⁻ t in timeIoo T, ‖‖ksWeightedLinCoeff W ψ₀.toDist t.toNNReal k‖‖ₑ)
        ≤ ∫⁻ t in timeIoo T,
            ENNReal.ofReal (Real.exp (W.w t.toNNReal k - W.w (0 : ℝ).toNNReal k -
              (t - 0) * ksSymbol L k)) * ENNReal.ofReal ‖fourierCoeffDist ψ₀.toDist k‖ :=
          lintegral_mono_ae h_ae_enorm
      _ = (∫⁻ t in timeIoo T,
            ENNReal.ofReal (Real.exp (W.w t.toNNReal k - W.w (0 : ℝ).toNNReal k -
              (t - 0) * ksSymbol L k))) * ENNReal.ofReal ‖fourierCoeffDist ψ₀.toDist k‖ :=
          lintegral_mul_const' _ _ ENNReal.ofReal_ne_top
      _ ≤ _ := mul_le_mul_of_nonneg_right hker_lt_top bot_le
  have hfin : (∫⁻ t in timeIoo T, ‖‖ksWeightedLinCoeff W ψ₀.toDist t.toNNReal k‖‖ₑ) < ⊤ :=
    hlint_le.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hint : IntegrableOn (fun t : ℝ ↦ ‖ksWeightedLinCoeff W ψ₀.toDist t.toNNReal k‖)
      (timeIoo T) volume := ⟨hmeas, hfin⟩
  refine ⟨hint, ?_⟩
  have hker_nn : 0 ≤ if k ∈ (omegaF_finite hL).toFinset then W.C₁ * T.toReal
      else Real.exp W.C₂ / (W.δ * ‖intVec k‖ ^ 4) := by
    split_ifs <;> first | have := W.C₁_pos; positivity | have := W.δ_pos; positivity
  have hint_real : (∫ t in timeIoo T, ‖ksWeightedLinCoeff W ψ₀.toDist t.toNNReal k‖) ≤
      (if k ∈ (omegaF_finite hL).toFinset then W.C₁ * T.toReal
        else Real.exp W.C₂ / (W.δ * ‖intVec k‖ ^ 4)) * ‖fourierCoeffDist ψ₀.toDist k‖ := by
    rw [← ENNReal.ofReal_le_ofReal_iff (mul_nonneg hker_nn (norm_nonneg _)),
      ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ norm_nonneg _),
      ENNReal.ofReal_mul hker_nn]
    have heq_lint :
        (∫⁻ t in timeIoo T, ENNReal.ofReal ‖ksWeightedLinCoeff W ψ₀.toDist t.toNNReal k‖) =
          ∫⁻ t in timeIoo T, ‖‖ksWeightedLinCoeff W ψ₀.toDist t.toNNReal k‖‖ₑ :=
      lintegral_congr fun _ ↦ by rw [ofReal_norm, eNorm_norm]
    rw [heq_lint]
    exact hlint_le
  have hnorm_pos := norm_intVec_pos_of_ne_zero hk
  have hpow3 : freqWeight 3 k = ‖intVec k‖ ^ (3 : ℕ) := by
    rw [freqWeight_of_ne_zero 3 hk, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  rw [hpow3, freqWeight_of_ne_zero (-1) hk, Real.rpow_neg_one]
  by_cases hkF : k ∈ (omegaF_finite hL).toFinset
  · have hne : (omegaF_finite hL).toFinset.Nonempty := ⟨k, hkF⟩
    have hle_M₃ : ‖intVec k‖ ≤ (omegaF_finite hL).toFinset.sup' hne fun m ↦ ‖intVec m‖ :=
      Finset.le_sup' (fun m ↦ ‖intVec m‖) hkF
    have h4 : ‖intVec k‖ ^ (3 : ℕ) = ‖intVec k‖ ^ (4 : ℕ) * ‖intVec k‖⁻¹ := by field_simp
    have h4_le : ‖intVec k‖ ^ (4 : ℕ) ≤
        ((omegaF_finite hL).toFinset.sup' hne fun m ↦ ‖intVec m‖) ^ 4 :=
      pow_le_pow_left₀ (norm_nonneg _) hle_M₃ 4
    have hcoeff_le : W.C₁ * T.toReal * ‖intVec k‖ ^ (4 : ℕ) ≤ wienerLinXConst hL W := by
      rw [wienerLinXConst_def, dite_eq_left hne]
      have hC₁T : 0 ≤ W.C₁ * T.toReal := mul_nonneg W.C₁_pos.le ENNReal.toReal_nonneg
      have hI : 0 ≤ Real.exp W.C₂ / W.δ := (div_pos (Real.exp_pos _) W.δ_pos).le
      linarith [mul_le_mul_of_nonneg_left h4_le hC₁T]
    simp only [hkF, ↓reduceIte] at hint_real
    calc
      ‖intVec k‖ ^ (3 : ℕ) * ∫ t in timeIoo T, ‖ksWeightedLinCoeff W ψ₀.toDist t.toNNReal k‖
        ≤ ‖intVec k‖ ^ (3 : ℕ) * (W.C₁ * T.toReal * ‖fourierCoeffDist ψ₀.toDist k‖) :=
          mul_le_mul_of_nonneg_left hint_real (by positivity)
      _ = (W.C₁ * T.toReal * ‖intVec k‖ ^ (4 : ℕ)) *
            (‖intVec k‖⁻¹ * ‖fourierCoeffDist ψ₀.toDist k‖) := by rw [h4]; ring
      _ ≤ wienerLinXConst hL W * (‖intVec k‖⁻¹ * ‖fourierCoeffDist ψ₀.toDist k‖) :=
          mul_le_mul_of_nonneg_right hcoeff_le (by positivity)
  · simp only [hkF, ↓reduceIte] at hint_real
    have h34 : ‖intVec k‖ ^ (3 : ℕ) * (Real.exp W.C₂ / (W.δ * ‖intVec k‖ ^ 4)) =
        (Real.exp W.C₂ / W.δ) * ‖intVec k‖⁻¹ := by field_simp
    have hcoeff_le : Real.exp W.C₂ / W.δ ≤ wienerLinXConst hL W := by
      rw [wienerLinXConst_def]
      have hF : 0 ≤ if h : (omegaF_finite hL).toFinset.Nonempty then
          W.C₁ * T.toReal * ((omegaF_finite hL).toFinset.sup' h fun m ↦ ‖intVec m‖) ^ 4
          else 0 := by
        split_ifs <;> first | exact le_rfl | have := W.C₁_pos; positivity
      linarith
    calc
      ‖intVec k‖ ^ (3 : ℕ) * ∫ t in timeIoo T, ‖ksWeightedLinCoeff W ψ₀.toDist t.toNNReal k‖
        ≤ ‖intVec k‖ ^ (3 : ℕ) *
            ((Real.exp W.C₂ / (W.δ * ‖intVec k‖ ^ 4)) * ‖fourierCoeffDist ψ₀.toDist k‖) :=
          mul_le_mul_of_nonneg_left hint_real (by positivity)
      _ = (Real.exp W.C₂ / W.δ) * (‖intVec k‖⁻¹ * ‖fourierCoeffDist ψ₀.toDist k‖) := by
          calc
            ‖intVec k‖ ^ (3 : ℕ) *
                ((Real.exp W.C₂ / (W.δ * ‖intVec k‖ ^ 4)) * ‖fourierCoeffDist ψ₀.toDist k‖)
              = (‖intVec k‖ ^ (3 : ℕ) * (Real.exp W.C₂ / (W.δ * ‖intVec k‖ ^ 4))) *
                  ‖fourierCoeffDist ψ₀.toDist k‖ := by ring
            _ = _ := by rw [h34, mul_assoc]
      _ ≤ wienerLinXConst hL W * (‖intVec k‖⁻¹ * ‖fourierCoeffDist ψ₀.toDist k‖) :=
          mul_le_mul_of_nonneg_right hcoeff_le (by positivity)

private noncomputable def ksWeightedSemigroupYXFun {n : ℕ} {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    (ψ₀ : ZeroMeanWiener n (-1)) : SpaceTimeYX n T (-1) 3 :=
  have hbdd : ∀ k : Fin n → ℤ,
      BddAbove (range fun t : NNReal ↦ ‖ksWeightedLinCoeff W ψ₀.toDist t k‖) := fun k ↦
    ⟨W.C₁ * ‖fourierCoeffDist ψ₀.toDist k‖, by
      rintro _ ⟨t, rfl⟩
      exact ksWeightedLinCoeff_norm_le W ψ₀ t k⟩
  SpaceTimeYX.ofModeTraj (fun t k ↦ ksWeightedLinCoeff W ψ₀.toDist t k)
    (fun t ↦ ksWeightedLinCoeff_zero_mode W ψ₀.toDist t)
    (fun t ht k ↦ by simp [ksWeightedLinCoeff_def, ht])
    (fun k ↦ aestronglyMeasurable_ksWeightedLinCoeff W ψ₀.toDist k)
    hbdd
    (Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (freqWeight_nonneg _ _)
        (Real.sSup_nonneg fun _ ⟨_, ht⟩ ↦ ht ▸ norm_nonneg _))
      (fun k ↦ mul_le_mul_of_nonneg_left (csSup_le (range_nonempty _) (by
        rintro _ ⟨t, rfl⟩
        exact ksWeightedLinCoeff_norm_le W ψ₀ t k)) (freqWeight_nonneg _ _))
      (((memWiener_def.1 ψ₀.mem_wiener).mul_left W.C₁).congr fun k ↦ by ring))
    (fun k ↦ (ksWeightedLinCoeff_integrableOn_YX hL hCase W ψ₀ k).1)
    (Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (freqWeight_nonneg _ _) (integral_nonneg fun _ ↦ norm_nonneg _))
      (fun k ↦ (ksWeightedLinCoeff_integrableOn_YX hL hCase W ψ₀ k).2)
      ((memWiener_def.1 ψ₀.mem_wiener).mul_left (wienerLinXConst hL W)))

private theorem fourierCoeffDist_ksWeightedSemigroupYXFun {n : ℕ} {L : Fin n → ℝ}
    (hL : ∀ j, 0 < L j) {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    (ψ₀ : ZeroMeanWiener n (-1)) (t : NNReal) (k : Fin n → ℤ) :
    fourierCoeffDist (ksWeightedSemigroupYXFun hL hCase W ψ₀ t) k =
      ksWeightedLinCoeff W ψ₀.toDist t k := by
  rw [ksWeightedSemigroupYXFun]
  exact SpaceTimeYX.fourierCoeffDist_ofModeTraj _ _ _ _ _ _ _ _ t k

/-- Continuous linear weighted semigroup operator
`ZeroMeanWiener n (-1) →L[ℂ] SpaceTimeYX n T (-1) 3` for arbitrary `W : KSWeight L T`. -/
def ksWeightedSemigroupYX {n : ℕ} {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T) :
    ZeroMeanWiener n (-1) →L[ℂ] SpaceTimeYX n T (-1) 3 :=
  LinearMap.mkContinuous
    { toFun := ksWeightedSemigroupYXFun hL hCase W
      map_add' := fun ψ₀ ψ₁ ↦ by
        ext1; funext t; apply PeriodicDist.ext_fourierCoeff; intro k
        simp only [SpaceTimeYX.toFun_eq_coe, SpaceTimeYX.add_apply, fourierCoeffDist_add,
          fourierCoeffDist_ksWeightedSemigroupYXFun, ZeroMeanWiener.toDist_add,
          ksWeightedLinCoeff_def]
        split_ifs <;> simp [mul_add]
      map_smul' := fun c ψ₀ ↦ by
        ext1; funext t; apply PeriodicDist.ext_fourierCoeff; intro k
        simp only [SpaceTimeYX.toFun_eq_coe, SpaceTimeYX.smul_apply, fourierCoeffDist_smul,
          RingHom.id_apply, fourierCoeffDist_ksWeightedSemigroupYXFun, ZeroMeanWiener.toDist_smul,
          ksWeightedLinCoeff_def]
        split_ifs <;> simp [smul_eq_mul]; ring }
    (W.C₁ + wienerLinXConst hL W)
    fun ψ₀ ↦ by
      have hY : normY (-1) (ksWeightedSemigroupYXFun hL hCase W ψ₀).toFun ≤ W.C₁ * ‖ψ₀‖ := by
        rw [normY_def, ZeroMeanWiener.norm_def, ← tsum_mul_left]
        refine ((memY_def (-1) _).1
          (ksWeightedSemigroupYXFun hL hCase W ψ₀).mem_Y).2.tsum_le_tsum (fun k ↦ ?_)
          ((memWiener_def.1 ψ₀.mem_wiener).mul_left W.C₁)
        have hsup : modeSup (ksWeightedSemigroupYXFun hL hCase W ψ₀).toFun k ≤
            W.C₁ * ‖fourierCoeffDist ψ₀.toDist k‖ := by
          refine modeSup_le fun t ↦ ?_
          rw [SpaceTimeYX.toFun_eq_coe, fourierCoeffDist_ksWeightedSemigroupYXFun]
          exact ksWeightedLinCoeff_norm_le W ψ₀ t k
        calc
          freqWeight (-1) k * modeSup (ksWeightedSemigroupYXFun hL hCase W ψ₀).toFun k
            ≤ freqWeight (-1) k * (W.C₁ * ‖fourierCoeffDist ψ₀.toDist k‖) :=
              mul_le_mul_of_nonneg_left hsup (freqWeight_nonneg _ _)
          _ = W.C₁ * (freqWeight (-1) k * ‖fourierCoeffDist ψ₀.toDist k‖) := by ring
      have hX : normX T 3 (ksWeightedSemigroupYXFun hL hCase W ψ₀).toFun ≤
          wienerLinXConst hL W * ‖ψ₀‖ := by
        rw [normX_def, ZeroMeanWiener.norm_def, ← tsum_mul_left]
        refine ((memX_def T 3 _).1
          (ksWeightedSemigroupYXFun hL hCase W ψ₀).mem_X).2.tsum_le_tsum (fun k ↦ ?_)
          ((memWiener_def.1 ψ₀.mem_wiener).mul_left (wienerLinXConst hL W))
        simpa only [SpaceTimeYX.toFun_eq_coe, fourierCoeffDist_ksWeightedSemigroupYXFun] using
          (ksWeightedLinCoeff_integrableOn_YX hL hCase W ψ₀ k).2
      rw [SpaceTimeYX.norm_def]
      change normY (-1) (ksWeightedSemigroupYXFun hL hCase W ψ₀).toFun +
        normX T 3 (ksWeightedSemigroupYXFun hL hCase W ψ₀).toFun ≤ _
      linarith

/-- Fourier coefficients of `ksWeightedSemigroupYX hL hCase W ψ₀ t` equal
`ksWeightedLinCoeff W ψ₀.toDist t`. -/
@[simp] theorem fourierCoeffDist_ksWeightedSemigroupYX {n : ℕ} {L : Fin n → ℝ}
    (hL : ∀ j, 0 < L j) {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    (ψ₀ : ZeroMeanWiener n (-1)) (t : NNReal) (k : Fin n → ℤ) :
    fourierCoeffDist (ksWeightedSemigroupYX hL hCase W ψ₀ t) k =
      ksWeightedLinCoeff W ψ₀.toDist t k :=
  fourierCoeffDist_ksWeightedSemigroupYXFun hL hCase W ψ₀ t k

/-- The `\mathcal{Y}^{-1}` norm bound on `ksWeightedSemigroupYX`. -/
theorem normY_ksWeightedSemigroupYX_le {n : ℕ} {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T) (ψ₀ : ZeroMeanWiener n (-1)) :
    normY (-1) (ksWeightedSemigroupYX hL hCase W ψ₀).toFun ≤ W.C₁ * ‖ψ₀‖ := by
  rw [normY_def, ZeroMeanWiener.norm_def, ← tsum_mul_left]
  refine ((memY_def (-1) _).1
    (ksWeightedSemigroupYX hL hCase W ψ₀).mem_Y).2.tsum_le_tsum (fun k ↦ ?_)
    ((memWiener_def.1 ψ₀.mem_wiener).mul_left W.C₁)
  have hsup : modeSup (ksWeightedSemigroupYX hL hCase W ψ₀).toFun k ≤
      W.C₁ * ‖fourierCoeffDist ψ₀.toDist k‖ := by
    refine modeSup_le fun t ↦ ?_
    rw [SpaceTimeYX.toFun_eq_coe, fourierCoeffDist_ksWeightedSemigroupYX]
    exact ksWeightedLinCoeff_norm_le W ψ₀ t k
  calc
    freqWeight (-1) k * modeSup (ksWeightedSemigroupYX hL hCase W ψ₀).toFun k
      ≤ freqWeight (-1) k * (W.C₁ * ‖fourierCoeffDist ψ₀.toDist k‖) :=
        mul_le_mul_of_nonneg_left hsup (freqWeight_nonneg _ _)
    _ = W.C₁ * (freqWeight (-1) k * ‖fourierCoeffDist ψ₀.toDist k‖) := by ring

/-- The `\mathcal{X}^3` norm bound on `ksWeightedSemigroupYX`. -/
theorem normX_ksWeightedSemigroupYX_le {n : ℕ} {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T) (ψ₀ : ZeroMeanWiener n (-1)) :
    normX T 3 (ksWeightedSemigroupYX hL hCase W ψ₀).toFun ≤ wienerLinXConst hL W * ‖ψ₀‖ := by
  rw [normX_def, ZeroMeanWiener.norm_def, ← tsum_mul_left]
  refine ((memX_def T 3 _).1
    (ksWeightedSemigroupYX hL hCase W ψ₀).mem_X).2.tsum_le_tsum (fun k ↦ ?_)
    ((memWiener_def.1 ψ₀.mem_wiener).mul_left (wienerLinXConst hL W))
  have heq : ∫ t in timeIoo T,
      ‖fourierCoeffDist ((ksWeightedSemigroupYX hL hCase W ψ₀).toFun t.toNNReal) k‖ =
      ∫ t in timeIoo T, ‖ksWeightedLinCoeff W ψ₀.toDist t.toNNReal k‖ := by
    simp only [SpaceTimeYX.toFun_eq_coe, fourierCoeffDist_ksWeightedSemigroupYX]
  rw [heq]
  exact (ksWeightedLinCoeff_integrableOn_YX hL hCase W ψ₀ k).2

/-- Full `SpaceTimeYX` norm bound on `ksWeightedSemigroupYX`. -/
theorem norm_ksWeightedSemigroupYX_le {n : ℕ} {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T) (ψ₀ : ZeroMeanWiener n (-1)) :
    ‖ksWeightedSemigroupYX hL hCase W ψ₀‖ ≤ (W.C₁ + wienerLinXConst hL W) * ‖ψ₀‖ := by
  rw [SpaceTimeYX.norm_def]
  linarith [normY_ksWeightedSemigroupYX_le hL hCase W ψ₀,
    normX_ksWeightedSemigroupYX_le hL hCase W ψ₀]

/-- Operator-norm bound on `ksWeightedSemigroupYX`. -/
theorem opNorm_ksWeightedSemigroupYX_le {n : ℕ} {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T) :
    ‖ksWeightedSemigroupYX hL hCase W‖ ≤ W.C₁ + wienerLinXConst hL W :=
  ContinuousLinearMap.opNorm_le_bound _ (add_nonneg W.C₁_pos.le (wienerLinXConst_pos hL W).le)
    (norm_ksWeightedSemigroupYX_le hL hCase W)

end Papers.arxiv_2308_08078
