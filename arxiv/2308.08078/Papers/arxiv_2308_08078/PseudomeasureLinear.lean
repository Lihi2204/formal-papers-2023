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
# Linear Estimates and Shared Inequalities for Pseudomeasure Spaces

This module formalizes Section 4.1 of Ambrose--Lopes
Filho--Nussenzveig Lopes (`arXiv:2308.08078`), together with the shared elementary lattice
inequalities, space-time kernel-sum estimate, and `k = 0` nonlinear mode integrability used
by the 1D and 2D pseudomeasure existence theorems and Section 5 analyticity.

## Main declarations

* `summable_intVec_rpow_of_lt_neg_dim`: convergence of `∑_{k ∈ ℤ^n_*} |k|^r` for `r < -n`.
* `ksKernelSumConst`, `ksKernelSumConst_pos`, `tsum_ksKernel_rpow_le`: uniform `ℝ≥0∞` bound on
  `∑_k |k|^α ∫_s^T exp(w(t,k) - w(s,k) - (t-s)σ(k)) dt` for `α - 4 < -n`.
* `ksWeightedSemigroupPMX`, `fourierCoeffDist_ksWeightedSemigroupPMX`,
  `normPM_ksWeightedSemigroupPMX_le`, `normX_ksWeightedSemigroupPMX_le`: continuous linear
  weighted semigroup `L_W : ZeroMeanPM n ℂ m₁ →L[ℂ] SpaceTimePMX n T m₁ m₂`.
* `ksSemigroupTraj`, `firstSemigroupLemma`,
  `secondSemigroupLemma`: unweighted semigroup estimates.
* `elementaryBoundsThreeFactors_left`, `elementaryBoundsThreeFactors_right`,
  `elementaryEstimateTwoFactors_left`, `elementaryEstimateTwoFactors_right`: inequalities
  \eqref{elementaryBoundsThreeFactors} and \eqref{elementaryEstimateTwoFactors} in any dimension.
* `ksNonlin_zero_mode_PMX`: a.e. summability and integrability of the `k = 0` nonlinear mode
  for `F : SpaceTimePMX n T m₁ m₂` with `2 ≤ m₁ + m₂`.
-/

public section
noncomputable section

open Complex Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Real

namespace Papers.arxiv_2308_08078

open Fourier

/-! ### 1. Lattice Power Summability and Shared Kernel-Sum Estimate -/

/-- For `r < -n` (`n ≥ 1`), the nonzero-mode series `∑_{k ∈ ℤ^n_*} |k|^r` converges. -/
theorem summable_intVec_rpow_of_lt_neg_dim {n : ℕ} [NeZero n] {r : ℝ} (hr : r < -(n : ℝ)) :
    Summable fun k : Fin n → ℤ ↦ if k = 0 then (0 : ℝ) else ‖intVec k‖ ^ r := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.succ_le_of_lt (NeZero.pos n)
  have hr_nonpos : r ≤ 0 := by linarith
  have htau : Summable fun k : Fin n → ℤ ↦ ‖k‖ ^ r :=
    TauCeti.summable_pi_int_norm_rpow r (by simpa [Fintype.card_fin] using hr)
  refine Summable.of_nonneg_of_le (fun k ↦ by split_ifs <;> positivity) (fun k ↦ ?_) htau
  by_cases hk : k = 0
  · simp only [hk, ↓reduceIte]
    positivity
  · simp only [hk, ↓reduceIte]
    exact Real.rpow_le_rpow_of_nonpos (norm_pos_iff.2 hk) (norm_pi_le_norm_intVec k) hr_nonpos

/-- Explicit kernel-sum constant for `tsum_ksKernel_rpow_le` and `normX_ksWeightedSemigroupPMX_le`,
combining the finite `Ω_F` bound `∑_{k ∈ Ω_F} C₁ T |k|^α` and the convergent `Ω_I` series
`(e^{C₂} / δ) ∑_{k ∈ ℤ^n_*} |k|^{α - 4}`. -/
def ksKernelSumConst {n : ℕ} {L : Fin n → ℝ} (hL : ∀ j, 0 < L j) {T : ℝ≥0∞}
    (W : KSWeight L T) (α : ℝ) : ℝ :=
  (∑ k ∈ (omegaF_finite hL).toFinset, W.C₁ * T.toReal * ‖intVec k‖ ^ α) +
    (Real.exp W.C₂ / W.δ) *
      ∑' k : Fin n → ℤ, if k = 0 then (0 : ℝ) else ‖intVec k‖ ^ (α - 4)

/-- Definitional unfolding of `ksKernelSumConst`. -/
theorem ksKernelSumConst_def {n : ℕ} {L : Fin n → ℝ} (hL : ∀ j, 0 < L j) {T : ℝ≥0∞}
    (W : KSWeight L T) (α : ℝ) :
    ksKernelSumConst hL W α =
      (∑ k ∈ (omegaF_finite hL).toFinset, W.C₁ * T.toReal * ‖intVec k‖ ^ α) +
        (Real.exp W.C₂ / W.δ) *
          ∑' k : Fin n → ℤ, if k = 0 then (0 : ℝ) else ‖intVec k‖ ^ (α - 4) := by
  rfl

/-- Positivity of `ksKernelSumConst` whenever `n ≥ 1` and `α - 4 < -n`. -/
theorem ksKernelSumConst_pos {n : ℕ} [NeZero n] {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) {α : ℝ} (hα : α - 4 < -(n : ℝ)) :
    0 < ksKernelSumConst hL W α := by
  rw [ksKernelSumConst_def]
  have hF : 0 ≤ ∑ k ∈ (omegaF_finite hL).toFinset, W.C₁ * T.toReal * ‖intVec k‖ ^ α :=
    Finset.sum_nonneg fun k _ ↦ by have := W.C₁_pos; positivity
  let e₀ : Fin n → ℤ := fun j ↦ if j = ⟨0, NeZero.pos n⟩ then 1 else 0
  have he₀ : e₀ ≠ 0 := fun h ↦ by
    have := congrFun h ⟨0, NeZero.pos n⟩
    simp [e₀] at this
  have hnorm_e₀ : ‖intVec e₀‖ = 1 := by
    refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 ?_
    rw [norm_intVec_sq, one_pow]
    have hsq : ∀ j : Fin n, (e₀ j : ℝ) ^ 2 =
        if j = ⟨0, NeZero.pos n⟩ then 1 else 0 := fun j ↦ by
      dsimp only [e₀]; split_ifs <;> norm_num
    simp_rw [hsq, Finset.sum_ite_eq', Finset.mem_univ]
    simp
  have hsum := summable_intVec_rpow_of_lt_neg_dim hα
  have h1_le : 1 ≤ ∑' k : Fin n → ℤ, if k = 0 then (0 : ℝ) else ‖intVec k‖ ^ (α - 4) := by
    have hle := hsum.le_tsum e₀ fun k _ ↦ by split_ifs <;> positivity
    simpa [he₀, hnorm_e₀] using hle
  have hcoeff_pos : 0 < Real.exp W.C₂ / W.δ := div_pos (Real.exp_pos _) W.δ_pos
  have hI : 0 < (Real.exp W.C₂ / W.δ) *
      ∑' k : Fin n → ℤ, if k = 0 then (0 : ℝ) else ‖intVec k‖ ^ (α - 4) :=
    mul_pos hcoeff_pos (zero_lt_one.trans_le h1_le)
  linarith

private theorem ksKernel_majorant_summable {n : ℕ} [NeZero n] {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) {α : ℝ} (hα : α - 4 < -(n : ℝ)) :
    Summable fun k : Fin n → ℤ ↦
      (if k ∈ (omegaF_finite hL).toFinset then W.C₁ * T.toReal * ‖intVec k‖ ^ α else 0) +
        (if k = 0 then (0 : ℝ) else (Real.exp W.C₂ / W.δ) * ‖intVec k‖ ^ (α - 4)) := by
  have hF : Summable fun k : Fin n → ℤ ↦
      if k ∈ (omegaF_finite hL).toFinset then W.C₁ * T.toReal * ‖intVec k‖ ^ α else 0 := by
    refine summable_of_ne_finset_zero (s := (omegaF_finite hL).toFinset) fun k hk ↦ ?_
    simp [hk]
  have hI : Summable fun k : Fin n → ℤ ↦
      if k = 0 then (0 : ℝ) else (Real.exp W.C₂ / W.δ) * ‖intVec k‖ ^ (α - 4) := by
    refine ((summable_intVec_rpow_of_lt_neg_dim hα).mul_left (Real.exp W.C₂ / W.δ)).congr
      fun k ↦ ?_
    by_cases hk : k = 0 <;> simp [hk]
  exact hF.add hI

private theorem ksKernel_majorant_tsum {n : ℕ} [NeZero n] {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    {T : ℝ≥0∞} (W : KSWeight L T) {α : ℝ} (hα : α - 4 < -(n : ℝ)) :
    (∑' k : Fin n → ℤ,
      ((if k ∈ (omegaF_finite hL).toFinset then W.C₁ * T.toReal * ‖intVec k‖ ^ α else 0) +
        (if k = 0 then (0 : ℝ) else (Real.exp W.C₂ / W.δ) * ‖intVec k‖ ^ (α - 4)))) =
      ksKernelSumConst hL W α := by
  have hF_sum : Summable fun k : Fin n → ℤ ↦
      if k ∈ (omegaF_finite hL).toFinset then W.C₁ * T.toReal * ‖intVec k‖ ^ α else 0 := by
    refine summable_of_ne_finset_zero (s := (omegaF_finite hL).toFinset) fun k hk ↦ ?_
    simp [hk]
  have hI_sum : Summable fun k : Fin n → ℤ ↦
      if k = 0 then (0 : ℝ) else (Real.exp W.C₂ / W.δ) * ‖intVec k‖ ^ (α - 4) := by
    refine ((summable_intVec_rpow_of_lt_neg_dim hα).mul_left (Real.exp W.C₂ / W.δ)).congr
      fun k ↦ ?_
    by_cases hk : k = 0 <;> simp [hk]
  rw [hF_sum.tsum_add hI_sum, ksKernelSumConst_def]
  congr 1
  · rw [tsum_eq_sum (s := (omegaF_finite hL).toFinset) fun k hk ↦ by simp [hk]]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp [hk]
  · rw [← tsum_mul_left]
    refine tsum_congr fun k ↦ ?_
    by_cases hk : k = 0 <;> simp [hk]

private theorem ksKernel_term_le {n : ℕ} {L : Fin n → ℝ} (hL : ∀ j, 0 < L j) {T : ℝ≥0∞}
    (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T) (α : ℝ) {s : ℝ} (hs : 0 ≤ s)
    (k : Fin n → ℤ) :
    ENNReal.ofReal (if k = 0 then (0 : ℝ) else ‖intVec k‖ ^ α) *
        (∫⁻ t in timeIoo T ∩ Ioi s,
          ENNReal.ofReal (Real.exp (W.w t.toNNReal k - W.w s.toNNReal k -
            (t - s) * ksSymbol L k))) ≤
      ENNReal.ofReal
        ((if k ∈ (omegaF_finite hL).toFinset then W.C₁ * T.toReal * ‖intVec k‖ ^ α else 0) +
          (if k = 0 then (0 : ℝ) else (Real.exp W.C₂ / W.δ) * ‖intVec k‖ ^ (α - 4))) := by
  by_cases hk0 : k = 0
  · simp [hk0]
  · simp only [hk0, ↓reduceIte]
    by_cases hkF : k ∈ omegaF L
    · have hkFin : k ∈ (omegaF_finite hL).toFinset := (omegaF_finite hL).mem_toFinset.2 hkF
      have hlint := lintegral_weight_kernel_omegaF_le hL W hCase hkF hs
      calc
        ENNReal.ofReal (‖intVec k‖ ^ α) *
            ∫⁻ t in timeIoo T ∩ Ioi s,
              ENNReal.ofReal (Real.exp (W.w t.toNNReal k - W.w s.toNNReal k -
                (t - s) * ksSymbol L k))
          ≤ ENNReal.ofReal (‖intVec k‖ ^ α) * ENNReal.ofReal (W.C₁ * T.toReal) := by
            gcongr
        _ = ENNReal.ofReal (W.C₁ * T.toReal * ‖intVec k‖ ^ α) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _), mul_comm]
        _ ≤ ENNReal.ofReal
              ((if k ∈ (omegaF_finite hL).toFinset then W.C₁ * T.toReal * ‖intVec k‖ ^ α else 0) +
                (Real.exp W.C₂ / W.δ) * ‖intVec k‖ ^ (α - 4)) := by
            apply ENNReal.ofReal_le_ofReal
            simp only [hkFin, ↓reduceIte]
            exact le_add_of_nonneg_right (by have := W.δ_pos; positivity)
    · have hkFin : k ∉ (omegaF_finite hL).toFinset :=
        fun h ↦ hkF ((omegaF_finite hL).mem_toFinset.1 h)
      have hkI : k ∈ omegaI L :=
        mem_omegaI.2 ⟨hk0, not_le.1 fun hle ↦ hkF (mem_omegaF.2 ⟨hk0, hle⟩)⟩
      have hlint := lintegral_weight_kernel_omegaI_le W hkI hs
      have hnorm_pos : 0 < ‖intVec k‖ := norm_intVec_pos_of_ne_zero hk0
      have hpow_eq :
          ‖intVec k‖ ^ α * (Real.exp W.C₂ / (W.δ * ‖intVec k‖ ^ 4)) =
            (Real.exp W.C₂ / W.δ) * ‖intVec k‖ ^ (α - 4) := by
        rw [Real.rpow_sub hnorm_pos, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hne : ‖intVec k‖ ^ (4 : ℕ) ≠ 0 := (pow_pos hnorm_pos 4).ne'
        field_simp
      calc
        ENNReal.ofReal (‖intVec k‖ ^ α) *
            ∫⁻ t in timeIoo T ∩ Ioi s,
              ENNReal.ofReal (Real.exp (W.w t.toNNReal k - W.w s.toNNReal k -
                (t - s) * ksSymbol L k))
          ≤ ENNReal.ofReal (‖intVec k‖ ^ α) *
              ENNReal.ofReal (Real.exp W.C₂ / (W.δ * ‖intVec k‖ ^ 4)) := by
            gcongr
        _ = ENNReal.ofReal ((Real.exp W.C₂ / W.δ) * ‖intVec k‖ ^ (α - 4)) := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg _) _), hpow_eq]
        _ ≤ ENNReal.ofReal
              ((if k ∈ (omegaF_finite hL).toFinset then W.C₁ * T.toReal * ‖intVec k‖ ^ α else 0) +
                (Real.exp W.C₂ / W.δ) * ‖intVec k‖ ^ (α - 4)) := by
            apply ENNReal.ofReal_le_ofReal
            simp only [hkFin, ↓reduceIte]
            linarith

/-- Uniform `ℝ≥0∞` kernel-sum estimate over `s ≥ 0` (Sections 4.1--4.3 and 5):
for `α - 4 < -n`, `∑'_k |k|^α ∫_s^T exp(w(t,k) - w(s,k) - (t-s)σ(k)) dt ≤ ksKernelSumConst`. -/
theorem tsum_ksKernel_rpow_le {n : ℕ} [NeZero n] {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T) {α : ℝ}
    (hα : α - 4 < -(n : ℝ)) {s : ℝ} (hs : 0 ≤ s) :
    (∑' k : Fin n → ℤ, ENNReal.ofReal (if k = 0 then (0 : ℝ) else ‖intVec k‖ ^ α) *
      (∫⁻ t in timeIoo T ∩ Ioi s,
        ENNReal.ofReal (Real.exp (W.w t.toNNReal k - W.w s.toNNReal k -
          (t - s) * ksSymbol L k)))) ≤ ENNReal.ofReal (ksKernelSumConst hL W α) := by
  have hle :
      (∑' k : Fin n → ℤ, ENNReal.ofReal (if k = 0 then (0 : ℝ) else ‖intVec k‖ ^ α) *
        (∫⁻ t in timeIoo T ∩ Ioi s,
          ENNReal.ofReal (Real.exp (W.w t.toNNReal k - W.w s.toNNReal k -
            (t - s) * ksSymbol L k)))) ≤
        ∑' k : Fin n → ℤ, ENNReal.ofReal
          ((if k ∈ (omegaF_finite hL).toFinset then W.C₁ * T.toReal * ‖intVec k‖ ^ α else 0) +
            (if k = 0 then (0 : ℝ) else (Real.exp W.C₂ / W.δ) * ‖intVec k‖ ^ (α - 4))) :=
    tsum_le_tsum fun k ↦ ksKernel_term_le hL hCase W α hs k
  have hsum := ksKernel_majorant_summable hL W hα
  have hnn : ∀ k : Fin n → ℤ,
      0 ≤ (if k ∈ (omegaF_finite hL).toFinset then W.C₁ * T.toReal * ‖intVec k‖ ^ α else 0) +
        (if k = 0 then (0 : ℝ) else (Real.exp W.C₂ / W.δ) * ‖intVec k‖ ^ (α - 4)) := by
    intro k
    refine add_nonneg ?_ ?_ <;> split_ifs <;>
      first | positivity | (have := W.C₁_pos; positivity) | (have := W.δ_pos; positivity)
  refine hle.trans_eq ?_
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsum, ksKernel_majorant_tsum hL W hα]

/-! ### 2. Weighted Linear Semigroup CLM `ZeroMeanPM →L[ℂ] SpaceTimePMX` -/

private theorem rpow_neg_mul_norm_le {n : ℕ} {m₁ : ℝ} (ψ₀ : ZeroMeanPM n ℂ m₁)
    {k : Fin n → ℤ} (hk : k ≠ 0) :
    ‖fourierCoeffDist ψ₀.toDist k‖ ≤ ‖intVec k‖ ^ (-m₁) * ‖ψ₀‖ := by
  have hpos := norm_intVec_pos_of_ne_zero hk
  have hmul := mul_norm_fourierCoeff_le_norm ψ₀ hk
  have h1 := mul_le_mul_of_nonneg_left hmul (Real.rpow_nonneg hpos.le (-m₁))
  rw [← mul_assoc, ← Real.rpow_add hpos, neg_add_cancel, Real.rpow_zero, one_mul] at h1
  exact h1

private theorem ksWeightedLinCoeff_integrableOn {n : ℕ} {L : Fin n → ℝ}
    (hL : ∀ j, 0 < L j) {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    {m₁ m₂ : ℝ} (ψ₀ : ZeroMeanPM n ℂ m₁) (k : Fin n → ℤ) :
    IntegrableOn (fun t : ℝ ↦ ‖ksWeightedLinCoeff W ψ₀.toDist t.toNNReal k‖)
      (timeIoo T) volume ∧
      freqWeight m₂ k * ∫ t in timeIoo T, ‖ksWeightedLinCoeff W ψ₀.toDist t.toNNReal k‖ ≤
        ((if k ∈ (omegaF_finite hL).toFinset then
            W.C₁ * T.toReal * ‖intVec k‖ ^ (m₂ - m₁) else 0) +
          (if k = 0 then (0 : ℝ) else
            (Real.exp W.C₂ / W.δ) * ‖intVec k‖ ^ (m₂ - m₁ - 4))) * ‖ψ₀‖ := by
  by_cases hk : k = 0
  · subst hk
    have h0 : (fun t : ℝ ↦ ‖ksWeightedLinCoeff W ψ₀.toDist t.toNNReal 0‖) = fun _ ↦ 0 := by
      ext t; simp
    rw [h0]
    refine ⟨integrableOn_zero, ?_⟩
    simp [(omegaF_finite hL).mem_toFinset]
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
  have hrpow_mul : ‖intVec k‖ ^ m₂ * ‖fourierCoeffDist ψ₀.toDist k‖ ≤
      ‖intVec k‖ ^ (m₂ - m₁) * ‖ψ₀‖ := by
    calc
      ‖intVec k‖ ^ m₂ * ‖fourierCoeffDist ψ₀.toDist k‖
        ≤ ‖intVec k‖ ^ m₂ * (‖intVec k‖ ^ (-m₁) * ‖ψ₀‖) :=
          mul_le_mul_of_nonneg_left (rpow_neg_mul_norm_le ψ₀ hk) (Real.rpow_nonneg hnorm_pos.le _)
      _ = (‖intVec k‖ ^ m₂ * ‖intVec k‖ ^ (-m₁)) * ‖ψ₀‖ := by ring
      _ = ‖intVec k‖ ^ (m₂ - m₁) * ‖ψ₀‖ := by
          rw [← Real.rpow_add hnorm_pos, sub_eq_add_neg]
  rw [freqWeight_of_ne_zero m₂ hk]
  have hbound1 : ‖intVec k‖ ^ m₂ * ∫ t in timeIoo T,
        ‖ksWeightedLinCoeff W ψ₀.toDist t.toNNReal k‖ ≤
      (if k ∈ (omegaF_finite hL).toFinset then W.C₁ * T.toReal
        else Real.exp W.C₂ / (W.δ * ‖intVec k‖ ^ 4)) *
        (‖intVec k‖ ^ (m₂ - m₁) * ‖ψ₀‖) := by
    calc
      ‖intVec k‖ ^ m₂ * ∫ t in timeIoo T, ‖ksWeightedLinCoeff W ψ₀.toDist t.toNNReal k‖
        ≤ ‖intVec k‖ ^ m₂ * ((if k ∈ (omegaF_finite hL).toFinset then W.C₁ * T.toReal
            else Real.exp W.C₂ / (W.δ * ‖intVec k‖ ^ 4)) * ‖fourierCoeffDist ψ₀.toDist k‖) :=
          mul_le_mul_of_nonneg_left hint_real (Real.rpow_nonneg hnorm_pos.le _)
      _ = (if k ∈ (omegaF_finite hL).toFinset then W.C₁ * T.toReal
            else Real.exp W.C₂ / (W.δ * ‖intVec k‖ ^ 4)) *
            (‖intVec k‖ ^ m₂ * ‖fourierCoeffDist ψ₀.toDist k‖) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hrpow_mul hker_nn
  refine hbound1.trans ?_
  by_cases hkF : k ∈ (omegaF_finite hL).toFinset
  · simp only [hkF, ↓reduceIte, hk]
    have h1 : (W.C₁ * T.toReal) * (‖intVec k‖ ^ (m₂ - m₁) * ‖ψ₀‖) =
        (W.C₁ * T.toReal * ‖intVec k‖ ^ (m₂ - m₁)) * ‖ψ₀‖ := by ring
    rw [h1]
    exact mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right (by have := W.δ_pos; positivity)) (norm_nonneg _)
  · simp only [hkF, ↓reduceIte, hk]
    have hpow4 : (Real.exp W.C₂ / (W.δ * ‖intVec k‖ ^ 4)) *
        (‖intVec k‖ ^ (m₂ - m₁) * ‖ψ₀‖) =
        ((Real.exp W.C₂ / W.δ) * ‖intVec k‖ ^ (m₂ - m₁ - 4)) * ‖ψ₀‖ := by
      have heq : ‖intVec k‖ ^ (m₂ - m₁ - 4) = ‖intVec k‖ ^ (m₂ - m₁) / ‖intVec k‖ ^ (4 : ℕ) := by
        rw [Real.rpow_sub hnorm_pos, show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
      rw [heq]
      have hne : ‖intVec k‖ ^ (4 : ℕ) ≠ 0 := (pow_pos hnorm_pos 4).ne'
      field_simp
    rw [hpow4]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left le_rfl) (norm_nonneg _)

private def ksWeightedSemigroupFun {n : ℕ} [NeZero n] {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T) {m₁ m₂ : ℝ}
    (hm : m₂ - m₁ - 4 < -(n : ℝ)) (ψ₀ : ZeroMeanPM n ℂ m₁) : SpaceTimePMX n T m₁ m₂ :=
  SpaceTimePMX.ofModeTraj (fun t k ↦ ksWeightedLinCoeff W ψ₀.toDist t k)
    (fun t ↦ ksWeightedLinCoeff_zero_mode W ψ₀.toDist t)
    (fun t ht k ↦ by simp [ksWeightedLinCoeff_def, ht])
    (fun k ↦ aestronglyMeasurable_ksWeightedLinCoeff W ψ₀.toDist k)
    (M := W.C₁ * ‖ψ₀‖)
    (fun t k hk ↦ by
      by_cases ht : T < (t : ℝ≥0∞)
      · simp only [ksWeightedLinCoeff_def, hk, ht, or_true, ↓reduceIte, norm_zero, mul_zero]
        exact mul_nonneg W.C₁_pos.le (norm_nonneg _)
      · have hle : (t : ℝ≥0∞) ≤ T := not_lt.1 ht
        rw [ksWeightedLinCoeff_eq_of_le W ψ₀.toDist hle hk, norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_pos _).le]
        calc
          ‖intVec k‖ ^ m₁ * (Real.exp (W.w t k - (t : ℝ) * ksSymbol L k) *
              ‖fourierCoeffDist ψ₀.toDist k‖)
            = Real.exp (W.w t k - (t : ℝ) * ksSymbol L k) *
                (‖intVec k‖ ^ m₁ * ‖fourierCoeffDist ψ₀.toDist k‖) := by ring
          _ ≤ W.C₁ * ‖ψ₀‖ :=
              mul_le_mul (W.exp_lin_bound hle hk) (mul_norm_fourierCoeff_le_norm ψ₀ hk)
                (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _)) W.C₁_pos.le)
    (fun k ↦ (ksWeightedLinCoeff_integrableOn (m₂ := m₂) hL hCase W ψ₀ k).1)
    (Summable.of_nonneg_of_le
      (fun k ↦ mul_nonneg (freqWeight_nonneg m₂ k) (integral_nonneg fun _ ↦ norm_nonneg _))
      (fun k ↦ (ksWeightedLinCoeff_integrableOn (m₂ := m₂) hL hCase W ψ₀ k).2)
      ((ksKernel_majorant_summable hL W hm).mul_right ‖ψ₀‖))

/-- Continuous linear weighted semigroup operator
`L_W : ZeroMeanPM n ℂ m₁ →L[ℂ] SpaceTimePMX n T m₁ m₂` for any `W : KSWeight L T` and
`m₂ - m₁ - 4 < -n`. -/
def ksWeightedSemigroupPMX {n : ℕ} [NeZero n] {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T) {m₁ m₂ : ℝ}
    (hm : m₂ - m₁ - 4 < -(n : ℝ)) :
    ZeroMeanPM n ℂ m₁ →L[ℂ] SpaceTimePMX n T m₁ m₂ :=
  LinearMap.mkContinuous
    { toFun := ksWeightedSemigroupFun hL hCase W hm
      map_add' := fun ψ₀ ψ₁ ↦ by
        ext1; funext t; apply PeriodicDist.ext_fourierCoeff; intro k
        simp only [ksWeightedSemigroupFun, SpaceTimePMX.toFun_eq_coe, SpaceTimePMX.add_apply,
          fourierCoeffDist_add, SpaceTimePMX.fourierCoeffDist_ofModeTraj, ZeroMeanPM.toDist_add]
        simp only [ksWeightedLinCoeff_def]
        split_ifs <;> simp [mul_add]
      map_smul' := fun c ψ₀ ↦ by
        ext1; funext t; apply PeriodicDist.ext_fourierCoeff; intro k
        simp only [ksWeightedSemigroupFun, SpaceTimePMX.toFun_eq_coe, SpaceTimePMX.smul_apply,
          fourierCoeffDist_smul, RingHom.id_apply, SpaceTimePMX.fourierCoeffDist_ofModeTraj,
          ZeroMeanPM.toDist_smul]
        simp only [ksWeightedLinCoeff_def]
        split_ifs <;> simp [smul_eq_mul]; ring }
    (W.C₁ + ksKernelSumConst hL W (m₂ - m₁))
    fun ψ₀ ↦ by
      have hPM : normPM m₁ (ksWeightedSemigroupFun hL hCase W hm ψ₀).toFun ≤ W.C₁ * ‖ψ₀‖ := by
        refine normPM_le (mul_nonneg W.C₁_pos.le (norm_nonneg _)) fun t k hk ↦ ?_
        simp only [ksWeightedSemigroupFun, SpaceTimePMX.toFun_eq_coe,
          SpaceTimePMX.fourierCoeffDist_ofModeTraj]
        by_cases ht : T < (t : ℝ≥0∞)
        · simp only [ksWeightedLinCoeff_def, hk, ht, or_true, ↓reduceIte, norm_zero, mul_zero]
          exact mul_nonneg W.C₁_pos.le (norm_nonneg _)
        · have hle : (t : ℝ≥0∞) ≤ T := not_lt.1 ht
          rw [ksWeightedLinCoeff_eq_of_le W ψ₀.toDist hle hk, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          calc
            ‖intVec k‖ ^ m₁ * (Real.exp (W.w t k - (t : ℝ) * ksSymbol L k) *
                ‖fourierCoeffDist ψ₀.toDist k‖)
              = Real.exp (W.w t k - (t : ℝ) * ksSymbol L k) *
                  (‖intVec k‖ ^ m₁ * ‖fourierCoeffDist ψ₀.toDist k‖) := by ring
            _ ≤ W.C₁ * ‖ψ₀‖ :=
                mul_le_mul (W.exp_lin_bound hle hk) (mul_norm_fourierCoeff_le_norm ψ₀ hk)
                  (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _)) W.C₁_pos.le
      have hX : normX T m₂ (ksWeightedSemigroupFun hL hCase W hm ψ₀).toFun ≤
          ksKernelSumConst hL W (m₂ - m₁) * ‖ψ₀‖ := by
        rw [normX_def]
        have htsum_eq : ∀ k : Fin n → ℤ,
            freqWeight m₂ k * ∫ t in timeIoo T,
              ‖fourierCoeffDist ((ksWeightedSemigroupFun hL hCase W hm ψ₀).toFun t.toNNReal) k‖ =
            freqWeight m₂ k * ∫ t in timeIoo T,
              ‖ksWeightedLinCoeff W ψ₀.toDist t.toNNReal k‖ := fun k ↦ by
          simp [ksWeightedSemigroupFun, SpaceTimePMX.toFun_eq_coe]
        simp_rw [htsum_eq]
        have hLHS_sum : Summable fun k : Fin n → ℤ ↦
            freqWeight m₂ k * ∫ t in timeIoo T, ‖ksWeightedLinCoeff W ψ₀.toDist t.toNNReal k‖ :=
          ((memX_def T m₂ _).1 (ksWeightedSemigroupFun hL hCase W hm ψ₀).mem_X).2.congr fun k ↦ by
            simp [ksWeightedSemigroupFun, SpaceTimePMX.toFun_eq_coe]
        have hRHS_sum := (ksKernel_majorant_summable hL W hm).mul_right ‖ψ₀‖
        calc
          ∑' k : Fin n → ℤ,
              freqWeight m₂ k * ∫ t in timeIoo T, ‖ksWeightedLinCoeff W ψ₀.toDist t.toNNReal k‖
            ≤ ∑' k : Fin n → ℤ,
                ((if k ∈ (omegaF_finite hL).toFinset then
                    W.C₁ * T.toReal * ‖intVec k‖ ^ (m₂ - m₁) else 0) +
                  (if k = 0 then (0 : ℝ) else
                    (Real.exp W.C₂ / W.δ) * ‖intVec k‖ ^ (m₂ - m₁ - 4))) * ‖ψ₀‖ :=
              hLHS_sum.tsum_le_tsum
                (fun k ↦ (ksWeightedLinCoeff_integrableOn (m₂ := m₂) hL hCase W ψ₀ k).2) hRHS_sum
          _ = ksKernelSumConst hL W (m₂ - m₁) * ‖ψ₀‖ := by
              rw [tsum_mul_right, ksKernel_majorant_tsum hL W hm]
      rw [SpaceTimePMX.norm_def]
      change normPM m₁ (ksWeightedSemigroupFun hL hCase W hm ψ₀).toFun +
        normX T m₂ (ksWeightedSemigroupFun hL hCase W hm ψ₀).toFun ≤ _
      linarith

/-- Fourier coefficients of `ksWeightedSemigroupPMX hL hCase W hm ψ₀ t` equal
`ksWeightedLinCoeff W ψ₀.toDist t`. -/
@[simp] theorem fourierCoeffDist_ksWeightedSemigroupPMX {n : ℕ} [NeZero n] {L : Fin n → ℝ}
    (hL : ∀ j, 0 < L j) {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    {m₁ m₂ : ℝ} (hm : m₂ - m₁ - 4 < -(n : ℝ)) (ψ₀ : ZeroMeanPM n ℂ m₁)
    (t : NNReal) (k : Fin n → ℤ) :
    fourierCoeffDist (ksWeightedSemigroupPMX hL hCase W hm ψ₀ t) k =
      ksWeightedLinCoeff W ψ₀.toDist t k := by
  change fourierCoeffDist (ksWeightedSemigroupFun hL hCase W hm ψ₀ t) k = _
  simp [ksWeightedSemigroupFun]

/-- The `\mathcal{PM}^{m_1}` norm bound on `ksWeightedSemigroupPMX`. -/
theorem normPM_ksWeightedSemigroupPMX_le {n : ℕ} [NeZero n] {L : Fin n → ℝ}
    (hL : ∀ j, 0 < L j) {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    {m₁ m₂ : ℝ} (hm : m₂ - m₁ - 4 < -(n : ℝ)) (ψ₀ : ZeroMeanPM n ℂ m₁) :
    normPM m₁ (ksWeightedSemigroupPMX hL hCase W hm ψ₀).toFun ≤ W.C₁ * ‖ψ₀‖ := by
  refine normPM_le (mul_nonneg W.C₁_pos.le (norm_nonneg _)) fun t k hk ↦ ?_
  rw [SpaceTimePMX.toFun_eq_coe, fourierCoeffDist_ksWeightedSemigroupPMX]
  by_cases ht : T < (t : ℝ≥0∞)
  · simp only [ksWeightedLinCoeff_def, hk, ht, or_true, ↓reduceIte, norm_zero, mul_zero]
    exact mul_nonneg W.C₁_pos.le (norm_nonneg _)
  · have hle : (t : ℝ≥0∞) ≤ T := not_lt.1 ht
    rw [ksWeightedLinCoeff_eq_of_le W ψ₀.toDist hle hk, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    calc
      ‖intVec k‖ ^ m₁ * (Real.exp (W.w t k - (t : ℝ) * ksSymbol L k) *
          ‖fourierCoeffDist ψ₀.toDist k‖)
        = Real.exp (W.w t k - (t : ℝ) * ksSymbol L k) *
            (‖intVec k‖ ^ m₁ * ‖fourierCoeffDist ψ₀.toDist k‖) := by ring
      _ ≤ W.C₁ * ‖ψ₀‖ :=
          mul_le_mul (W.exp_lin_bound hle hk) (mul_norm_fourierCoeff_le_norm ψ₀ hk)
            (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _)) W.C₁_pos.le

/-- The `\mathcal{X}^{m_2}` norm bound on `ksWeightedSemigroupPMX`, with explicit constant
`ksKernelSumConst hL W (m₂ - m₁) > 0`. -/
theorem normX_ksWeightedSemigroupPMX_le {n : ℕ} [NeZero n] {L : Fin n → ℝ}
    (hL : ∀ j, 0 < L j) {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    {m₁ m₂ : ℝ} (hm : m₂ - m₁ - 4 < -(n : ℝ)) (ψ₀ : ZeroMeanPM n ℂ m₁) :
    normX T m₂ (ksWeightedSemigroupPMX hL hCase W hm ψ₀).toFun ≤
      ksKernelSumConst hL W (m₂ - m₁) * ‖ψ₀‖ := by
  rw [normX_def]
  have htsum_eq : ∀ k : Fin n → ℤ,
      freqWeight m₂ k * ∫ t in timeIoo T,
        ‖fourierCoeffDist ((ksWeightedSemigroupPMX hL hCase W hm ψ₀).toFun t.toNNReal) k‖ =
      freqWeight m₂ k * ∫ t in timeIoo T,
        ‖ksWeightedLinCoeff W ψ₀.toDist t.toNNReal k‖ := fun k ↦ by
    simp [SpaceTimePMX.toFun_eq_coe]
  simp_rw [htsum_eq]
  have hLHS_sum : Summable fun k : Fin n → ℤ ↦
      freqWeight m₂ k * ∫ t in timeIoo T, ‖ksWeightedLinCoeff W ψ₀.toDist t.toNNReal k‖ :=
    ((memX_def T m₂ _).1 (ksWeightedSemigroupPMX hL hCase W hm ψ₀).mem_X).2.congr fun k ↦ by
      simp [SpaceTimePMX.toFun_eq_coe]
  have hRHS_sum := (ksKernel_majorant_summable hL W hm).mul_right ‖ψ₀‖
  calc
    ∑' k : Fin n → ℤ,
        freqWeight m₂ k * ∫ t in timeIoo T, ‖ksWeightedLinCoeff W ψ₀.toDist t.toNNReal k‖
      ≤ ∑' k : Fin n → ℤ,
          ((if k ∈ (omegaF_finite hL).toFinset then
              W.C₁ * T.toReal * ‖intVec k‖ ^ (m₂ - m₁) else 0) +
            (if k = 0 then (0 : ℝ) else
              (Real.exp W.C₂ / W.δ) * ‖intVec k‖ ^ (m₂ - m₁ - 4))) * ‖ψ₀‖ :=
        hLHS_sum.tsum_le_tsum
          (fun k ↦ (ksWeightedLinCoeff_integrableOn (m₂ := m₂) hL hCase W ψ₀ k).2) hRHS_sum
    _ = ksKernelSumConst hL W (m₂ - m₁) * ‖ψ₀‖ := by
        rw [tsum_mul_right, ksKernel_majorant_tsum hL W hm]

/-- Full `SpaceTimePMX` norm bound on `ksWeightedSemigroupPMX`. -/
theorem norm_ksWeightedSemigroupPMX_le {n : ℕ} [NeZero n] {L : Fin n → ℝ}
    (hL : ∀ j, 0 < L j) {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    {m₁ m₂ : ℝ} (hm : m₂ - m₁ - 4 < -(n : ℝ)) (ψ₀ : ZeroMeanPM n ℂ m₁) :
    ‖ksWeightedSemigroupPMX hL hCase W hm ψ₀‖ ≤
      (W.C₁ + ksKernelSumConst hL W (m₂ - m₁)) * ‖ψ₀‖ := by
  rw [SpaceTimePMX.norm_def]
  linarith [normPM_ksWeightedSemigroupPMX_le hL hCase W hm ψ₀,
    normX_ksWeightedSemigroupPMX_le hL hCase W hm ψ₀]

/-- Operator-norm bound on `ksWeightedSemigroupPMX`. -/
theorem opNorm_ksWeightedSemigroupPMX_le {n : ℕ} [NeZero n] {L : Fin n → ℝ}
    (hL : ∀ j, 0 < L j) {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) (W : KSWeight L T)
    {m₁ m₂ : ℝ} (hm : m₂ - m₁ - 4 < -(n : ℝ)) :
    ‖ksWeightedSemigroupPMX hL hCase W hm‖ ≤ W.C₁ + ksKernelSumConst hL W (m₂ - m₁) := by
  refine ContinuousLinearMap.opNorm_le_bound _ ?_ (norm_ksWeightedSemigroupPMX_le hL hCase W hm)
  exact add_nonneg W.C₁_pos.le (ksKernelSumConst_pos hL W hm).le

/-! ### 3. Unweighted Semigroup `ksSemigroupTraj`, Lemma 3, and Lemma 4 -/

private theorem isTemperateFourier_ksSemigroup {n : ℕ} (L : Fin n → ℝ) (T : ℝ≥0∞)
    (ψ₀ : PeriodicDist n ℂ) (t : NNReal) :
    IsTemperateFourier fun k : Fin n → ℤ ↦
      if k = 0 ∨ T < (t : ℝ≥0∞) then 0
      else ((Real.exp (-(t : ℝ) * ksSymbol L k) : ℝ) : ℂ) * fourierCoeffDist ψ₀ k := by
  obtain ⟨C, N, hC, hbound⟩ := isTemperateFourier_def.1 (isTemperateFourier_fourierCoeffDist ψ₀)
  refine isTemperateFourier_def.2 ⟨Real.exp ((t : ℝ) / 4) * C, N, by positivity, fun k ↦ ?_⟩
  by_cases hk : k = 0 ∨ T < (t : ℝ≥0∞)
  · simp only [hk, ↓reduceIte, norm_zero]
    exact mul_nonneg (mul_nonneg (Real.exp_pos _).le hC) (pow_nonneg (by positivity) N)
  · simp only [hk, ↓reduceIte, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_pos _).le]
    have hsym : -(1 / 4 : ℝ) ≤ ksSymbol L k := by
      rw [ksSymbol_def]; nlinarith [sq_nonneg (ksFreqSq L k - 1 / 2)]
    have hexp : Real.exp (-(t : ℝ) * ksSymbol L k) ≤ Real.exp ((t : ℝ) / 4) := by
      apply Real.exp_le_exp.2
      nlinarith [t.coe_nonneg]
    calc
      Real.exp (-(t : ℝ) * ksSymbol L k) * ‖fourierCoeffDist ψ₀ k‖
        ≤ Real.exp ((t : ℝ) / 4) * (C * (1 + ‖intVec k‖) ^ N) :=
          mul_le_mul hexp (hbound k) (norm_nonneg _) (Real.exp_pos _).le
      _ = Real.exp ((t : ℝ) / 4) * C * (1 + ‖intVec k‖) ^ N := by ring

/-- The unweighted Kuramoto-Sivashinsky linear semigroup trajectory `(S ψ₀)(t)`, supported on
`t ≤ T` with zero spatial mean and `k`-th mode `exp(-t σ(Δ^2 + Δ)(k)) ψ̂₀(k)` for `k ≠ 0`. -/
def ksSemigroupTraj {n : ℕ} (L : Fin n → ℝ) (T : ℝ≥0∞) (ψ₀ : PeriodicDist n ℂ)
    (t : NNReal) : PeriodicDist n ℂ :=
  PeriodicDist.ofFourierCoeffs
    (fun k ↦ if k = 0 ∨ T < (t : ℝ≥0∞) then 0
      else ((Real.exp (-(t : ℝ) * ksSymbol L k) : ℝ) : ℂ) * fourierCoeffDist ψ₀ k)
    (isTemperateFourier_ksSemigroup L T ψ₀ t)

@[simp] theorem fourierCoeffDist_ksSemigroupTraj {n : ℕ} (L : Fin n → ℝ) (T : ℝ≥0∞)
    (ψ₀ : PeriodicDist n ℂ) (t : NNReal) (k : Fin n → ℤ) :
    fourierCoeffDist (ksSemigroupTraj L T ψ₀ t) k =
      if k = 0 ∨ T < (t : ℝ≥0∞) then 0
      else ((Real.exp (-(t : ℝ) * ksSymbol L k) : ℝ) : ℂ) * fourierCoeffDist ψ₀ k := by
  rw [ksSemigroupTraj, fourierCoeffDist_ofFourierCoeffs]

theorem fourierCoeffDist_ksSemigroupTraj_zero_mode {n : ℕ} (L : Fin n → ℝ) (T : ℝ≥0∞)
    (ψ₀ : PeriodicDist n ℂ) (t : NNReal) :
    fourierCoeffDist (ksSemigroupTraj L T ψ₀ t) 0 = 0 := by
  simp

theorem fourierCoeffDist_ksSemigroupTraj_eq_of_le {n : ℕ} (L : Fin n → ℝ) (T : ℝ≥0∞)
    (ψ₀ : PeriodicDist n ℂ) {t : NNReal} (ht : (t : ℝ≥0∞) ≤ T) {k : Fin n → ℤ} (hk : k ≠ 0) :
    fourierCoeffDist (ksSemigroupTraj L T ψ₀ t) k =
      ((Real.exp (-(t : ℝ) * ksSymbol L k) : ℝ) : ℂ) * fourierCoeffDist ψ₀ k := by
  simp [hk, not_lt.2 ht]

/-- **Lemma 3** (`\label{firstSemigroupLemma}` in `arXiv:2308.08078`):
for any `m : ℝ` and `M₁ > 0` satisfying \eqref{M1}, the semigroup trajectory
`ksSemigroupTraj L T ψ₀.toDist` belongs to `\mathcal{PM}^m` and satisfies
`‖S ψ₀‖_{\mathcal{PM}^m} ≤ M₁ ‖ψ₀‖_{PM^m}`. -/
theorem firstSemigroupLemma {n : ℕ} {L : Fin n → ℝ} {T : ℝ≥0∞} {m : ℝ}
    {M₁ : ℝ} (hM₁_pos : 0 < M₁)
    (hM₁ : ∀ t : NNReal, (t : ℝ≥0∞) ≤ T → ∀ k : Fin n → ℤ, k ≠ 0 →
      Real.exp (-(t : ℝ) * ksSymbol L k) ≤ M₁)
    (ψ₀ : ZeroMeanPM n ℂ m) :
    MemPM m (ksSemigroupTraj L T ψ₀.toDist) ∧
      normPM m (ksSemigroupTraj L T ψ₀.toDist) ≤ M₁ * ‖ψ₀‖ := by
  have hbound : ∀ t : NNReal, ∀ k : Fin n → ℤ, k ≠ 0 →
      ‖intVec k‖ ^ m * ‖fourierCoeffDist (ksSemigroupTraj L T ψ₀.toDist t) k‖ ≤ M₁ * ‖ψ₀‖ := by
    intro t k hk
    by_cases ht : T < (t : ℝ≥0∞)
    · simp only [fourierCoeffDist_ksSemigroupTraj, hk, ht, or_true, ↓reduceIte, norm_zero,
        mul_zero]
      exact mul_nonneg hM₁_pos.le (norm_nonneg _)
    · have hle : (t : ℝ≥0∞) ≤ T := not_lt.1 ht
      rw [fourierCoeffDist_ksSemigroupTraj_eq_of_le L T ψ₀.toDist hle hk, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      calc
        ‖intVec k‖ ^ m * (Real.exp (-(t : ℝ) * ksSymbol L k) * ‖fourierCoeffDist ψ₀.toDist k‖)
          = Real.exp (-(t : ℝ) * ksSymbol L k) *
              (‖intVec k‖ ^ m * ‖fourierCoeffDist ψ₀.toDist k‖) := by ring
        _ ≤ M₁ * ‖ψ₀‖ :=
            mul_le_mul (hM₁ t hle k hk) (mul_norm_fourierCoeff_le_norm ψ₀ hk)
              (mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _) (norm_nonneg _)) hM₁_pos.le
  refine ⟨(memPM_def m _).2 ⟨M₁ * ‖ψ₀‖, ?_⟩,
    normPM_le (mul_nonneg hM₁_pos.le (norm_nonneg _)) hbound⟩
  rintro _ ⟨⟨k, t⟩, rfl⟩
  by_cases hk : k = 0
  · simpa [hk] using mul_nonneg hM₁_pos.le (norm_nonneg _)
  · simpa [hk] using hbound t k hk

/-- **Lemma 4** (`\label{secondSemigroupLemma}` in `arXiv:2308.08078`):
for `m₁, m₂ ∈ ℝ` satisfying `m₂ - m₁ - 4 < -n`, there exists `K > 0` such that for any
`ψ₀ : ZeroMeanPM n ℂ m₁`, `ksSemigroupTraj L T ψ₀.toDist` belongs to `\mathcal{X}^{m_2}` and
satisfies `‖S ψ₀‖_{\mathcal{X}^{m_2}} ≤ K ‖ψ₀‖_{PM^{m_1}}`. -/
theorem secondSemigroupLemma {n : ℕ} [NeZero n] {L : Fin n → ℝ} (hL : ∀ j, 0 < L j)
    {T : ℝ≥0∞} (hCase : IsCaseA L ∨ T < ⊤) {m₁ m₂ : ℝ} (hm : m₂ - m₁ - 4 < -(n : ℝ)) :
    ∃ K : ℝ, 0 < K ∧ ∀ ψ₀ : ZeroMeanPM n ℂ m₁,
      MemX T m₂ (ksSemigroupTraj L T ψ₀.toDist) ∧
        normX T m₂ (ksSemigroupTraj L T ψ₀.toDist) ≤ K * ‖ψ₀‖ := by
  obtain ⟨M₁, hM₁_ge, hM₁⟩ := exists_M1 hL hCase.symm
  obtain ⟨M₂, hM₂_pos, hM₂⟩ := exists_M2 hL
  let W : KSWeight L T := KSWeight.unweighted (zero_lt_one.trans_le hM₁_ge) hM₁ hM₂_pos hM₂
  refine ⟨ksKernelSumConst hL W (m₂ - m₁), ksKernelSumConst_pos hL W hm, fun ψ₀ ↦ ?_⟩
  have heq : ksSemigroupTraj L T ψ₀.toDist =
      (ksWeightedSemigroupPMX hL hCase W hm ψ₀).toFun := by
    funext t
    apply PeriodicDist.ext_fourierCoeff
    intro k
    rw [SpaceTimePMX.toFun_eq_coe, fourierCoeffDist_ksWeightedSemigroupPMX]
    simp [W, ksWeightedLinCoeff_def]
  rw [heq]
  exact ⟨(ksWeightedSemigroupPMX hL hCase W hm ψ₀).mem_X,
    normX_ksWeightedSemigroupPMX_le hL hCase W hm ψ₀⟩

/-! ### 4. Elementary Frequency-Ratio Inequalities (All Dimensions) -/

/-- Left half of \eqref{elementaryBoundsThreeFactors}, valid in any dimension `n`:
`|k - j|^p / (|k|^p |j|^p) ≤ 2^p` for `p > 0` and nonzero `k, j` with `k ≠ j`. -/
theorem elementaryBoundsThreeFactors_left {n : ℕ} {p : ℝ} (hp : 0 < p) {k j : Fin n → ℤ}
    (hk : k ≠ 0) (hj : j ≠ 0) (_hkj : k ≠ j) :
    ‖intVec (k - j)‖ ^ p / (‖intVec k‖ ^ p * ‖intVec j‖ ^ p) ≤ 2 ^ p := by
  have hk1 : 1 ≤ ‖intVec k‖ := one_le_norm_intVec_of_ne_zero hk
  have hj1 : 1 ≤ ‖intVec j‖ := one_le_norm_intVec_of_ne_zero hj
  have hkpos : 0 < ‖intVec k‖ := zero_lt_one.trans_le hk1
  have hjpos : 0 < ‖intVec j‖ := zero_lt_one.trans_le hj1
  have htri : ‖intVec (k - j)‖ ≤ ‖intVec k‖ + ‖intVec j‖ := by
    rw [intVec_sub]; exact norm_sub_le _ _
  have hmul : ‖intVec (k - j)‖ ≤ 2 * (‖intVec k‖ * ‖intVec j‖) := by
    have h1 : ‖intVec k‖ ≤ ‖intVec k‖ * ‖intVec j‖ := le_mul_of_one_le_right hkpos.le hj1
    have h2 : ‖intVec j‖ ≤ ‖intVec k‖ * ‖intVec j‖ := le_mul_of_one_le_left hjpos.le hk1
    linarith
  have hdiv : ‖intVec (k - j)‖ / (‖intVec k‖ * ‖intVec j‖) ≤ 2 :=
    (div_le_iff₀ (mul_pos hkpos hjpos)).2 (by linarith)
  have hpow : (‖intVec (k - j)‖ / (‖intVec k‖ * ‖intVec j‖)) ^ p ≤ (2 : ℝ) ^ p :=
    Real.rpow_le_rpow (div_nonneg (norm_nonneg _) (mul_pos hkpos hjpos).le) hdiv hp.le
  rw [Real.div_rpow (norm_nonneg _) (mul_pos hkpos hjpos).le,
    Real.mul_rpow hkpos.le hjpos.le] at hpow
  exact hpow

/-- Right half of \eqref{elementaryBoundsThreeFactors}, valid in any dimension `n`:
`|j|^p / (|k|^p |k - j|^p) ≤ 2^p` for `p > 0` and nonzero `k, j` with `k ≠ j`. -/
theorem elementaryBoundsThreeFactors_right {n : ℕ} {p : ℝ} (hp : 0 < p) {k j : Fin n → ℤ}
    (hk : k ≠ 0) (hj : j ≠ 0) (hkj : k ≠ j) :
    ‖intVec j‖ ^ p / (‖intVec k‖ ^ p * ‖intVec (k - j)‖ ^ p) ≤ 2 ^ p := by
  have hkj' : k - j ≠ 0 := sub_ne_zero.2 hkj
  have hne : k ≠ k - j := fun h ↦ hj (by rw [eq_sub_iff_add_eq] at h; simpa using h.symm)
  have h := elementaryBoundsThreeFactors_left hp hk hkj' hne
  simpa only [sub_sub_cancel] using h

/-- Left half of \eqref{elementaryEstimateTwoFactors}, valid in any dimension `n`:
`|k - j|^p / |j|^p ≤ 2^p |k|^p` for `p > 0` and nonzero `k, j`. -/
theorem elementaryEstimateTwoFactors_left {n : ℕ} {p : ℝ} (hp : 0 < p) {k j : Fin n → ℤ}
    (hk : k ≠ 0) (hj : j ≠ 0) :
    ‖intVec (k - j)‖ ^ p / ‖intVec j‖ ^ p ≤ 2 ^ p * ‖intVec k‖ ^ p := by
  have hk1 : 1 ≤ ‖intVec k‖ := one_le_norm_intVec_of_ne_zero hk
  have hj1 : 1 ≤ ‖intVec j‖ := one_le_norm_intVec_of_ne_zero hj
  have hkpos : 0 < ‖intVec k‖ := zero_lt_one.trans_le hk1
  have hjpos : 0 < ‖intVec j‖ := zero_lt_one.trans_le hj1
  have htri : ‖intVec (k - j)‖ ≤ ‖intVec k‖ + ‖intVec j‖ := by
    rw [intVec_sub]; exact norm_sub_le _ _
  have hmul : ‖intVec (k - j)‖ ≤ (2 * ‖intVec k‖) * ‖intVec j‖ := by
    have h1 : ‖intVec k‖ ≤ ‖intVec k‖ * ‖intVec j‖ := le_mul_of_one_le_right hkpos.le hj1
    have h2 : ‖intVec j‖ ≤ ‖intVec k‖ * ‖intVec j‖ := le_mul_of_one_le_left hjpos.le hk1
    linarith
  have hdiv : ‖intVec (k - j)‖ / ‖intVec j‖ ≤ 2 * ‖intVec k‖ :=
    (div_le_iff₀ hjpos).2 hmul
  have hpow : (‖intVec (k - j)‖ / ‖intVec j‖) ^ p ≤ (2 * ‖intVec k‖) ^ p :=
    Real.rpow_le_rpow (div_nonneg (norm_nonneg _) hjpos.le) hdiv hp.le
  rw [Real.div_rpow (norm_nonneg _) hjpos.le, Real.mul_rpow zero_le_two hkpos.le] at hpow
  exact hpow

/-- Right half of \eqref{elementaryEstimateTwoFactors}, valid in any dimension `n`:
`|j|^p / |k - j|^p ≤ 2^p |k|^p` for `p > 0`, `k ≠ 0`, and `k ≠ j`. -/
theorem elementaryEstimateTwoFactors_right {n : ℕ} {p : ℝ} (hp : 0 < p) {k j : Fin n → ℤ}
    (hk : k ≠ 0) (hkj : k ≠ j) :
    ‖intVec j‖ ^ p / ‖intVec (k - j)‖ ^ p ≤ 2 ^ p * ‖intVec k‖ ^ p := by
  simpa only [sub_sub_cancel] using elementaryEstimateTwoFactors_left hp hk (sub_ne_zero.2 hkj)

/-! ### 5. Zero-Mode `k = 0` Summability and Integrability in `SpaceTimePMX` -/

private theorem norm_ksNonlinTerm_zero_mode_le {n : ℕ} [NeZero n] (L : Fin n → ℝ)
    {T : ℝ≥0∞} {m₁ m₂ : ℝ} (hm : 2 ≤ m₁ + m₂) (F : SpaceTimePMX n T m₁ m₂)
    (s : ℝ) (j : Fin n → ℤ) :
    ‖ksNonlinTerm L (F s.toNNReal) (F s.toNNReal) 0 j‖ ≤
      (ksScaleMax L * normPM m₁ F.toFun) *
        (freqWeight m₂ j * ‖fourierCoeffDist (F s.toNNReal) j‖) := by
  have hsc : 0 ≤ ksScaleMax L := by
    have j₀ : Fin n := ⟨0, NeZero.pos n⟩
    exact (sq_nonneg _).trans (le_ksScaleMax L j₀)
  have hC0 : 0 ≤ ksScaleMax L * normPM m₁ F.toFun :=
    mul_nonneg hsc (normPM_nonneg m₁ F.toFun)
  by_cases hj : j = 0
  · subst hj
    simp only [ksNonlinTerm_zero_right, norm_zero]
    exact mul_nonneg hC0 (mul_nonneg (freqWeight_nonneg m₂ 0) (norm_nonneg _))
  · have hnorm_pos := norm_intVec_pos_of_ne_zero hj
    have hj1 := one_le_norm_intVec_of_ne_zero hj
    have hpm : ‖intVec j‖ ^ m₁ * ‖fourierCoeffDist (F s.toNNReal) (-j)‖ ≤ normPM m₁ F.toFun := by
      have h := SpaceTimePMX.rpow_mul_norm_le_normPM F s.toNNReal (neg_ne_zero.2 hj)
      simpa only [intVec_neg, norm_neg] using h
    have hneg_le : ‖fourierCoeffDist (F s.toNNReal) (-j)‖ ≤
        ‖intVec j‖ ^ (-m₁) * normPM m₁ F.toFun := by
      have h1 := mul_le_mul_of_nonneg_left hpm (Real.rpow_nonneg hnorm_pos.le (-m₁))
      rw [← mul_assoc, ← Real.rpow_add hnorm_pos, neg_add_cancel, Real.rpow_zero, one_mul] at h1
      exact h1
    have hterm_norm : ‖ksNonlinTerm L (F s.toNNReal) (F s.toNNReal) 0 j‖ =
        ksFreqSq L j * ‖fourierCoeffDist (F s.toNNReal) (-j)‖ *
          ‖fourierCoeffDist (F s.toNNReal) j‖ := by
      rw [ksNonlinTerm_def, ksInner_zero_left, zero_sub]
      simp only [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (ksFreqSq_nonneg L j)]
    rw [hterm_norm, freqWeight_of_ne_zero m₂ hj]
    calc
      ksFreqSq L j * ‖fourierCoeffDist (F s.toNNReal) (-j)‖ *
          ‖fourierCoeffDist (F s.toNNReal) j‖
        ≤ (ksScaleMax L * ‖intVec j‖ ^ 2) * (‖intVec j‖ ^ (-m₁) * normPM m₁ F.toFun) *
            ‖fourierCoeffDist (F s.toNNReal) j‖ := by
          refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
          exact mul_le_mul (ksFreqSq_le_ksScaleMax_mul_norm_sq L j) hneg_le (norm_nonneg _)
            (mul_nonneg hsc (sq_nonneg _))
      _ = (ksScaleMax L * normPM m₁ F.toFun) *
            (‖intVec j‖ ^ (2 - m₁) * ‖fourierCoeffDist (F s.toNNReal) j‖) := by
          have hexp : ‖intVec j‖ ^ (2 : ℕ) * ‖intVec j‖ ^ (-m₁) = ‖intVec j‖ ^ (2 - m₁) := by
            rw [← Real.rpow_natCast ‖intVec j‖ 2, ← Real.rpow_add hnorm_pos, sub_eq_add_neg]
            norm_num
          calc
            ksScaleMax L * ‖intVec j‖ ^ 2 * (‖intVec j‖ ^ (-m₁) * normPM m₁ F.toFun) *
                ‖fourierCoeffDist (F s.toNNReal) j‖
              = (ksScaleMax L * normPM m₁ F.toFun) *
                  ((‖intVec j‖ ^ (2 : ℕ) * ‖intVec j‖ ^ (-m₁)) *
                    ‖fourierCoeffDist (F s.toNNReal) j‖) := by ring
            _ = _ := by rw [hexp]
      _ ≤ (ksScaleMax L * normPM m₁ F.toFun) *
            (‖intVec j‖ ^ m₂ * ‖fourierCoeffDist (F s.toNNReal) j‖) := by
          refine mul_le_mul_of_nonneg_left ?_ hC0
          exact mul_le_mul_of_nonneg_right
            (Real.rpow_le_rpow_of_exponent_le hj1 (by linarith)) (norm_nonneg _)

private theorem aestronglyMeasurable_ksNonlinCoeff_zero {n : ℕ} (L : Fin n → ℝ) {T : ℝ≥0∞}
    {m₁ m₂ : ℝ} (F : SpaceTimePMX n T m₁ m₂)
    (hsum : ∀ᵐ s ∂volume.restrict (timeIoo T),
      Summable fun j : Fin n → ℤ ↦ ksNonlinTerm L (F s.toNNReal) (F s.toNNReal) 0 j) :
    AEStronglyMeasurable (fun s : ℝ ↦ ksNonlinCoeff L (F s.toNNReal) (F s.toNNReal) 0)
      (volume.restrict (timeIoo T)) := by
  have hterm : ∀ j : Fin n → ℤ, AEStronglyMeasurable
      (fun s : ℝ ↦ ksNonlinTerm L (F s.toNNReal) (F s.toNNReal) 0 j)
      (volume.restrict (timeIoo T)) := fun j ↦ by
    have hF : ∀ k, AEStronglyMeasurable (fun s : ℝ ↦ fourierCoeffDist (F s.toNNReal) k)
        (volume.restrict (timeIoo T)) := fun k ↦ by
      simpa only [SpaceTimePMX.toFun_eq_coe] using F.meas k
    exact ((aestronglyMeasurable_const.mul (hF (0 - j))).mul (hF j)).congr
      (Eventually.of_forall fun _ ↦ (ksNonlinTerm_def L _ _ 0 j).symm)
  obtain ⟨e, he⟩ := exists_surjective_nat (Fin n → ℤ)
  let sFin : ℕ → Finset (Fin n → ℤ) := fun N ↦ (Finset.range N).image e
  have hs_tendsto : Tendsto sFin atTop atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro A
    have hex : ∀ j ∈ A, ∃ m : ℕ, e m = j := fun j _ ↦ he j
    choose idx hidx using hex
    refine ⟨(A.attach.sup fun x ↦ idx x.1 x.2) + 1, fun N hN j hj ↦ ?_⟩
    rw [Finset.mem_image]
    refine ⟨idx j hj, Finset.mem_range.2 ?_, hidx j hj⟩
    have hle : idx j hj ≤ A.attach.sup fun x ↦ idx x.1 x.2 :=
      Finset.le_sup (f := fun x : {x // x ∈ A} ↦ idx x.1 x.2) (Finset.mem_attach A ⟨j, hj⟩)
    omega
  have hconv : AEStronglyMeasurable
      (fun s : ℝ ↦ ∑' j : Fin n → ℤ, ksNonlinTerm L (F s.toNNReal) (F s.toNNReal) 0 j)
      (volume.restrict (timeIoo T)) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop
      (f := fun N s ↦ ∑ j ∈ sFin N, ksNonlinTerm L (F s.toNNReal) (F s.toNNReal) 0 j)
      (fun N ↦ Finset.aestronglyMeasurable_fun_sum _ fun j _ ↦ hterm j) ?_
    filter_upwards [hsum] with s hs
    exact hs.hasSum.comp hs_tendsto
  simpa only [ksNonlinCoeff_def] using hconv

private theorem summable_ofReal_of_tsum_ne_top {ι : Type*} {f : ι → ℝ} (hf : ∀ i, 0 ≤ f i)
    (hne : (∑' i : ι, ENNReal.ofReal (f i)) ≠ ⊤) : Summable f := by
  let g : ι → ℝ≥0 := fun i ↦ Real.toNNReal (f i)
  have hcoe : (∑' i : ι, (g i : ℝ≥0∞)) ≠ ⊤ := by
    simpa only [g, ENNReal.ofReal] using hne
  have hg : Summable g := ENNReal.tsum_coe_ne_top_iff_summable.1 hcoe
  refine (NNReal.summable_coe.2 hg).congr fun i ↦ ?_
  exact Real.coe_toNNReal (f i) (hf i)

/-- Shared `k = 0` nonlinear summability and integrability for `SpaceTimePMX n T m₁ m₂` when
`2 ≤ m₁ + m₂` (used to lift zero-mean solutions in both 1D and 2D via
`isMildKSSolution_liftZeroMeanTraj`). -/
theorem ksNonlin_zero_mode_PMX {n : ℕ} (L : Fin n → ℝ) {T : ℝ≥0∞} {m₁ m₂ : ℝ}
    (hm : 2 ≤ m₁ + m₂) (F : SpaceTimePMX n T m₁ m₂) {t : NNReal} (ht : (t : ℝ≥0∞) ≤ T) :
    (∀ᵐ s ∂volume.restrict (Ioo (0 : ℝ) (t : ℝ)),
      Summable fun j : Fin n → ℤ ↦ ksNonlinTerm L (F s.toNNReal) (F s.toNNReal) 0 j) ∧
    IntegrableOn (fun s : ℝ ↦ ksNonlinCoeff L (F s.toNNReal) (F s.toNNReal) 0)
      (Ioo (0 : ℝ) (t : ℝ)) volume := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have hterm0 : ∀ s : ℝ, ∀ j : Fin 0 → ℤ,
        ksNonlinTerm L (F s.toNNReal) (F s.toNNReal) 0 j = 0 := fun s j ↦ by
      rw [Subsingleton.elim j 0, ksNonlinTerm_zero_right]
    have hcoeff0 : (fun s : ℝ ↦ ksNonlinCoeff L (F s.toNNReal) (F s.toNNReal) 0) = fun _ ↦ 0 := by
      ext s; rw [ksNonlinCoeff_def]; simp_rw [hterm0 s]; exact tsum_zero
    refine ⟨Eventually.of_forall fun s ↦ ?_, ?_⟩
    · simp_rw [hterm0]; exact summable_zero
    · rw [hcoeff0]; exact integrableOn_zero
  have : NeZero n := ⟨hn.ne'⟩
  let μ := volume.restrict (timeIoo T)
  let u : (Fin n → ℤ) → ℝ → ℝ≥0∞ := fun j s ↦
    ENNReal.ofReal (freqWeight m₂ j * ‖fourierCoeffDist (F s.toNNReal) j‖)
  have hu_meas : ∀ j : Fin n → ℤ, AEMeasurable (u j) μ := fun j ↦ by
    have hmF : AEStronglyMeasurable (fun s : ℝ ↦ fourierCoeffDist (F s.toNNReal) j) μ := by
      simpa only [SpaceTimePMX.toFun_eq_coe] using F.meas j
    exact (hmF.norm.const_mul (freqWeight m₂ j)).aemeasurable.ennreal_ofReal
  have hlint_eq : (∫⁻ s, ∑' j : Fin n → ℤ, u j s ∂μ) = ENNReal.ofReal (normX T m₂ F.toFun) := by
    rw [lintegral_tsum hu_meas]
    have hmode : ∀ j : Fin n → ℤ,
        (∫⁻ s, u j s ∂μ) = ENNReal.ofReal
          (freqWeight m₂ j * ∫ s in timeIoo T, ‖fourierCoeffDist (F s.toNNReal) j‖) := by
      intro j
      have hm_int : IntegrableOn (fun s : ℝ ↦ ‖fourierCoeffDist (F s.toNNReal) j‖)
          (timeIoo T) volume := by
        simpa only [SpaceTimePMX.toFun_eq_coe] using ((memX_def T m₂ _).1 F.mem_X).1 j
      have h1 : (fun s : ℝ ↦ u j s) = fun s : ℝ ↦
          ENNReal.ofReal (freqWeight m₂ j) * ‖fourierCoeffDist (F s.toNNReal) j‖ₑ := by
        ext s
        dsimp only [u]
        rw [ENNReal.ofReal_mul (freqWeight_nonneg m₂ j), ofReal_norm]
      rw [h1, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ENNReal.ofReal_mul (freqWeight_nonneg m₂ j)]
      congr 1
      rw [ofReal_integral_eq_lintegral_ofReal hm_int (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      congr 1; ext s; rw [ofReal_norm]
    simp_rw [hmode]
    have hXsum : Summable fun j : Fin n → ℤ ↦
        freqWeight m₂ j * ∫ s in timeIoo T, ‖fourierCoeffDist (F s.toNNReal) j‖ := by
      simpa only [SpaceTimePMX.toFun_eq_coe] using ((memX_def T m₂ _).1 F.mem_X).2
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun j ↦ mul_nonneg (freqWeight_nonneg m₂ j) (integral_nonneg fun _ ↦ norm_nonneg _))
      hXsum, normX_def]
    simp [SpaceTimePMX.toFun_eq_coe]
  have htsum_lt_top : ∀ᵐ s ∂μ, (∑' j : Fin n → ℤ, u j s) < ⊤ :=
    ae_lt_top' (AEMeasurable.tsum hu_meas) (hlint_eq ▸ ENNReal.ofReal_lt_top.ne)
  have hsum_w : ∀ᵐ s ∂μ,
      Summable fun j : Fin n → ℤ ↦ freqWeight m₂ j * ‖fourierCoeffDist (F s.toNNReal) j‖ := by
    filter_upwards [htsum_lt_top] with s hs
    exact summable_ofReal_of_tsum_ne_top
      (fun j ↦ mul_nonneg (freqWeight_nonneg m₂ j) (norm_nonneg _)) hs.ne
  have hC0 : 0 ≤ ksScaleMax L * normPM m₁ F.toFun := by
    have j₀ : Fin n := ⟨0, NeZero.pos n⟩
    exact mul_nonneg ((sq_nonneg _).trans (le_ksScaleMax L j₀)) (normPM_nonneg m₁ F.toFun)
  have hsum_term : ∀ᵐ s ∂μ,
      Summable fun j : Fin n → ℤ ↦ ksNonlinTerm L (F s.toNNReal) (F s.toNNReal) 0 j := by
    filter_upwards [hsum_w] with s hs
    refine Summable.of_norm_bounded (hs.mul_left (ksScaleMax L * normPM m₁ F.toFun)) fun j ↦ ?_
    exact norm_ksNonlinTerm_zero_mode_le L hm F s j
  have hmeas_coeff : AEStronglyMeasurable
      (fun s : ℝ ↦ ksNonlinCoeff L (F s.toNNReal) (F s.toNNReal) 0) μ :=
    aestronglyMeasurable_ksNonlinCoeff_zero L F hsum_term
  have h_ae_enorm : ∀ᵐ s ∂μ,
      ‖ksNonlinCoeff L (F s.toNNReal) (F s.toNNReal) 0‖ₑ ≤
        ENNReal.ofReal (ksScaleMax L * normPM m₁ F.toFun) * ∑' j : Fin n → ℤ, u j s := by
    filter_upwards [hsum_w, hsum_term] with s hsw hst
    have hnorm : ‖ksNonlinCoeff L (F s.toNNReal) (F s.toNNReal) 0‖ ≤
        (ksScaleMax L * normPM m₁ F.toFun) *
          ∑' j : Fin n → ℤ, freqWeight m₂ j * ‖fourierCoeffDist (F s.toNNReal) j‖ := by
      rw [ksNonlinCoeff_def]
      calc
        ‖∑' j : Fin n → ℤ, ksNonlinTerm L (F s.toNNReal) (F s.toNNReal) 0 j‖
          ≤ ∑' j : Fin n → ℤ, ‖ksNonlinTerm L (F s.toNNReal) (F s.toNNReal) 0 j‖ :=
            norm_tsum_le_tsum_norm hst.norm
        _ ≤ ∑' j : Fin n → ℤ, (ksScaleMax L * normPM m₁ F.toFun) *
              (freqWeight m₂ j * ‖fourierCoeffDist (F s.toNNReal) j‖) :=
            hst.norm.tsum_le_tsum (fun j ↦ norm_ksNonlinTerm_zero_mode_le L hm F s j)
              (hsw.mul_left _)
        _ = _ := tsum_mul_left
    rw [← ofReal_norm]
    refine (ENNReal.ofReal_le_ofReal hnorm).trans_eq ?_
    rw [ENNReal.ofReal_mul hC0,
      ENNReal.ofReal_tsum_of_nonneg (fun j ↦ mul_nonneg (freqWeight_nonneg m₂ j) (norm_nonneg _))
        hsw]
  have hlint_coeff : (∫⁻ s, ‖ksNonlinCoeff L (F s.toNNReal) (F s.toNNReal) 0‖ₑ ∂μ) < ⊤ := by
    calc
      (∫⁻ s, ‖ksNonlinCoeff L (F s.toNNReal) (F s.toNNReal) 0‖ₑ ∂μ)
        ≤ ∫⁻ s, ENNReal.ofReal (ksScaleMax L * normPM m₁ F.toFun) * ∑' j : Fin n → ℤ, u j s ∂μ :=
          lintegral_mono_ae h_ae_enorm
      _ = ENNReal.ofReal (ksScaleMax L * normPM m₁ F.toFun) *
            ∫⁻ s, ∑' j : Fin n → ℤ, u j s ∂μ :=
          lintegral_const_mul' _ _ ENNReal.ofReal_ne_top
      _ = ENNReal.ofReal (ksScaleMax L * normPM m₁ F.toFun) *
            ENNReal.ofReal (normX T m₂ F.toFun) := by rw [hlint_eq]
      _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hint_timeIoo : IntegrableOn
      (fun s : ℝ ↦ ksNonlinCoeff L (F s.toNNReal) (F s.toNNReal) 0) (timeIoo T) volume :=
    ⟨hmeas_coeff, hlint_coeff⟩
  have hsub := Ioo_subset_timeIoo ht
  exact ⟨ae_mono (Measure.restrict_mono hsub le_rfl) hsum_term, hint_timeIoo.mono_set hsub⟩

end Papers.arxiv_2308_08078
