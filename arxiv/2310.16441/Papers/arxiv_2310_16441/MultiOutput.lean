module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noam Levi, Alon Beck, Yohai Bar-Sinai,
   "Grokking in Linear Estimators -- A Solvable Model that Groks without Understanding",
   arXiv:2310.16441 (v1), https://arxiv.org/abs/2310.16441. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16441.Basic
public import Papers.arxiv_2310_16441.SpectralConvergence
public import TauCeti.Probability.Distributions.ChiSquared.Basic
public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance
import TauCeti.Probability.Distributions.Gaussian.ChiSquared

/-!
# Multi-Output Gradient Flow Dynamics and `χ²_{d_out}` Accuracy

This module formalizes the multi-output `d_out ≥ 1` extension of the linear teacher-student
grokking model in `arXiv:2310.16441v1`:

- `gfDiffMat`, `hasDerivAt_gfDiffMat`: matrix gradient-flow trajectory
  `D(t) = exp((-2 η₀ / d_out) t Cov) D₀`.
- `gfTrainLossMat_eq_sum_cols`, `gfGenLossMat_eq_sum_cols`,
  `spectral_gfLossesMat_isotropic`, `expected_gfLossesMat_eq_spectralIntegral_gaussian`:
  columnwise, isotropic, and Gaussian-initialization spectral decompositions of multi-output
  training and generalization losses into rescaled `d_out = 1` trajectories.
- `multiOutAccuracy`, `chiSquared_accuracy_eq_multiOutAccuracy`,
  `gaussian_vec_accuracy_eq_multiOutAccuracy`, `tendsto_multiOutAccuracy_atTop`,
  `tendsto_multiOutAccuracy_atTop_of_lt`, `multiOutAccuracy_large_loss_counterexample`,
  `not_tendsto_multiOutAccuracy_one_of_lt`:
  exact `χ²_{d_out}` accuracy formula via regularized incomplete Gamma functions, Gaussian vector
  accuracy identity, and large-`d_out` dichotomy (`A → 1` for `L < ε` vs. `A → 0` for `L > ε`).

## Source correspondence

- `arXiv:2310.16441v1`, Section 3.2 (`\label{sec:d_out_main}`, Eq. `\ref{eq:d_out_metrics}`) and
  Appendix C (`\label{sec:app_d_out_effect}`, Eq. `\ref{eq:app_dout_GD}`, `Main_Arxiv.tex:778`).

## Formalization notes

- Section 3.2 (line 469) states `A → 1` as `d_out → ∞` "for any value of `L` and `ε`"; by the
  law of large numbers for `(L / d_out) χ²_{d_out}`, `A → 1` holds for `L < ε` while `A → 0` for
  `L > ε` (see `tendsto_multiOutAccuracy_atTop_of_lt`, `multiOutAccuracy_large_loss_counterexample`,
  and `not_tendsto_multiOutAccuracy_one_of_lt`).
-/

public section

namespace Papers.arxiv_2310_16441

open Matrix Finset BigOperators MeasureTheory Filter Set Topology
open scoped ENNReal NNReal

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

section MultiOutput

/-- Multi-output gradient-flow trajectory
`D(t) = exp((-2 η₀ / dOut) * t • Cov) * D₀` for `dOut` outputs. -/
noncomputable def gfDiffMat {dIn dOut : ℕ}
    (Cov : Matrix (Fin dIn) (Fin dIn) ℝ) (η₀ : ℝ)
    (D₀ : Matrix (Fin dIn) (Fin dOut) ℝ) (t : ℝ) : Matrix (Fin dIn) (Fin dOut) ℝ :=
  NormedSpace.exp ((-2 * η₀ / (dOut : ℝ) * t) • Cov) * D₀

theorem gfDiffMat_def {dIn dOut : ℕ}
    (Cov : Matrix (Fin dIn) (Fin dIn) ℝ) (η₀ : ℝ)
    (D₀ : Matrix (Fin dIn) (Fin dOut) ℝ) (t : ℝ) :
    gfDiffMat Cov η₀ D₀ t = NormedSpace.exp ((-2 * η₀ / (dOut : ℝ) * t) • Cov) * D₀ := by
  unfold gfDiffMat
  rfl

/-- Initial condition `D(0) = D₀` for the multi-output gradient-flow trajectory. -/
@[simp]
theorem gfDiffMat_zero {dIn dOut : ℕ}
    (Cov : Matrix (Fin dIn) (Fin dIn) ℝ) (η₀ : ℝ)
    (D₀ : Matrix (Fin dIn) (Fin dOut) ℝ) :
    gfDiffMat Cov η₀ D₀ 0 = D₀ := by
  simp [gfDiffMat]

private lemma hasDerivAt_matrix_entry {m n : ℕ}
    {S : ℝ → Matrix (Fin m) (Fin n) ℝ} {S' : Matrix (Fin m) (Fin n) ℝ} {t : ℝ}
    (hS : HasDerivAt S S' t) (i : Fin m) (j : Fin n) :
    HasDerivAt (fun s ↦ S s i j) (S' i j) t := by
  have hi : HasDerivAt (fun s ↦ S s i) (S' i) t :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ Fin n → ℝ) i
      |>.hasFDerivAt).comp_hasDerivAt t hS
  exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j
    |>.hasFDerivAt).comp_hasDerivAt t hi

private lemma hasDerivAt_matrix_of_entries {m n : ℕ}
    {S : ℝ → Matrix (Fin m) (Fin n) ℝ} {S' : Matrix (Fin m) (Fin n) ℝ} {t : ℝ}
    (h : ∀ i : Fin m, ∀ j : Fin n, HasDerivAt (fun s ↦ S s i j) (S' i j) t) :
    HasDerivAt S S' t := by
  dsimp only [HasDerivAt, HasDerivAtFilter] at h ⊢
  exact hasFDerivAtFilter_pi.mpr fun i ↦ hasFDerivAtFilter_pi.mpr fun j ↦ h i j

/-- Continuous-time multi-output gradient-flow ODE
`dD/dt = (-2 η₀ / dOut) • (Cov * D(t))`. -/
theorem hasDerivAt_gfDiffMat {dIn dOut : ℕ}
    (Cov : Matrix (Fin dIn) (Fin dIn) ℝ) (η₀ : ℝ)
    (D₀ : Matrix (Fin dIn) (Fin dOut) ℝ) (t : ℝ) :
    HasDerivAt (gfDiffMat Cov η₀ D₀)
      ((-2 * η₀ / (dOut : ℝ)) • (Cov * gfDiffMat Cov η₀ D₀ t)) t := by
  set c := -2 * η₀ / (dOut : ℝ)
  have hexp := hasDerivAt_exp_smul_mul Cov c t
  refine hasDerivAt_matrix_of_entries fun i j ↦ ?_
  have hsum := HasDerivAt.sum fun k (_ : k ∈ Finset.univ) ↦
    (hasDerivAt_matrix_entry hexp i k).mul_const (D₀ k j)
  convert hsum using 1
  · ext s
    simp only [gfDiffMat_def, Matrix.mul_apply, Finset.sum_apply, c]
  · simp only [exp_smul_mul_comm, gfDiffMat_def, Matrix.smul_apply, Matrix.mul_apply,
      smul_eq_mul, c]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring

private lemma gfDiffMat_col_eq {dIn dOut : ℕ}
    (Cov : Matrix (Fin dIn) (Fin dIn) ℝ) (η₀ : ℝ)
    (D₀ : Matrix (Fin dIn) (Fin dOut) ℝ) (t : ℝ) (j : Fin dOut) :
    (gfDiffMat Cov η₀ D₀ t).col j = gfDiffVec Cov (η₀ / (dOut : ℝ)) (D₀.col j) t := by
  ext i
  simp only [gfDiffMat_def, gfDiffVec_def, col_apply, Matrix.mul_apply, mulVec, dotProduct]
  have hc : -2 * η₀ / (dOut : ℝ) * t = -2 * (η₀ / (dOut : ℝ)) * t := by ring
  rw [hc]

private lemma trace_transpose_mul_mul_eq_sum_cols {dIn dOut : ℕ}
    (Cov : Matrix (Fin dIn) (Fin dIn) ℝ) (D : Matrix (Fin dIn) (Fin dOut) ℝ) :
    Matrix.trace (Dᵀ * Cov * D) =
      ∑ j : Fin dOut, D.col j ⬝ᵥ Cov.mulVec (D.col j) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
    mulVec, col_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hinner : ∀ l : Fin dIn,
      (∑ k : Fin dIn, D k j * Cov k l) * D l j =
        ∑ k : Fin dIn, D k j * (Cov k l * D l j) := by
    intro l
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  simp_rw [hinner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.mul_sum]

/-- Multi-output training loss decomposes as `(1 / dOut)` times the sum of `dOut = 1` training
losses of the initial columns `D₀.col j` with rescaled learning rate `η₀ / dOut`. -/
theorem gfTrainLossMat_eq_sum_cols {dIn dOut : ℕ}
    (Cov : Matrix (Fin dIn) (Fin dIn) ℝ) (η₀ : ℝ)
    (D₀ : Matrix (Fin dIn) (Fin dOut) ℝ) (t : ℝ) :
    gramLoss Cov (gfDiffMat Cov η₀ D₀ t) =
      (dOut : ℝ)⁻¹ * ∑ j : Fin dOut, gfTrainLossVec Cov (η₀ / (dOut : ℝ)) (D₀.col j) t := by
  rw [gramLoss_def, trace_transpose_mul_mul_eq_sum_cols]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [gfTrainLossVec_def, gfDiffMat_col_eq]

/-- Multi-output generalization loss decomposes as `(1 / dOut)` times the sum of `dOut = 1`
generalization losses of the initial columns `D₀.col j` with rescaled learning rate `η₀ / dOut`. -/
theorem gfGenLossMat_eq_sum_cols {dIn dOut : ℕ}
    (Cov : Matrix (Fin dIn) (Fin dIn) ℝ) (η₀ : ℝ)
    (D₀ : Matrix (Fin dIn) (Fin dOut) ℝ) (t : ℝ) :
    frobeniusLoss (gfDiffMat Cov η₀ D₀ t) =
      (dOut : ℝ)⁻¹ * ∑ j : Fin dOut, gfGenLossVec Cov (η₀ / (dOut : ℝ)) (D₀.col j) t := by
  rw [frobeniusLoss_def, ← Matrix.mul_one (gfDiffMat Cov η₀ D₀ t)ᵀ,
    trace_transpose_mul_mul_eq_sum_cols (1 : Matrix (Fin dIn) (Fin dIn) ℝ)]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [gfGenLossVec_def, gfDiffMat_col_eq]

/-- Under equalized eigenmode projections `(Uᵀ D₀.col j)_i² = 1 / (dIn * dOut)`, the multi-output
gradient-flow losses decompose into `(1 / dOut)` times the rescaled spectral eigenvalue averages. -/
theorem spectral_gfLossesMat_isotropic {dIn dOut : ℕ}
    {Cov U : Matrix (Fin dIn) (Fin dIn) ℝ} {ν : Fin dIn → ℝ}
    (hU : Uᵀ * U = 1) (hdiag : Cov = U * Matrix.diagonal ν * Uᵀ)
    (η₀ : ℝ) {D₀ : Matrix (Fin dIn) (Fin dOut) ℝ}
    (hiso : ∀ i : Fin dIn, ∀ j : Fin dOut,
      (Uᵀ.mulVec (D₀.col j) i) ^ 2 = ((dIn : ℝ) * (dOut : ℝ))⁻¹) (t : ℝ) :
    gramLoss Cov (gfDiffMat Cov η₀ D₀ t) =
        (dOut : ℝ)⁻¹ *
          ((dIn : ℝ)⁻¹ * ∑ i : Fin dIn, Real.exp (-4 * (η₀ / (dOut : ℝ)) * ν i * t) * ν i) ∧
      frobeniusLoss (gfDiffMat Cov η₀ D₀ t) =
        (dOut : ℝ)⁻¹ *
          ((dIn : ℝ)⁻¹ * ∑ i : Fin dIn, Real.exp (-4 * (η₀ / (dOut : ℝ)) * ν i * t)) := by
  rw [gfTrainLossMat_eq_sum_cols, gfGenLossMat_eq_sum_cols]
  have hcols : ∀ j : Fin dOut,
      gfTrainLossVec Cov (η₀ / (dOut : ℝ)) (D₀.col j) t =
          (dOut : ℝ)⁻¹ * ((dIn : ℝ)⁻¹ *
            ∑ i : Fin dIn, Real.exp (-4 * (η₀ / (dOut : ℝ)) * ν i * t) * ν i) ∧
        gfGenLossVec Cov (η₀ / (dOut : ℝ)) (D₀.col j) t =
          (dOut : ℝ)⁻¹ * ((dIn : ℝ)⁻¹ *
            ∑ i : Fin dIn, Real.exp (-4 * (η₀ / (dOut : ℝ)) * ν i * t)) := by
    intro j
    obtain ⟨htr, hgen⟩ := spectral_gfLosses hU hdiag (η₀ / (dOut : ℝ)) (D₀.col j) t
    have hj : ∀ i : Fin dIn, (Uᵀ.mulVec (D₀.col j) i) ^ 2 = ((dIn : ℝ) * (dOut : ℝ))⁻¹ :=
      fun i ↦ hiso i j
    simp_rw [hj] at htr hgen
    refine ⟨?_, ?_⟩
    · rw [htr]
      have hmul1 : (∑ i : Fin dIn, ((dIn : ℝ) * (dOut : ℝ))⁻¹ * ν i *
            Real.exp (-4 * (η₀ / (dOut : ℝ)) * ν i * t)) =
          ∑ i : Fin dIn, (dOut : ℝ)⁻¹ * ((dIn : ℝ)⁻¹ *
            (Real.exp (-4 * (η₀ / (dOut : ℝ)) * ν i * t) * ν i)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [_root_.mul_inv_rev]
        ring
      rw [hmul1, ← Finset.mul_sum, ← Finset.mul_sum]
    · rw [hgen]
      have hmul2 : (∑ i : Fin dIn, ((dIn : ℝ) * (dOut : ℝ))⁻¹ *
            Real.exp (-4 * (η₀ / (dOut : ℝ)) * ν i * t)) =
          ∑ i : Fin dIn, (dOut : ℝ)⁻¹ * ((dIn : ℝ)⁻¹ *
            Real.exp (-4 * (η₀ / (dOut : ℝ)) * ν i * t)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [_root_.mul_inv_rev]
        ring
      rw [hmul2, ← Finset.mul_sum, ← Finset.mul_sum]
  refine ⟨?_, ?_⟩
  · have hsum : ∑ j : Fin dOut, gfTrainLossVec Cov (η₀ / (dOut : ℝ)) (D₀.col j) t =
        ∑ _j : Fin dOut, ((dOut : ℝ)⁻¹ * ((dIn : ℝ)⁻¹ *
          ∑ i : Fin dIn, Real.exp (-4 * (η₀ / (dOut : ℝ)) * ν i * t) * ν i)) :=
      Finset.sum_congr rfl fun j _ ↦ (hcols j).1
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases eq_or_ne dOut 0 with rfl | hd0
    · simp
    · have hd0' : (dOut : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hd0', one_mul]
  · have hsum : ∑ j : Fin dOut, gfGenLossVec Cov (η₀ / (dOut : ℝ)) (D₀.col j) t =
        ∑ _j : Fin dOut, ((dOut : ℝ)⁻¹ * ((dIn : ℝ)⁻¹ *
          ∑ i : Fin dIn, Real.exp (-4 * (η₀ / (dOut : ℝ)) * ν i * t))) :=
      Finset.sum_congr rfl fun j _ ↦ (hcols j).2
    rw [hsum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rcases eq_or_ne dOut 0 with rfl | hd0
    · simp
    · have hd0' : (dOut : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0
      rw [← mul_assoc, ← mul_assoc, inv_mul_cancel₀ hd0', one_mul]

private lemma gfLossesVec_smul {dIn : ℕ}
    (Cov : Matrix (Fin dIn) (Fin dIn) ℝ) (η' c : ℝ) (v : Fin dIn → ℝ) (t : ℝ) :
    gfTrainLossVec Cov η' (c • v) t = c ^ 2 * gfTrainLossVec Cov η' v t ∧
      gfGenLossVec Cov η' (c • v) t = c ^ 2 * gfGenLossVec Cov η' v t := by
  have hdiff : gfDiffVec Cov η' (c • v) t = c • gfDiffVec Cov η' v t := by
    simp [gfDiffVec_def, Matrix.mulVec_smul]
  refine ⟨?_, ?_⟩
  · simp [gfTrainLossVec_def, hdiff, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct,
      smul_eq_mul]
    ring
  · simp [gfGenLossVec_def, hdiff, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring

/-- Exact finite-`dIn` expectation of the multi-output training and generalization losses over
independent i.i.d. Gaussian initialization matrices `S₀, T ~ N(0, (2 dIn dOut)⁻¹)` equals
`(1 / dOut)` times the rescaled spectral integral. -/
theorem expected_gfLossesMat_eq_spectralIntegral_gaussian
    {Ω : Type*} [MeasureSpace Ω] [IsProbabilityMeasure (volume : Measure Ω)]
    {dIn dOut : ℕ} (hdIn : 0 < dIn) (hdOut : 0 < dOut)
    {Cov U : Matrix (Fin dIn) (Fin dIn) ℝ} {ν : Fin dIn → ℝ}
    (hU : Uᵀ * U = 1) (hdiag : Cov = U * Matrix.diagonal ν * Uᵀ)
    (hHerm : Cov.IsHermitian)
    {S₀ T : Ω → Matrix (Fin dIn) (Fin dOut) ℝ}
    (hS_law : ∀ i j, ProbabilityTheory.HasLaw (fun ω ↦ S₀ ω i j)
      (ProbabilityTheory.gaussianReal 0
        ⟨(2 * (dIn : ℝ) * (dOut : ℝ))⁻¹, by positivity⟩) volume)
    (hT_law : ∀ i j, ProbabilityTheory.HasLaw (fun ω ↦ T ω i j)
      (ProbabilityTheory.gaussianReal 0
        ⟨(2 * (dIn : ℝ) * (dOut : ℝ))⁻¹, by positivity⟩) volume)
    (hS_indep : ProbabilityTheory.iIndepFun
      (fun ij : Fin dIn × Fin dOut ↦ fun ω ↦ S₀ ω ij.1 ij.2) volume)
    (hT_indep : ProbabilityTheory.iIndepFun
      (fun ij : Fin dIn × Fin dOut ↦ fun ω ↦ T ω ij.1 ij.2) volume)
    (hST_indep : ProbabilityTheory.IndepFun S₀ T volume)
    (η₀ t : ℝ) :
    (∫ ω, gramLoss Cov (gfDiffMat Cov η₀ (S₀ ω - T ω) t) =
        (dOut : ℝ)⁻¹ * ∫ x, x * Real.exp (-4 * (η₀ / (dOut : ℝ)) * x * t)
          ∂(@Matrix.spectralMeasure (Fin dIn) ℝ _ _ _
            (Fin.pos_iff_nonempty.mp hdIn) Cov hHerm)) ∧
      (∫ ω, frobeniusLoss (gfDiffMat Cov η₀ (S₀ ω - T ω) t) =
        (dOut : ℝ)⁻¹ * ∫ x, Real.exp (-4 * (η₀ / (dOut : ℝ)) * x * t)
          ∂(@Matrix.spectralMeasure (Fin dIn) ℝ _ _ _
            (Fin.pos_iff_nonempty.mp hdIn) Cov hHerm)) := by
  have hdOut_pos : (0 : ℝ) < (dOut : ℝ) := Nat.cast_pos.mpr hdOut
  set c : ℝ := Real.sqrt (dOut : ℝ)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr hdOut_pos
  have hc_sq : c ^ 2 = (dOut : ℝ) := Real.sq_sqrt hdOut_pos.le
  let v : ℝ≥0 := ⟨(2 * (dIn : ℝ))⁻¹, by positivity⟩
  let v0 : ℝ≥0 := ⟨(2 * (dIn : ℝ) * (dOut : ℝ))⁻¹, by positivity⟩
  have hscale : ProbabilityTheory.HasLaw (fun x : ℝ ↦ c * x)
      (ProbabilityTheory.gaussianReal 0 v) (ProbabilityTheory.gaussianReal 0 v0) := by
    refine ⟨by fun_prop, ?_⟩
    rw [ProbabilityTheory.gaussianReal_map_const_mul, mul_zero]
    congr 1
    refine NNReal.coe_injective ?_
    change c ^ 2 * (2 * (dIn : ℝ) * (dOut : ℝ))⁻¹ = (2 * (dIn : ℝ))⁻¹
    rw [hc_sq]
    have hdIn0 : (dIn : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hdIn.ne'
    field_simp [hdIn0, hdOut_pos.ne']
  have hcol_res : ∀ j : Fin dOut,
      Integrable (fun ω ↦ gfTrainLossVec Cov (η₀ / (dOut : ℝ)) ((S₀ ω - T ω).col j) t)
          volume ∧
        Integrable (fun ω ↦ gfGenLossVec Cov (η₀ / (dOut : ℝ)) ((S₀ ω - T ω).col j) t)
          volume ∧
        (∫ ω, gfTrainLossVec Cov (η₀ / (dOut : ℝ)) ((S₀ ω - T ω).col j) t =
          (dOut : ℝ)⁻¹ * ∫ x, x * Real.exp (-4 * (η₀ / (dOut : ℝ)) * x * t)
            ∂(@Matrix.spectralMeasure (Fin dIn) ℝ _ _ _
              (Fin.pos_iff_nonempty.mp hdIn) Cov hHerm)) ∧
        (∫ ω, gfGenLossVec Cov (η₀ / (dOut : ℝ)) ((S₀ ω - T ω).col j) t =
          (dOut : ℝ)⁻¹ * ∫ x, Real.exp (-4 * (η₀ / (dOut : ℝ)) * x * t)
            ∂(@Matrix.spectralMeasure (Fin dIn) ℝ _ _ _
              (Fin.pos_iff_nonempty.mp hdIn) Cov hHerm)) := by
    intro j
    let S' : Ω → Fin dIn → ℝ := fun ω i ↦ c * S₀ ω i j
    let T' : Ω → Fin dIn → ℝ := fun ω i ↦ c * T ω i j
    have hS'_law : ∀ i, ProbabilityTheory.HasLaw (fun ω ↦ S' ω i)
        (ProbabilityTheory.gaussianReal 0 v) volume := fun i ↦ hscale.comp (hS_law i j)
    have hT'_law : ∀ i, ProbabilityTheory.HasLaw (fun ω ↦ T' ω i)
        (ProbabilityTheory.gaussianReal 0 v) volume := fun i ↦ hscale.comp (hT_law i j)
    have hS'_mem : ∀ i, MemLp (fun ω ↦ S' ω i) 2 volume := fun i ↦
      (hS'_law i).memLp (ProbabilityTheory.memLp_id_gaussianReal 2)
    have hT'_mem : ∀ i, MemLp (fun ω ↦ T' ω i) 2 volume := fun i ↦
      (hT'_law i).memLp (ProbabilityTheory.memLp_id_gaussianReal 2)
    have hS'_mean : ∀ i, ∫ ω, S' ω i = 0 := fun i ↦ by
      rw [(hS'_law i).integral_eq]
      exact ProbabilityTheory.integral_id_gaussianReal
    have hT'_mean : ∀ i, ∫ ω, T' ω i = 0 := fun i ↦ by
      rw [(hT'_law i).integral_eq]
      exact ProbabilityTheory.integral_id_gaussianReal
    have hS'_cov : ∀ i k, ∫ ω, S' ω i * S' ω k = if i = k then (2 * (dIn : ℝ))⁻¹ else 0 := by
      intro i k
      by_cases hik : i = k
      · subst hik
        have hv := ProbabilityTheory.variance_eq_sub (hS'_mem i)
        rw [(hS'_law i).variance_eq, hS'_mean i, ProbabilityTheory.variance_id_gaussianReal] at hv
        have hv' : (v : ℝ) = (2 * (dIn : ℝ))⁻¹ := rfl
        rw [hv'] at hv
        simpa [sq] using hv.symm
      · have hne : (i, j) ≠ (k, j) := fun h ↦ hik (congrArg Prod.fst h)
        have hind : ProbabilityTheory.IndepFun (fun ω ↦ S' ω i) (fun ω ↦ S' ω k) volume :=
          (hS_indep.indepFun hne).comp (measurable_const.mul measurable_id)
            (measurable_const.mul measurable_id)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hik),
          hind.integral_fun_mul_eq_mul_integral
            ((hS'_mem i).integrable one_le_two).aestronglyMeasurable
            ((hS'_mem k).integrable one_le_two).aestronglyMeasurable,
          hS'_mean i, zero_mul]
    have hT'_cov : ∀ i k, ∫ ω, T' ω i * T' ω k = if i = k then (2 * (dIn : ℝ))⁻¹ else 0 := by
      intro i k
      by_cases hik : i = k
      · subst hik
        have hv := ProbabilityTheory.variance_eq_sub (hT'_mem i)
        rw [(hT'_law i).variance_eq, hT'_mean i, ProbabilityTheory.variance_id_gaussianReal] at hv
        have hv' : (v : ℝ) = (2 * (dIn : ℝ))⁻¹ := rfl
        rw [hv'] at hv
        simpa [sq] using hv.symm
      · have hne : (i, j) ≠ (k, j) := fun h ↦ hik (congrArg Prod.fst h)
        have hind : ProbabilityTheory.IndepFun (fun ω ↦ T' ω i) (fun ω ↦ T' ω k) volume :=
          (hT_indep.indepFun hne).comp (measurable_const.mul measurable_id)
            (measurable_const.mul measurable_id)
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hik),
          hind.integral_fun_mul_eq_mul_integral
            ((hT'_mem i).integrable one_le_two).aestronglyMeasurable
            ((hT'_mem k).integrable one_le_two).aestronglyMeasurable,
          hT'_mean i, zero_mul]
    have hST'_indep : ∀ i k,
        ProbabilityTheory.IndepFun (fun ω ↦ S' ω i) (fun ω ↦ T' ω k) volume := by
      intro i k
      have hm_i : Measurable (fun M : Matrix (Fin dIn) (Fin dOut) ℝ ↦ c * M i j) :=
        measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply i))
      have hm_k : Measurable (fun M : Matrix (Fin dIn) (Fin dOut) ℝ ↦ c * M k j) :=
        measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply k))
      exact hST_indep.comp hm_i hm_k
    have hcol_smul : ∀ ω, (S₀ ω - T ω).col j = c⁻¹ • (S' ω - T' ω) := by
      intro ω
      ext i
      simp only [col_apply, Matrix.sub_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, S', T']
      field_simp [hc_pos.ne']
    have htr_eq : (fun ω ↦ gfTrainLossVec Cov (η₀ / (dOut : ℝ)) ((S₀ ω - T ω).col j) t) =
        fun ω ↦ (dOut : ℝ)⁻¹ * gfTrainLossVec Cov (η₀ / (dOut : ℝ)) (S' ω - T' ω) t := by
      ext ω
      rw [hcol_smul ω, (gfLossesVec_smul Cov (η₀ / (dOut : ℝ)) c⁻¹ (S' ω - T' ω) t).1,
        inv_pow, hc_sq]
    have hgen_eq : (fun ω ↦ gfGenLossVec Cov (η₀ / (dOut : ℝ)) ((S₀ ω - T ω).col j) t) =
        fun ω ↦ (dOut : ℝ)⁻¹ * gfGenLossVec Cov (η₀ / (dOut : ℝ)) (S' ω - T' ω) t := by
      ext ω
      rw [hcol_smul ω, (gfLossesVec_smul Cov (η₀ / (dOut : ℝ)) c⁻¹ (S' ω - T' ω) t).2,
        inv_pow, hc_sq]
    have hproj_sq_int : ∀ i : Fin dIn,
        Integrable (fun ω ↦ (Uᵀ.mulVec (S' ω - T' ω) i) ^ 2) volume := by
      intro i
      have hcoeff : (fun ω ↦ (Uᵀ.mulVec (S' ω - T' ω) i) ^ 2) =
          fun ω ↦ ∑ k : Fin dIn, ∑ l : Fin dIn, (U k i * U l i) *
            ((S' ω k - T' ω k) * (S' ω l - T' ω l)) := by
        ext ω
        have hm : Uᵀ.mulVec (S' ω - T' ω) i = ∑ k : Fin dIn, U k i * (S' ω k - T' ω k) := by
          simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply]
        rw [hm, sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun l _ ↦ ?_
        ring
      rw [hcoeff]
      exact MeasureTheory.integrable_finsetSum _ fun k _ ↦
        MeasureTheory.integrable_finsetSum _ fun l _ ↦
          (((hS'_mem k).sub (hT'_mem k)).integrable_mul
            ((hS'_mem l).sub (hT'_mem l))).const_mul _
    have hint_tr' : Integrable
        (fun ω ↦ gfTrainLossVec Cov (η₀ / (dOut : ℝ)) (S' ω - T' ω) t) volume := by
      have heq : (fun ω ↦ gfTrainLossVec Cov (η₀ / (dOut : ℝ)) (S' ω - T' ω) t) =
          fun ω ↦ ∑ i : Fin dIn, (Uᵀ.mulVec (S' ω - T' ω) i) ^ 2 *
            (ν i * Real.exp (-4 * (η₀ / (dOut : ℝ)) * ν i * t)) := by
        ext ω
        rw [(spectral_gfLosses hU hdiag (η₀ / (dOut : ℝ)) (S' ω - T' ω) t).1]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
      rw [heq]
      exact MeasureTheory.integrable_finsetSum _ fun i _ ↦ (hproj_sq_int i).mul_const _
    have hint_gen' : Integrable
        (fun ω ↦ gfGenLossVec Cov (η₀ / (dOut : ℝ)) (S' ω - T' ω) t) volume := by
      have heq : (fun ω ↦ gfGenLossVec Cov (η₀ / (dOut : ℝ)) (S' ω - T' ω) t) =
          fun ω ↦ ∑ i : Fin dIn, (Uᵀ.mulVec (S' ω - T' ω) i) ^ 2 *
            Real.exp (-4 * (η₀ / (dOut : ℝ)) * ν i * t) := by
        ext ω
        exact (spectral_gfLosses hU hdiag (η₀ / (dOut : ℝ)) (S' ω - T' ω) t).2
      rw [heq]
      exact MeasureTheory.integrable_finsetSum _ fun i _ ↦ (hproj_sq_int i).mul_const _
    obtain ⟨hexp_tr, hexp_gen⟩ := expected_gfLosses_eq_spectralIntegral hdIn hU hdiag hHerm
      hS'_mem hT'_mem hS'_mean hT'_mean hST'_indep hS'_cov hT'_cov (η₀ / (dOut : ℝ)) t
    refine ⟨htr_eq ▸ hint_tr'.const_mul _, hgen_eq ▸ hint_gen'.const_mul _, ?_, ?_⟩
    · rw [htr_eq, integral_const_mul, hexp_tr]
    · rw [hgen_eq, integral_const_mul, hexp_gen]
  refine ⟨?_, ?_⟩
  · have hfn : (fun ω ↦ gramLoss Cov (gfDiffMat Cov η₀ (S₀ ω - T ω) t)) =
        fun ω ↦ (dOut : ℝ)⁻¹ * ∑ j : Fin dOut,
          gfTrainLossVec Cov (η₀ / (dOut : ℝ)) ((S₀ ω - T ω).col j) t := by
      ext ω
      exact gfTrainLossMat_eq_sum_cols Cov η₀ (S₀ ω - T ω) t
    rw [hfn, integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun j _ ↦ (hcol_res j).1]
    simp_rw [fun j ↦ (hcol_res j).2.2.1]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hdOut_pos.ne', one_mul]
  · have hfn : (fun ω ↦ frobeniusLoss (gfDiffMat Cov η₀ (S₀ ω - T ω) t)) =
        fun ω ↦ (dOut : ℝ)⁻¹ * ∑ j : Fin dOut,
          gfGenLossVec Cov (η₀ / (dOut : ℝ)) ((S₀ ω - T ω).col j) t := by
      ext ω
      exact gfGenLossMat_eq_sum_cols Cov η₀ (S₀ ω - T ω) t
    rw [hfn, integral_const_mul,
      MeasureTheory.integral_finsetSum _ fun j _ ↦ (hcol_res j).2.1]
    simp_rw [fun j ↦ (hcol_res j).2.2.2]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hdOut_pos.ne', one_mul]

/-- Multi-output `ε`-ball accuracy formula
`A = 1 - Γ(d_out / 2, d_out * ε / (2 L)) / Γ(d_out / 2)`. -/
noncomputable def multiOutAccuracy (dOut : ℕ) (eps loss : ℝ) : ℝ :=
  1 - Real.regularizedUpperGamma ((dOut : ℝ) / 2) ((dOut : ℝ) * eps / (2 * loss))

theorem multiOutAccuracy_def (dOut : ℕ) (eps loss : ℝ) :
    multiOutAccuracy dOut eps loss =
      1 - Real.regularizedUpperGamma ((dOut : ℝ) / 2) ((dOut : ℝ) * eps / (2 * loss)) := by
  unfold multiOutAccuracy
  rfl

/-- Exact `χ²_{d_out}` representation of multi-output accuracy: for `dOut ≥ 1`, `0 < loss`, and
`W ~ χ²_{dOut}`, `ℙ((loss / dOut) * W ≤ eps) = multiOutAccuracy dOut eps loss`. -/
theorem chiSquared_accuracy_eq_multiOutAccuracy {Ω : Type*} [MeasureSpace Ω]
    {dOut : ℕ} (hdOut : 1 ≤ dOut) {eps loss : ℝ} (hloss : 0 < loss)
    {W : Ω → ℝ}
    (hW : ProbabilityTheory.HasLaw W (TauCeti.Probability.chiSquaredMeasure (dOut : ℝ)) volume) :
    (volume {ω | (loss / (dOut : ℝ)) * W ω ≤ eps}).toReal =
      multiOutAccuracy dOut eps loss := by
  have hdPos : (0 : ℝ) < (dOut : ℝ) := Nat.cast_pos.mpr hdOut
  have hhalf : (0 : ℝ) < (dOut : ℝ) / 2 := half_pos hdPos
  have hset : {ω | (loss / (dOut : ℝ)) * W ω ≤ eps} =
      {ω | W ω ≤ (dOut : ℝ) * eps / loss} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    constructor
    · intro h
      have h1 : W ω ≤ eps / (loss / (dOut : ℝ)) :=
        (le_div_iff₀' (div_pos hloss hdPos)).mpr h
      have h2 : eps / (loss / (dOut : ℝ)) = (dOut : ℝ) * eps / loss := by
        field_simp [hdPos.ne', hloss.ne']
      rwa [h2] at h1
    · intro h
      have h1 : W ω ≤ eps / (loss / (dOut : ℝ)) := by
        have h2 : eps / (loss / (dOut : ℝ)) = (dOut : ℝ) * eps / loss := by
          field_simp [hdPos.ne', hloss.ne']
        rwa [h2]
      exact (le_div_iff₀' (div_pos hloss hdPos)).mp h1
  rw [hset]
  have hW' : ProbabilityTheory.HasLaw W
      (ProbabilityTheory.gammaMeasure ((dOut : ℝ) / 2) (1 / 2)) volume := by
    rwa [← TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hdPos]
  have hmeas := TauCeti.Probability.measureReal_le_of_hasLaw_gammaMeasure
    hhalf one_half_pos hW' ((dOut : ℝ) * eps / loss)
  rw [measureReal_def] at hmeas
  rw [hmeas, multiOutAccuracy_def, Real.regularizedUpperGamma_eq_one_sub hhalf]
  have harg : (1 / 2 : ℝ) * ((dOut : ℝ) * eps / loss) = (dOut : ℝ) * eps / (2 * loss) := by
    ring
  rw [harg, sub_sub_cancel]

/-- For an i.i.d. centered Gaussian output vector `z : Ω → Fin dOut → ℝ` with component
variance `loss > 0`, the probability `ℙ((1 / dOut) ∑ j, z_j² ≤ eps)` equals
`multiOutAccuracy dOut eps loss` (Eq. `\ref{eq:d_out_metrics}`). -/
theorem gaussian_vec_accuracy_eq_multiOutAccuracy {Ω : Type*} [MeasureSpace Ω]
    {dOut : ℕ} (hdOut : 1 ≤ dOut) {eps loss : ℝ} (hloss : 0 < loss)
    {z : Ω → Fin dOut → ℝ}
    (hLaw : ∀ j, ProbabilityTheory.HasLaw (fun ω ↦ z ω j)
      (ProbabilityTheory.gaussianReal 0 ⟨loss, hloss.le⟩) volume)
    (hIndep : ProbabilityTheory.iIndepFun (fun j ω ↦ z ω j) volume) :
    (volume {ω | (dOut : ℝ)⁻¹ * ∑ j : Fin dOut, z ω j ^ 2 ≤ eps}).toReal =
      multiOutAccuracy dOut eps loss := by
  let X : Fin dOut → Ω → ℝ := fun j ω ↦ (Real.sqrt loss)⁻¹ * z ω j
  let W : Ω → ℝ := fun ω ↦ ∑ j : Fin dOut, X j ω ^ 2
  have hscale : ProbabilityTheory.HasLaw (fun x : ℝ ↦ (Real.sqrt loss)⁻¹ * x)
      (ProbabilityTheory.gaussianReal 0 1)
      (ProbabilityTheory.gaussianReal 0 ⟨loss, hloss.le⟩) := by
    refine ⟨by fun_prop, ?_⟩
    have hmap := ProbabilityTheory.gaussianReal_map_const_mul
      (μ := (0 : ℝ)) (v := (⟨loss, hloss.le⟩ : ℝ≥0)) ((Real.sqrt loss)⁻¹)
    rw [hmap, mul_zero]
    congr 1
    refine NNReal.coe_injective ?_
    change ((Real.sqrt loss)⁻¹) ^ 2 * loss = (1 : ℝ)
    rw [inv_pow, Real.sq_sqrt hloss.le, inv_mul_cancel₀ hloss.ne']
  have hLawX : ∀ j,
      ProbabilityTheory.HasLaw (X j) (ProbabilityTheory.gaussianReal 0 1) volume :=
    fun j ↦ hscale.comp (hLaw j)
  have hIndepX : ProbabilityTheory.iIndepFun X volume :=
    hIndep.comp (fun (_ : Fin dOut) (x : ℝ) ↦ (Real.sqrt loss)⁻¹ * x) (fun _ ↦ by fun_prop)
  have hLawW : ProbabilityTheory.HasLaw W (TauCeti.Probability.chiSquaredMeasure (dOut : ℝ))
      volume := by
    simpa [W, Fintype.card_fin] using TauCeti.Probability.iIndepFun.hasLaw_sum_sq_gaussian hIndepX
      hLawX
  have hset : {ω | (dOut : ℝ)⁻¹ * ∑ j : Fin dOut, z ω j ^ 2 ≤ eps} =
      {ω | (loss / (dOut : ℝ)) * W ω ≤ eps} := by
    ext ω
    simp only [Set.mem_ofPred_eq]
    have heq : (loss / (dOut : ℝ)) * W ω = (dOut : ℝ)⁻¹ * ∑ j : Fin dOut, z ω j ^ 2 := by
      dsimp only [W, X]
      simp_rw [mul_pow, inv_pow, Real.sq_sqrt hloss.le, ← Finset.mul_sum]
      have h1 : (loss / (dOut : ℝ)) * (loss⁻¹ * ∑ j : Fin dOut, z ω j ^ 2) =
          (loss * loss⁻¹) * ((dOut : ℝ)⁻¹ * ∑ j : Fin dOut, z ω j ^ 2) := by ring
      rw [h1, mul_inv_cancel₀ hloss.ne', one_mul]
    rw [heq]
  rw [hset]
  exact chiSquared_accuracy_eq_multiOutAccuracy hdOut hloss hLawW

private lemma chiSquared_integrable_and_variance {k : ℝ} (hk : 0 < k) :
    IsProbabilityMeasure (TauCeti.Probability.chiSquaredMeasure k) ∧
      Integrable (fun x : ℝ ↦ (x - k) ^ 2) (TauCeti.Probability.chiSquaredMeasure k) ∧
      ∫ x, (x - k) ^ 2 ∂TauCeti.Probability.chiSquaredMeasure k = 2 * k := by
  set μ := TauCeti.Probability.chiSquaredMeasure k
  have hprob : IsProbabilityMeasure μ :=
    TauCeti.Probability.isProbabilityMeasure_chiSquaredMeasure hk.le
  have hmem2 : MemLp id 2 μ := by
    rw [memLp_two_iff_integrable_sq measurable_id.aestronglyMeasurable]
    simpa [Real.rpow_two] using
      (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hk 2).mpr (by linarith)
  have hint_id : Integrable (fun x : ℝ ↦ x) μ := hmem2.integrable one_le_two
  have hint_sq : Integrable (fun x : ℝ ↦ x ^ 2) μ := by
    simpa [Real.rpow_two] using
      (TauCeti.Probability.integrable_rpow_chiSquaredMeasure_iff hk 2).mpr (by linarith)
  have hint_dev : Integrable (fun x : ℝ ↦ (x - k) ^ 2) μ := by
    have heq : (fun x : ℝ ↦ (x - k) ^ 2) = fun x : ℝ ↦ x ^ 2 - (2 * k * x - k ^ 2) := by
      ext x; ring
    rw [heq]
    exact hint_sq.sub ((hint_id.const_mul (2 * k)).sub (integrable_const (k ^ 2)))
  have hmean : ∫ x, x ∂μ = k := TauCeti.Probability.integral_id_chiSquaredMeasure hk.le
  have hvar : ∫ x, (x - k) ^ 2 ∂μ = 2 * k := by
    have hv := TauCeti.Probability.variance_id_chiSquaredMeasure hk.le
    rw [ProbabilityTheory.variance_eq_sub hmem2] at hv
    simp only [Pi.pow_apply, id_eq] at hv
    rw [hmean] at hv
    have hexp : ∫ x, (x - k) ^ 2 ∂μ =
        ∫ x, x ^ 2 ∂μ - (2 * k * ∫ x, x ∂μ - k ^ 2) := by
      have heq : (fun x : ℝ ↦ (x - k) ^ 2) = fun x : ℝ ↦ x ^ 2 - (2 * k * x - k ^ 2) := by
        ext x; ring
      have hint_lin : Integrable (fun x : ℝ ↦ 2 * k * x - k ^ 2) μ :=
        (hint_id.const_mul (2 * k)).sub (integrable_const (k ^ 2))
      rw [heq, integral_sub hint_sq hint_lin,
        integral_sub (hint_id.const_mul (2 * k)) (integrable_const (k ^ 2)),
        integral_const_mul, integral_const]
      simp [probReal_univ]
    rw [hmean] at hexp
    linarith [hv, hexp]
  exact ⟨hprob, hint_dev, hvar⟩

private lemma chiSquared_tail_le_chebyshev {k r : ℝ} (hk : 0 < k) (hr : 1 < r) :
    (TauCeti.Probability.chiSquaredMeasure k).real (Set.Ioi (k * r)) ≤
      (2 / (r - 1) ^ 2) * k⁻¹ := by
  set μ := TauCeti.Probability.chiSquaredMeasure k
  obtain ⟨hprob, hint_dev, hvar⟩ := chiSquared_integrable_and_variance hk
  have hc_pos : 0 < k * (r - 1) := mul_pos hk (sub_pos.mpr hr)
  have hle_int : ∫ x in Set.Ioi (k * r), (k * (r - 1)) ^ 2 ∂μ ≤
      ∫ x in Set.Ioi (k * r), (x - k) ^ 2 ∂μ := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) hint_dev.integrableOn
      measurableSet_Ioi fun x hx ↦ ?_
    rw [Set.mem_Ioi] at hx
    have h1 : k * (r - 1) ≤ x - k := by linarith
    exact sq_le_sq.mpr (by rw [abs_of_pos hc_pos, abs_of_nonneg (hc_pos.le.trans h1)]; exact h1)
  have hset_le : ∫ x in Set.Ioi (k * r), (x - k) ^ 2 ∂μ ≤ ∫ x, (x - k) ^ 2 ∂μ :=
    setIntegral_le_integral hint_dev (.of_forall fun x ↦ sq_nonneg (x - k))
  rw [setIntegral_const, smul_eq_mul, mul_comm] at hle_int
  have hmul : (k * (r - 1)) ^ 2 * μ.real (Set.Ioi (k * r)) ≤ 2 * k := by
    linarith [hle_int, hset_le, hvar]
  have hdiv : μ.real (Set.Ioi (k * r)) ≤ 2 * k / (k * (r - 1)) ^ 2 :=
    (le_div_iff₀' (sq_pos_of_pos hc_pos)).mpr hmul
  have halg : 2 * k / (k * (r - 1)) ^ 2 = (2 / (r - 1) ^ 2) * k⁻¹ := by
    field_simp [hk.ne', (sub_pos.mpr hr).ne']
  rwa [halg] at hdiv

private lemma chiSquared_left_tail_le_chebyshev {k r : ℝ} (hk : 0 < k) (hr : r < 1) :
    (TauCeti.Probability.chiSquaredMeasure k).real (Set.Iic (k * r)) ≤
      (2 / (1 - r) ^ 2) * k⁻¹ := by
  set μ := TauCeti.Probability.chiSquaredMeasure k
  obtain ⟨hprob, hint_dev, hvar⟩ := chiSquared_integrable_and_variance hk
  have hc_pos : 0 < k * (1 - r) := mul_pos hk (sub_pos.mpr hr)
  have hle_int : ∫ x in Set.Iic (k * r), (k * (1 - r)) ^ 2 ∂μ ≤
      ∫ x in Set.Iic (k * r), (x - k) ^ 2 ∂μ := by
    refine setIntegral_mono_on (integrableOn_const (by simp)) hint_dev.integrableOn
      measurableSet_Iic fun x hx ↦ ?_
    rw [Set.mem_Iic] at hx
    have h1 : k * (1 - r) ≤ k - x := by linarith
    have hsq : (x - k) ^ 2 = (k - x) ^ 2 := by ring
    rw [hsq]
    exact sq_le_sq.mpr (by rw [abs_of_pos hc_pos, abs_of_nonneg (hc_pos.le.trans h1)]; exact h1)
  have hset_le : ∫ x in Set.Iic (k * r), (x - k) ^ 2 ∂μ ≤ ∫ x, (x - k) ^ 2 ∂μ :=
    setIntegral_le_integral hint_dev (.of_forall fun x ↦ sq_nonneg (x - k))
  rw [setIntegral_const, smul_eq_mul, mul_comm] at hle_int
  have hmul : (k * (1 - r)) ^ 2 * μ.real (Set.Iic (k * r)) ≤ 2 * k := by
    linarith [hle_int, hset_le, hvar]
  have hdiv : μ.real (Set.Iic (k * r)) ≤ 2 * k / (k * (1 - r)) ^ 2 :=
    (le_div_iff₀' (sq_pos_of_pos hc_pos)).mpr hmul
  have halg : 2 * k / (k * (1 - r)) ^ 2 = (2 / (1 - r) ^ 2) * k⁻¹ := by
    field_simp [hk.ne', (sub_pos.mpr hr).ne']
  rwa [halg] at hdiv

/-- Large-`d_out` accuracy concentration: whenever `0 < loss` and `loss < eps`,
`multiOutAccuracy dOut eps loss → 1` as `dOut → ∞`. -/
theorem tendsto_multiOutAccuracy_atTop {eps loss : ℝ} (hloss : 0 < loss) (hlt : loss < eps) :
    Tendsto (fun dOut : ℕ ↦ multiOutAccuracy dOut eps loss) atTop (𝓝 1) := by
  have hr : 1 < eps / loss := (one_lt_div hloss).mpr hlt
  have hzero : Tendsto (fun dOut : ℕ ↦ (2 / (eps / loss - 1) ^ 2) * ((dOut : ℝ)⁻¹))
      atTop (𝓝 0) := by
    have h0 : (2 / (eps / loss - 1) ^ 2) * (0 : ℝ) = 0 := mul_zero _
    rw [← h0]
    exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
      (2 / (eps / loss - 1) ^ 2)
  have htail : Tendsto
      (fun dOut : ℕ ↦ (TauCeti.Probability.chiSquaredMeasure (dOut : ℝ)).real
        (Set.Ioi ((dOut : ℝ) * (eps / loss)))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
    · filter_upwards with dOut
      exact measureReal_nonneg
    · filter_upwards [eventually_ge_atTop 1] with dOut hdOut
      exact chiSquared_tail_le_chebyshev (Nat.cast_pos.mpr hdOut) hr
  have hacc : ∀ᶠ dOut : ℕ in atTop,
      multiOutAccuracy dOut eps loss =
        1 - (TauCeti.Probability.chiSquaredMeasure (dOut : ℝ)).real
          (Set.Ioi ((dOut : ℝ) * (eps / loss))) := by
    filter_upwards [eventually_ge_atTop 1] with dOut hdOut
    have hdPos : (0 : ℝ) < (dOut : ℝ) := Nat.cast_pos.mpr hdOut
    rw [multiOutAccuracy_def, TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hdPos,
      TauCeti.Probability.measureReal_Ioi_gammaMeasure (half_pos hdPos) one_half_pos,
      Real.regularizedUpperGamma_eq_one_sub (half_pos hdPos)]
    have harg : (1 / 2 : ℝ) * ((dOut : ℝ) * (eps / loss)) = (dOut : ℝ) * eps / (2 * loss) := by
      ring
    rw [harg]
  have hsub : Tendsto
      (fun dOut : ℕ ↦ 1 - (TauCeti.Probability.chiSquaredMeasure (dOut : ℝ)).real
        (Set.Ioi ((dOut : ℝ) * (eps / loss)))) atTop (𝓝 1) := by
    simpa only [sub_zero] using tendsto_const_nhds.sub htail
  exact hsub.congr' (hacc.mono fun _ hd ↦ hd.symm)

/-- Large-`d_out` accuracy vanishing: whenever `0 < eps` and `eps < loss`,
`multiOutAccuracy dOut eps loss → 0` as `dOut → ∞` (completing the dichotomy with
`tendsto_multiOutAccuracy_atTop` against Section 3.2, line 469). -/
theorem tendsto_multiOutAccuracy_atTop_of_lt {eps loss : ℝ} (heps : 0 < eps) (hlt : eps < loss) :
    Tendsto (fun dOut : ℕ ↦ multiOutAccuracy dOut eps loss) atTop (𝓝 0) := by
  have hloss : 0 < loss := heps.trans hlt
  have hr : eps / loss < 1 := (div_lt_one hloss).mpr hlt
  have hzero : Tendsto (fun dOut : ℕ ↦ (2 / (1 - eps / loss) ^ 2) * ((dOut : ℝ)⁻¹))
      atTop (𝓝 0) := by
    have h0 : (2 / (1 - eps / loss) ^ 2) * (0 : ℝ) = 0 := mul_zero _
    rw [← h0]
    exact (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
      (2 / (1 - eps / loss) ^ 2)
  have htail : Tendsto
      (fun dOut : ℕ ↦ (TauCeti.Probability.chiSquaredMeasure (dOut : ℝ)).real
        (Set.Iic ((dOut : ℝ) * (eps / loss)))) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hzero ?_ ?_
    · filter_upwards with dOut
      exact measureReal_nonneg
    · filter_upwards [eventually_ge_atTop 1] with dOut hdOut
      exact chiSquared_left_tail_le_chebyshev (Nat.cast_pos.mpr hdOut) hr
  have hacc : ∀ᶠ dOut : ℕ in atTop,
      multiOutAccuracy dOut eps loss =
        (TauCeti.Probability.chiSquaredMeasure (dOut : ℝ)).real
          (Set.Iic ((dOut : ℝ) * (eps / loss))) := by
    filter_upwards [eventually_ge_atTop 1] with dOut hdOut
    have hdPos : (0 : ℝ) < (dOut : ℝ) := Nat.cast_pos.mpr hdOut
    have hlaw : ProbabilityTheory.HasLaw (id : ℝ → ℝ)
        (ProbabilityTheory.gammaMeasure ((dOut : ℝ) / 2) (1 / 2))
        (TauCeti.Probability.chiSquaredMeasure (dOut : ℝ)) :=
      ⟨aemeasurable_id, by simp [TauCeti.Probability.chiSquaredMeasure_eq_gammaMeasure hdPos]⟩
    have hmeas := TauCeti.Probability.measureReal_le_of_hasLaw_gammaMeasure
      (half_pos hdPos) one_half_pos hlaw ((dOut : ℝ) * (eps / loss))
    rw [measureReal_def] at hmeas
    have harg : (dOut : ℝ) * eps / (2 * loss) = (1 / 2 : ℝ) * ((dOut : ℝ) * (eps / loss)) := by
      ring
    rw [multiOutAccuracy_def, Real.regularizedUpperGamma_eq_one_sub (half_pos hdPos),
      sub_sub_cancel, harg, ← hmeas, measureReal_def]
    rfl
  exact htail.congr' (hacc.mono fun _ hd ↦ hd.symm)

/-- Counterexample to the claim in Section 3.2 (line 469) that `A → 1` as `d_out → ∞` "for any
value of `L` and `ε`": when `L > ε` (here `dOut = 2`, `eps = 1`, `loss = 10`),
`multiOutAccuracy 2 1 10 < 1 / 2`. -/
theorem multiOutAccuracy_large_loss_counterexample :
    multiOutAccuracy 2 1 10 < 1 / 2 := by
  rw [multiOutAccuracy_def]
  norm_num [Real.regularizedUpperGamma_one_left]
  have hexp : Real.exp (-(1 / 10 : ℝ)) > 1 / 2 := by
    have h1 := Real.add_one_lt_exp (by norm_num : (-(1 / 10 : ℝ)) ≠ 0)
    linarith
  linarith

/-- Whenever `0 < eps < loss`, `multiOutAccuracy dOut eps loss` does not converge to `1` as
`dOut → ∞`, refuting the claim in Section 3.2 (line 469) for `L > ε`. -/
theorem not_tendsto_multiOutAccuracy_one_of_lt {eps loss : ℝ} (heps : 0 < eps) (hlt : eps < loss) :
    ¬ Tendsto (fun dOut : ℕ ↦ multiOutAccuracy dOut eps loss) atTop (𝓝 1) := by
  intro h
  have h01 : (0 : ℝ) = 1 := tendsto_nhds_unique (tendsto_multiOutAccuracy_atTop_of_lt heps hlt) h
  norm_num at h01

end MultiOutput

end Papers.arxiv_2310_16441
