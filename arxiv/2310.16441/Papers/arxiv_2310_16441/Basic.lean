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

public import Mathlib.Analysis.Normed.Algebra.Exponential
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Independence.Integration
import Mathlib.Probability.Moments.Variance

/-!
# Linear Teacher-Student Setup and Gradient-Flow Training Dynamics

This module formalizes the linear teacher-student model, empirical and generalization mean
squared error (MSE) losses, discrete gradient descent updates with weight decay, and exact
gradient-flow solutions for single-output linear estimators.

## Main declarations

- `empiricalGram`: empirical input covariance matrix `(1 / N) * ∑ i, x_i x_iᵀ`.
- `empiricalLoss`, `gramLoss`, `frobeniusLoss`: sample-averaged and covariance-weighted MSE
  losses, together with `empiricalLoss_eq_gramLoss`, `expected_sq_dotProduct_gaussian`,
  `expected_generalization_loss_eq_frobeniusLoss`, and `hasDerivAt_gramLoss_along`.
- `gdStepWD`: discrete full-batch gradient descent update with L2 weight decay, including
  `gdStepWD_dOut_one`.
- `gfDiffVec`, `gfTrainLossVec`, `gfGenLossVec`: exact continuous-time gradient-flow solution
  `D(t) = exp(-2 η₀ t Cov) D₀`, quadratic-form loss formulas, the differential identity
  `d L_gen / dt = -4 η₀ L_tr`, monotonicity, and orthogonal eigenbasis decompositions
  (`spectral_gfLosses`, `spectral_gfLosses_isotropic`).

## Source correspondence

- `arXiv:2310.16441v1`, Section 3 (`\label{sec:training_dynamics}`, Eqs. `\ref{eq:linear_loss}`,
  `\ref{eq:generalization_linear_loss}`, `\ref{eq:GD}`) and Section 3.1 (`\label{sec:simplified}`,
  Eqs. `\ref{eq:gdflow_sol}`, `\ref{eq:losses_general_sol}`, `\ref{eq:MP_loss_sums}`), plus
  Section 3.3 (`\ref{eq:GD_WD}`) and Appendix B.

## Formalization notes

None for the results formalized in this module.
-/

public section

namespace Papers.arxiv_2310_16441

open Matrix Finset BigOperators MeasureTheory

attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra

section GramAndLosses

/-- The empirical input covariance (Gram) matrix
`(1 / N) * ∑ i, x i ⊗ x i` for a dataset `x : Fin N → Fin dIn → ℝ`. -/
noncomputable def empiricalGram {N dIn : ℕ} (x : Fin N → Fin dIn → ℝ) :
    Matrix (Fin dIn) (Fin dIn) ℝ :=
  ((N : ℝ)⁻¹) • ∑ i : Fin N, Matrix.vecMulVec (x i) (x i)

theorem empiricalGram_def {N dIn : ℕ} (x : Fin N → Fin dIn → ℝ) :
    empiricalGram x = ((N : ℝ)⁻¹) • ∑ i : Fin N, Matrix.vecMulVec (x i) (x i) := by
  unfold empiricalGram
  rfl

@[simp]
theorem empiricalGram_apply {N dIn : ℕ} (x : Fin N → Fin dIn → ℝ) (j k : Fin dIn) :
    empiricalGram x j k = (N : ℝ)⁻¹ * ∑ i : Fin N, x i j * x i k := by
  simp [empiricalGram, Matrix.sum_apply, Matrix.vecMulVec_apply]

/-- The empirical Gram matrix is symmetric (`Covᵀ = Cov`). -/
theorem empiricalGram_transpose {N dIn : ℕ} (x : Fin N → Fin dIn → ℝ) :
    (empiricalGram x)ᵀ = empiricalGram x := by
  ext j k
  simp [mul_comm]

/-- Quadratic form of the empirical Gram matrix is the sample average of squared projections. -/
theorem dotProduct_empiricalGram_mulVec {N dIn : ℕ}
    (x : Fin N → Fin dIn → ℝ) (v : Fin dIn → ℝ) :
    v ⬝ᵥ (empiricalGram x).mulVec v = (N : ℝ)⁻¹ * ∑ i : Fin N, (v ⬝ᵥ x i) ^ 2 := by
  simp only [dotProduct, mulVec, empiricalGram_apply]
  have h1 : ∀ j : Fin dIn,
      v j * ∑ k : Fin dIn, ((N : ℝ)⁻¹ * ∑ i : Fin N, x i j * x i k) * v k =
      (N : ℝ)⁻¹ * ∑ i : Fin N, ∑ k : Fin dIn, v j * x i j * (v k * x i k) := by
    intro j
    rw [Finset.mul_sum]
    have hinner : ∀ k : Fin dIn,
        v j * (((N : ℝ)⁻¹ * ∑ i : Fin N, x i j * x i k) * v k) =
        (N : ℝ)⁻¹ * ∑ i : Fin N, v j * x i j * (v k * x i k) := by
      intro k
      rw [← mul_assoc, mul_left_comm (v j), mul_right_comm ((N : ℝ)⁻¹), Finset.mul_sum,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr (M := ℝ) rfl fun i _ ↦ ?_
      ring
    simp_rw [hinner]
    rw [← Finset.mul_sum]
    exact congrArg ((N : ℝ)⁻¹ * ·) Finset.sum_comm
  simp_rw [h1]
  rw [← Finset.mul_sum]
  refine congrArg ((N : ℝ)⁻¹ * ·) ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]

/-- The empirical Gram matrix is positive semidefinite. -/
theorem empiricalGram_posSemidef {N dIn : ℕ} (x : Fin N → Fin dIn → ℝ) :
    (empiricalGram x).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun v ↦ ?_
  · ext j k
    simp [conjTranspose_apply, mul_comm]
  · rw [star_trivial, dotProduct_empiricalGram_mulVec]
    positivity

/-- Covariance-weighted MSE loss `(1 / dOut) * Tr(Dᵀ Cov D)` for difference matrix `D`. -/
noncomputable def gramLoss {dIn dOut : ℕ}
    (Cov : Matrix (Fin dIn) (Fin dIn) ℝ) (D : Matrix (Fin dIn) (Fin dOut) ℝ) : ℝ :=
  ((dOut : ℝ)⁻¹) * Matrix.trace (Dᵀ * Cov * D)

theorem gramLoss_def {dIn dOut : ℕ}
    (Cov : Matrix (Fin dIn) (Fin dIn) ℝ) (D : Matrix (Fin dIn) (Fin dOut) ℝ) :
    gramLoss Cov D = ((dOut : ℝ)⁻¹) * Matrix.trace (Dᵀ * Cov * D) := by
  unfold gramLoss
  rfl

/-- Generalization MSE loss `(1 / dOut) * Tr(Dᵀ D)` with isotropic unit covariance. -/
noncomputable def frobeniusLoss {dIn dOut : ℕ} (D : Matrix (Fin dIn) (Fin dOut) ℝ) : ℝ :=
  ((dOut : ℝ)⁻¹) * Matrix.trace (Dᵀ * D)

theorem frobeniusLoss_def {dIn dOut : ℕ} (D : Matrix (Fin dIn) (Fin dOut) ℝ) :
    frobeniusLoss D = ((dOut : ℝ)⁻¹) * Matrix.trace (Dᵀ * D) := by
  unfold frobeniusLoss
  rfl

/-- Generalization loss equals covariance-weighted loss at the identity covariance `Σ_gen = I`. -/
theorem frobeniusLoss_eq_gramLoss_one {dIn dOut : ℕ} (D : Matrix (Fin dIn) (Fin dOut) ℝ) :
    frobeniusLoss D = gramLoss 1 D := by
  simp [frobeniusLoss, gramLoss]

/-- Generalization loss in terms of the entrywise squared Frobenius norm. -/
theorem frobeniusLoss_eq_sum_sq {dIn dOut : ℕ} (D : Matrix (Fin dIn) (Fin dOut) ℝ) :
    frobeniusLoss D = (dOut : ℝ)⁻¹ * ∑ i : Fin dIn, ∑ j : Fin dOut, D i j ^ 2 := by
  simp only [frobeniusLoss, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
    sq]
  rw [Finset.sum_comm]

/-- Empirical training MSE loss
`1 / (N * dOut) * ∑ i, ∑ j, ((S - T)ᵀ x_i)_j ^ 2` over a dataset `x`. -/
noncomputable def empiricalLoss {N dIn dOut : ℕ}
    (x : Fin N → Fin dIn → ℝ) (S T : Matrix (Fin dIn) (Fin dOut) ℝ) : ℝ :=
  ((N : ℝ) * (dOut : ℝ))⁻¹ * ∑ i : Fin N, ∑ j : Fin dOut,
    ((S - T).col j ⬝ᵥ x i) ^ 2

theorem empiricalLoss_def {N dIn dOut : ℕ}
    (x : Fin N → Fin dIn → ℝ) (S T : Matrix (Fin dIn) (Fin dOut) ℝ) :
    empiricalLoss x S T = ((N : ℝ) * (dOut : ℝ))⁻¹ * ∑ i : Fin N, ∑ j : Fin dOut,
      ((S - T).col j ⬝ᵥ x i) ^ 2 := by
  unfold empiricalLoss
  rfl

/-- Exact trace identity for the empirical training loss:
`L_tr = (1 / dOut) * Tr(Dᵀ Σ_tr D)` where `D = S - T`. -/
theorem empiricalLoss_eq_gramLoss {N dIn dOut : ℕ}
    (x : Fin N → Fin dIn → ℝ) (S T : Matrix (Fin dIn) (Fin dOut) ℝ) :
    empiricalLoss x S T = gramLoss (empiricalGram x) (S - T) := by
  set D := S - T
  have htr : Matrix.trace (Dᵀ * empiricalGram x * D) =
      ∑ j : Fin dOut, D.col j ⬝ᵥ (empiricalGram x).mulVec (D.col j) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
      mulVec, col_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hinner : ∀ l : Fin dIn,
        (∑ k : Fin dIn, D k j * empiricalGram x k l * D l j) =
        D l j * ∑ k : Fin dIn, empiricalGram x l k * D k j := by
      intro l
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hsymm : empiricalGram x k l = empiricalGram x l k := by
        simpa using congrFun (congrFun (empiricalGram_transpose x) l) k
      rw [hsymm]
      ring
    simp_rw [Finset.sum_mul, hinner]
  rw [gramLoss_def, htr]
  simp_rw [dotProduct_empiricalGram_mulVec]
  rw [← Finset.mul_sum]
  have hswap : (∑ j : Fin dOut, ∑ i : Fin N, (D.col j ⬝ᵥ x i) ^ 2) =
      ∑ i : Fin N, ∑ j : Fin dOut, (D.col j ⬝ᵥ x i) ^ 2 := Finset.sum_comm
  rw [hswap]
  simp only [empiricalLoss_def, _root_.mul_inv_rev]
  ring

/-- For an i.i.d. standard normal input vector `X : Ω → Fin dIn → ℝ`, the expected squared
projection `E[(v ⬝ᵥ X)²]` equals the Euclidean squared norm `∑ j, (v j)²`. -/
theorem expected_sq_dotProduct_gaussian {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    {dIn : ℕ} {X : Ω → Fin dIn → ℝ}
    (hLaw : ∀ j, ProbabilityTheory.HasLaw (fun ω ↦ X ω j)
      (ProbabilityTheory.gaussianReal 0 1) volume)
    (hIndep : ProbabilityTheory.iIndepFun (fun j ω ↦ X ω j) volume)
    (v : Fin dIn → ℝ) :
    ∫ ω, (v ⬝ᵥ X ω) ^ 2 = ∑ j : Fin dIn, v j ^ 2 := by
  have hmem0 : ∀ j : Fin dIn, MemLp (fun ω ↦ X ω j) 2 volume := by
    intro j
    have hm := (hLaw j).aemeasurable
    have hgm : MemLp id 2 (volume.map (fun ω ↦ X ω j)) := by
      rw [(hLaw j).map_eq]
      exact ProbabilityTheory.memLp_id_gaussianReal 2
    exact (memLp_map_measure_iff hgm.aestronglyMeasurable hm).mp hgm
  have hint1 : ∀ j : Fin dIn, Integrable (fun ω ↦ X ω j) volume := fun j ↦
    (hmem0 j).integrable one_le_two
  have hmean0 : ∀ j : Fin dIn, ∫ ω, X ω j = 0 := fun j ↦ by
    rw [(hLaw j).integral_eq, ProbabilityTheory.integral_id_gaussianReal]
  have hdiag : ∀ j : Fin dIn, ∫ ω, X ω j * X ω j = 1 := by
    intro j
    have hv : ProbabilityTheory.variance (fun ω ↦ X ω j) volume = 1 := by
      rw [(hLaw j).variance_eq, ProbabilityTheory.variance_id_gaussianReal, NNReal.coe_one]
    rw [ProbabilityTheory.variance_eq_sub (hmem0 j)] at hv
    simp only [Pi.pow_apply, hmean0 j, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      sub_zero] at hv
    simpa [sq] using hv
  have hoff : ∀ j k : Fin dIn, j ≠ k → ∫ ω, X ω j * X ω k = 0 := by
    intro j k hjk
    have hind := hIndep.indepFun hjk
    have hmul : ∫ ω, X ω j * X ω k = (∫ ω, X ω j) * (∫ ω, X ω k) :=
      hind.integral_mul_eq_mul_integral (hint1 j).aestronglyMeasurable
        (hint1 k).aestronglyMeasurable
    rw [hmul, hmean0 j, zero_mul]
  have hint_prod : ∀ j k : Fin dIn, Integrable (fun ω ↦ (v j * v k) * (X ω j * X ω k)) volume := by
    intro j k
    exact ((hmem0 j).integrable_mul (hmem0 k)).const_mul (v j * v k)
  have hexpand : (fun ω ↦ (v ⬝ᵥ X ω) ^ 2) =
      fun ω ↦ ∑ j : Fin dIn, ∑ k : Fin dIn, (v j * v k) * (X ω j * X ω k) := by
    ext ω
    simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hexpand, MeasureTheory.integral_finsetSum _ fun j _ ↦
    MeasureTheory.integrable_finsetSum _ fun k _ ↦ hint_prod j k]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ hint_prod j k]
  simp_rw [integral_const_mul]
  rw [Finset.sum_eq_single j]
  · rw [hdiag j]
    ring
  · intro k _ hkj
    rw [hoff j k hkj.symm, mul_zero]
  · intro hj
    exact absurd (Finset.mem_univ j) hj

/-- Generalization MSE loss over standard normal inputs `X ~ N(0, I)` equals `frobeniusLoss`:
`E[(1 / dOut) * ‖(S - T)ᵀ X‖²] = (1 / dOut) * Tr((S - T)ᵀ (S - T))`. -/
theorem expected_generalization_loss_eq_frobeniusLoss {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    {dIn dOut : ℕ} {X : Ω → Fin dIn → ℝ}
    (hLaw : ∀ j, ProbabilityTheory.HasLaw (fun ω ↦ X ω j)
      (ProbabilityTheory.gaussianReal 0 1) volume)
    (hIndep : ProbabilityTheory.iIndepFun (fun j ω ↦ X ω j) volume)
    (S T : Matrix (Fin dIn) (Fin dOut) ℝ) :
    ∫ ω, (dOut : ℝ)⁻¹ * ∑ j : Fin dOut, ((S - T).col j ⬝ᵥ X ω) ^ 2 = frobeniusLoss (S - T) := by
  have hmem0 : ∀ j : Fin dIn, MemLp (fun ω ↦ X ω j) 2 volume := by
    intro j
    have hm := (hLaw j).aemeasurable
    have hgm : MemLp id 2 (volume.map (fun ω ↦ X ω j)) := by
      rw [(hLaw j).map_eq]
      exact ProbabilityTheory.memLp_id_gaussianReal 2
    exact (memLp_map_measure_iff hgm.aestronglyMeasurable hm).mp hgm
  have hint_dot : ∀ k : Fin dOut, Integrable (fun ω ↦ ((S - T).col k ⬝ᵥ X ω) ^ 2) volume := by
    intro k
    have hexpand : (fun ω ↦ ((S - T).col k ⬝ᵥ X ω) ^ 2) =
        fun ω ↦ ∑ a : Fin dIn, ∑ b : Fin dIn,
          ((S - T).col k a * (S - T).col k b) * (X ω a * X ω b) := by
      ext ω
      simp only [dotProduct, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
      ring
    rw [hexpand]
    exact MeasureTheory.integrable_finsetSum _ fun a _ ↦
      MeasureTheory.integrable_finsetSum _ fun b _ ↦
        ((hmem0 a).integrable_mul (hmem0 b)).const_mul _
  rw [integral_const_mul, MeasureTheory.integral_finsetSum _ fun k _ ↦ hint_dot k]
  simp_rw [expected_sq_dotProduct_gaussian hLaw hIndep]
  rw [frobeniusLoss_eq_sum_sq]
  simp only [col_apply]
  rw [Finset.sum_comm]

/-- Directional derivative of `D ↦ gramLoss Cov D` for symmetric `Cov`, yielding the Frobenius
gradient `∇_D L_tr = (2 / dOut) * Cov * D` (`Tr(Hᵀ ((2 / dOut) • (Cov * D)))`). -/
theorem hasDerivAt_gramLoss_along {dIn dOut : ℕ}
    {Cov : Matrix (Fin dIn) (Fin dIn) ℝ} (hCov : Covᵀ = Cov)
    (D H : Matrix (Fin dIn) (Fin dOut) ℝ) :
    HasDerivAt (fun s : ℝ ↦ gramLoss Cov (D + s • H))
      (Matrix.trace (Hᵀ * ((2 / (dOut : ℝ)) • (Cov * D)))) 0 := by
  have hpoly : (fun s : ℝ ↦ gramLoss Cov (D + s • H)) = fun s : ℝ ↦
      gramLoss Cov D + Matrix.trace (Hᵀ * ((2 / (dOut : ℝ)) • (Cov * D))) * s +
        gramLoss Cov H * s ^ 2 := by
    ext s
    have hcross : Matrix.trace (Dᵀ * Cov * H) = Matrix.trace (Hᵀ * Cov * D) := by
      rw [← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_mul,
        Matrix.transpose_transpose, hCov, Matrix.mul_assoc]
    have hexp : (D + s • H)ᵀ * Cov * (D + s • H) =
        Dᵀ * Cov * D + (s • (Dᵀ * Cov * H + Hᵀ * Cov * D)) + (s ^ 2) • (Hᵀ * Cov * H) := by
      simp only [Matrix.transpose_add, Matrix.transpose_smul, Matrix.add_mul, Matrix.mul_add,
        Matrix.smul_mul, Matrix.mul_smul, smul_add, smul_smul]
      rw [show s * s = s ^ 2 by ring]
      abel
    rw [gramLoss_def, gramLoss_def, gramLoss_def, hexp, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_add, hcross, smul_eq_mul, smul_eq_mul,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_assoc, Matrix.mul_assoc]
    ring
  rw [hpoly]
  have h1 : HasDerivAt (fun s : ℝ ↦ gramLoss Cov D +
      Matrix.trace (Hᵀ * ((2 / (dOut : ℝ)) • (Cov * D))) * s)
      (Matrix.trace (Hᵀ * ((2 / (dOut : ℝ)) • (Cov * D)))) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul
      (Matrix.trace (Hᵀ * ((2 / (dOut : ℝ)) • (Cov * D))))).const_add (gramLoss Cov D)
  have h2 : HasDerivAt (fun s : ℝ ↦ gramLoss Cov H * s ^ 2) 0 0 := by
    simpa using (((hasDerivAt_id (0 : ℝ)).pow 2).const_mul (gramLoss Cov H))
  exact (h1.add h2).congr_deriv (add_zero _)

end GramAndLosses

section DiscreteGD

/-- One discrete full-batch gradient descent step on `D = S - T` with learning rate `η` and
L2 weight decay `γ`: `D_{t+1} = (I - (2 η / dOut) Cov) D_t - (η γ / dOut) (D_t + T)`. -/
noncomputable def gdStepWD {dIn dOut : ℕ}
    (Cov : Matrix (Fin dIn) (Fin dIn) ℝ) (η gamma : ℝ)
    (T D : Matrix (Fin dIn) (Fin dOut) ℝ) : Matrix (Fin dIn) (Fin dOut) ℝ :=
  ((1 : Matrix (Fin dIn) (Fin dIn) ℝ) - ((2 * η / (dOut : ℝ)) • Cov)) * D -
    ((η * gamma / (dOut : ℝ)) • (D + T))

theorem gdStepWD_def {dIn dOut : ℕ}
    (Cov : Matrix (Fin dIn) (Fin dIn) ℝ) (η gamma : ℝ)
    (T D : Matrix (Fin dIn) (Fin dOut) ℝ) :
    gdStepWD Cov η gamma T D =
      ((1 : Matrix (Fin dIn) (Fin dIn) ℝ) - ((2 * η / (dOut : ℝ)) • Cov)) * D -
        ((η * gamma / (dOut : ℝ)) • (D + T)) := by
  unfold gdStepWD
  rfl

/-- Without weight decay (`γ = 0`), discrete gradient descent reduces to
`D_{t+1} = (I - (2 η / dOut) Cov) D_t`. -/
@[simp]
theorem gdStepWD_zero_gamma {dIn dOut : ℕ}
    (Cov : Matrix (Fin dIn) (Fin dIn) ℝ) (η : ℝ)
    (T D : Matrix (Fin dIn) (Fin dOut) ℝ) :
    gdStepWD Cov η 0 T D =
      ((1 : Matrix (Fin dIn) (Fin dIn) ℝ) - ((2 * η / (dOut : ℝ)) • Cov)) * D := by
  simp [gdStepWD]

/-- Discrete gradient descent on `D = S - T` equals `S_{t+1} - T` where
`S_{t+1} = S_t - η * ((2 / dOut) Cov (S_t - T) + (γ / dOut) S_t)`. -/
theorem gdStepWD_eq_student_update_sub {dIn dOut : ℕ}
    (Cov : Matrix (Fin dIn) (Fin dIn) ℝ) (η gamma : ℝ)
    (S T : Matrix (Fin dIn) (Fin dOut) ℝ) :
    gdStepWD Cov η gamma T (S - T) =
      (S - η • (((2 / (dOut : ℝ)) • (Cov * (S - T))) + ((gamma / (dOut : ℝ)) • S))) - T := by
  rw [gdStepWD_def, Matrix.sub_mul, Matrix.one_mul, Matrix.smul_mul, sub_add_cancel]
  rw [smul_add, smul_smul, smul_smul]
  have h1 : η * (2 / (dOut : ℝ)) = 2 * η / (dOut : ℝ) := by ring
  have h2 : η * (gamma / (dOut : ℝ)) = η * gamma / (dOut : ℝ) := by ring
  rw [h1, h2]
  abel

/-- For scalar outputs (`dOut = 1`), the weight-decay update shifts the covariance by `(γ/2) I`:
`D_{t+1} = D_t - 2 η (Cov + (γ/2) I) D_t - η γ T`. -/
theorem gdStepWD_dOut_one {dIn : ℕ}
    (Cov : Matrix (Fin dIn) (Fin dIn) ℝ) (η gamma : ℝ)
    (T D : Matrix (Fin dIn) (Fin 1) ℝ) :
    gdStepWD Cov η gamma T D =
      D - (2 * η) • ((Cov + (gamma / 2) • (1 : Matrix (Fin dIn) (Fin dIn) ℝ)) * D) -
        (η * gamma) • T := by
  rw [gdStepWD_def]
  simp only [Nat.cast_one, div_one, Matrix.sub_mul, Matrix.one_mul, Matrix.add_mul,
    Matrix.smul_mul, smul_add, smul_smul]
  have h1 : (2 * η) * (gamma / 2) = η * gamma := by ring
  rw [h1]
  abel

end DiscreteGD

section ScalarGradientFlow

/-- Exact gradient-flow trajectory `D(t) = exp(-2 η₀ t Cov) D₀` for `dOut = 1` and `γ = 0`. -/
noncomputable def gfDiffVec {dIn : ℕ}
    (Cov : Matrix (Fin dIn) (Fin dIn) ℝ) (η₀ : ℝ) (D₀ : Fin dIn → ℝ) (t : ℝ) : Fin dIn → ℝ :=
  (NormedSpace.exp ((-2 * η₀ * t) • Cov)).mulVec D₀

theorem gfDiffVec_def {dIn : ℕ}
    (Cov : Matrix (Fin dIn) (Fin dIn) ℝ) (η₀ : ℝ) (D₀ : Fin dIn → ℝ) (t : ℝ) :
    gfDiffVec Cov η₀ D₀ t = (NormedSpace.exp ((-2 * η₀ * t) • Cov)).mulVec D₀ := by
  unfold gfDiffVec
  rfl

/-- Initial condition `D(0) = D₀` for the gradient-flow trajectory. -/
@[simp]
theorem gfDiffVec_zero {dIn : ℕ}
    (Cov : Matrix (Fin dIn) (Fin dIn) ℝ) (η₀ : ℝ) (D₀ : Fin dIn → ℝ) :
    gfDiffVec Cov η₀ D₀ 0 = D₀ := by
  simp [gfDiffVec]

/-- Time derivative of the matrix exponential `t ↦ exp((c * t) • A)`. -/
theorem hasDerivAt_exp_smul_mul {dIn : ℕ} (A : Matrix (Fin dIn) (Fin dIn) ℝ) (c t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp ((c * s) • A))
      (c • (NormedSpace.exp ((c * t) • A) * A)) t := by
  have h1 : HasDerivAt (fun u : ℝ ↦ NormedSpace.exp (u • A))
      (NormedSpace.exp ((c * t) • A) * A) (c * t) :=
    hasDerivAt_exp_smul_const A (c * t)
  have h2 : HasDerivAt (fun s : ℝ ↦ c * s) c t := by
    simpa using (hasDerivAt_id t).const_mul c
  have hcomp := h1.scomp t h2
  convert hcomp using 1 <;> rfl

/-- Commutativity of `exp(a • A)` with `A`. -/
theorem exp_smul_mul_comm {dIn : ℕ} (A : Matrix (Fin dIn) (Fin dIn) ℝ) (a : ℝ) :
    NormedSpace.exp (a • A) * A = A * NormedSpace.exp (a • A) := by
  have hc : Commute (a • A) A := (Commute.refl A).smul_left a
  exact hc.exp_left

/-- Gradient-flow ODE `dD/dt = -2 η₀ Cov D(t)` for `D(t) = exp(-2 η₀ t Cov) D₀`. -/
theorem hasDerivAt_gfDiffVec {dIn : ℕ}
    (Cov : Matrix (Fin dIn) (Fin dIn) ℝ) (η₀ : ℝ) (D₀ : Fin dIn → ℝ) (t : ℝ) :
    HasDerivAt (gfDiffVec Cov η₀ D₀) ((-2 * η₀) • Cov.mulVec (gfDiffVec Cov η₀ D₀ t)) t := by
  have hexp := hasDerivAt_exp_smul_mul Cov (-2 * η₀) t
  let f : Matrix (Fin dIn) (Fin dIn) ℝ →ₗ[ℝ] (Fin dIn → ℝ) :=
    { toFun := fun M ↦ M.mulVec D₀
      map_add' := fun M N ↦ Matrix.add_mulVec M N D₀
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M D₀ }
  have hcomp := f.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hexp
  have heq : ((-2 * η₀) • (NormedSpace.exp ((-2 * η₀ * t) • Cov) * Cov)).mulVec D₀ =
      (-2 * η₀) • Cov.mulVec (gfDiffVec Cov η₀ D₀ t) := by
    rw [exp_smul_mul_comm, Matrix.smul_mulVec, ← Matrix.mulVec_mulVec]
    rfl
  have hfn : (⇑f.toContinuousLinearMap ∘ fun s : ℝ ↦ NormedSpace.exp ((-2 * η₀ * s) • Cov)) =
      gfDiffVec Cov η₀ D₀ := rfl
  rw [hfn] at hcomp
  convert hcomp using 2
  exact heq.symm

/-- Training loss `L_tr(t) = D(t)ᵀ Cov D(t)` along the `dOut = 1` gradient-flow trajectory. -/
noncomputable def gfTrainLossVec {dIn : ℕ}
    (Cov : Matrix (Fin dIn) (Fin dIn) ℝ) (η₀ : ℝ) (D₀ : Fin dIn → ℝ) (t : ℝ) : ℝ :=
  gfDiffVec Cov η₀ D₀ t ⬝ᵥ Cov.mulVec (gfDiffVec Cov η₀ D₀ t)

theorem gfTrainLossVec_def {dIn : ℕ}
    (Cov : Matrix (Fin dIn) (Fin dIn) ℝ) (η₀ : ℝ) (D₀ : Fin dIn → ℝ) (t : ℝ) :
    gfTrainLossVec Cov η₀ D₀ t = gfDiffVec Cov η₀ D₀ t ⬝ᵥ Cov.mulVec (gfDiffVec Cov η₀ D₀ t) := by
  unfold gfTrainLossVec
  rfl

/-- Generalization loss `L_gen(t) = D(t)ᵀ D(t)` along the `dOut = 1` gradient-flow trajectory. -/
noncomputable def gfGenLossVec {dIn : ℕ}
    (Cov : Matrix (Fin dIn) (Fin dIn) ℝ) (η₀ : ℝ) (D₀ : Fin dIn → ℝ) (t : ℝ) : ℝ :=
  gfDiffVec Cov η₀ D₀ t ⬝ᵥ gfDiffVec Cov η₀ D₀ t

theorem gfGenLossVec_def {dIn : ℕ}
    (Cov : Matrix (Fin dIn) (Fin dIn) ℝ) (η₀ : ℝ) (D₀ : Fin dIn → ℝ) (t : ℝ) :
    gfGenLossVec Cov η₀ D₀ t = gfDiffVec Cov η₀ D₀ t ⬝ᵥ gfDiffVec Cov η₀ D₀ t := by
  unfold gfGenLossVec
  rfl

/-- Helper lemma `exp(a • A) * exp(a • A) = exp((2 * a) • A)`. -/
theorem exp_smul_mul_exp_smul {dIn : ℕ} (A : Matrix (Fin dIn) (Fin dIn) ℝ) (a : ℝ) :
    NormedSpace.exp (a • A) * NormedSpace.exp (a • A) = NormedSpace.exp ((2 * a) • A) := by
  have h1 := NormedSpace.exp_add_of_commute (Commute.refl (a • A))
  rw [← two_smul ℝ (a • A), smul_smul] at h1
  exact h1.symm

/-- Closed-form expression `L_tr(t) = D₀ᵀ exp(-4 η₀ t Cov) Cov D₀` for symmetric `Cov`. -/
theorem gfTrainLossVec_eq_quadForm {dIn : ℕ}
    {Cov : Matrix (Fin dIn) (Fin dIn) ℝ} (hCov : Covᵀ = Cov)
    (η₀ : ℝ) (D₀ : Fin dIn → ℝ) (t : ℝ) :
    gfTrainLossVec Cov η₀ D₀ t =
      D₀ ⬝ᵥ (NormedSpace.exp ((-4 * η₀ * t) • Cov) * Cov).mulVec D₀ := by
  have hexpT : (NormedSpace.exp ((-2 * η₀ * t) • Cov))ᵀ =
      NormedSpace.exp ((-2 * η₀ * t) • Cov) := by
    rw [← Matrix.exp_transpose, transpose_smul, hCov]
  have hadd : NormedSpace.exp ((-2 * η₀ * t) • Cov) * NormedSpace.exp ((-2 * η₀ * t) • Cov) =
      NormedSpace.exp ((-4 * η₀ * t) • Cov) := by
    rw [exp_smul_mul_exp_smul]
    congr 2
    ring
  have hcomm : NormedSpace.exp ((-2 * η₀ * t) • Cov) *
      (Cov * NormedSpace.exp ((-2 * η₀ * t) • Cov)) =
      NormedSpace.exp ((-4 * η₀ * t) • Cov) * Cov := by
    calc NormedSpace.exp ((-2 * η₀ * t) • Cov) * (Cov * NormedSpace.exp ((-2 * η₀ * t) • Cov))
        = (NormedSpace.exp ((-2 * η₀ * t) • Cov) * Cov) *
            NormedSpace.exp ((-2 * η₀ * t) • Cov) := (Matrix.mul_assoc _ _ _).symm
      _ = (Cov * NormedSpace.exp ((-2 * η₀ * t) • Cov)) *
            NormedSpace.exp ((-2 * η₀ * t) • Cov) := by rw [exp_smul_mul_comm]
      _ = Cov * (NormedSpace.exp ((-2 * η₀ * t) • Cov) *
            NormedSpace.exp ((-2 * η₀ * t) • Cov)) := Matrix.mul_assoc _ _ _
      _ = Cov * NormedSpace.exp ((-4 * η₀ * t) • Cov) := by rw [hadd]
      _ = NormedSpace.exp ((-4 * η₀ * t) • Cov) * Cov := (exp_smul_mul_comm Cov _).symm
  calc gfTrainLossVec Cov η₀ D₀ t
      = (NormedSpace.exp ((-2 * η₀ * t) • Cov) *ᵥ D₀) ⬝ᵥ
          (Cov *ᵥ (NormedSpace.exp ((-2 * η₀ * t) • Cov) *ᵥ D₀)) := rfl
    _ = (D₀ ᵥ* (NormedSpace.exp ((-2 * η₀ * t) • Cov))ᵀ) ⬝ᵥ
          (Cov *ᵥ (NormedSpace.exp ((-2 * η₀ * t) • Cov) *ᵥ D₀)) := by
        rw [Matrix.vecMul_transpose]
    _ = D₀ ⬝ᵥ ((NormedSpace.exp ((-2 * η₀ * t) • Cov))ᵀ *ᵥ
          (Cov *ᵥ (NormedSpace.exp ((-2 * η₀ * t) • Cov) *ᵥ D₀))) :=
        (Matrix.dotProduct_mulVec D₀ _ _).symm
    _ = D₀ ⬝ᵥ ((NormedSpace.exp ((-4 * η₀ * t) • Cov) * Cov) *ᵥ D₀) := by
        rw [hexpT, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc, hcomm]

/-- Closed-form expression `L_gen(t) = D₀ᵀ exp(-4 η₀ t Cov) D₀` for symmetric `Cov`. -/
theorem gfGenLossVec_eq_quadForm {dIn : ℕ}
    {Cov : Matrix (Fin dIn) (Fin dIn) ℝ} (hCov : Covᵀ = Cov)
    (η₀ : ℝ) (D₀ : Fin dIn → ℝ) (t : ℝ) :
    gfGenLossVec Cov η₀ D₀ t =
      D₀ ⬝ᵥ (NormedSpace.exp ((-4 * η₀ * t) • Cov)).mulVec D₀ := by
  have hexpT : (NormedSpace.exp ((-2 * η₀ * t) • Cov))ᵀ =
      NormedSpace.exp ((-2 * η₀ * t) • Cov) := by
    rw [← Matrix.exp_transpose, transpose_smul, hCov]
  have hadd : NormedSpace.exp ((-2 * η₀ * t) • Cov) * NormedSpace.exp ((-2 * η₀ * t) • Cov) =
      NormedSpace.exp ((-4 * η₀ * t) • Cov) := by
    rw [exp_smul_mul_exp_smul]
    congr 2
    ring
  calc gfGenLossVec Cov η₀ D₀ t
      = (NormedSpace.exp ((-2 * η₀ * t) • Cov) *ᵥ D₀) ⬝ᵥ
          (NormedSpace.exp ((-2 * η₀ * t) • Cov) *ᵥ D₀) := rfl
    _ = (D₀ ᵥ* (NormedSpace.exp ((-2 * η₀ * t) • Cov))ᵀ) ⬝ᵥ
          (NormedSpace.exp ((-2 * η₀ * t) • Cov) *ᵥ D₀) := by
        rw [Matrix.vecMul_transpose]
    _ = D₀ ⬝ᵥ ((NormedSpace.exp ((-2 * η₀ * t) • Cov))ᵀ *ᵥ
          (NormedSpace.exp ((-2 * η₀ * t) • Cov) *ᵥ D₀)) :=
        (Matrix.dotProduct_mulVec D₀ _ _).symm
    _ = D₀ ⬝ᵥ ((NormedSpace.exp ((-4 * η₀ * t) • Cov)) *ᵥ D₀) := by
        rw [hexpT, Matrix.mulVec_mulVec, hadd]

private lemma hasDerivAt_finset_sum_real {ι : Type*} (s : Finset ι) {f : ι → ℝ → ℝ}
    {f' : ι → ℝ} {t : ℝ} (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) t) :
    HasDerivAt (fun x ↦ ∑ i ∈ s, f i x) (∑ i ∈ s, f' i) t := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const t (0 : ℝ)
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert.mpr (Or.inl rfl))).add
      (ih fun x hx ↦ hf x (Finset.mem_insert.mpr (Or.inr hx)))

/-- Differential relation `d L_gen / dt = -4 η₀ L_tr(t)` linking the generalization and
training loss trajectories for symmetric `Cov`. -/
theorem hasDerivAt_gfGenLossVec {dIn : ℕ}
    {Cov : Matrix (Fin dIn) (Fin dIn) ℝ} (hCov : Covᵀ = Cov)
    (η₀ : ℝ) (D₀ : Fin dIn → ℝ) (t : ℝ) :
    HasDerivAt (gfGenLossVec Cov η₀ D₀) (-4 * η₀ * gfTrainLossVec Cov η₀ D₀ t) t := by
  have heq : gfGenLossVec Cov η₀ D₀ =
      fun s ↦ D₀ ⬝ᵥ (NormedSpace.exp ((-4 * η₀ * s) • Cov)).mulVec D₀ := by
    ext s
    exact gfGenLossVec_eq_quadForm hCov η₀ D₀ s
  rw [heq, gfTrainLossVec_eq_quadForm hCov]
  have hexp := hasDerivAt_exp_smul_mul Cov (-4 * η₀) t
  let f : Matrix (Fin dIn) (Fin dIn) ℝ →ₗ[ℝ] (Fin dIn → ℝ) :=
    { toFun := fun M ↦ M.mulVec D₀
      map_add' := fun M N ↦ Matrix.add_mulVec M N D₀
      map_smul' := fun c M ↦ Matrix.smul_mulVec c M D₀ }
  have hmv := f.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hexp
  have hdot : HasDerivAt (fun s : ℝ ↦ D₀ ⬝ᵥ (NormedSpace.exp ((-4 * η₀ * s) • Cov)).mulVec D₀)
      (D₀ ⬝ᵥ ((-4 * η₀) • (NormedSpace.exp ((-4 * η₀ * t) • Cov) * Cov)).mulVec D₀) t := by
    refine hasDerivAt_finset_sum_real Finset.univ fun i _ ↦ ?_
    let p : (Fin dIn → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
    have hi : HasDerivAt (fun s : ℝ ↦ (NormedSpace.exp ((-4 * η₀ * s) • Cov)).mulVec D₀ i)
        (((-4 * η₀) • (NormedSpace.exp ((-4 * η₀ * t) • Cov) * Cov)).mulVec D₀ i) t :=
      p.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hmv
    simpa [f, p, mul_comm] using hi.const_mul (D₀ i)
  have hsimp : D₀ ⬝ᵥ ((-4 * η₀) • (NormedSpace.exp ((-4 * η₀ * t) • Cov) * Cov)).mulVec D₀ =
      -4 * η₀ * (D₀ ⬝ᵥ (NormedSpace.exp ((-4 * η₀ * t) • Cov) * Cov).mulVec D₀) := by
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
  rwa [hsimp] at hdot

/-- Training loss along gradient flow is nonnegative whenever `Cov` is positive semidefinite. -/
theorem gfTrainLossVec_nonneg {dIn : ℕ}
    {Cov : Matrix (Fin dIn) (Fin dIn) ℝ} (hCov : Cov.PosSemidef)
    (η₀ : ℝ) (D₀ : Fin dIn → ℝ) (t : ℝ) :
    0 ≤ gfTrainLossVec Cov η₀ D₀ t := by
  simpa [gfTrainLossVec_def, star_trivial] using
    hCov.dotProduct_mulVec_nonneg (gfDiffVec Cov η₀ D₀ t)

/-- Generalization loss is monotonically non-increasing along gradient flow for `η₀ ≥ 0` and
positive semidefinite `Cov`. -/
theorem antitone_gfGenLossVec {dIn : ℕ}
    {Cov : Matrix (Fin dIn) (Fin dIn) ℝ} (hCov : Cov.PosSemidef) {η₀ : ℝ} (hη : 0 ≤ η₀)
    (D₀ : Fin dIn → ℝ) :
    Antitone (gfGenLossVec Cov η₀ D₀) := by
  have hSymm : Covᵀ = Cov := by
    ext i j
    have := congrFun (congrFun hCov.isHermitian i) j
    simpa [conjTranspose_apply] using this
  refine antitone_of_deriv_nonpos
    (fun t ↦ (hasDerivAt_gfGenLossVec hSymm η₀ D₀ t).differentiableAt) fun t ↦ ?_
  rw [(hasDerivAt_gfGenLossVec hSymm η₀ D₀ t).deriv]
  have hnonneg := gfTrainLossVec_nonneg hCov η₀ D₀ t
  nlinarith

/-- Spectral decomposition of `L_tr(t)` and `L_gen(t)` in an orthogonal eigenbasis
`Cov = U * diagonal ν * Uᵀ` with `Uᵀ * U = 1`. -/
theorem spectral_gfLosses {dIn : ℕ}
    {Cov U : Matrix (Fin dIn) (Fin dIn) ℝ} {ν : Fin dIn → ℝ}
    (hU : Uᵀ * U = 1) (hdiag : Cov = U * Matrix.diagonal ν * Uᵀ)
    (η₀ : ℝ) (D₀ : Fin dIn → ℝ) (t : ℝ) :
    gfTrainLossVec Cov η₀ D₀ t =
        ∑ i : Fin dIn, (Uᵀ.mulVec D₀ i) ^ 2 * ν i * Real.exp (-4 * η₀ * ν i * t) ∧
      gfGenLossVec Cov η₀ D₀ t =
        ∑ i : Fin dIn, (Uᵀ.mulVec D₀ i) ^ 2 * Real.exp (-4 * η₀ * ν i * t) := by
  have hCov : Covᵀ = Cov := by
    rw [hdiag, Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      Matrix.diagonal_transpose, Matrix.mul_assoc]
  have hUU : U * Uᵀ = 1 := mul_eq_one_comm.mp hU
  have hunit : IsUnit U := ⟨⟨U, Uᵀ, hUU, hU⟩, rfl⟩
  have hUinv : U⁻¹ = Uᵀ := Matrix.inv_eq_left_inv hU
  have hcomm : (-4 * η₀ * t) • Cov = U * Matrix.diagonal (fun i ↦ -4 * η₀ * ν i * t) * U⁻¹ := by
    rw [hUinv, hdiag]
    ext i j
    simp only [Matrix.smul_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.transpose_apply,
      smul_eq_mul]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp_rw [← mul_assoc (-4 * η₀ * t), Finset.mul_sum]
    congr 1
    refine Finset.sum_congr (M := ℝ) rfl fun l _ ↦ ?_
    split_ifs with hkl
    · subst hkl; ring
    · simp
  have hdiag_exp : NormedSpace.exp (Matrix.diagonal (fun i : Fin dIn ↦ -4 * η₀ * ν i * t)) =
      Matrix.diagonal (fun i ↦ Real.exp (-4 * η₀ * ν i * t)) := by
    rw [Matrix.exp_diagonal]
    congr 1
    ext i
    have h1 := (Pi.hasSum.mp (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ)
      (fun k : Fin dIn ↦ -4 * η₀ * ν k * t)) i).tsum_eq
    have h2 := (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℝ) (-4 * η₀ * ν i * t)).tsum_eq
    simp only [Pi.smul_apply, Pi.pow_apply] at h1
    rw [← h1, h2]
    exact congrFun Real.exp_eq_exp_ℝ.symm (-4 * η₀ * ν i * t)
  have hexp : NormedSpace.exp ((-4 * η₀ * t) • Cov) =
      U * Matrix.diagonal (fun i ↦ Real.exp (-4 * η₀ * ν i * t)) * Uᵀ := by
    rw [hcomm, Matrix.exp_conj _ _ hunit, hdiag_exp, hUinv]
  have hvec : D₀ ᵥ* U = Uᵀ *ᵥ D₀ := by
    ext i
    simp [vecMul, mulVec, dotProduct, mul_comm]
  constructor
  · rw [gfTrainLossVec_eq_quadForm hCov, hexp, hdiag]
    have hprod : U * Matrix.diagonal (fun i ↦ Real.exp (-4 * η₀ * ν i * t)) * Uᵀ *
        (U * Matrix.diagonal ν * Uᵀ) =
        U * Matrix.diagonal (fun i ↦ ν i * Real.exp (-4 * η₀ * ν i * t)) * Uᵀ := by
      calc U * Matrix.diagonal (fun i ↦ Real.exp (-4 * η₀ * ν i * t)) * Uᵀ *
            (U * Matrix.diagonal ν * Uᵀ)
          = U * (Matrix.diagonal (fun i ↦ Real.exp (-4 * η₀ * ν i * t)) * (Uᵀ * U) *
              Matrix.diagonal ν) * Uᵀ := by simp only [Matrix.mul_assoc]
        _ = U * (Matrix.diagonal (fun i ↦ Real.exp (-4 * η₀ * ν i * t)) *
              Matrix.diagonal ν) * Uᵀ := by rw [hU, Matrix.mul_one]
        _ = U * Matrix.diagonal (fun i ↦ ν i * Real.exp (-4 * η₀ * ν i * t)) * Uᵀ := by
          rw [Matrix.diagonal_mul_diagonal]
          have hfn : (fun i : Fin dIn ↦ Real.exp (-4 * η₀ * ν i * t) * ν i) =
              fun i ↦ ν i * Real.exp (-4 * η₀ * ν i * t) := by
            ext i
            ring
          rw [hfn]
    rw [hprod, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, hvec]
    simp only [dotProduct, mulVec_diagonal, sq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  · rw [gfGenLossVec_eq_quadForm hCov, hexp, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
      ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, hvec]
    simp only [dotProduct, mulVec_diagonal, sq]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring

/-- Under equalized eigenmode projections `(Uᵀ D₀)_i² = 1 / dIn`, the spectral gradient-flow
losses reduce to the empirical eigenvalue averages
`(1 / dIn) ∑ i, exp(-4 η₀ ν_i t) ν_i` and `(1 / dIn) ∑ i, exp(-4 η₀ ν_i t)`. -/
theorem spectral_gfLosses_isotropic {dIn : ℕ}
    {Cov U : Matrix (Fin dIn) (Fin dIn) ℝ} {ν : Fin dIn → ℝ}
    (hU : Uᵀ * U = 1) (hdiag : Cov = U * Matrix.diagonal ν * Uᵀ)
    (η₀ : ℝ) {D₀ : Fin dIn → ℝ}
    (hiso : ∀ i : Fin dIn, (Uᵀ.mulVec D₀ i) ^ 2 = (dIn : ℝ)⁻¹) (t : ℝ) :
    gfTrainLossVec Cov η₀ D₀ t =
        (dIn : ℝ)⁻¹ * ∑ i : Fin dIn, Real.exp (-4 * η₀ * ν i * t) * ν i ∧
      gfGenLossVec Cov η₀ D₀ t =
        (dIn : ℝ)⁻¹ * ∑ i : Fin dIn, Real.exp (-4 * η₀ * ν i * t) := by
  obtain ⟨htr, hgen⟩ := spectral_gfLosses hU hdiag η₀ D₀ t
  simp_rw [hiso] at htr hgen
  refine ⟨?_, ?_⟩
  · rw [htr, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ by ring
  · rw [hgen, Finset.mul_sum]

end ScalarGradientFlow

end Papers.arxiv_2310_16441
