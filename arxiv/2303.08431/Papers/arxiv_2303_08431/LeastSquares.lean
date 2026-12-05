module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinbin Han, Meisam Razaviyayn, Renyuan Xu,
   "Policy Gradient Converges to the Globally Optimal Policy for Nearly Linear-Quadratic
   Regulators", arXiv:2303.08431 (v1), https://arxiv.org/abs/2303.08431. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.HighDimensional.SubgaussianCovariance
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2303_08431.Defs

import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Least-Squares Parameter Estimation and Exploration Sampling Model

This file formalizes the model-free least-squares dynamics estimation procedure, deterministic
exact recovery of `(A, B, C)` and `K^{lin}` under design-matrix invertibility, and the
Gaussian-Dirac exploration control law and i.i.d. sampling model from `arXiv:2303.08431v1`.

## Main declarations

* `Papers.arxiv_2303_08431.regIdxEquiv`, `regFeature`, `oneStepState`, `trueTheta`, `thetaA`,
  `thetaB`, `thetaC`, `designMat`, `respMat`, `olsObj`, `olsTheta`, `olsA`, `olsB`, `olsC`,
  `olsDareP`, `olsLinK1`, `olsLinK2`, `olsLinK`, `olsTheta_eq_of_isUnit`,
  `ols_exact_recovery_of_isUnit`, `ols_unique_minimizer_of_isUnit`: deterministic least-squares
  formulation and exact parameter recovery.
* `Papers.arxiv_2303_08431.alg2ControlLaw`, `isSubgaussianTailVec_alg2ControlLaw`,
  `measureReal_inner_pos_alg2ControlLaw`, `IsAlg2Sample`, `alg2SampleMeasure`,
  `isAlg2Sample_alg2SampleMeasure`: Gaussian-Dirac exploration control law and sampling model.

## Source correspondence

* `arxiv.tex`, Sections 3 and 4.1.
-/

public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ENNReal InnerProductSpace Matrix Matrix.Norms.Frobenius NNReal

namespace Papers.arxiv_2303_08431

/-! ### 1. Least-Squares Parameter Estimation and Deterministic Recovery -/

section LeastSquaresAlgebra

variable {N n p d : ℕ}

/-- Index equivalence `(Fin n ⊕ Fin p) ⊕ Fin d ≃ Fin (n + p + d)` for regression blocks. -/
def regIdxEquiv (n p d : ℕ) : (Fin n ⊕ Fin p) ⊕ Fin d ≃ Fin (n + p + d) :=
  (finSumFinEquiv.sumCongr (Equiv.refl (Fin d))).trans finSumFinEquiv

theorem regIdxEquiv_def (n p d : ℕ) :
    regIdxEquiv n p d = (finSumFinEquiv.sumCongr (Equiv.refl (Fin d))).trans finSumFinEquiv := by
  rfl

/-- Augmented covariate vector `φ_reg(x, u) = [xᵀ, uᵀ, φ(x)ᵀ]ᵀ ∈ ℝ^{n + p + d}`. -/
def regFeature (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin p)) :
    EuclideanSpace ℝ (Fin (n + p + d)) :=
  WithLp.toLp 2 (Sum.elim (Sum.elim x.ofLp u.ofLp) (φ x).ofLp ∘ (regIdxEquiv n p d).symm)

theorem regFeature_def (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin p)) :
    regFeature φ x u =
      WithLp.toLp 2 (Sum.elim (Sum.elim x.ofLp u.ofLp) (φ x).ofLp ∘ (regIdxEquiv n p d).symm) := by
  rfl

@[simp] theorem regFeature_state (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin p)) (i : Fin n) :
    regFeature φ x u (regIdxEquiv n p d (Sum.inl (Sum.inl i))) = x i := by simp [regFeature]

@[simp] theorem regFeature_control (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin p)) (j : Fin p) :
    regFeature φ x u (regIdxEquiv n p d (Sum.inl (Sum.inr j))) = u j := by simp [regFeature]

@[simp] theorem regFeature_feat (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin p)) (l : Fin d) :
    regFeature φ x u (regIdxEquiv n p d (Sum.inr l)) = φ x l := by simp [regFeature]

/-- Squared Euclidean norm decomposition `‖regFeature φ x u‖^2 = ‖psi φ x‖^2 + ‖u‖^2`. -/
theorem norm_regFeature_sq (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin p)) :
    ‖regFeature φ x u‖ ^ 2 = ‖psi φ x‖ ^ 2 + ‖u‖ ^ 2 := by
  rw [norm_psi_sq]; simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
  rw [← (regIdxEquiv n p d).sum_comp]
  simp only [Fintype.sum_sum_type, regFeature_state, regFeature_control, regFeature_feat]; ring

/-- Open-loop one-step dynamics `x₁ = A x₀ + B u₀ + C φ(x₀)`. -/
def oneStepState (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p)) : EuclideanSpace ℝ (Fin n) :=
  A.toEuclideanLin x₀ + B.toEuclideanLin u₀ + C.toEuclideanLin (φ x₀)

theorem oneStepState_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p)) :
    oneStepState A B C φ x₀ u₀ =
      A.toEuclideanLin x₀ + B.toEuclideanLin u₀ + C.toEuclideanLin (φ x₀) := by rfl

/-- True stacked dynamics parameter matrix `Θ = [A, B, C]ᵀ ∈ ℝ^{(n + p + d) × n}`. -/
def trueTheta (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) : Matrix (Fin (n + p + d)) (Fin n) ℝ :=
  Matrix.of fun k r ↦ match (regIdxEquiv n p d).symm k with
    | Sum.inl (Sum.inl i) => A r i | Sum.inl (Sum.inr j) => B r j | Sum.inr l => C r l

theorem trueTheta_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) :
    trueTheta A B C = Matrix.of fun k r ↦ match (regIdxEquiv n p d).symm k with
      | Sum.inl (Sum.inl i) => A r i | Sum.inl (Sum.inr j) => B r j | Sum.inr l => C r l := by rfl

@[simp] theorem trueTheta_state (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (i r : Fin n) :
    trueTheta A B C (regIdxEquiv n p d (Sum.inl (Sum.inl i))) r = A r i := by simp [trueTheta]

@[simp] theorem trueTheta_control (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (j : Fin p) (r : Fin n) :
    trueTheta A B C (regIdxEquiv n p d (Sum.inl (Sum.inr j))) r = B r j := by simp [trueTheta]

@[simp] theorem trueTheta_feat (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (l : Fin d) (r : Fin n) :
    trueTheta A B C (regIdxEquiv n p d (Sum.inr l)) r = C r l := by simp [trueTheta]

/-- Linear regression identity `Θᵀ φ_reg(x₀, u₀) = A x₀ + B u₀ + C φ(x₀)`. -/
theorem trueTheta_transpose_toEuclideanLin_regFeature (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (x₀ : EuclideanSpace ℝ (Fin n)) (u₀ : EuclideanSpace ℝ (Fin p)) :
    (trueTheta A B C)ᵀ.toEuclideanLin (regFeature φ x₀ u₀) = oneStepState A B C φ x₀ u₀ := by
  ext r; simp only [oneStepState_def, Matrix.toLpLin_apply, PiLp.add_apply, Matrix.mulVec,
    dotProduct, Matrix.transpose_apply, ← (regIdxEquiv n p d).sum_comp, Fintype.sum_sum_type,
    trueTheta_state, trueTheta_control, trueTheta_feat, regFeature_state, regFeature_control,
    regFeature_feat]

/-- State dynamics block `Â ∈ ℝ^{n × n}` extracted from `Θ`. -/
def thetaA (Θ : Matrix (Fin (n + p + d)) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r i ↦ Θ (regIdxEquiv n p d (Sum.inl (Sum.inl i))) r

/-- Control input block `B̂ ∈ ℝ^{n × p}` extracted from `Θ`. -/
def thetaB (Θ : Matrix (Fin (n + p + d)) (Fin n) ℝ) : Matrix (Fin n) (Fin p) ℝ :=
  Matrix.of fun r j ↦ Θ (regIdxEquiv n p d (Sum.inl (Sum.inr j))) r

/-- Nonlinear feature block `Ĉ ∈ ℝ^{n × d}` extracted from `Θ`. -/
def thetaC (Θ : Matrix (Fin (n + p + d)) (Fin n) ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun r l ↦ Θ (regIdxEquiv n p d (Sum.inr l)) r

theorem thetaA_def (Θ : Matrix (Fin (n + p + d)) (Fin n) ℝ) :
    thetaA Θ = Matrix.of fun r i ↦ Θ (regIdxEquiv n p d (Sum.inl (Sum.inl i))) r := by rfl

theorem thetaB_def (Θ : Matrix (Fin (n + p + d)) (Fin n) ℝ) :
    thetaB Θ = Matrix.of fun r j ↦ Θ (regIdxEquiv n p d (Sum.inl (Sum.inr j))) r := by rfl

theorem thetaC_def (Θ : Matrix (Fin (n + p + d)) (Fin n) ℝ) :
    thetaC Θ = Matrix.of fun r l ↦ Θ (regIdxEquiv n p d (Sum.inr l)) r := by rfl

@[simp] theorem thetaA_trueTheta (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) : thetaA (trueTheta A B C) = A := by ext r i; simp [thetaA]

@[simp] theorem thetaB_trueTheta (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) : thetaB (trueTheta A B C) = B := by ext r j; simp [thetaB]

@[simp] theorem thetaC_trueTheta (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) : thetaC (trueTheta A B C) = C := by ext r l; simp [thetaC]

@[simp] theorem trueTheta_theta_blocks (Θ : Matrix (Fin (n + p + d)) (Fin n) ℝ) :
    trueTheta (thetaA Θ) (thetaB Θ) (thetaC Θ) = Θ := by
  ext k r; obtain ⟨s, rfl⟩ := (regIdxEquiv n p d).surjective k
  rcases s with (i | j) | l <;> simp [thetaA, thetaB, thetaC]

/-- Sample design matrix `Φ_N ∈ ℝ^{N × (n + p + d)}` with rows `regFeature φ (x₀ i) (u₀ i)`. -/
def designMat (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (x₀ : Fin N → EuclideanSpace ℝ (Fin n)) (u₀ : Fin N → EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin N) (Fin (n + p + d)) ℝ := Matrix.of fun i k ↦ regFeature φ (x₀ i) (u₀ i) k

theorem designMat_def (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (x₀ : Fin N → EuclideanSpace ℝ (Fin n)) (u₀ : Fin N → EuclideanSpace ℝ (Fin p)) :
    designMat φ x₀ u₀ = Matrix.of fun i k ↦ regFeature φ (x₀ i) (u₀ i) k := by rfl

@[simp] theorem designMat_apply (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (x₀ : Fin N → EuclideanSpace ℝ (Fin n)) (u₀ : Fin N → EuclideanSpace ℝ (Fin p))
    (i : Fin N) (k : Fin (n + p + d)) : designMat φ x₀ u₀ i k = regFeature φ (x₀ i) (u₀ i) k := by
  rfl

/-- Sample response matrix `X_N ∈ ℝ^{N × n}` generated by `(A, B, C)` from `(x₀, u₀)`. -/
def respMat (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (x₀ : Fin N → EuclideanSpace ℝ (Fin n)) (u₀ : Fin N → EuclideanSpace ℝ (Fin p)) :
    Matrix (Fin N) (Fin n) ℝ := Matrix.of fun i r ↦ oneStepState A B C φ (x₀ i) (u₀ i) r

theorem respMat_def (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (x₀ : Fin N → EuclideanSpace ℝ (Fin n)) (u₀ : Fin N → EuclideanSpace ℝ (Fin p)) :
    respMat A B C φ x₀ u₀ = Matrix.of fun i r ↦ oneStepState A B C φ (x₀ i) (u₀ i) r := by rfl

@[simp] theorem respMat_apply (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (x₀ : Fin N → EuclideanSpace ℝ (Fin n)) (u₀ : Fin N → EuclideanSpace ℝ (Fin p))
    (i : Fin N) (r : Fin n) : respMat A B C φ x₀ u₀ i r = oneStepState A B C φ (x₀ i) (u₀ i) r := by
  rfl

/-- Exact matrix linear model identity `X_N = Φ_N Θ`. -/
theorem respMat_eq_designMat_mul_trueTheta (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (x₀ : Fin N → EuclideanSpace ℝ (Fin n)) (u₀ : Fin N → EuclideanSpace ℝ (Fin p)) :
    respMat A B C φ x₀ u₀ = designMat φ x₀ u₀ * trueTheta A B C := by
  ext i r; rw [respMat_apply, ← trueTheta_transpose_toEuclideanLin_regFeature]
  simp only [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Matrix.mul_apply, designMat_apply]
  exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

/-- Empirical least-squares objective
`(1 / 2) ∑ i, ‖Ã x₀^{(i)} + B̃ u₀^{(i)} + C̃ φ(x₀^{(i)}) - x₁^{(i)}‖^2`. -/
def olsObj (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (x₀ : Fin N → EuclideanSpace ℝ (Fin n)) (u₀ : Fin N → EuclideanSpace ℝ (Fin p))
    (x₁ : Fin N → EuclideanSpace ℝ (Fin n)) (A_tilde : Matrix (Fin n) (Fin n) ℝ)
    (B_tilde : Matrix (Fin n) (Fin p) ℝ) (C_tilde : Matrix (Fin n) (Fin d) ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ i : Fin N, ‖oneStepState A_tilde B_tilde C_tilde φ (x₀ i) (u₀ i) - x₁ i‖ ^ 2

theorem olsObj_def (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (x₀ : Fin N → EuclideanSpace ℝ (Fin n)) (u₀ : Fin N → EuclideanSpace ℝ (Fin p))
    (x₁ : Fin N → EuclideanSpace ℝ (Fin n)) (A_tilde : Matrix (Fin n) (Fin n) ℝ)
    (B_tilde : Matrix (Fin n) (Fin p) ℝ) (C_tilde : Matrix (Fin n) (Fin d) ℝ) :
    olsObj φ x₀ u₀ x₁ A_tilde B_tilde C_tilde =
      (1 / 2 : ℝ) *
        ∑ i : Fin N, ‖oneStepState A_tilde B_tilde C_tilde φ (x₀ i) (u₀ i) - x₁ i‖ ^ 2 := by rfl

/-- Matrix Frobenius norm representation of the empirical least-squares objective. -/
theorem olsObj_eq_half_frobenius_norm_sq (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (x₀ : Fin N → EuclideanSpace ℝ (Fin n)) (u₀ : Fin N → EuclideanSpace ℝ (Fin p))
    (x₁ : Fin N → EuclideanSpace ℝ (Fin n)) (A_tilde : Matrix (Fin n) (Fin n) ℝ)
    (B_tilde : Matrix (Fin n) (Fin p) ℝ) (C_tilde : Matrix (Fin n) (Fin d) ℝ) :
    olsObj φ x₀ u₀ x₁ A_tilde B_tilde C_tilde =
      (1 / 2 : ℝ) * ‖designMat φ x₀ u₀ * trueTheta A_tilde B_tilde C_tilde -
        Matrix.of fun i r ↦ x₁ i r‖ ^ 2 := by
  rw [olsObj_def, ← respMat_eq_designMat_mul_trueTheta]
  simp_rw [EuclideanSpace.norm_sq_eq]
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
  simp only [Real.norm_eq_abs, PiLp.sub_apply, Matrix.sub_apply, respMat_apply,
    Matrix.of_apply, sq, abs_mul_abs_self]

/-- Ordinary least-squares estimator `Θ̂ = (Φ_Nᵀ Φ_N)⁻¹ Φ_Nᵀ X_N`. -/
def olsTheta {k : ℕ} (Φ_N : Matrix (Fin N) (Fin k) ℝ) (X_N : Matrix (Fin N) (Fin n) ℝ) :
    Matrix (Fin k) (Fin n) ℝ := (Φ_Nᵀ * Φ_N)⁻¹ * Φ_Nᵀ * X_N

theorem olsTheta_def {k : ℕ} (Φ_N : Matrix (Fin N) (Fin k) ℝ) (X_N : Matrix (Fin N) (Fin n) ℝ) :
    olsTheta Φ_N X_N = (Φ_Nᵀ * Φ_N)⁻¹ * Φ_Nᵀ * X_N := by rfl

/-- Least-squares estimate `Â` of the linear state matrix `A`. -/
def olsA (Φ_N : Matrix (Fin N) (Fin (n + p + d)) ℝ) (X_N : Matrix (Fin N) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ := thetaA (olsTheta Φ_N X_N)

/-- Least-squares estimate `B̂` of the control matrix `B`. -/
def olsB (Φ_N : Matrix (Fin N) (Fin (n + p + d)) ℝ) (X_N : Matrix (Fin N) (Fin n) ℝ) :
    Matrix (Fin n) (Fin p) ℝ := thetaB (olsTheta Φ_N X_N)

/-- Least-squares estimate `Ĉ` of the nonlinear feature matrix `C`. -/
def olsC (Φ_N : Matrix (Fin N) (Fin (n + p + d)) ℝ) (X_N : Matrix (Fin N) (Fin n) ℝ) :
    Matrix (Fin n) (Fin d) ℝ := thetaC (olsTheta Φ_N X_N)

theorem olsA_def (Φ_N : Matrix (Fin N) (Fin (n + p + d)) ℝ) (X_N : Matrix (Fin N) (Fin n) ℝ) :
    olsA Φ_N X_N = thetaA (olsTheta Φ_N X_N) := by rfl

theorem olsB_def (Φ_N : Matrix (Fin N) (Fin (n + p + d)) ℝ) (X_N : Matrix (Fin N) (Fin n) ℝ) :
    olsB Φ_N X_N = thetaB (olsTheta Φ_N X_N) := by rfl

theorem olsC_def (Φ_N : Matrix (Fin N) (Fin (n + p + d)) ℝ) (X_N : Matrix (Fin N) (Fin n) ℝ) :
    olsC Φ_N X_N = thetaC (olsTheta Φ_N X_N) := by rfl

/-- Plug-in stabilizing DARE solution `P̂` formed from `(Â, B̂, Q, R)`. -/
def olsDareP (Φ_N : Matrix (Fin N) (Fin (n + p + d)) ℝ) (X_N : Matrix (Fin N) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  dareP (olsA Φ_N X_N) (olsB Φ_N X_N) Q R

/-- Plug-in linear feedback gain `K̂₁^{lin} = (R + B̂ᵀ P̂ B̂)⁻¹ B̂ᵀ P̂ Â`. -/
def olsLinK1 (Φ_N : Matrix (Fin N) (Fin (n + p + d)) ℝ) (X_N : Matrix (Fin N) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin n) ℝ :=
  linK1 (olsA Φ_N X_N) (olsB Φ_N X_N) Q R

/-- Plug-in nonlinear-feature gain `K̂₂^{lin} = (R + B̂ᵀ P̂ B̂)⁻¹ B̂ᵀ P̂ Ĉ`. -/
def olsLinK2 (Φ_N : Matrix (Fin N) (Fin (n + p + d)) ℝ) (X_N : Matrix (Fin N) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin d) ℝ :=
  linK2 (olsA Φ_N X_N) (olsB Φ_N X_N) (olsC Φ_N X_N) Q R

/-- Plug-in combined LQR initializer `K̂^{lin} = (K̂₁^{lin}, K̂₂^{lin})`. -/
def olsLinK (Φ_N : Matrix (Fin N) (Fin (n + p + d)) ℝ) (X_N : Matrix (Fin N) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ) :
    Matrix (Fin p) (Fin n ⊕ Fin d) ℝ := linK (olsA Φ_N X_N) (olsB Φ_N X_N) (olsC Φ_N X_N) Q R

theorem olsDareP_def (Φ_N : Matrix (Fin N) (Fin (n + p + d)) ℝ) (X_N : Matrix (Fin N) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ) :
    olsDareP Φ_N X_N Q R = dareP (olsA Φ_N X_N) (olsB Φ_N X_N) Q R := by rfl

theorem olsLinK1_def (Φ_N : Matrix (Fin N) (Fin (n + p + d)) ℝ) (X_N : Matrix (Fin N) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ) :
    olsLinK1 Φ_N X_N Q R = linK1 (olsA Φ_N X_N) (olsB Φ_N X_N) Q R := by rfl

theorem olsLinK2_def (Φ_N : Matrix (Fin N) (Fin (n + p + d)) ℝ) (X_N : Matrix (Fin N) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ) :
    olsLinK2 Φ_N X_N Q R = linK2 (olsA Φ_N X_N) (olsB Φ_N X_N) (olsC Φ_N X_N) Q R := by rfl

theorem olsLinK_def (Φ_N : Matrix (Fin N) (Fin (n + p + d)) ℝ) (X_N : Matrix (Fin N) (Fin n) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ) :
    olsLinK Φ_N X_N Q R = linK (olsA Φ_N X_N) (olsB Φ_N X_N) (olsC Φ_N X_N) Q R := by rfl

/-- Deterministic exact recovery: when `Φ_Nᵀ Φ_N` is invertible, `olsTheta Φ_N (Φ_N Θ) = Θ`. -/
theorem olsTheta_eq_of_isUnit {k : ℕ} {Φ_N : Matrix (Fin N) (Fin k) ℝ}
    {Θ : Matrix (Fin k) (Fin n) ℝ} (hInv : IsUnit (Φ_Nᵀ * Φ_N)) : olsTheta Φ_N (Φ_N * Θ) = Θ := by
  have hdet : IsUnit (Φ_Nᵀ * Φ_N).det := (Matrix.isUnit_iff_isUnit_det _).mp hInv
  rw [olsTheta_def, Matrix.mul_assoc, ← Matrix.mul_assoc Φ_Nᵀ Φ_N Θ, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ hdet, Matrix.one_mul]

/-- Deterministic exact recovery of `(A, B, C)` and `K^{lin}` whenever `Φ_Nᵀ Φ_N` is invertible. -/
theorem ols_exact_recovery_of_isUnit (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (x₀ : Fin N → EuclideanSpace ℝ (Fin n)) (u₀ : Fin N → EuclideanSpace ℝ (Fin p))
    (hInv : IsUnit ((designMat φ x₀ u₀)ᵀ * designMat φ x₀ u₀)) :
    let Φ_N := designMat φ x₀ u₀
    let X_N := respMat A B C φ x₀ u₀
    olsTheta Φ_N X_N = trueTheta A B C ∧
      olsA Φ_N X_N = A ∧ olsB Φ_N X_N = B ∧ olsC Φ_N X_N = C ∧
      olsDareP Φ_N X_N Q R = dareP A B Q R ∧ olsLinK1 Φ_N X_N Q R = linK1 A B Q R ∧
      olsLinK2 Φ_N X_N Q R = linK2 A B C Q R ∧ olsLinK Φ_N X_N Q R = linK A B C Q R := by
  dsimp only
  have hΘ : olsTheta (designMat φ x₀ u₀) (respMat A B C φ x₀ u₀) = trueTheta A B C := by
    rw [respMat_eq_designMat_mul_trueTheta]; exact olsTheta_eq_of_isUnit hInv
  have hA : olsA (designMat φ x₀ u₀) (respMat A B C φ x₀ u₀) = A := by
    rw [olsA_def, hΘ, thetaA_trueTheta]
  have hB : olsB (designMat φ x₀ u₀) (respMat A B C φ x₀ u₀) = B := by
    rw [olsB_def, hΘ, thetaB_trueTheta]
  have hC : olsC (designMat φ x₀ u₀) (respMat A B C φ x₀ u₀) = C := by
    rw [olsC_def, hΘ, thetaC_trueTheta]
  exact ⟨hΘ, hA, hB, hC, by rw [olsDareP_def, hA, hB], by rw [olsLinK1_def, hA, hB],
    by rw [olsLinK2_def, hA, hB, hC], by rw [olsLinK_def, hA, hB, hC]⟩

/-- Unique global optimality of `(Â, B̂, Ĉ)` for the empirical least-squares objective whenever
`Φ_Nᵀ Φ_N` is invertible. -/
theorem ols_unique_minimizer_of_isUnit (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (x₀ : Fin N → EuclideanSpace ℝ (Fin n)) (u₀ : Fin N → EuclideanSpace ℝ (Fin p))
    (x₁ : Fin N → EuclideanSpace ℝ (Fin n))
    (hInv : IsUnit ((designMat φ x₀ u₀)ᵀ * designMat φ x₀ u₀))
    (A_tilde : Matrix (Fin n) (Fin n) ℝ) (B_tilde : Matrix (Fin n) (Fin p) ℝ)
    (C_tilde : Matrix (Fin n) (Fin d) ℝ) :
    let Φ_N := designMat φ x₀ u₀
    let X_N : Matrix (Fin N) (Fin n) ℝ := Matrix.of fun i r ↦ x₁ i r
    olsObj φ x₀ u₀ x₁ (olsA Φ_N X_N) (olsB Φ_N X_N) (olsC Φ_N X_N) ≤
      olsObj φ x₀ u₀ x₁ A_tilde B_tilde C_tilde ∧
      (olsObj φ x₀ u₀ x₁ A_tilde B_tilde C_tilde =
          olsObj φ x₀ u₀ x₁ (olsA Φ_N X_N) (olsB Φ_N X_N) (olsC Φ_N X_N) ↔
        A_tilde = olsA Φ_N X_N ∧ B_tilde = olsB Φ_N X_N ∧ C_tilde = olsC Φ_N X_N) := by
  dsimp only
  set Φ_N := designMat φ x₀ u₀
  set X_N : Matrix (Fin N) (Fin n) ℝ := Matrix.of fun i r ↦ x₁ i r
  set Θ_hat := olsTheta Φ_N X_N
  set Δ := trueTheta A_tilde B_tilde C_tilde - Θ_hat
  have hdet : IsUnit (Φ_Nᵀ * Φ_N).det := (Matrix.isUnit_iff_isUnit_det _).mp hInv
  have hblocks : trueTheta (olsA Φ_N X_N) (olsB Φ_N X_N) (olsC Φ_N X_N) = Θ_hat :=
    trueTheta_theta_blocks Θ_hat
  have hnorm_eq : (Φ_Nᵀ * Φ_N) * Θ_hat = Φ_Nᵀ * X_N := by
    rw [show Θ_hat = (Φ_Nᵀ * Φ_N)⁻¹ * Φ_Nᵀ * X_N from rfl, Matrix.mul_assoc _ _ X_N,
      ← Matrix.mul_assoc (Φ_Nᵀ * Φ_N), Matrix.mul_nonsing_inv _ hdet, Matrix.one_mul]
  have horth : ⟪Φ_N * Δ, Φ_N * Θ_hat - X_N⟫_ℝ = 0 := by
    have hzero : Φ_Nᵀ * (Φ_N * Θ_hat - X_N) = 0 := by
      rw [Matrix.mul_sub, ← Matrix.mul_assoc, hnorm_eq, sub_self]
    have hct : (Φ_N * Δ)ᴴ = Δᵀ * Φ_Nᵀ := by
      rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_mul]
    rw [Matrix.frobenius_inner_eq_trace_conjTranspose_mul, hct, Matrix.mul_assoc, hzero,
      Matrix.mul_zero, Matrix.trace_zero]
  have hpyth : ‖Φ_N * trueTheta A_tilde B_tilde C_tilde - X_N‖ ^ 2 =
      ‖Φ_N * Δ‖ ^ 2 + ‖Φ_N * Θ_hat - X_N‖ ^ 2 := by
    have hsplit : Φ_N * trueTheta A_tilde B_tilde C_tilde - X_N =
        Φ_N * Δ + (Φ_N * Θ_hat - X_N) := by simp only [Δ, Matrix.mul_sub]; abel
    rw [hsplit, norm_add_sq_real, horth]; ring
  rw [olsObj_eq_half_frobenius_norm_sq, olsObj_eq_half_frobenius_norm_sq,
    show designMat φ x₀ u₀ = Φ_N from rfl, show (Matrix.of fun i r ↦ x₁ i r) = X_N from rfl,
    hblocks, hpyth]
  refine ⟨by nlinarith [sq_nonneg ‖Φ_N * Δ‖], ⟨fun heq ↦ ?_, ?_⟩⟩
  · have hΦΔ : Φ_N * Δ = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith [sq_nonneg ‖Φ_N * Δ‖]))
    have hΔ0 : Δ = 0 := by
      have h1 : (Φ_Nᵀ * Φ_N) * Δ = 0 := by rw [Matrix.mul_assoc, hΦΔ, Matrix.mul_zero]
      simpa [← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hdet] using
        congrArg ((Φ_Nᵀ * Φ_N)⁻¹ * ·) h1
    have hΘeq : trueTheta A_tilde B_tilde C_tilde = Θ_hat := sub_eq_zero.mp hΔ0
    exact ⟨by rw [← thetaA_trueTheta A_tilde B_tilde C_tilde, hΘeq]; rfl,
      by rw [← thetaB_trueTheta A_tilde B_tilde C_tilde, hΘeq]; rfl,
      by rw [← thetaC_trueTheta A_tilde B_tilde C_tilde, hΘeq]; rfl⟩
  · rintro ⟨rfl, rfl, rfl⟩; have hΔ0 : Δ = 0 := by simp [Δ, hblocks]
    simp [hΔ0]

end LeastSquaresAlgebra

/-! ### 2. Gaussian-Dirac Exploration Control Law and Sampling Model -/

/-- Exploration control law `(1/2) N(0, I_p) + (1/2) δ_0` on `ℝ^p`. -/
def alg2ControlLaw (p : ℕ) : Measure (EuclideanSpace ℝ (Fin p)) :=
  (2 : ℝ≥0∞)⁻¹ • multivariateGaussian 0 (1 : Matrix (Fin p) (Fin p) ℝ) +
    (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0

theorem alg2ControlLaw_def (p : ℕ) :
    alg2ControlLaw p = (2 : ℝ≥0∞)⁻¹ • multivariateGaussian 0 (1 : Matrix (Fin p) (Fin p) ℝ) +
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac 0 := by rfl

/-- The Gaussian-Dirac exploration control law is a probability measure. -/
instance isProbabilityMeasure_alg2ControlLaw (p : ℕ) :
    IsProbabilityMeasure (alg2ControlLaw p) where
  measure_univ := by
    rw [alg2ControlLaw_def, add_apply, smul_apply, smul_apply, measure_univ, measure_univ,
      smul_eq_mul, mul_one, ← two_mul, ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- Any random vector with law `alg2ControlLaw p` is `√2`-sub-Gaussian. -/
theorem isSubgaussianTailVec_alg2ControlLaw {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {u₀ : Ω → EuclideanSpace ℝ (Fin p)} {P : Measure Ω} (hu₀ : HasLaw u₀ (alg2ControlLaw p) P) :
    IsSubgaussianTailVec u₀ (Real.sqrt 2) P := by
  let γ : Measure (EuclideanSpace ℝ (Fin p)) :=
    multivariateGaussian 0 (1 : Matrix (Fin p) (Fin p) ℝ)
  have hmax1 : max (Matrix.spectralNorm (1 : Matrix (Fin p) (Fin p) ℝ)) 1 = 1 :=
    max_eq_right ((Matrix.spectralNorm_le_iff zero_le_one).mpr fun x ↦ by simp)
  have hγ_subg : IsSubgaussianTailVec (id : EuclideanSpace ℝ (Fin p) → EuclideanSpace ℝ (Fin p))
      (Real.sqrt 2) γ := by
    simpa only [hmax1, mul_one] using isSubgaussianTailVec_multivariateGaussian_zero
      (MeasurePreserving.id γ |>.hasLaw) Matrix.PosDef.one
  refine ⟨by positivity, fun v hv t ht ↦ ?_⟩
  let S : Set (EuclideanSpace ℝ (Fin p)) := {u | t < |⟪u, v⟫_ℝ|}
  have hS_meas : MeasurableSet S := measurableSet_lt measurable_const
    (continuous_abs.measurable.comp
      (Continuous.inner (𝕜 := ℝ) continuous_id continuous_const).measurable)
  rw [hu₀.measureReal_eq (p := fun u ↦ t < |⟪u, v⟫_ℝ|) hS_meas]
  have hdirac0 : (Measure.dirac (0 : EuclideanSpace ℝ (Fin p))) S = 0 := by
    rw [Measure.dirac_apply' 0 hS_meas]
    exact Set.indicator_of_notMem (by simp [S, not_lt.mpr ht]) 1
  have hle : (alg2ControlLaw p).real S ≤ γ.real S := by
    rw [Measure.real, Measure.real, alg2ControlLaw_def, add_apply, smul_apply, smul_apply,
      hdirac0, smul_zero, add_zero, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_inv]
    have hnn : 0 ≤ (γ S).toReal := ENNReal.toReal_nonneg
    have hhalf : ((2 : ℝ≥0∞).toReal)⁻¹ = (1 / 2 : ℝ) := by norm_num
    change ((2 : ℝ≥0∞).toReal)⁻¹ * (γ S).toReal ≤ (γ S).toReal
    rw [hhalf]; linarith
  exact hle.trans (hγ_subg.2 v hv t ht)

/-- Under `alg2ControlLaw p`, for every `w ≠ 0`, `P(|⟪w, u₀⟫_ℝ| > 0) = 1 / 2 ∈ (0, 1)`. -/
theorem measureReal_inner_pos_alg2ControlLaw {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {u₀ : Ω → EuclideanSpace ℝ (Fin p)} {P : Measure Ω}
    (hu₀ : HasLaw u₀ (alg2ControlLaw p) P) {w : EuclideanSpace ℝ (Fin p)} (hw : w ≠ 0) :
    P.real {ω | 0 < |⟪w, u₀ ω⟫_ℝ|} = 1 / 2 ∧
      0 < P.real {ω | 0 < |⟪w, u₀ ω⟫_ℝ|} ∧ P.real {ω | 0 < |⟪w, u₀ ω⟫_ℝ|} < 1 := by
  let γ : Measure (EuclideanSpace ℝ (Fin p)) :=
    multivariateGaussian 0 (1 : Matrix (Fin p) (Fin p) ℝ)
  let E : Set (EuclideanSpace ℝ (Fin p)) := {u | 0 < |⟪w, u⟫_ℝ|}
  have hmeas_inner : Measurable (fun u : EuclideanSpace ℝ (Fin p) ↦ ⟪w, u⟫_ℝ) :=
    (Continuous.inner (𝕜 := ℝ) continuous_const continuous_id).measurable
  have hE_meas : MeasurableSet E :=
    measurableSet_lt measurable_const (continuous_abs.measurable.comp hmeas_inner)
  have hdirac : (Measure.dirac (0 : EuclideanSpace ℝ (Fin p))) E = 0 := by
    rw [Measure.dirac_apply' 0 hE_meas]; exact Set.indicator_of_notMem (by simp [E]) 1
  have hγ_zero : γ Eᶜ = 0 := by
    have hEc : Eᶜ = (fun u : EuclideanSpace ℝ (Fin p) ↦ ⟪w, u⟫_ℝ) ⁻¹' {0} := by
      ext u; simp [E, abs_pos]
    rw [hEc, ← Measure.map_apply hmeas_inner (measurableSet_singleton 0),
      TauCeti.Probability.map_inner_multivariateGaussian 0 w Matrix.PosDef.one.posSemidef,
      inner_zero_right]
    have hq_pos : 0 < ⟪w, (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin w⟫_ℝ := by
      have heq : (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin w = w := by simp
      rw [heq, real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hw)
    have hv_ne : (⟪w, (1 : Matrix (Fin p) (Fin p) ℝ).toEuclideanLin w⟫_ℝ).toNNReal ≠ 0 :=
      (Real.toNNReal_pos.mpr hq_pos).ne'
    rw [gaussianReal_apply 0 hv_ne {0},
      Measure.restrict_eq_zero.mpr (Real.volume_singleton (a := 0)), lintegral_zero_measure]
  have hγ_one : γ E = 1 := by
    have huniv := measure_add_measure_compl hE_meas (μ := γ)
    rwa [hγ_zero, add_zero, measure_univ] at huniv
  have hval : P.real {ω | 0 < |⟪w, u₀ ω⟫_ℝ|} = 1 / 2 := by
    rw [hu₀.measureReal_eq (p := fun u ↦ 0 < |⟪w, u⟫_ℝ|) hE_meas, Measure.real,
      alg2ControlLaw_def, add_apply, smul_apply, smul_apply, hγ_one, hdirac, smul_zero,
      add_zero, smul_eq_mul, mul_one, ENNReal.toReal_inv]
    norm_num
  exact ⟨hval, by linarith, by linarith⟩

/-- Independent sampling assumption on `(x₀^{(i)}, u₀^{(i)})` (`i : Fin N`) under `P`. -/
def IsAlg2Sample {Ω : Type*} [MeasurableSpace Ω] {N n p : ℕ}
    (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) (x₀ : Fin N → Ω → EuclideanSpace ℝ (Fin n))
    (u₀ : Fin N → Ω → EuclideanSpace ℝ (Fin p)) (P : Measure Ω) : Prop :=
  IsProbabilityMeasure P ∧ iIndepFun (fun i ω ↦ (x₀ i ω, u₀ i ω)) P ∧
    (∀ i, Measurable (x₀ i)) ∧ (∀ i, Measurable (u₀ i)) ∧
    (∀ i, HasLaw (x₀ i) μ₀ P) ∧ (∀ i, HasLaw (u₀ i) (alg2ControlLaw p) P) ∧
    (∀ i, IndepFun (x₀ i) (u₀ i) P)

theorem isAlg2Sample_def {Ω : Type*} [MeasurableSpace Ω] {N n p : ℕ}
    (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) (x₀ : Fin N → Ω → EuclideanSpace ℝ (Fin n))
    (u₀ : Fin N → Ω → EuclideanSpace ℝ (Fin p)) (P : Measure Ω) :
    IsAlg2Sample μ₀ x₀ u₀ P = (IsProbabilityMeasure P ∧ iIndepFun (fun i ω ↦ (x₀ i ω, u₀ i ω)) P ∧
      (∀ i, Measurable (x₀ i)) ∧ (∀ i, Measurable (u₀ i)) ∧
      (∀ i, HasLaw (x₀ i) μ₀ P) ∧ (∀ i, HasLaw (u₀ i) (alg2ControlLaw p) P) ∧
      (∀ i, IndepFun (x₀ i) (u₀ i) P)) := by rfl

/-- Canonical product probability measure `(μ₀ × alg2ControlLaw p)^⊗N` for `N` i.i.d. samples. -/
def alg2SampleMeasure {n : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) (p N : ℕ) :
    Measure (Fin N → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p)) :=
  Measure.pi fun _ : Fin N ↦ μ₀.prod (alg2ControlLaw p)

theorem alg2SampleMeasure_def {n : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin n))) (p N : ℕ) :
    alg2SampleMeasure μ₀ p N = Measure.pi fun _ : Fin N ↦ μ₀.prod (alg2ControlLaw p) := by rfl

/-- Coordinate projections on `alg2SampleMeasure μ₀ p N` satisfy `IsAlg2Sample`. -/
theorem isAlg2Sample_alg2SampleMeasure {n : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure μ₀] (p N : ℕ) :
    IsAlg2Sample μ₀ (fun i ω ↦ (ω i).1) (fun i ω ↦ (ω i).2) (alg2SampleMeasure μ₀ p N) := by
  rw [isAlg2Sample_def, alg2SampleMeasure_def]
  let ν := μ₀.prod (alg2ControlLaw p)
  have hmp : ∀ i : Fin N, MeasurePreserving (Function.eval i)
      (Measure.pi fun _ : Fin N ↦ ν) ν := fun i ↦ measurePreserving_eval (μ := fun _ ↦ ν) i
  refine ⟨inferInstance, iIndepFun_pi fun _ ↦ measurable_id.aemeasurable,
    fun i ↦ measurable_fst.comp (measurable_pi_apply i),
    fun i ↦ measurable_snd.comp (measurable_pi_apply i),
    fun i ↦ ((measurePreserving_fst (μ := μ₀) (ν := alg2ControlLaw p)).comp (hmp i)).hasLaw,
    fun i ↦ ((measurePreserving_snd (μ := μ₀) (ν := alg2ControlLaw p)).comp (hmp i)).hasLaw,
    fun i ↦ indepFun_iff_measure_inter_preimage_eq_mul.mpr fun s t hs ht ↦ ?_⟩
  have hinter : ((fun ω : Fin N → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦
        (ω i).1) ⁻¹' s) ∩ ((fun ω ↦ (ω i).2) ⁻¹' t) = Function.eval i ⁻¹' (s ×ˢ t) := rfl
  have hfst : ((fun ω : Fin N → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦
        (ω i).1) ⁻¹' s) = Function.eval i ⁻¹' (s ×ˢ Set.univ) := by ext ω; simp
  have hsnd : ((fun ω : Fin N → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin p) ↦
        (ω i).2) ⁻¹' t) = Function.eval i ⁻¹' (Set.univ ×ˢ t) := by ext ω; simp
  rw [hinter, hfst, hsnd, (hmp i).measure_preimage (hs.prod ht).nullMeasurableSet,
    (hmp i).measure_preimage (hs.prod MeasurableSet.univ).nullMeasurableSet,
    (hmp i).measure_preimage (MeasurableSet.univ.prod ht).nullMeasurableSet,
    Measure.prod_prod, Measure.prod_prod, Measure.prod_prod,
    measure_univ, measure_univ, mul_one, one_mul]

end Papers.arxiv_2303_08431

end
end
