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

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Optimization.Control.Controllability.Basic
public import PaperLib.Optimization.Control.DiscreteLyapunov.Basic
public import PaperLib.Optimization.Control.Riccati.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef
public import TauCeti.Analysis.Matrix.Frobenius

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import PaperLib.Optimization.Control.Riccati.InfiniteHorizon
import PaperLib.Statistics.Whitening.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Norm
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Core Definitions, Assumptions, and Linear-Quadratic Initialization

This file defines the nearly linear-quadratic regulator (nearly LQR) dynamics, stationary
kernel-linear policy parameterization, quadratic infinite-horizon cost, admissible stability domain
`Omega`, Frobenius ball `Lambda`, Assumptions 4.1 and 4.3--4.5, and the Riccati initialization
`linK` from `arXiv:2303.08431v5`.

## Main declarations

* `Papers.arxiv_2303_08431.FeatureAssump`: Assumption 4.1.
* `Papers.arxiv_2303_08431.CostAssump`: Assumption 4.3.
* `Papers.arxiv_2303_08431.InitDistrAssump`: Assumption 4.4.
* `Papers.arxiv_2303_08431.InitAssump`: Assumption 4.5.
* `Papers.arxiv_2303_08431.psi`, `k1`, `k2`, `Hmat`, `traj`, `policyAct`, `stageCost`,
  `valFun`, `costFun`, `Omega`, `Lambda`: system and objective primitives.
* `Papers.arxiv_2303_08431.dareP`, `linK1`, `linK2`, `linK`, `Gamma`,
  `existsUnique_isStabilizingDARE_of_posDef`, `exists_linInit_stability_constants`:
  unique stabilizing DARE solution and linear-quadratic initializer.

## Source correspondence

* `arxiv.tex`, Section 2, Section 3, and Section 4.

## Formalization Notes

* Assumption `\label{ass:feature}` (`arxiv.tex:373`) writes $\phi : \mathbb{R}^n \to \mathbb{R}^m$,
  whereas the dynamics (`arxiv.tex:200-202`) and Section 4 use codomain $\mathbb{R}^d$; this
  formalization consistently uses $\mathbb{R}^d$.
-/

public section

noncomputable section

open MeasureTheory
open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2303_08431

/-! ### 1. Feature Map, Block Matrices, and Assumptions -/

/-- Assumption 4.1: `φ : ℝ^n → ℝ^d` is differentiable with `φ 0 = 0`,
`ℓ`-Lipschitz (`ℓ > 0`), and `ℓ'`-gradient-Lipschitz (`ℓ' > 0`). -/
def FeatureAssump {n d : ℕ} (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (ℓ ℓ' : ℝ) : Prop :=
  0 < ℓ ∧ 0 < ℓ' ∧ Differentiable ℝ φ ∧ φ 0 = 0 ∧
    (∀ x y, ‖φ x - φ y‖ ≤ ℓ * ‖x - y‖) ∧
    (∀ x y, ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ ℓ' * ‖x - y‖)

/-- Definitional expansion of `FeatureAssump`. -/
theorem featureAssump_def {n d : ℕ} (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (ℓ ℓ' : ℝ) :
    FeatureAssump φ ℓ ℓ' = (0 < ℓ ∧ 0 < ℓ' ∧ Differentiable ℝ φ ∧ φ 0 = 0 ∧
      (∀ x y, ‖φ x - φ y‖ ≤ ℓ * ‖x - y‖) ∧
      (∀ x y, ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ ℓ' * ‖x - y‖)) := by
  rfl

/-- Equivalence characterization of `FeatureAssump`. -/
@[simp]
theorem featureAssump_iff {n d : ℕ} {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {ℓ ℓ' : ℝ} :
    FeatureAssump φ ℓ ℓ' ↔ 0 < ℓ ∧ 0 < ℓ' ∧ Differentiable ℝ φ ∧ φ 0 = 0 ∧
      (∀ x y, ‖φ x - φ y‖ ≤ ℓ * ‖x - y‖) ∧
      (∀ x y, ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ ℓ' * ‖x - y‖) := by
  exact Iff.rfl

namespace FeatureAssump

variable {n d : ℕ} {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} {ℓ ℓ' : ℝ}

/-- Strict positivity of the Lipschitz constant `ℓ`. -/
theorem pos_lip (h : FeatureAssump φ ℓ ℓ') : 0 < ℓ := h.1

/-- Strict positivity of the gradient-Lipschitz constant `ℓ'`. -/
theorem pos_gradLip (h : FeatureAssump φ ℓ ℓ') : 0 < ℓ' := h.2.1

/-- Differentiability of `φ`. -/
theorem differentiable (h : FeatureAssump φ ℓ ℓ') : Differentiable ℝ φ := h.2.2.1

/-- Normalization `φ 0 = 0`. -/
theorem map_zero (h : FeatureAssump φ ℓ ℓ') : φ 0 = 0 := h.2.2.2.1

/-- `ℓ`-Lipschitz bound on `φ`. -/
theorem lip (h : FeatureAssump φ ℓ ℓ') (x y : EuclideanSpace ℝ (Fin n)) :
    ‖φ x - φ y‖ ≤ ℓ * ‖x - y‖ := h.2.2.2.2.1 x y

/-- `ℓ'`-Lipschitz bound on `fderiv ℝ φ`. -/
theorem gradLip (h : FeatureAssump φ ℓ ℓ') (x y : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ φ x - fderiv ℝ φ y‖ ≤ ℓ' * ‖x - y‖ := h.2.2.2.2.2 x y

/-- Growth bound `‖φ x‖ ≤ ℓ * ‖x‖`. -/
theorem norm_le (h : FeatureAssump φ ℓ ℓ') (x : EuclideanSpace ℝ (Fin n)) :
    ‖φ x‖ ≤ ℓ * ‖x‖ := by
  simpa only [sub_zero, h.map_zero] using h.lip x 0

/-- Operator norm bound `‖fderiv ℝ φ x‖ ≤ ℓ`. -/
theorem opNorm_fderiv_le (h : FeatureAssump φ ℓ ℓ') (x : EuclideanSpace ℝ (Fin n)) :
    ‖fderiv ℝ φ x‖ ≤ ℓ := by
  have hL : LipschitzWith ⟨ℓ, h.pos_lip.le⟩ φ :=
    lipschitzWith_iff_norm_sub_le.mpr fun a b ↦ h.lip a b
  exact norm_fderiv_le_of_lipschitz ℝ hL

/-- Continuity of `φ`. -/
theorem continuous (h : FeatureAssump φ ℓ ℓ') : Continuous φ :=
  h.differentiable.continuous

/-- Continuity of `fderiv ℝ φ`. -/
theorem continuous_fderiv (h : FeatureAssump φ ℓ ℓ') : Continuous (fderiv ℝ φ) :=
  Metric.continuous_iff.mpr fun x ε hε ↦
    ⟨ε / ℓ', div_pos hε h.pos_gradLip, fun y hy ↦ by
      rw [dist_eq_norm] at hy ⊢
      exact (h.gradLip y x).trans_lt (by
        calc ℓ' * ‖y - x‖ < ℓ' * (ε / ℓ') := mul_lt_mul_of_pos_left hy h.pos_gradLip
          _ = ε := mul_div_cancel₀ _ h.pos_gradLip.ne')⟩

end FeatureAssump

/-- Augmented feature map `ψ(x) = (x, φ(x)) ∈ ℝ^{n + d}`. -/
def psi {n d : ℕ} (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n ⊕ Fin d) :=
  WithLp.toLp 2 (Sum.elim x.ofLp (φ x).ofLp)

/-- Definitional expansion of `psi`. -/
theorem psi_def {n d : ℕ} (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin n)) :
    psi φ x = WithLp.toLp 2 (Sum.elim x.ofLp (φ x).ofLp) := by
  rfl

@[simp]
theorem psi_inl {n d : ℕ} (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    psi φ x (Sum.inl i) = x i := by
  rfl

@[simp]
theorem psi_inr {n d : ℕ} (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin d) :
    psi φ x (Sum.inr j) = φ x j := by
  rfl

/-- `ψ(0) = 0` whenever `φ(0) = 0`. -/
theorem psi_zero {n d : ℕ} {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    (h0 : φ 0 = 0) : psi φ 0 = 0 := by
  ext s; cases s with
  | inl i => simp
  | inr j => simp [h0]

/-- Squared Euclidean norm identity `‖ψ(x)‖^2 = ‖x‖^2 + ‖φ(x)‖^2`. -/
theorem norm_psi_sq {n d : ℕ} (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin n)) :
    ‖psi φ x‖ ^ 2 = ‖x‖ ^ 2 + ‖φ x‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type, psi_inl,
    psi_inr]

/-- `ψ` is `√(1 + ℓ^2)`-Lipschitz whenever `φ` is `ℓ`-Lipschitz. -/
theorem lip_psi {n d : ℕ} {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} {ℓ : ℝ}
    (hφ : ∀ x y, ‖φ x - φ y‖ ≤ ℓ * ‖x - y‖) (x y : EuclideanSpace ℝ (Fin n)) :
    ‖psi φ x - psi φ y‖ ≤ Real.sqrt (1 + ℓ ^ 2) * ‖x - y‖ := by
  refine (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp ?_
  have hdiff : psi φ x - psi φ y = WithLp.toLp 2 (Sum.elim (x - y).ofLp (φ x - φ y).ofLp) := by
    ext s; cases s <;> simp
  have hsq : ‖psi φ x - psi φ y‖ ^ 2 = ‖x - y‖ ^ 2 + ‖φ x - φ y‖ ^ 2 := by
    rw [hdiff]
    simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, PiLp.sub_apply]
  rw [hsq, mul_pow, Real.sq_sqrt (by positivity)]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) (hφ x y) 2
  nlinarith

/-- Norm bound `‖ψ(x)‖ ≤ √(1 + ℓ^2) * ‖x‖`. -/
theorem norm_psi_le {n d : ℕ} {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    {ℓ ℓ' : ℝ} (hφ : FeatureAssump φ ℓ ℓ') (x : EuclideanSpace ℝ (Fin n)) :
    ‖psi φ x‖ ≤ Real.sqrt (1 + ℓ ^ 2) * ‖x‖ := by
  simpa only [sub_zero, psi_zero hφ.map_zero] using lip_psi hφ.lip x 0

/-- Continuity of `psi φ` from continuity of `φ`. -/
theorem continuous_psi {n d : ℕ} {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    (hφ : Continuous φ) : Continuous (psi φ) := by
  rw [continuous_iff_continuousAt]
  intro x
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n ⊕ Fin d ↦ ℝ)).continuousAt.comp ?_
  rw [continuousAt_pi]
  intro s
  cases s with
  | inl i => exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).continuousAt
  | inr j => exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).continuousAt.comp hφ.continuousAt

/-- Measurability of `psi φ` from measurability of `φ`. -/
theorem measurable_psi {n d : ℕ} {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)}
    (hφ : Measurable φ) : Measurable (psi φ) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin n ⊕ Fin d ↦ ℝ)).measurable.comp
    (measurable_pi_iff.mpr fun s ↦ ?_)
  cases s with
  | inl i => exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable
  | inr j => exact (PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).measurable.comp hφ

/-- Left (linear-state) block `K₁ : ℝ^{p × n}` of a combined policy `K : ℝ^{p × (n + d)}`. -/
def k1 {p n d : ℕ} (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) : Matrix (Fin p) (Fin n) ℝ :=
  K.submatrix id Sum.inl

/-- Right (kernel-feature) block `K₂ : ℝ^{p × d}` of a combined policy `K : ℝ^{p × (n + d)}`. -/
def k2 {p n d : ℕ} (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) : Matrix (Fin p) (Fin d) ℝ :=
  K.submatrix id Sum.inr

/-- Combined dynamics coefficient matrix `H = (A, C) ∈ ℝ^{n × (n + d)}`. -/
def Hmat {n d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin n) (Fin d) ℝ) :
    Matrix (Fin n) (Fin n ⊕ Fin d) ℝ :=
  Matrix.fromCols A C

theorem k1_def {p n d : ℕ} (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    k1 K = K.submatrix id Sum.inl := by
  rfl

theorem k2_def {p n d : ℕ} (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    k2 K = K.submatrix id Sum.inr := by
  rfl

theorem Hmat_def {n d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (C : Matrix (Fin n) (Fin d) ℝ) :
    Hmat A C = Matrix.fromCols A C := by
  rfl

@[simp]
theorem k1_apply {p n d : ℕ} (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (i : Fin p) (j : Fin n) :
    k1 K i j = K i (Sum.inl j) := by
  rfl

@[simp]
theorem k2_apply {p n d : ℕ} (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (i : Fin p) (j : Fin d) :
    k2 K i j = K i (Sum.inr j) := by
  rfl

@[simp]
theorem k1_fromCols {p n d : ℕ} (K₁ : Matrix (Fin p) (Fin n) ℝ) (K₂ : Matrix (Fin p) (Fin d) ℝ) :
    k1 (Matrix.fromCols K₁ K₂) = K₁ := by
  ext i j; simp

@[simp]
theorem k2_fromCols {p n d : ℕ} (K₁ : Matrix (Fin p) (Fin n) ℝ) (K₂ : Matrix (Fin p) (Fin d) ℝ) :
    k2 (Matrix.fromCols K₁ K₂) = K₂ := by
  ext i j; simp

@[simp]
theorem fromCols_k1_k2 {p n d : ℕ} (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    Matrix.fromCols (k1 K) (k2 K) = K := by
  ext i s; cases s <;> simp

@[simp]
theorem k1_sub {p n d : ℕ} (K K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    k1 (K - K') = k1 K - k1 K' := by
  ext i j; simp

@[simp]
theorem k2_sub {p n d : ℕ} (K K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    k2 (K - K') = k2 K - k2 K' := by
  ext i j; simp

@[simp]
theorem k1_add {p n d : ℕ} (K K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    k1 (K + K') = k1 K + k1 K' := by
  ext i j; simp

@[simp]
theorem k2_add {p n d : ℕ} (K K' : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    k2 (K + K') = k2 K + k2 K' := by
  ext i j; simp

@[simp]
theorem k1_smul {p n d : ℕ} (a : ℝ) (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    k1 (a • K) = a • k1 K := by
  ext i j; simp

@[simp]
theorem k2_smul {p n d : ℕ} (a : ℝ) (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    k2 (a • K) = a • k2 K := by
  ext i j; simp

/-- Frobenius norm identity `‖K‖_F^2 = ‖K₁‖_F^2 + ‖K₂‖_F^2`. -/
theorem frobenius_norm_sq_eq_k1_add_k2 {p n d : ℕ} (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    ‖K‖ ^ 2 = ‖k1 K‖ ^ 2 + ‖k2 K‖ ^ 2 := by
  simp only [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
    Fintype.sum_sum_type, k1_apply, k2_apply, Finset.sum_add_distrib]

/-- Block Frobenius bound `‖k1 K‖_F ≤ ‖K‖_F`. -/
theorem frobenius_norm_k1_le {p n d : ℕ} (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    ‖k1 K‖ ≤ ‖K‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    linarith [frobenius_norm_sq_eq_k1_add_k2 K, sq_nonneg ‖k2 K‖]

/-- Block Frobenius bound `‖k2 K‖_F ≤ ‖K‖_F`. -/
theorem frobenius_norm_k2_le {p n d : ℕ} (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    ‖k2 K‖ ≤ ‖K‖ :=
  (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    linarith [frobenius_norm_sq_eq_k1_add_k2 K, sq_nonneg ‖k1 K‖]

/-- Block spectral norm bound `spectralNorm (k1 K) ≤ spectralNorm K`. -/
theorem spectralNorm_k1_le {p n d : ℕ} (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    Matrix.spectralNorm (k1 K) ≤ Matrix.spectralNorm K := by
  refine (Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg K)).mpr fun x ↦ ?_
  let z : EuclideanSpace ℝ (Fin n ⊕ Fin d) := WithLp.toLp 2 (Sum.elim x.ofLp 0)
  have hz_norm : ‖z‖ = ‖x‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp [z, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  have heq : (k1 K).toEuclideanLin x = K.toEuclideanLin z := by
    ext i
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, z]
  rw [heq, ← hz_norm]
  exact Matrix.norm_toEuclideanLin_le_spectralNorm K z

/-- Block spectral norm bound `spectralNorm (k2 K) ≤ spectralNorm K`. -/
theorem spectralNorm_k2_le {p n d : ℕ} (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    Matrix.spectralNorm (k2 K) ≤ Matrix.spectralNorm K := by
  refine (Matrix.spectralNorm_le_iff (Matrix.spectralNorm_nonneg K)).mpr fun y ↦ ?_
  let z : EuclideanSpace ℝ (Fin n ⊕ Fin d) := WithLp.toLp 2 (Sum.elim 0 y.ofLp)
  have hz_norm : ‖z‖ = ‖y‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    simp [z, EuclideanSpace.norm_sq_eq, Fintype.sum_sum_type]
  have heq : (k2 K).toEuclideanLin y = K.toEuclideanLin z := by
    ext i
    simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, z]
  rw [heq, ← hz_norm]
  exact Matrix.norm_toEuclideanLin_le_spectralNorm K z

/-- Action of `K.toEuclideanLin` on `psi φ x`. -/
theorem mul_psi_eq {p n d : ℕ} (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin n)) :
    K.toEuclideanLin (psi φ x) = (k1 K).toEuclideanLin x + (k2 K).toEuclideanLin (φ x) := by
  ext i
  simp [Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type]

/-- Action of `(H - B * K)` on `psi φ x`. -/
theorem Hmat_sub_mul_toEuclideanLin_psi {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    (Hmat A C - B * K).toEuclideanLin (psi φ x) =
      (A - B * k1 K).toEuclideanLin x + (C - B * k2 K).toEuclideanLin (φ x) := by
  ext i
  simp only [Hmat_def, Matrix.toLpLin_apply, PiLp.add_apply, Matrix.sub_mulVec, Pi.sub_apply]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_sum_type,
    Matrix.fromCols_apply_inl, Matrix.fromCols_apply_inr, psi_def, WithLp.ofLp_toLp,
    Sum.elim_inl, Sum.elim_inr, Finset.sum_mul, k1_apply, k2_apply]
  abel

/-! ### 2. Closed-Loop Dynamics, Cost Function, and Stability Domains -/

/-- Closed-loop state trajectory `x_t` starting at `x₀` under policy `K = (K₁, K₂)`. -/
def traj {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n)
  | 0 => x₀
  | t + 1 => (Hmat A C - B * K).toEuclideanLin (psi φ (traj A B C φ K x₀ t))

theorem traj_def {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    traj A B C φ K x₀ =
      Nat.rec x₀ (fun _ xt ↦ (Hmat A C - B * K).toEuclideanLin (psi φ xt)) := by
  funext t; induction t with
  | zero => rfl
  | succ t ih => simp only [traj, ih]

@[simp]
theorem traj_zero {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    traj A B C φ K x₀ 0 = x₀ := by
  rfl

theorem traj_succ_Hmat {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    traj A B C φ K x₀ (t + 1) =
      (Hmat A C - B * K).toEuclideanLin (psi φ (traj A B C φ K x₀ t)) := by
  rfl

theorem traj_succ {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    traj A B C φ K x₀ (t + 1) =
      (A - B * k1 K).toEuclideanLin (traj A B C φ K x₀ t) +
        (C - B * k2 K).toEuclideanLin (φ (traj A B C φ K x₀ t)) := by
  rw [traj_succ_Hmat, Hmat_sub_mul_toEuclideanLin_psi]

/-- Trajectory starting from `0` stays at `0` when `φ 0 = 0`. -/
theorem traj_zero_init {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} (hφ0 : φ 0 = 0)
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (t : ℕ) :
    traj A B C φ K 0 t = 0 := by
  induction t with
  | zero => simp
  | succ t ih => simp [traj_succ_Hmat, ih, psi_zero hφ0]

/-- Stationary feedback policy action `u(x) = -K₁ x - K₂ φ(x) = -K ψ(x)`. -/
def policyAct {n p d : ℕ} (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin p) :=
  -(K.toEuclideanLin (psi φ x))

theorem policyAct_def {n p d : ℕ} (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    policyAct φ K x = -(K.toEuclideanLin (psi φ x)) := by
  rfl

theorem policyAct_eq_neg_k1_sub_k2 {n p d : ℕ}
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    policyAct φ K x = -((k1 K).toEuclideanLin x + (k2 K).toEuclideanLin (φ x)) := by
  rw [policyAct_def, mul_psi_eq]

/-- Instantaneous quadratic stage cost `xᵀ Q x + uᵀ R u`. -/
def stageCost {n p : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin p)) : ℝ :=
  ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪u, R.toEuclideanLin u⟫_ℝ

theorem stageCost_def {n p : ℕ} (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (u : EuclideanSpace ℝ (Fin p)) :
    stageCost Q R x u = ⟪x, Q.toEuclideanLin x⟫_ℝ + ⟪u, R.toEuclideanLin u⟫_ℝ := by
  rfl

/-- Stage cost is nonnegative whenever `Q` and `R` are positive semidefinite. -/
theorem stageCost_nonneg {n p : ℕ} {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef) (x : EuclideanSpace ℝ (Fin n))
    (u : EuclideanSpace ℝ (Fin p)) :
    0 ≤ stageCost Q R x u := by
  rw [stageCost_def]
  have hx : 0 ≤ ⟪x, Q.toEuclideanLin x⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp, dotProduct_comm]
    exact hQ.dotProduct_mulVec_nonneg x.ofLp
  have hu : 0 ≤ ⟪u, R.toEuclideanLin u⟫_ℝ := by
    rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, Matrix.toLpLin_apply,
      WithLp.ofLp_toLp, dotProduct_comm]
    exact hR.dotProduct_mulVec_nonneg u.ofLp
  exact add_nonneg hx hu

/-- Infinite-horizon value function `V_K(x₀)`. -/
def valFun {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑' t : ℕ, stageCost Q R (traj A B C φ K x₀ t) (policyAct φ K (traj A B C φ K x₀ t))

theorem valFun_def {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    valFun A B C Q R φ K x₀ =
      ∑' t : ℕ, stageCost Q R (traj A B C φ K x₀ t) (policyAct φ K (traj A B C φ K x₀ t)) := by
  rfl

/-- Total expected cost function `𝒞(K) = 𝔼_{x₀ ∼ 𝒟}[V_K(x₀)]`. -/
def costFun {n p d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) : ℝ :=
  ∫ x₀, valFun A B C Q R φ K x₀ ∂μ₀

theorem costFun_def {n p d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    costFun μ₀ A B C Q R φ K = ∫ x₀, valFun A B C Q R φ K x₀ ∂μ₀ := by
  rfl

/-- Value function is nonnegative for PSD cost matrices. -/
theorem valFun_nonneg {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (x₀ : EuclideanSpace ℝ (Fin n)) :
    0 ≤ valFun A B C Q R φ K x₀ :=
  tsum_nonneg fun _ ↦ stageCost_nonneg hQ hR _ _

/-- Cost function is nonnegative for PSD cost matrices. -/
theorem costFun_nonneg {n p d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q.PosSemidef) (hR : R.PosSemidef)
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d))
    (K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :
    0 ≤ costFun μ₀ A B C Q R φ K := by
  rw [costFun_def]
  exact integral_nonneg fun x₀ ↦ valFun_nonneg A B C hQ hR φ K x₀

/-- Admissible stability region `Ω`. -/
def Omega {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (c₁ ρ₁ c₂ : ℝ) :
    Set (Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :=
  {K | (∀ t : ℕ, 1 ≤ t → Matrix.spectralNorm ((A - B * k1 K) ^ t) ≤ c₁ * ρ₁ ^ t) ∧
    Matrix.spectralNorm (C - B * k2 K) ≤ c₂}

theorem omega_def {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (c₁ ρ₁ c₂ : ℝ) :
    Omega A B C c₁ ρ₁ c₂ =
      {K | (∀ t : ℕ, 1 ≤ t → Matrix.spectralNorm ((A - B * k1 K) ^ t) ≤ c₁ * ρ₁ ^ t) ∧
        Matrix.spectralNorm (C - B * k2 K) ≤ c₂} := by
  rfl

@[simp]
theorem mem_omega_iff {n p d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    {C : Matrix (Fin n) (Fin d) ℝ} {c₁ ρ₁ c₂ : ℝ} {K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} :
    K ∈ Omega A B C c₁ ρ₁ c₂ ↔
      (∀ t : ℕ, 1 ≤ t → Matrix.spectralNorm ((A - B * k1 K) ^ t) ≤ c₁ * ρ₁ ^ t) ∧
      Matrix.spectralNorm (C - B * k2 K) ≤ c₂ := by
  exact Iff.rfl

/-- Frobenius-norm ball `Λ(δ) = {K : ‖K - K_lin‖_F ≤ δ}` around a reference policy `K_lin`. -/
def Lambda {p n d : ℕ} (Klin : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (δ : ℝ) :
    Set (Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) :=
  Metric.closedBall Klin δ

theorem lambda_def {p n d : ℕ} (Klin : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ) (δ : ℝ) :
    Lambda Klin δ = Metric.closedBall Klin δ := by
  rfl

@[simp]
theorem mem_lambda_iff {p n d : ℕ} {Klin K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ} {δ : ℝ} :
    K ∈ Lambda Klin δ ↔ ‖K - Klin‖ ≤ δ := by
  rw [lambda_def, Metric.mem_closedBall, dist_eq_norm]

/-- For `K ∈ Ω(c₁, ρ₁, c₂)` with `1 ≤ c₁` and `ρ₁ ∈ (0, 1)`, `‖(A - B K₁)^t‖ ≤ c₁ ρ₁^t` holds
for all `t ≥ 0` and `(A - B K₁)` is Schur stable. -/
theorem spectralNorm_pow_le_of_mem_omega {n p d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin n) (Fin d) ℝ} {c₁ ρ₁ c₂ : ℝ}
    (hc₁ : 1 ≤ c₁) {K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ}
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) (t : ℕ) :
    Matrix.spectralNorm ((A - B * k1 K) ^ t) ≤ c₁ * ρ₁ ^ t := by
  rcases t with _ | t
  · simp only [pow_zero, mul_one]
    refine (Matrix.spectralNorm_le_iff (zero_le_one.trans hc₁)).mpr fun x ↦ ?_
    have hone : (1 : Matrix (Fin n) (Fin n) ℝ).toEuclideanLin x = x := by
      ext i; simp
    rw [hone]
    exact le_mul_of_one_le_left (norm_nonneg x) hc₁
  · exact (mem_omega_iff.mp hK).1 (t + 1) (Nat.succ_pos _)

/-- Closed-loop matrix `A - B K₁` is Schur stable for every `K ∈ Ω(c₁, ρ₁, c₂)`
with `ρ₁ ∈ (0, 1)`. -/
theorem isSchurStable_of_mem_omega {n p d : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} {C : Matrix (Fin n) (Fin d) ℝ} {c₁ ρ₁ c₂ : ℝ}
    (hρ : ρ₁ ∈ Set.Ioo (0 : ℝ) 1) {K : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ}
    (hK : K ∈ Omega A B C c₁ ρ₁ c₂) :
    (A - B * k1 K).IsSchurStable := by
  rw [Matrix.isSchurStable_iff_exists_mulVec_norm_bound]
  rcases le_or_gt c₁ 0 with hc | hc
  · refine ⟨1, zero_lt_one, ρ₁, hρ, fun k x ↦ ?_⟩
    rcases k with _ | k
    · simp [Matrix.one_mulVec]
    · have hbd := (mem_omega_iff.mp hK).1 (k + 1) (Nat.succ_pos _)
      have hnonpos : c₁ * ρ₁ ^ (k + 1) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hc (pow_nonneg hρ.1.le _)
      have hsn0 : Matrix.spectralNorm ((A - B * k1 K) ^ (k + 1)) = 0 :=
        le_antisymm (hbd.trans hnonpos) (Matrix.spectralNorm_nonneg _)
      have heq0 : (A - B * k1 K) ^ (k + 1) = 0 := (Matrix.spectralNorm_eq_zero_iff _).mp hsn0
      have hz : (WithLp.toLp 2 (0 : Fin n → ℝ) : EuclideanSpace ℝ (Fin n)) = 0 := by
        ext i; simp
      rw [heq0, Matrix.zero_mulVec, hz, norm_zero]
      exact mul_nonneg (mul_nonneg zero_le_one (pow_nonneg hρ.1.le _)) (norm_nonneg _)
  · refine ⟨max c₁ 1, by positivity, ρ₁, hρ, fun k x ↦ ?_⟩
    rcases k with _ | k
    · simp only [pow_zero, Matrix.one_mulVec, mul_one]
      exact le_mul_of_one_le_left (norm_nonneg _) (le_max_right c₁ 1)
    · have h1 := Matrix.norm_toEuclideanLin_le_spectralNorm ((A - B * k1 K) ^ (k + 1))
        (WithLp.toLp 2 x)
      have h2 := (mem_omega_iff.mp hK).1 (k + 1) (Nat.succ_pos _)
      have h3 : (((A - B * k1 K) ^ (k + 1)).toEuclideanLin (WithLp.toLp 2 x)) =
          WithLp.toLp 2 (((A - B * k1 K) ^ (k + 1)) *ᵥ x) := by
        ext i; rfl
      rw [h3] at h1
      calc ‖WithLp.toLp 2 (((A - B * k1 K) ^ (k + 1)) *ᵥ x)‖
          ≤ Matrix.spectralNorm ((A - B * k1 K) ^ (k + 1)) * ‖WithLp.toLp 2 x‖ := h1
        _ ≤ (c₁ * ρ₁ ^ (k + 1)) * ‖WithLp.toLp 2 x‖ :=
            mul_le_mul_of_nonneg_right h2 (norm_nonneg _)
        _ ≤ max c₁ 1 * ρ₁ ^ (k + 1) * ‖WithLp.toLp 2 x‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_max_left c₁ 1) (pow_nonneg hρ.1.le _))
              (norm_nonneg _)

/-! ### 3. Cost, Initial Distribution, and Controllability Assumptions -/

/-- Assumption 4.3: `Q` and `R` are symmetric positive definite with
`‖Q‖₂ ≤ 1`, `‖R‖₂ ≤ 1`, and `R + Bᵀ Q B ⪰ σ I` for some `σ > 0`. -/
def CostAssump {n p : ℕ} (B : Matrix (Fin n) (Fin p) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (σ : ℝ) : Prop :=
  0 < σ ∧ Q.PosDef ∧ R.PosDef ∧
    Matrix.spectralNorm Q ≤ 1 ∧ Matrix.spectralNorm R ≤ 1 ∧
    ((R + Bᵀ * Q * B) - σ • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef

theorem costAssump_def {n p : ℕ} (B : Matrix (Fin n) (Fin p) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) (σ : ℝ) :
    CostAssump B Q R σ = (0 < σ ∧ Q.PosDef ∧ R.PosDef ∧
      Matrix.spectralNorm Q ≤ 1 ∧ Matrix.spectralNorm R ≤ 1 ∧
      ((R + Bᵀ * Q * B) - σ • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef) := by
  rfl

@[simp]
theorem costAssump_iff {n p : ℕ} {B : Matrix (Fin n) (Fin p) ℝ} {Q : Matrix (Fin n) (Fin n) ℝ}
    {R : Matrix (Fin p) (Fin p) ℝ} {σ : ℝ} :
    CostAssump B Q R σ ↔ 0 < σ ∧ Q.PosDef ∧ R.PosDef ∧
      Matrix.spectralNorm Q ≤ 1 ∧ Matrix.spectralNorm R ≤ 1 ∧
      ((R + Bᵀ * Q * B) - σ • (1 : Matrix (Fin p) (Fin p) ℝ)).PosSemidef := by
  exact Iff.rfl

/-- Population second-moment matrix `𝔼[ψ(x₀) ψ(x₀)ᵀ]` under initial distribution `μ₀`. -/
def popPsiSecondMoment {n d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ :=
  ∫ x, Matrix.vecMulVec (psi φ x).ofLp (psi φ x).ofLp ∂μ₀

theorem popPsiSecondMoment_def {n d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)) :
    popPsiSecondMoment μ₀ φ = ∫ x, Matrix.vecMulVec (psi φ x).ofLp (psi φ x).ofLp ∂μ₀ := by
  rfl

/-- Assumption 4.4: `μ₀` is a probability measure supported inside
`closedBall 0 D₀` (`D₀ > 0`) with diverse-covariate second moment `𝔼[ψ(x₀)ψ(x₀)ᵀ] ⪰ σ_x I`. -/
def InitDistrAssump {n d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)) (D₀ σ_x : ℝ) : Prop :=
  IsProbabilityMeasure μ₀ ∧ 0 < D₀ ∧ 0 < σ_x ∧
    (∀ᵐ x ∂μ₀, ‖x‖ ≤ D₀) ∧
    (popPsiSecondMoment μ₀ φ - σ_x • (1 : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ)).PosSemidef

theorem initDistrAssump_def {n d : ℕ} (μ₀ : Measure (EuclideanSpace ℝ (Fin n)))
    (φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)) (D₀ σ_x : ℝ) :
    InitDistrAssump μ₀ φ D₀ σ_x = (IsProbabilityMeasure μ₀ ∧ 0 < D₀ ∧ 0 < σ_x ∧
      (∀ᵐ x ∂μ₀, ‖x‖ ≤ D₀) ∧
      (popPsiSecondMoment μ₀ φ -
        σ_x • (1 : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ)).PosSemidef) := by
  rfl

@[simp]
theorem initDistrAssump_iff {n d : ℕ} {μ₀ : Measure (EuclideanSpace ℝ (Fin n))}
    {φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin d)} {D₀ σ_x : ℝ} :
    InitDistrAssump μ₀ φ D₀ σ_x ↔ IsProbabilityMeasure μ₀ ∧ 0 < D₀ ∧ 0 < σ_x ∧
      (∀ᵐ x ∂μ₀, ‖x‖ ≤ D₀) ∧
      (popPsiSecondMoment μ₀ φ -
        σ_x • (1 : Matrix (Fin n ⊕ Fin d) (Fin n ⊕ Fin d) ℝ)).PosSemidef := by
  exact Iff.rfl

/-- Assumption 4.5: `(A, B)` is controllable. -/
def InitAssump {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) : Prop :=
  Matrix.IsControllable A B

theorem initAssump_def {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) :
    InitAssump A B = Matrix.IsControllable A B := by
  rfl

@[simp]
theorem initAssump_iff {n p : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {B : Matrix (Fin n) (Fin p) ℝ} :
    InitAssump A B ↔ Matrix.IsControllable A B := by
  exact Iff.rfl

/-! ### 4. Linear-Quadratic Riccati Initialization `K^{lin}` and Scale `Γ` -/

/-- Existence and uniqueness of the stabilizing DARE solution `P` when `(A, B)` is controllable
and `Q, R` are positive definite. -/
theorem existsUnique_isStabilizingDARE_of_posDef {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hctrl : Matrix.IsControllable A B) :
    ∃! P : Matrix (Fin n) (Fin n) ℝ, Matrix.IsStabilizingDARE A B Q R P := by
  let Qsqrt : Matrix (Fin n) (Fin n) ℝ := Matrix.covSqrt Q
  have hQsqrt_symm : Qsqrt.IsSymm := Matrix.isSymm_covSqrt Q
  have hQsqrt_mul : Qsqrtᵀ * Qsqrt = Q := by
    rw [hQsqrt_symm.eq]
    exact hQ.posSemidef.covSqrt_mul_self
  have hQsqrt_pos : Qsqrt.PosDef := hQ.posDef_covSqrt
  have hobs : Matrix.IsObservable A Qsqrt := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have hx0 : Qsqrt *ᵥ x = 0 := by simpa only [pow_zero, Matrix.mul_one] using hx 0
    have hdot : x ⬝ᵥ (Qsqrt *ᵥ x) = 0 := by rw [hx0, dotProduct_zero]
    by_contra hne
    exact (hQsqrt_pos.dotProduct_mulVec_pos hne).ne' hdot
  rw [← hQsqrt_mul]
  exact Matrix.existsUnique_isStabilizingDARE hR hctrl.isStabilizable hobs.isDetectable

/-- Stabilizing DARE solution `P` defined as the Loewner limit of Riccati
iterations from `0`. -/
def dareP {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.loewnerLim (Matrix.riccatiIter A B Q R 0)

theorem dareP_def {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ) :
    dareP A B Q R = Matrix.loewnerLim (Matrix.riccatiIter A B Q R 0) := by
  rfl

/-- Under `Q.PosDef`, `R.PosDef`, and controllability of `(A, B)`, `dareP` is positive definite
and is the unique stabilizing DARE solution. -/
theorem dareP_isStabilizingDARE {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hctrl : Matrix.IsControllable A B) :
    Matrix.IsStabilizingDARE A B Q R (dareP A B Q R) ∧ (dareP A B Q R).PosDef := by
  let Qsqrt : Matrix (Fin n) (Fin n) ℝ := Matrix.covSqrt Q
  have hQsqrt_mul : Qsqrtᵀ * Qsqrt = Q := by
    rw [(Matrix.isSymm_covSqrt Q).eq]
    exact hQ.posSemidef.covSqrt_mul_self
  have hQsqrt_pos : Qsqrt.PosDef := hQ.posDef_covSqrt
  have hobs : Matrix.IsObservable A Qsqrt := by
    rw [Matrix.isObservable_iff_forall_eq_zero]
    intro x hx
    have hx0 : Qsqrt *ᵥ x = 0 := by simpa only [pow_zero, Matrix.mul_one] using hx 0
    by_contra hne
    exact (hQsqrt_pos.dotProduct_mulVec_pos hne).ne' (by rw [hx0, dotProduct_zero])
  have hdare := Matrix.isStabilizingDARE_loewnerLim_riccatiIter hR hctrl.isStabilizable
    hobs.isDetectable (C := Qsqrt)
  have hpos := Matrix.posDef_loewnerLim_riccatiIter_of_isObservable hR hctrl.isStabilizable hobs
  rw [hQsqrt_mul] at hdare hpos
  rw [dareP_def]
  exact ⟨hdare, hpos⟩

/-- Linear part `K₁^{lin} = (R + Bᵀ P B)⁻¹ Bᵀ P A`. -/
def linK1 {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin n) ℝ :=
  Matrix.lqrGain A B R (dareP A B Q R)

/-- Nonlinear-kernel part `K₂^{lin} = (R + Bᵀ P B)⁻¹ Bᵀ P C`. -/
def linK2 {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin d) ℝ :=
  (Matrix.lqrControlHessian B R (dareP A B Q R))⁻¹ * (Bᵀ * dareP A B Q R * C)

/-- Full LQR-based initialization `K^{lin} = (K₁^{lin}, K₂^{lin})`. -/
def linK {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin p) (Fin n ⊕ Fin d) ℝ :=
  Matrix.fromCols (linK1 A B Q R) (linK2 A B C Q R)

theorem linK1_def {n p : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ) :
    linK1 A B Q R = Matrix.lqrGain A B R (dareP A B Q R) := by
  rfl

theorem linK2_def {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) :
    linK2 A B C Q R =
      (Matrix.lqrControlHessian B R (dareP A B Q R))⁻¹ * (Bᵀ * dareP A B Q R * C) := by
  rfl

theorem linK_def {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) :
    linK A B C Q R = Matrix.fromCols (linK1 A B Q R) (linK2 A B C Q R) := by
  rfl

@[simp]
theorem k1_linK {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) :
    k1 (linK A B C Q R) = linK1 A B Q R := by
  rw [linK_def, k1_fromCols]

@[simp]
theorem k2_linK {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) :
    k2 (linK A B C Q R) = linK2 A B C Q R := by
  rw [linK_def, k2_fromCols]

/-- Problem scale constant `Γ = max {‖A‖₂, ‖B‖₂, ‖C‖₂, ‖K^{lin}‖_F, 1}` (`arxiv.tex:487`). -/
def Gamma {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) : ℝ :=
  max (max (max (max (Matrix.spectralNorm A) (Matrix.spectralNorm B))
    (Matrix.spectralNorm C)) ‖linK A B C Q R‖) 1

theorem gamma_def {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) :
    Gamma A B C Q R = max (max (max (max (Matrix.spectralNorm A) (Matrix.spectralNorm B))
      (Matrix.spectralNorm C)) ‖linK A B C Q R‖) 1 := by
  rfl

theorem one_le_gamma {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (C : Matrix (Fin n) (Fin d) ℝ) (Q : Matrix (Fin n) (Fin n) ℝ)
    (R : Matrix (Fin p) (Fin p) ℝ) :
    1 ≤ Gamma A B C Q R := by
  rw [gamma_def]; exact le_max_right _ _

theorem spectralNorm_A_le_gamma {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.spectralNorm A ≤ Gamma A B C Q R := by
  rw [gamma_def]
  exact (le_max_left _ _).trans <| (le_max_left _ _).trans <|
    (le_max_left _ _).trans <| le_max_left _ _

theorem spectralNorm_B_le_gamma {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.spectralNorm B ≤ Gamma A B C Q R := by
  rw [gamma_def]
  exact (le_max_right _ _).trans <| (le_max_left _ _).trans <|
    (le_max_left _ _).trans <| le_max_left _ _

theorem spectralNorm_C_le_gamma {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ) :
    Matrix.spectralNorm C ≤ Gamma A B C Q R := by
  rw [gamma_def]
  exact (le_max_right _ _).trans <| (le_max_left _ _).trans <| le_max_left _ _

theorem norm_linK_le_gamma {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    (Q : Matrix (Fin n) (Fin n) ℝ) (R : Matrix (Fin p) (Fin p) ℝ) :
    ‖linK A B C Q R‖ ≤ Gamma A B C Q R := by
  rw [gamma_def]
  exact (le_max_right _ _).trans <| le_max_left _ _

/-- Existence of stability constants `c₁^{lin} > 0`, `ρ₁^{lin} ∈ (0, 1)`, and `c₂^{lin} > 0`
for `K^{lin}` under Assumption 4.5 (`arxiv.tex:429`). -/
theorem exists_linInit_stability_constants {n p d : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin p) ℝ) (C : Matrix (Fin n) (Fin d) ℝ)
    {Q : Matrix (Fin n) (Fin n) ℝ} {R : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q.PosDef) (hR : R.PosDef) (hctrl : Matrix.IsControllable A B) :
    ∃ c₁Lin > 0, ∃ ρ₁Lin ∈ Set.Ioo (0 : ℝ) 1, ∃ c₂Lin > 0,
      linK A B C Q R ∈ Omega A B C c₁Lin ρ₁Lin c₂Lin := by
  have ⟨hdare, _⟩ := dareP_isStabilizingDARE A B hQ hR hctrl
  have hstab : (A - B * linK1 A B Q R).IsSchurStable := by
    rw [linK1_def]
    exact (Matrix.isStabilizingDARE_iff.mp hdare).2.2
  rw [Matrix.isSchurStable_iff_exists_mulVec_norm_bound] at hstab
  obtain ⟨M, hM, γ, hγ, hbound⟩ := hstab
  refine ⟨M, hM, γ, hγ, max (Matrix.spectralNorm (C - B * linK2 A B C Q R)) 1,
    by positivity, ?_⟩
  rw [mem_omega_iff, k1_linK, k2_linK]
  refine ⟨fun t _ ↦ ?_, le_max_left _ _⟩
  refine (Matrix.spectralNorm_le_iff (mul_nonneg hM.le (pow_nonneg hγ.1.le _))).mpr fun x ↦ ?_
  have hstep := hbound t x.ofLp
  have hvec : ((A - B * linK1 A B Q R) ^ t).toEuclideanLin x =
      WithLp.toLp 2 (((A - B * linK1 A B Q R) ^ t) *ᵥ x.ofLp) := by
    ext i; rfl
  rw [hvec]
  exact hstep

end Papers.arxiv_2303_08431

end
end
