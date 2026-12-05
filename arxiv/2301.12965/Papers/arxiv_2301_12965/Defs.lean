module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng Zhai, Hengchao Chen, Qiang Sun,
   "Quadratic Matrix Factorization with Applications to Manifold Learning", arXiv:2301.12965
   (v1), https://arxiv.org/abs/2301.12965. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import TauCeti.MeasureTheory.Measure.SymmetricMatrix.Basic

import Mathlib.Topology.Constructions.SumProd
import TauCeti.Topology.Instances.Matrix

/-!
# Quadratic Feature Liftings and Symmetric Tensors

Core index types, quadratic monomial and lifted feature maps `ψ` and `ξ`, and slice-wise symmetric
`D × d × d` tensors `B` with bilinear evaluations, matrix actions, and adjoints for Zhai, Chen,
and Sun, *Quadratic Matrix Factorization with Applications to Manifold Learning*
(`arXiv:2301.12965v1`), proved under standard Lean axioms.

## Main declarations

* `QuadIdx`, `FeatureIdx`: upper-triangular index set for quadratic monomials and full lifted
  feature index `[1, τᵀ, ψ(τ)ᵀ]ᵀ`.
* `psi`, `xi`: quadratic monomial map `ψ(τ)` and lifted feature vector `ξ(τ)`.
* `IsSymTensor`, `tensorEval`, `tensorAction`, `tensorAdjoint`: slice-wise symmetric `D × d × d`
  tensors `B`, bilinear action `B(τ, η)`, matrix action `B_η`, and adjoint `B^*(v)`.

## Source correspondence

* `manuscript.tex` (`arXiv:2301.12965v1`), Section `\ref{sec:notation}` and equations
  `\eqref{equ:F}`, `\eqref{xi}`, and `\eqref{equ:24}`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2301_12965

open Matrix

/-! ### 1. Quadratic and Lifted Feature Indices -/

/-- Upper-triangular pair index `(i, j)` with `i ≤ j` for quadratic monomials. -/
abbrev QuadIdx (d : ℕ) := TauCeti.upperTriangle d

/-- Lifted feature index `[1, τᵀ, ψ(τ)ᵀ]ᵀ` of cardinality `(2 + 3 * d + d ^ 2) / 2`. -/
abbrev FeatureIdx (d : ℕ) := Fin 1 ⊕ Fin d ⊕ QuadIdx d

/-- Cardinality of `QuadIdx d`: `d * (d + 1) / 2`. -/
theorem card_quadIdx (d : ℕ) : Fintype.card (QuadIdx d) = d * (d + 1) / 2 :=
  TauCeti.card_upperTriangle d

/-- Cardinality of `FeatureIdx d`: `(2 + 3 * d + d ^ 2) / 2`. -/
theorem card_featureIdx (d : ℕ) :
    Fintype.card (FeatureIdx d) = (2 + 3 * d + d ^ 2) / 2 := by
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_fin, Fintype.card_fin, card_quadIdx]
  have h : 2 + 3 * d + d ^ 2 = 2 * (1 + d) + d * (d + 1) := by ring
  rw [h, Nat.mul_add_div zero_lt_two]
  omega

/-- Canonical equivalence between `QuadIdx d` and `Fin (d * (d + 1) / 2)`. -/
def quadIdxEquivFin (d : ℕ) : QuadIdx d ≃ Fin (d * (d + 1) / 2) :=
  Fintype.equivFinOfCardEq (card_quadIdx d)

/-- Canonical equivalence between `FeatureIdx d` and `Fin ((2 + 3 * d + d ^ 2) / 2)`. -/
def featureIdxEquivFin (d : ℕ) : FeatureIdx d ≃ Fin ((2 + 3 * d + d ^ 2) / 2) :=
  Fintype.equivFinOfCardEq (card_featureIdx d)

/-! ### 2. Quadratic Feature Maps `psi` and `xi` -/

/-- Quadratic feature vector `ψ(τ)` collecting all `τ_i * τ_j` for `i ≤ j`. -/
def psi {d : ℕ} (tau : Fin d → ℝ) : QuadIdx d → ℝ :=
  fun ij ↦ tau ij.1.1 * tau ij.1.2

/-- Definitional expansion of `psi`. -/
theorem psi_def {d : ℕ} (tau : Fin d → ℝ) :
    psi tau = fun ij ↦ tau ij.1.1 * tau ij.1.2 := by rfl

@[simp]
theorem psi_apply {d : ℕ} (tau : Fin d → ℝ) (ij : QuadIdx d) :
    psi tau ij = tau ij.1.1 * tau ij.1.2 := by rfl

@[simp]
theorem psi_zero (d : ℕ) : psi (0 : Fin d → ℝ) = 0 := by
  ext ij; simp

/-- Continuity of the quadratic feature map `psi`. -/
theorem continuous_psi (d : ℕ) : Continuous (psi : (Fin d → ℝ) → QuadIdx d → ℝ) := by
  have h : (psi : (Fin d → ℝ) → QuadIdx d → ℝ) = fun tau ij ↦ tau ij.1.1 * tau ij.1.2 := by
    ext tau ij; rfl
  rw [h]; fun_prop

/-- Lifted feature vector `ξ(τ) = [1, τᵀ, ψ(τ)ᵀ]ᵀ`. -/
def xi {d : ℕ} (tau : Fin d → ℝ) : FeatureIdx d → ℝ
  | Sum.inl _ => 1
  | Sum.inr (Sum.inl i) => tau i
  | Sum.inr (Sum.inr ij) => psi tau ij

/-- Definitional expansion of `xi` by block cases. -/
theorem xi_def {d : ℕ} (tau : Fin d → ℝ) :
    xi tau = fun idx ↦ match idx with
      | Sum.inl _ => 1
      | Sum.inr (Sum.inl i) => tau i
      | Sum.inr (Sum.inr ij) => psi tau ij := by rfl

@[simp]
theorem xi_inl {d : ℕ} (tau : Fin d → ℝ) (i : Fin 1) : xi tau (Sum.inl i) = 1 := by rfl

@[simp]
theorem xi_inr_inl {d : ℕ} (tau : Fin d → ℝ) (i : Fin d) :
    xi tau (Sum.inr (Sum.inl i)) = tau i := by rfl

@[simp]
theorem xi_inr_inr {d : ℕ} (tau : Fin d → ℝ) (ij : QuadIdx d) :
    xi tau (Sum.inr (Sum.inr ij)) = psi tau ij := by rfl

/-- Continuity of the lifted feature map `xi`. -/
theorem continuous_xi (d : ℕ) : Continuous (xi : (Fin d → ℝ) → FeatureIdx d → ℝ) := by
  refine continuous_pi fun idx ↦ ?_
  rcases idx with _ | i | ij
  · simp only [xi_inl]; exact continuous_const
  · simp only [xi_inr_inl]; exact continuous_apply i
  · simp only [xi_inr_inr]; exact (continuous_apply ij).comp (continuous_psi d)

/-! ### 3. Symmetric Tensors, Actions, and Adjoints -/

/-- A `D × d × d` tensor `B` (modeled by its `D` slices `B k`) is symmetric if each slice
`B k` is a symmetric matrix. -/
def IsSymTensor {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ) : Prop :=
  ∀ k : Fin D, (B k).IsSymm

/-- Definitional characterization of `IsSymTensor`. -/
theorem isSymTensor_def {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ) :
    IsSymTensor B ↔ ∀ k : Fin D, (B k).IsSymm := by rfl

@[simp]
theorem isSymTensor_iff {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ) :
    IsSymTensor B ↔ ∀ k : Fin D, (B k).IsSymm := by rfl

/-- Bilinear evaluation `B(τ, η) ∈ ℝ^D` with `k`-th coordinate `τᵀ B_k η`. -/
def tensorEval {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (tau eta : Fin d → ℝ) : Fin D → ℝ :=
  fun k ↦ tau ⬝ᵥ (B k *ᵥ eta)

/-- Definitional expansion of `tensorEval`. -/
theorem tensorEval_def {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (tau eta : Fin d → ℝ) : tensorEval B tau eta = fun k ↦ tau ⬝ᵥ (B k *ᵥ eta) := by rfl

@[simp]
theorem tensorEval_apply {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (tau eta : Fin d → ℝ) (k : Fin D) :
    tensorEval B tau eta k = tau ⬝ᵥ (B k *ᵥ eta) := by rfl

/-- Symmetry of `tensorEval B tau eta` in `(tau, eta)` for a symmetric tensor `B`. -/
theorem tensorEval_symm {D d : ℕ} {B : Fin D → Matrix (Fin d) (Fin d) ℝ}
    (hB : IsSymTensor B) (tau eta : Fin d → ℝ) :
    tensorEval B tau eta = tensorEval B eta tau := by
  ext k
  simp only [tensorEval_apply, dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  rw [isSymTensor_iff] at hB
  rw [(hB k).apply i j]
  ring

@[simp]
theorem tensorEval_zero_left {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (eta : Fin d → ℝ) : tensorEval B 0 eta = 0 := by
  ext k; simp

@[simp]
theorem tensorEval_zero_right {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (tau : Fin d → ℝ) : tensorEval B tau 0 = 0 := by
  ext k; simp

/-- Left additivity of `tensorEval`. -/
theorem tensorEval_add_left {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (tau₁ tau₂ eta : Fin d → ℝ) :
    tensorEval B (tau₁ + tau₂) eta = tensorEval B tau₁ eta + tensorEval B tau₂ eta := by
  ext k; simp [add_dotProduct]

/-- Right additivity of `tensorEval`. -/
theorem tensorEval_add_right {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (tau eta₁ eta₂ : Fin d → ℝ) :
    tensorEval B tau (eta₁ + eta₂) = tensorEval B tau eta₁ + tensorEval B tau eta₂ := by
  ext k; simp [mulVec_add, dotProduct_add]

/-- Left negation of `tensorEval`. -/
@[simp]
theorem tensorEval_neg_left {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (tau eta : Fin d → ℝ) :
    tensorEval B (-tau) eta = -tensorEval B tau eta := by
  ext k; simp

/-- Right negation of `tensorEval`. -/
@[simp]
theorem tensorEval_neg_right {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (tau eta : Fin d → ℝ) :
    tensorEval B tau (-eta) = -tensorEval B tau eta := by
  ext k; simp [mulVec_neg]

/-- Left homogeneity of `tensorEval`. -/
theorem tensorEval_smul_left {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (a : ℝ) (tau eta : Fin d → ℝ) :
    tensorEval B (a • tau) eta = a • tensorEval B tau eta := by
  ext k; simp

/-- Right homogeneity of `tensorEval`. -/
theorem tensorEval_smul_right {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (a : ℝ) (tau eta : Fin d → ℝ) :
    tensorEval B tau (a • eta) = a • tensorEval B tau eta := by
  ext k; simp [mulVec_smul]

/-- Matrix action `B_η = [B_1 η, ..., B_D η]ᵀ ∈ ℝ^{D × d}`. -/
def tensorAction {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (eta : Fin d → ℝ) : Matrix (Fin D) (Fin d) ℝ :=
  Matrix.of fun k i ↦ (B k *ᵥ eta) i

/-- Definitional expansion of `tensorAction`. -/
theorem tensorAction_def {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (eta : Fin d → ℝ) :
    tensorAction B eta = Matrix.of fun k i ↦ (B k *ᵥ eta) i := by rfl

@[simp]
theorem tensorAction_apply {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (eta : Fin d → ℝ) (k : Fin D) (i : Fin d) :
    tensorAction B eta k i = (B k *ᵥ eta) i := by rfl

@[simp]
theorem tensorAction_zero {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ) :
    tensorAction B 0 = 0 := by
  ext k i; simp

/-- Additivity of `tensorAction`. -/
theorem tensorAction_add {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (eta₁ eta₂ : Fin d → ℝ) :
    tensorAction B (eta₁ + eta₂) = tensorAction B eta₁ + tensorAction B eta₂ := by
  ext k i; simp [mulVec_add]

/-- Negation of `tensorAction`. -/
@[simp]
theorem tensorAction_neg {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (eta : Fin d → ℝ) :
    tensorAction B (-eta) = -tensorAction B eta := by
  ext k i; simp [mulVec_neg]

/-- Homogeneity of `tensorAction`. -/
theorem tensorAction_smul {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (a : ℝ) (eta : Fin d → ℝ) :
    tensorAction B (a • eta) = a • tensorAction B eta := by
  ext k i; simp [mulVec_smul]

/-- Matrix-vector action `B_η τ = B(τ, η)`. -/
theorem tensorAction_mulVec {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (eta tau : Fin d → ℝ) :
    tensorAction B eta *ᵥ tau = tensorEval B tau eta := by
  ext k
  rw [mulVec, dotProduct_comm, tensorEval_apply]
  rfl

/-- Adjoint operator `B^*(v) = ∑ k, v_k B_k ∈ ℝ^{d × d}`. -/
def tensorAdjoint {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (v : Fin D → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ k : Fin D, v k • B k

/-- Definitional expansion of `tensorAdjoint`. -/
theorem tensorAdjoint_def {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (v : Fin D → ℝ) :
    tensorAdjoint B v = ∑ k : Fin D, v k • B k := by rfl

@[simp]
theorem tensorAdjoint_apply {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (v : Fin D → ℝ) (i j : Fin d) :
    tensorAdjoint B v i j = ∑ k : Fin D, v k * B k i j := by
  simp [tensorAdjoint, Matrix.sum_apply]

@[simp]
theorem tensorAdjoint_zero {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ) :
    tensorAdjoint B 0 = 0 := by
  ext i j; simp

/-- Additivity of `tensorAdjoint`. -/
theorem tensorAdjoint_add {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (u v : Fin D → ℝ) :
    tensorAdjoint B (u + v) = tensorAdjoint B u + tensorAdjoint B v := by
  ext i j; simp [add_mul, Finset.sum_add_distrib]

/-- Negation of `tensorAdjoint`. -/
@[simp]
theorem tensorAdjoint_neg {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (v : Fin D → ℝ) :
    tensorAdjoint B (-v) = -tensorAdjoint B v := by
  ext i j; simp

/-- Subtraction of `tensorAdjoint`. -/
theorem tensorAdjoint_sub {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (u v : Fin D → ℝ) :
    tensorAdjoint B (u - v) = tensorAdjoint B u - tensorAdjoint B v := by
  ext i j; simp [sub_mul, Finset.sum_sub_distrib]

/-- Homogeneity of `tensorAdjoint`. -/
theorem tensorAdjoint_smul {D d : ℕ} (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (a : ℝ) (v : Fin D → ℝ) :
    tensorAdjoint B (a • v) = a • tensorAdjoint B v := by
  ext i j; simp [Finset.mul_sum, mul_assoc]

/-- Symmetry of `tensorAdjoint B v` when `B` is symmetric. -/
theorem isSymm_tensorAdjoint {D d : ℕ} {B : Fin D → Matrix (Fin d) (Fin d) ℝ}
    (hB : IsSymTensor B) (v : Fin D → ℝ) : (tensorAdjoint B v).IsSymm := by
  ext i j
  simp only [transpose_apply, tensorAdjoint_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [(hB k).apply i j]

/-- Adjoint identity `τᵀ B^*(v) η = vᵀ B(τ, η)`. -/
theorem dotProduct_tensorAdjoint_mulVec {D d : ℕ}
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (v : Fin D → ℝ) (tau eta : Fin d → ℝ) :
    tau ⬝ᵥ (tensorAdjoint B v *ᵥ eta) = v ⬝ᵥ tensorEval B tau eta := by
  simp only [dotProduct, mulVec, tensorAdjoint_apply, tensorEval_apply, Finset.sum_mul,
    Finset.mul_sum]
  trans ∑ k : Fin D, ∑ i : Fin d, ∑ j : Fin d, tau i * (v k * B k i j * eta j)
  · rw [Finset.sum_congr rfl fun i _ ↦
      Finset.sum_comm (f := fun (j : Fin d) (k : Fin D) ↦ tau i * (v k * B k i j * eta j))]
    exact Finset.sum_comm
      (f := fun (i : Fin d) (k : Fin D) ↦ ∑ j : Fin d, tau i * (v k * B k i j * eta j))
  · refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ by ring

/-- Transpose action identity `B_ηᵀ *ᵥ v = B^*(v) *ᵥ η`. -/
theorem tensorAction_transpose_mulVec {D d : ℕ}
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ) (v : Fin D → ℝ) (eta : Fin d → ℝ) :
    (tensorAction B eta)ᵀ *ᵥ v = tensorAdjoint B v *ᵥ eta := by
  ext i
  simp only [mulVec, dotProduct, transpose_apply, tensorAction_apply, tensorAdjoint_apply,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

/-- Transpose inner-product identity `uᵀ B_ηᵀ v = uᵀ B^*(v) η`. -/
theorem dotProduct_tensorAction_transpose {D d : ℕ}
    (B : Fin D → Matrix (Fin d) (Fin d) ℝ)
    (u : Fin d → ℝ) (v : Fin D → ℝ) (eta : Fin d → ℝ) :
    u ⬝ᵥ ((tensorAction B eta)ᵀ *ᵥ v) = u ⬝ᵥ (tensorAdjoint B v *ᵥ eta) := by
  rw [tensorAction_transpose_mulVec]

end Papers.arxiv_2301_12965
