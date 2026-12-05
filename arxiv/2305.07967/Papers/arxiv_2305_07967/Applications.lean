module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jayadev Naram, Tanmay Kumar Sinha, Pawan
   Kumar, "Structured Low-Rank Tensor Learning", arXiv:2305.07967 (v1),
   https://arxiv.org/abs/2305.07967v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07967.DualFramework

/-!
# Applications: Nonnegative and Hankel Tensor Completion

This module formalizes Section 6 of Jayadev Naram, Tanmay Kumar Sinha, and Pawan Kumar,
*Structured Low-Rank Tensor Learning* (`arXiv:2305.07967v1`), covering Nonnegative Tensor
Completion (Section 6.1), Hankel Tensor Completion (Section 6.2), and concrete non-vacuity and
duality-cone witnesses.

## Main declarations

* `Papers.arxiv_2305_07967.IsNonnegTensor`, `Papers.arxiv_2305_07967.nonnegTensorCone`,
  `Papers.arxiv_2305_07967.isStructuralAdjoint_id`,
  `Papers.arxiv_2305_07967.isStructurallyFeasible_id_iff_isNonnegTensor`,
  `Papers.arxiv_2305_07967.nonnegInnerObjective`,
  `Papers.arxiv_2305_07967.fixedRankInnerObjective_id_eq_nonnegInnerObjective`,
  `Papers.arxiv_2305_07967.nonnegZLeastSquaresObjective`,
  `Papers.arxiv_2305_07967.nonnegSLeastSquaresObjective`: Section 6.1 nonnegative tensor
  completion cone, self-adjoint identity structural operator, inner objective (11), and
  alternating least-squares characterizations in $\mathcal{Z}$ and $\mathcal{S}$.
* `Papers.arxiv_2305_07967.IsValidHankelWindow`, `Papers.arxiv_2305_07967.hankelTransform`,
  `Papers.arxiv_2305_07967.hankelTransformLinearMap`,
  `Papers.arxiv_2305_07967.hankelEvenModeUnfold`, `Papers.arxiv_2305_07967.hankelModeUnfold`,
  `Papers.arxiv_2305_07967.hankelPrimalObjective`, `Papers.arxiv_2305_07967.hankelAdjoint`,
  `Papers.arxiv_2305_07967.hankelAdjointLinearMap`,
  `Papers.arxiv_2305_07967.hankelPrimalObjective_eq_sInf_hankelRewrittenPrimalObjective`,
  `Papers.arxiv_2305_07967.inner_hankelTransform_eq_frobeniusInner_hankelAdjoint`,
  `Papers.arxiv_2305_07967.hankelInnerObjective`: Section 6.2 multi-way Hankel transform
  $\mathcal{H}_\tau$, its mode-$2k$ unfolding $\mathcal{H}_{2k}$, exact anti-diagonal summation
  adjoint $\mathcal{H}_\tau^*$, primal objective (12), Lemma 1 variational equivalence, constrained
  inner dual objective (14), and Lagrangian weak/strong duality theorems.
* `Papers.arxiv_2305_07967.exists_nondegenerate_tensor_completion_witness`,
  `Papers.arxiv_2305_07967.exists_unconstrained_dual_multiplier_violates_inequality_duality`,
  `Papers.arxiv_2305_07967.exists_unhalved_primal_ne_rewritten_primal`: concrete order-$2$
  ($2 \times 2$) non-vacuity, unconstrained-multiplier, and factor-of-2 regularizer witnesses.

## Source correspondence

* `main_arxiv.tex`, Section 6.1 (,
  , ,
  lines 310–333) and Section 6.2 (,
  ,
  , lines 335–357).
-/

public section

noncomputable section

namespace Papers.arxiv_2305_07967

open Matrix
open scoped BigOperators InnerProductSpace MatrixOrder

/-! ### 1. Section 6.1: Nonnegative Tensor Completion -/

section NonnegativeTensorCompletion

variable {K : ℕ} {n : Fin K → ℕ}

/-- Entrywise nonnegativity predicate $\mathcal{S} \ge 0$ for an order-$K$ tensor
$\mathcal{S} \in \mathbb{R}^{n_1 \times \cdots \times n_K}$ (Section 6.1, equations (9) and (11),
, ). -/
def IsNonnegTensor (S : ((k : Fin K) → Fin (n k)) → ℝ) : Prop := 0 ≤ S

/-- Definitional expansion of `IsNonnegTensor`. -/
theorem isNonnegTensor_def (S : ((k : Fin K) → Fin (n k)) → ℝ) :
    IsNonnegTensor S ↔ 0 ≤ S := Iff.rfl

/-- Simplification equivalence for `IsNonnegTensor`. -/
@[simp, grind =] theorem isNonnegTensor_iff {S : ((k : Fin K) → Fin (n k)) → ℝ} :
    IsNonnegTensor S ↔ 0 ≤ S := Iff.rfl

/-- Pointwise characterization of `IsNonnegTensor`: $\mathcal{S} \ge 0 \iff \forall i,\; 0 \le
\mathcal{S}_i$. -/
theorem isNonnegTensor_iff_forall {S : ((k : Fin K) → Fin (n k)) → ℝ} :
    IsNonnegTensor S ↔ ∀ i : (k : Fin K) → Fin (n k), 0 ≤ S i := by
  rw [isNonnegTensor_def]; rfl

/-- The nonnegative tensor cone
$\mathbb{R}_+^{n_1 \times \cdots \times n_K} = \{\mathcal{S} \in
\mathbb{R}^{n_1 \times \cdots \times n_K} : \mathcal{S} \ge 0\}$ (Section 6.1, line 329). -/
def nonnegTensorCone : Set (((k : Fin K) → Fin (n k)) → ℝ) := {S | IsNonnegTensor S}

/-- Definitional expansion of `nonnegTensorCone`. -/
theorem nonnegTensorCone_def : nonnegTensorCone (n := n) = {S | IsNonnegTensor S} := by rfl

/-- Membership in `nonnegTensorCone` unfolds to `IsNonnegTensor`. -/
@[simp, grind =] theorem mem_nonnegTensorCone_iff {S : ((k : Fin K) → Fin (n k)) → ℝ} :
    S ∈ nonnegTensorCone ↔ IsNonnegTensor S := Iff.rfl

/-- The zero tensor belongs to `nonnegTensorCone`. -/
theorem zero_mem_nonnegTensorCone : (0 : ((k : Fin K) → Fin (n k)) → ℝ) ∈ nonnegTensorCone := by
  simp

/-- The identity linear map $A = \mathrm{id}$ on $\mathbb{R}^{n_1 \times \cdots \times n_K}$ is
self-adjoint with respect to the dot product and `Matrix.frobeniusInner`. -/
theorem isStructuralAdjoint_id :
    IsStructuralAdjoint
      (LinearMap.id : (((k : Fin K) → Fin (n k)) → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
      LinearMap.id := by
  rw [isStructuralAdjoint_def]; intro s W; simp [dotProduct, Matrix.frobeniusInner_def]

/-- Structural feasibility under $A = \mathrm{id}$ coincides with the nonnegativity constraint
$\sum_{k=1}^K \mathcal{W}^{(k)} \ge 0$ of equation (9). -/
theorem isStructurallyFeasible_id_iff_isNonnegTensor
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ) :
    IsStructurallyFeasible
      (LinearMap.id : (((k : Fin K) → Fin (n k)) → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
      W_comp ↔ IsNonnegTensor (∑ k : Fin K, W_comp k) := by
  rw [isStructurallyFeasible_iff, isNonnegTensor_iff, LinearMap.id_apply]

/-- The nonnegative tensor completion inner objective function of equation (11)
(, Section 6.1, line 328). -/
def nonnegInnerObjective {r : Fin K → ℕ} (C : ℝ) (lam : Fin K → ℝ)
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ) (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z S : ((k : Fin K) → Fin (n k)) → ℝ) : ℝ :=
  Matrix.frobeniusInner Z Y_Ω - (1 / (4 * C)) * Matrix.frobeniusNorm Z ^ 2 -
    ∑ k : Fin K, (lam k / 2) *
      matNormSq ((U k)ᵀ * Matrix.modeUnfold k Z + (U k)ᵀ * Matrix.modeUnfold k S)

/-- Definitional expansion of `nonnegInnerObjective`. -/
theorem nonnegInnerObjective_def {r : Fin K → ℕ} (C : ℝ) (lam : Fin K → ℝ)
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ) (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (Z S : ((k : Fin K) → Fin (n k)) → ℝ) :
    nonnegInnerObjective C lam Y_Ω U Z S =
      Matrix.frobeniusInner Z Y_Ω - (1 / (4 * C)) * Matrix.frobeniusNorm Z ^ 2 -
        ∑ k : Fin K, (lam k / 2) *
          matNormSq ((U k)ᵀ * Matrix.modeUnfold k Z + (U k)ᵀ * Matrix.modeUnfold k S) := by rfl

/-- Specializing `fixedRankInnerObjective` to $A^* = \mathrm{id}$ yields `nonnegInnerObjective`. -/
theorem fixedRankInnerObjective_id_eq_nonnegInnerObjective {r : Fin K → ℕ} (C : ℝ)
    (lam : Fin K → ℝ) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ) (Z S : ((k : Fin K) → Fin (n k)) → ℝ) :
    fixedRankInnerObjective C lam Y_Ω
      (LinearMap.id : (((k : Fin K) → Fin (n k)) → ℝ) →ₗ[ℝ] (((k : Fin K) → Fin (n k)) → ℝ))
      U Z S = nonnegInnerObjective C lam Y_Ω U Z S := by
  rw [fixedRankInnerObjective_def, nonnegInnerObjective_def]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [LinearMap.id_apply, Matrix.mul_add]

/-- The unconstrained least-squares subproblem objective in $\mathcal{Z}$ when solving problem (11)
by alternating optimization with $U$ and $\mathcal{S}$ fixed (Section 6.1, line 331). -/
def nonnegZLeastSquaresObjective {r : Fin K → ℕ} (C : ℝ) (lam : Fin K → ℝ)
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ) (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (S Z : ((k : Fin K) → Fin (n k)) → ℝ) : ℝ :=
  (1 / (4 * C)) * Matrix.frobeniusNorm Z ^ 2 +
    (∑ k : Fin K, (lam k / 2) *
      matNormSq ((U k)ᵀ * Matrix.modeUnfold k Z + (U k)ᵀ * Matrix.modeUnfold k S)) -
    Matrix.frobeniusInner Z Y_Ω

/-- Definitional expansion of `nonnegZLeastSquaresObjective`. -/
theorem nonnegZLeastSquaresObjective_def {r : Fin K → ℕ} (C : ℝ) (lam : Fin K → ℝ)
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ) (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ)
    (S Z : ((k : Fin K) → Fin (n k)) → ℝ) :
    nonnegZLeastSquaresObjective C lam Y_Ω U S Z =
      (1 / (4 * C)) * Matrix.frobeniusNorm Z ^ 2 +
        (∑ k : Fin K, (lam k / 2) *
          matNormSq ((U k)ᵀ * Matrix.modeUnfold k Z + (U k)ᵀ * Matrix.modeUnfold k S)) -
        Matrix.frobeniusInner Z Y_Ω := by rfl

/-- `nonnegInnerObjective` is the negation of `nonnegZLeastSquaresObjective`. -/
theorem nonnegInnerObjective_eq_neg_nonnegZLeastSquaresObjective {r : Fin K → ℕ} (C : ℝ)
    (lam : Fin K → ℝ) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ) (Z S : ((k : Fin K) → Fin (n k)) → ℝ) :
    nonnegInnerObjective C lam Y_Ω U Z S = -nonnegZLeastSquaresObjective C lam Y_Ω U S Z := by
  rw [nonnegInnerObjective_def, nonnegZLeastSquaresObjective_def]; ring

/-- Alternating optimization in $\mathcal{Z}$ (Section 6.1, line 331): maximizing
`nonnegInnerObjective` over $\mathcal{Z} \in \mathcal{C}(\Omega)$ is equivalent to minimizing
`nonnegZLeastSquaresObjective` over $\mathcal{Z} \in \mathcal{C}(\Omega)$. -/
theorem max_nonnegInnerObjective_z_iff_min_nonnegZLeastSquaresObjective {r : Fin K → ℕ} (C : ℝ)
    (lam : Fin K → ℝ) (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ) (S Z : ((k : Fin K) → Fin (n k)) → ℝ) :
    (∀ Z' ∈ obsSubspace Ω,
      nonnegInnerObjective C lam Y_Ω U Z' S ≤ nonnegInnerObjective C lam Y_Ω U Z S) ↔
    (∀ Z' ∈ obsSubspace Ω,
      nonnegZLeastSquaresObjective C lam Y_Ω U S Z ≤
        nonnegZLeastSquaresObjective C lam Y_Ω U S Z') := by
  refine ⟨fun h Z' hZ' ↦ ?_, fun h Z' hZ' ↦ ?_⟩ <;>
  · have hle := h Z' hZ'
    rw [nonnegInnerObjective_eq_neg_nonnegZLeastSquaresObjective,
      nonnegInnerObjective_eq_neg_nonnegZLeastSquaresObjective] at *
    linarith

/-- The nonnegative least-squares (NNLS) subproblem objective in $\mathcal{S} \in
\mathbb{R}_+^{n_1 \times \cdots \times n_K}$ when solving problem (11) with $U$ and $\mathcal{Z}$
fixed (Section 6.1, line 331). -/
def nonnegSLeastSquaresObjective {r : Fin K → ℕ} (lam : Fin K → ℝ)
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ) (Z S : ((k : Fin K) → Fin (n k)) → ℝ) :
    ℝ :=
  ∑ k : Fin K, (lam k / 2) *
    matNormSq ((U k)ᵀ * Matrix.modeUnfold k S + (U k)ᵀ * Matrix.modeUnfold k Z)

/-- Definitional expansion of `nonnegSLeastSquaresObjective`. -/
theorem nonnegSLeastSquaresObjective_def {r : Fin K → ℕ} (lam : Fin K → ℝ)
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ) (Z S : ((k : Fin K) → Fin (n k)) → ℝ) :
    nonnegSLeastSquaresObjective lam U Z S =
      ∑ k : Fin K, (lam k / 2) *
        matNormSq ((U k)ᵀ * Matrix.modeUnfold k S + (U k)ᵀ * Matrix.modeUnfold k Z) := by rfl

/-- Decomposition of `nonnegInnerObjective` into the $\mathcal{S}$-independent observation term and
`nonnegSLeastSquaresObjective`. -/
theorem nonnegInnerObjective_eq_sub_nonnegSLeastSquaresObjective {r : Fin K → ℕ} (C : ℝ)
    (lam : Fin K → ℝ) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ) (Z S : ((k : Fin K) → Fin (n k)) → ℝ) :
    nonnegInnerObjective C lam Y_Ω U Z S =
      (Matrix.frobeniusInner Z Y_Ω - (1 / (4 * C)) * Matrix.frobeniusNorm Z ^ 2) -
        nonnegSLeastSquaresObjective lam U Z S := by
  rw [nonnegInnerObjective_def, nonnegSLeastSquaresObjective_def]
  congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [add_comm ((U k)ᵀ * Matrix.modeUnfold k Z)]

/-- Alternating optimization in $\mathcal{S}$ (Section 6.1, line 331): maximizing
`nonnegInnerObjective` over $\mathcal{S} \in \mathbb{R}_+^{n_1 \times \cdots \times n_K}$ is
equivalent to minimizing `nonnegSLeastSquaresObjective` over $\mathcal{S} \in
\mathbb{R}_+^{n_1 \times \cdots \times n_K}$. -/
theorem max_nonnegInnerObjective_s_iff_min_nonnegSLeastSquaresObjective {r : Fin K → ℕ} (C : ℝ)
    (lam : Fin K → ℝ) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (U : (k : Fin K) → Matrix (Fin (n k)) (Fin (r k)) ℝ) (Z S : ((k : Fin K) → Fin (n k)) → ℝ) :
    (∀ S' ∈ nonnegTensorCone,
      nonnegInnerObjective C lam Y_Ω U Z S' ≤ nonnegInnerObjective C lam Y_Ω U Z S) ↔
    (∀ S' ∈ nonnegTensorCone,
      nonnegSLeastSquaresObjective lam U Z S ≤ nonnegSLeastSquaresObjective lam U Z S') := by
  refine ⟨fun h S' hS' ↦ ?_, fun h S' hS' ↦ ?_⟩ <;>
  · have hle := h S' hS'
    rw [nonnegInnerObjective_eq_sub_nonnegSLeastSquaresObjective,
      nonnegInnerObjective_eq_sub_nonnegSLeastSquaresObjective] at *
    linarith

end NonnegativeTensorCompletion

/-! ### 2. Section 6.2: Hankel Tensor Completion -/

section HankelTensorCompletion

variable {K : ℕ} {n τ : Fin K → ℕ}

/-- Validity predicate $1 \le \tau_k \le n_k$ for the Hankel duplication parameter
$\tau = (\tau_1, \dots, \tau_K)$ (Section 6.2, line 341). -/
def IsValidHankelWindow (n τ : Fin K → ℕ) : Prop := ∀ k : Fin K, 1 ≤ τ k ∧ τ k ≤ n k

/-- Definitional expansion of `IsValidHankelWindow`. -/
theorem isValidHankelWindow_def (n τ : Fin K → ℕ) :
    IsValidHankelWindow n τ ↔ ∀ k : Fin K, 1 ≤ τ k ∧ τ k ≤ n k := Iff.rfl

/-- Simplification equivalence for `IsValidHankelWindow`. -/
@[simp, grind =] theorem isValidHankelWindow_iff :
    IsValidHankelWindow n τ ↔ ∀ k : Fin K, 1 ≤ τ k ∧ τ k ≤ n k := Iff.rfl

/-- The Hankel anti-diagonal index map sending $p_k = (j_k, l_k)$ to $i_k = j_k + l_k$. -/
def hankelIndex (hτ : IsValidHankelWindow n τ)
    (p : (k : Fin K) → Fin (τ k) × Fin (n k - τ k + 1)) : (k : Fin K) → Fin (n k) :=
  fun k ↦ ⟨(p k).1.1 + (p k).2.1, by
    have h1 := (p k).1.2; have h2 := (p k).2.2; have h3 := (hτ k).2; omega⟩

/-- Coordinate evaluation of `hankelIndex`. -/
@[simp, grind =] theorem hankelIndex_val (hτ : IsValidHankelWindow n τ)
    (p : (k : Fin K) → Fin (τ k) × Fin (n k - τ k + 1)) (k : Fin K) :
    (hankelIndex hτ p k : ℕ) = (p k).1.1 + (p k).2.1 := by rfl

/-- Characterization of `hankelIndex hτ p = i` by modewise anti-diagonal equations
$j_k + l_k = i_k$. -/
theorem hankelIndex_eq_iff (hτ : IsValidHankelWindow n τ)
    (p : (k : Fin K) → Fin (τ k) × Fin (n k - τ k + 1)) (i : (k : Fin K) → Fin (n k)) :
    hankelIndex hτ p = i ↔ ∀ k : Fin K, (p k).1.1 + (p k).2.1 = (i k : ℕ) :=
  ⟨fun h k ↦ by rw [← h]; rfl, fun h ↦ funext fun k ↦ Fin.ext (h k)⟩

/-- The multi-way Hankel transform $\mathcal{H}_\tau$ (Section 6.2, line 341). -/
def hankelTransform (hτ : IsValidHankelWindow n τ) (W : ((k : Fin K) → Fin (n k)) → ℝ) :
    ((k : Fin K) → Fin (τ k) × Fin (n k - τ k + 1)) → ℝ :=
  fun p ↦ W (hankelIndex hτ p)

/-- Definitional expansion of `hankelTransform`. -/
theorem hankelTransform_def (hτ : IsValidHankelWindow n τ) (W : ((k : Fin K) → Fin (n k)) → ℝ)
    (p : (k : Fin K) → Fin (τ k) × Fin (n k - τ k + 1)) :
    hankelTransform hτ W p = W (hankelIndex hτ p) := by rfl

/-- Bundled linear map for the multi-way Hankel transform $\mathcal{H}_\tau$. -/
def hankelTransformLinearMap (hτ : IsValidHankelWindow n τ) :
    (((k : Fin K) → Fin (n k)) → ℝ) →ₗ[ℝ]
      (((k : Fin K) → Fin (τ k) × Fin (n k - τ k + 1)) → ℝ) where
  toFun := hankelTransform hτ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Applying `hankelTransformLinearMap` evaluates `hankelTransform`. -/
@[simp] theorem hankelTransformLinearMap_apply (hτ : IsValidHankelWindow n τ)
    (W : ((k : Fin K) → Fin (n k)) → ℝ) :
    hankelTransformLinearMap hτ W = hankelTransform hτ W := by rfl

/-- Mode-$2k$ unfolding $S_{2k}$ of an order-$2K$ tensor $\mathcal{S}$ in the Hankel codomain,
with row dimension $n_k - \tau_k + 1$ matching $U_k \in S_{r_k}^{n_k - \tau_k + 1}$ in
equations (13)–(14). -/
def hankelEvenModeUnfold (k : Fin K)
    (S : ((j : Fin K) → Fin (τ j) × Fin (n j - τ j + 1)) → ℝ) :
    Matrix (Fin (n k - τ k + 1))
      (Fin (τ k) × ((j : {j : Fin K // j ≠ k}) → Fin (τ j) × Fin (n j - τ j + 1))) ℝ :=
  fun l_k col ↦ S fun j ↦ if h : j = k then h ▸ (col.1, l_k) else col.2 ⟨j, h⟩

/-- Definitional expansion of `hankelEvenModeUnfold`. -/
theorem hankelEvenModeUnfold_def (k : Fin K)
    (S : ((j : Fin K) → Fin (τ j) × Fin (n j - τ j + 1)) → ℝ) (l_k : Fin (n k - τ k + 1))
    (col : Fin (τ k) × ((j : {j : Fin K // j ≠ k}) → Fin (τ j) × Fin (n j - τ j + 1))) :
    hankelEvenModeUnfold k S l_k col =
      S fun j ↦ if h : j = k then h ▸ (col.1, l_k) else col.2 ⟨j, h⟩ := by rfl

/-- Mode-$2k$ unfolding `hankelEvenModeUnfold k` is a Frobenius inner-product isometry:
$\langle S_{2k}, T_{2k} \rangle_F = \langle \mathcal{S}, \mathcal{T} \rangle$. -/
theorem matInner_hankelEvenModeUnfold (k : Fin K)
    (S T : ((j : Fin K) → Fin (τ j) × Fin (n j - τ j + 1)) → ℝ) :
    matInner (hankelEvenModeUnfold k S) (hankelEvenModeUnfold k T) =
      Matrix.frobeniusInner S T := by
  rw [matInner_eq_sum, Matrix.frobeniusInner_def, ← Fintype.sum_prod_type']
  let e1 : Fin (n k - τ k + 1) ×
      (Fin (τ k) × ((j : {j : Fin K // j ≠ k}) → Fin (τ j) × Fin (n j - τ j + 1))) ≃
      (Fin (τ k) × Fin (n k - τ k + 1)) ×
        ((j : {j : Fin K // j ≠ k}) → Fin (τ j) × Fin (n j - τ j + 1)) :=
    { toFun := fun ⟨l_k, j_k, rest⟩ ↦ ((j_k, l_k), rest)
      invFun := fun ⟨⟨j_k, l_k⟩, rest⟩ ↦ (l_k, j_k, rest)
      left_inv := fun ⟨_, _, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let e2 : (Fin (τ k) × Fin (n k - τ k + 1)) ×
      ((j : {j : Fin K // j ≠ k}) → Fin (τ j) × Fin (n j - τ j + 1)) ≃
      ((j : Fin K) → Fin (τ j) × Fin (n j - τ j + 1)) :=
    (Equiv.piSplitAt k (fun j ↦ Fin (τ j) × Fin (n j - τ j + 1))).symm
  refine Fintype.sum_equiv (e1.trans e2) _ _ fun ⟨l_k, j_k, rest⟩ ↦ ?_
  have he : (e1.trans e2) (l_k, j_k, rest) =
      fun j ↦ if h : j = k then h ▸ (j_k, l_k) else rest ⟨j, h⟩ := by
    refine funext fun j ↦ ?_
    by_cases h : j = k
    · subst h; simp [e1, e2, Equiv.piSplitAt]
    · simp [e1, e2, Equiv.piSplitAt, h]
  rw [hankelEvenModeUnfold_def, hankelEvenModeUnfold_def, he]

/-- The mode-$2k$ unfolded Hankel operator $\mathcal{H}_{2k} = \mathrm{unfold}_{2k} \circ
\mathcal{H}_\tau$ appearing in the Hankel primal problem (12). -/
def hankelModeUnfold (hτ : IsValidHankelWindow n τ) (k : Fin K)
    (W : ((j : Fin K) → Fin (n j)) → ℝ) :
    Matrix (Fin (n k - τ k + 1))
      (Fin (τ k) × ((j : {j : Fin K // j ≠ k}) → Fin (τ j) × Fin (n j - τ j + 1))) ℝ :=
  hankelEvenModeUnfold k (hankelTransform hτ W)

/-- Definitional expansion of `hankelModeUnfold`. -/
theorem hankelModeUnfold_def (hτ : IsValidHankelWindow n τ) (k : Fin K)
    (W : ((j : Fin K) → Fin (n j)) → ℝ) :
    hankelModeUnfold hτ k W = hankelEvenModeUnfold k (hankelTransform hτ W) := by rfl

/-- The Hankel tensor completion primal objective function of equation (12)
(, Section 6.2, line 339) with weight $1/(2\lambda_k)$. -/
def hankelPrimalObjective (hτ : IsValidHankelWindow n τ) (C : ℝ) (lam : Fin K → ℝ)
    (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ) : ℝ :=
  C * Matrix.frobeniusNorm (obsProj Ω (∑ k : Fin K, W_comp k) - Y_Ω) ^ 2 +
    ∑ k : Fin K, (1 / (2 * lam k)) * Matrix.nuclearNorm (hankelModeUnfold hτ k (W_comp k)) ^ 2

/-- Definitional expansion of `hankelPrimalObjective`. -/
theorem hankelPrimalObjective_def (hτ : IsValidHankelWindow n τ) (C : ℝ) (lam : Fin K → ℝ)
    (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ) :
    hankelPrimalObjective hτ C lam Ω Y_Ω W_comp =
      C * Matrix.frobeniusNorm (obsProj Ω (∑ k : Fin K, W_comp k) - Y_Ω) ^ 2 +
        ∑ k : Fin K, (1 / (2 * lam k)) *
          Matrix.nuclearNorm (hankelModeUnfold hτ k (W_comp k)) ^ 2 := by rfl

/-- The unhalved Hankel primal objective as printed in display (12) (,
line 339) with weight $1/\lambda_k$. -/
def unhalvedHankelPrimalObjective (hτ : IsValidHankelWindow n τ) (C : ℝ) (lam : Fin K → ℝ)
    (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ) : ℝ :=
  C * Matrix.frobeniusNorm (obsProj Ω (∑ k : Fin K, W_comp k) - Y_Ω) ^ 2 +
    ∑ k : Fin K, (1 / lam k) * Matrix.nuclearNorm (hankelModeUnfold hτ k (W_comp k)) ^ 2

/-- Definitional expansion of `unhalvedHankelPrimalObjective`. -/
theorem unhalvedHankelPrimalObjective_def (hτ : IsValidHankelWindow n τ) (C : ℝ)
    (lam : Fin K → ℝ) (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ) :
    unhalvedHankelPrimalObjective hτ C lam Ω Y_Ω W_comp =
      C * Matrix.frobeniusNorm (obsProj Ω (∑ k : Fin K, W_comp k) - Y_Ω) ^ 2 +
        ∑ k : Fin K, (1 / lam k) *
          Matrix.nuclearNorm (hankelModeUnfold hτ k (W_comp k)) ^ 2 := by rfl

/-- Rewritten Hankel primal objective obtained by applying Lemma 1
to each mode-$2k$ Hankel unfolding $\mathcal{H}_{2k}(\mathcal{W}^{(k)})$ with
$\Theta_k \in P^{n_k - \tau_k + 1}$. -/
def hankelRewrittenPrimalObjective (hτ : IsValidHankelWindow n τ) (C : ℝ) (lam : Fin K → ℝ)
    (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (Θ : (k : Fin K) → Matrix (Fin (n k - τ k + 1)) (Fin (n k - τ k + 1)) ℝ)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ) : ℝ :=
  C * Matrix.frobeniusNorm (obsProj Ω (∑ k : Fin K, W_comp k) - Y_Ω) ^ 2 +
    ∑ k : Fin K, (1 / (2 * lam k)) *
      matInner ((Θ k).hermitianPseudoInverse * hankelModeUnfold hτ k (W_comp k))
        (hankelModeUnfold hτ k (W_comp k))

/-- Definitional expansion of `hankelRewrittenPrimalObjective`. -/
theorem hankelRewrittenPrimalObjective_def (hτ : IsValidHankelWindow n τ) (C : ℝ)
    (lam : Fin K → ℝ) (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (Θ : (k : Fin K) → Matrix (Fin (n k - τ k + 1)) (Fin (n k - τ k + 1)) ℝ)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ) :
    hankelRewrittenPrimalObjective hτ C lam Ω Y_Ω Θ W_comp =
      C * Matrix.frobeniusNorm (obsProj Ω (∑ k : Fin K, W_comp k) - Y_Ω) ^ 2 +
        ∑ k : Fin K, (1 / (2 * lam k)) *
          matInner ((Θ k).hermitianPseudoInverse * hankelModeUnfold hτ k (W_comp k))
            (hankelModeUnfold hτ k (W_comp k)) := by rfl

/-- Pointwise Lemma 1 lower bound for Hankel tensor completion (Section 6.2, equation (12)):
for $\lambda_k > 0$, $\Theta_k \in P^{n_k - \tau_k + 1}$, and
$\mathrm{range}(\mathcal{H}_{2k}(\mathcal{W}^{(k)})) \subseteq \mathrm{range}(\Theta_k)$,
`hankelPrimalObjective ≤ hankelRewrittenPrimalObjective`. -/
theorem hankelPrimalObjective_le_hankelRewrittenPrimalObjective (hτ : IsValidHankelWindow n τ)
    (C : ℝ) {lam : Fin K → ℝ} (hlam : ∀ k : Fin K, 0 < lam k)
    (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    {Θ : (k : Fin K) → Matrix (Fin (n k - τ k + 1)) (Fin (n k - τ k + 1)) ℝ}
    (hΘ : ∀ k : Fin K, IsUnitTracePSD (Θ k))
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ)
    (hrange : ∀ k : Fin K,
      LinearMap.range (hankelModeUnfold hτ k (W_comp k)).toEuclideanLin ≤
        LinearMap.range (Θ k).toEuclideanLin) :
    hankelPrimalObjective hτ C lam Ω Y_Ω W_comp ≤
      hankelRewrittenPrimalObjective hτ C lam Ω Y_Ω Θ W_comp := by
  rw [hankelPrimalObjective_def, hankelRewrittenPrimalObjective_def]
  have hsum : (∑ k : Fin K, (1 / (2 * lam k)) *
        Matrix.nuclearNorm (hankelModeUnfold hτ k (W_comp k)) ^ 2) ≤
      ∑ k : Fin K, (1 / (2 * lam k)) *
        matInner ((Θ k).hermitianPseudoInverse * hankelModeUnfold hτ k (W_comp k))
          (hankelModeUnfold hτ k (W_comp k)) := by
    refine Finset.sum_le_sum fun k _ ↦ ?_
    have hk : 0 ≤ 1 / (2 * lam k) := by have := hlam k; positivity
    exact mul_le_mul_of_nonneg_left
      (sq_nuclearNorm_le_matInner_hermitianPseudoInverse
        (hankelModeUnfold hτ k (W_comp k)) (hΘ k) (hrange k)) hk
  linarith

/-- Attainment of `hankelPrimalObjective` over the Hankel spectrahedron product
$\prod_{k=1}^K P^{n_k - \tau_k + 1}$ via Lemma 1 (handling zero unfoldings cleanly). -/
theorem exists_isUnitTracePSD_hankelRewrittenPrimalObjective_eq_hankelPrimalObjective
    (hτ : IsValidHankelWindow n τ) (C : ℝ) (lam : Fin K → ℝ)
    (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ) :
    ∃ Θ : (k : Fin K) → Matrix (Fin (n k - τ k + 1)) (Fin (n k - τ k + 1)) ℝ,
      (∀ k : Fin K, IsUnitTracePSD (Θ k)) ∧
      (∀ k : Fin K,
        LinearMap.range (hankelModeUnfold hτ k (W_comp k)).toEuclideanLin ≤
          LinearMap.range (Θ k).toEuclideanLin) ∧
      hankelRewrittenPrimalObjective hτ C lam Ω Y_Ω Θ W_comp =
        hankelPrimalObjective hτ C lam Ω Y_Ω W_comp := by
  classical
  have hmode : ∀ k : Fin K,
      ∃ Θ_k : Matrix (Fin (n k - τ k + 1)) (Fin (n k - τ k + 1)) ℝ,
        IsUnitTracePSD Θ_k ∧
        LinearMap.range (hankelModeUnfold hτ k (W_comp k)).toEuclideanLin ≤
          LinearMap.range Θ_k.toEuclideanLin ∧
        matInner (Θ_k.hermitianPseudoInverse * hankelModeUnfold hτ k (W_comp k))
          (hankelModeUnfold hτ k (W_comp k)) =
          Matrix.nuclearNorm (hankelModeUnfold hτ k (W_comp k)) ^ 2 := by
    intro k
    by_cases hW : hankelModeUnfold hτ k (W_comp k) = 0
    · have : Nonempty (Fin (n k - τ k + 1)) := ⟨⟨0, Nat.succ_pos _⟩⟩
      obtain ⟨Θ₀, hΘ₀⟩ := unitTraceSpectrahedron_nonempty (d := Fin (n k - τ k + 1))
      refine ⟨Θ₀, mem_unitTraceSpectrahedron_iff.mp hΘ₀, ?_, ?_⟩
      · rw [hW]; simp
      · rw [hW]; simp
    · refine ⟨nuclearNormMinimizer (hankelModeUnfold hτ k (W_comp k)),
        isUnitTracePSD_nuclearNormMinimizer hW,
        range_le_range_nuclearNormMinimizer hW,
        matInner_hermitianPseudoInverse_nuclearNormMinimizer _⟩
  choose Θ hΘ hrange hmat using hmode
  refine ⟨Θ, hΘ, hrange, ?_⟩
  rw [hankelRewrittenPrimalObjective_def, hankelPrimalObjective_def]
  congr 1
  exact Finset.sum_congr rfl fun k _ ↦ by rw [hmat k]

/-- Exact Lemma 1 variational equivalence for Hankel tensor completion:
`hankelPrimalObjective` equals the infimum of `hankelRewrittenPrimalObjective` over all
$\Theta \in \prod_{k=1}^K P^{n_k - \tau_k + 1}$ with
$\mathrm{range}(\mathcal{H}_{2k}(\mathcal{W}^{(k)})) \subseteq \mathrm{range}(\Theta_k)$. -/
theorem hankelPrimalObjective_eq_sInf_hankelRewrittenPrimalObjective
    (hτ : IsValidHankelWindow n τ) (C : ℝ) {lam : Fin K → ℝ} (hlam : ∀ k : Fin K, 0 < lam k)
    (Ω : Set ((k : Fin K) → Fin (n k))) (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ) :
    sInf {v : ℝ | ∃ Θ : (k : Fin K) → Matrix (Fin (n k - τ k + 1)) (Fin (n k - τ k + 1)) ℝ,
      (∀ k : Fin K, IsUnitTracePSD (Θ k)) ∧
      (∀ k : Fin K,
        LinearMap.range (hankelModeUnfold hτ k (W_comp k)).toEuclideanLin ≤
          LinearMap.range (Θ k).toEuclideanLin) ∧
      v = hankelRewrittenPrimalObjective hτ C lam Ω Y_Ω Θ W_comp} =
      hankelPrimalObjective hτ C lam Ω Y_Ω W_comp := by
  obtain ⟨Θ₀, hΘ₀, hrange₀, hEq₀⟩ :=
    exists_isUnitTracePSD_hankelRewrittenPrimalObjective_eq_hankelPrimalObjective
      hτ C lam Ω Y_Ω W_comp
  refine IsLeast.csInf_eq ⟨⟨Θ₀, hΘ₀, hrange₀, hEq₀.symm⟩, ?_⟩
  rintro _ ⟨Θ, hΘ, hrange, rfl⟩
  exact hankelPrimalObjective_le_hankelRewrittenPrimalObjective
    hτ C hlam Ω Y_Ω hΘ W_comp hrange

/-- The adjoint Hankel transform $\mathcal{H}_\tau^*$ mapping an order-$2K$ tensor $\mathcal{S}$ to
an order-$K$ tensor $\mathcal{H}_\tau^*(\mathcal{S}) \in \mathbb{R}^{n_1 \times \cdots \times n_K}$
by summing over all Hankel anti-diagonals $p$ with $(p_k)_1 + (p_k)_2 = i_k$ (Section 6.2,
equation (14), , line 351). -/
def hankelAdjoint (hτ : IsValidHankelWindow n τ)
    (S : ((k : Fin K) → Fin (τ k) × Fin (n k - τ k + 1)) → ℝ) : ((k : Fin K) → Fin (n k)) → ℝ :=
  fun i ↦ ∑ p ∈ Finset.univ.filter (fun p ↦ hankelIndex hτ p = i), S p

/-- Definitional expansion of `hankelAdjoint`. -/
theorem hankelAdjoint_def (hτ : IsValidHankelWindow n τ)
    (S : ((k : Fin K) → Fin (τ k) × Fin (n k - τ k + 1)) → ℝ) (i : (k : Fin K) → Fin (n k)) :
    hankelAdjoint hτ S i =
      ∑ p ∈ Finset.univ.filter (fun p ↦ hankelIndex hτ p = i), S p := by rfl

/-- Bundled linear map for the adjoint Hankel transform $\mathcal{H}_\tau^*$. -/
def hankelAdjointLinearMap (hτ : IsValidHankelWindow n τ) :
    (((k : Fin K) → Fin (τ k) × Fin (n k - τ k + 1)) → ℝ) →ₗ[ℝ]
      (((k : Fin K) → Fin (n k)) → ℝ) where
  toFun := hankelAdjoint hτ
  map_add' _ _ := by ext i; simp [hankelAdjoint_def, Finset.sum_add_distrib]
  map_smul' _ _ := by ext i; simp [hankelAdjoint_def, Finset.mul_sum]

/-- Applying `hankelAdjointLinearMap` evaluates `hankelAdjoint`. -/
@[simp] theorem hankelAdjointLinearMap_apply (hτ : IsValidHankelWindow n τ)
    (S : ((k : Fin K) → Fin (τ k) × Fin (n k - τ k + 1)) → ℝ) :
    hankelAdjointLinearMap hτ S = hankelAdjoint hτ S := by rfl

/-- Exact adjointness of the multi-way Hankel transform $\mathcal{H}_\tau$ and its anti-diagonal
summation adjoint $\mathcal{H}_\tau^*$ with respect to `Matrix.frobeniusInner`:
$\langle \mathcal{H}_\tau(\mathcal{W}), \mathcal{S} \rangle =
\langle \mathcal{W}, \mathcal{H}_\tau^*(\mathcal{S}) \rangle$. -/
theorem inner_hankelTransform_eq_frobeniusInner_hankelAdjoint (hτ : IsValidHankelWindow n τ)
    (W : ((k : Fin K) → Fin (n k)) → ℝ)
    (S : ((k : Fin K) → Fin (τ k) × Fin (n k - τ k + 1)) → ℝ) :
    Matrix.frobeniusInner (hankelTransform hτ W) S =
      Matrix.frobeniusInner W (hankelAdjoint hτ S) := by
  simp only [Matrix.frobeniusInner_def, hankelTransform_def, hankelAdjoint_def]
  have hfib := Finset.sum_fiberwise_of_maps_to
    (g := hankelIndex hτ) (f := fun p ↦ W (hankelIndex hτ p) * S p)
    (s := Finset.univ) (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)
  rw [← hfib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun p hp ↦ ?_
  rw [(Finset.mem_filter.mp hp).2]

/-- Mode-$2k$ adjoint identity: $\langle S_{2k}, \mathcal{H}_{2k}(\mathcal{W}) \rangle_F =
\langle \mathcal{H}_\tau^*(\mathcal{S}), \mathcal{W} \rangle$. -/
theorem matInner_hankelModeUnfold_right (hτ : IsValidHankelWindow n τ) (k : Fin K)
    (S : ((j : Fin K) → Fin (τ j) × Fin (n j - τ j + 1)) → ℝ)
    (W : ((j : Fin K) → Fin (n j)) → ℝ) :
    matInner (hankelEvenModeUnfold k S) (hankelModeUnfold hτ k W) =
      Matrix.frobeniusInner (hankelAdjoint hτ S) W := by
  rw [hankelModeUnfold_def, matInner_hankelEvenModeUnfold, Matrix.frobeniusInner_comm,
    inner_hankelTransform_eq_frobeniusInner_hankelAdjoint, Matrix.frobeniusInner_comm]

/-- Equality constraint $\mathcal{H}_\tau^*(\mathcal{S}) = \mathcal{Z}$ in the constrained Hankel
dual inner problem (14). -/
def IsHankelDualFeasible (hτ : IsValidHankelWindow n τ) (Z : ((k : Fin K) → Fin (n k)) → ℝ)
    (S : ((k : Fin K) → Fin (τ k) × Fin (n k - τ k + 1)) → ℝ) : Prop :=
  hankelAdjoint hτ S = Z

/-- Definitional expansion of `IsHankelDualFeasible`. -/
theorem isHankelDualFeasible_def (hτ : IsValidHankelWindow n τ)
    (Z : ((k : Fin K) → Fin (n k)) → ℝ)
    (S : ((k : Fin K) → Fin (τ k) × Fin (n k - τ k + 1)) → ℝ) :
    IsHankelDualFeasible hτ Z S ↔ hankelAdjoint hτ S = Z := Iff.rfl

/-- The constrained Hankel fixed-rank inner dual objective of equation (14)
(, Section 6.2, line 351). -/
def hankelInnerObjective {r : Fin K → ℕ} (C : ℝ) (lam : Fin K → ℝ)
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (U : (k : Fin K) → Matrix (Fin (n k - τ k + 1)) (Fin (r k)) ℝ)
    (Z : ((k : Fin K) → Fin (n k)) → ℝ)
    (S : ((k : Fin K) → Fin (τ k) × Fin (n k - τ k + 1)) → ℝ) : ℝ :=
  Matrix.frobeniusInner Z Y_Ω - (1 / (4 * C)) * Matrix.frobeniusNorm Z ^ 2 -
    ∑ k : Fin K, (lam k / 2) * matNormSq ((U k)ᵀ * hankelEvenModeUnfold k S)

/-- Definitional expansion of `hankelInnerObjective`. -/
theorem hankelInnerObjective_def {r : Fin K → ℕ} (C : ℝ) (lam : Fin K → ℝ)
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (U : (k : Fin K) → Matrix (Fin (n k - τ k + 1)) (Fin (r k)) ℝ)
    (Z : ((k : Fin K) → Fin (n k)) → ℝ)
    (S : ((k : Fin K) → Fin (τ k) × Fin (n k - τ k + 1)) → ℝ) :
    hankelInnerObjective C lam Y_Ω U Z S =
      Matrix.frobeniusInner Z Y_Ω - (1 / (4 * C)) * Matrix.frobeniusNorm Z ^ 2 -
        ∑ k : Fin K, (lam k / 2) * matNormSq ((U k)ᵀ * hankelEvenModeUnfold k S) := by rfl

private theorem frobeniusNorm_sq_add_div_two_mul {C : ℝ} (hC : C ≠ 0)
    (D Z : ((k : Fin K) → Fin (n k)) → ℝ) :
    C * Matrix.frobeniusNorm (D + (1 / (2 * C)) • Z) ^ 2 =
      C * Matrix.frobeniusNorm D ^ 2 + Matrix.frobeniusInner Z D +
        (1 / (4 * C)) * Matrix.frobeniusNorm Z ^ 2 := by
  simp only [Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_def, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_; field_simp [hC]; ring

private theorem matInner_hermitianPseudoInverse_sub_factorizedTheta {d r T : Type*}
    [Fintype d] [Fintype r] [Fintype T] [DecidableEq d] {lam : ℝ} (hlam : lam ≠ 0)
    (U : Matrix d r ℝ) (H S : Matrix d T ℝ)
    (hrange : (U * Uᵀ) * ((U * Uᵀ).hermitianPseudoInverse * H) = H) :
    (1 / (2 * lam)) *
        matInner ((U * Uᵀ).hermitianPseudoInverse * (H - lam • ((U * Uᵀ) * S)))
          (H - lam • ((U * Uᵀ) * S)) =
      (1 / (2 * lam)) * matInner ((U * Uᵀ).hermitianPseudoInverse * H) H -
        matInner S H + (lam / 2) * matNormSq (Uᵀ * S) := by
  set Θ := U * Uᵀ
  have hΘsymm : Θ.IsSymm := by
    dsimp [Θ]; rw [Matrix.IsSymm, transpose_mul, transpose_transpose]
  have hΘherm : Θ.IsHermitian := by simpa using hΘsymm
  have hPIdSymm : Θ.hermitianPseudoInverse.IsSymm := by
    simpa using Matrix.isHermitian_hermitianPseudoInverse Θ
  have hpen : Θ * Θ.hermitianPseudoInverse * Θ = Θ :=
    Matrix.mul_hermitianPseudoInverse_mul hΘherm
  have hcross1 : matInner (Θ.hermitianPseudoInverse * H) (Θ * S) = matInner S H := by
    rw [matInner_comm, matInner_mul_left, hΘsymm.eq, hrange]
  have hcross2 : matInner (Θ.hermitianPseudoInverse * (Θ * S)) H = matInner S H := by
    rw [matInner_mul_left, hPIdSymm.eq, matInner_mul_left, hΘsymm.eq, hrange]
  have hquad : matInner (Θ.hermitianPseudoInverse * (Θ * S)) (Θ * S) = matNormSq (Uᵀ * S) := by
    rw [matInner_mul_left, hPIdSymm.eq, matInner_mul_left, hΘsymm.eq, ← Matrix.mul_assoc,
      ← Matrix.mul_assoc, hpen, matInner_mul_transpose_mul_self]
  simp only [Matrix.mul_sub, Matrix.mul_smul, matInner_sub_left, matInner_sub_right,
    matInner_smul_left, matInner_smul_right, hcross1, hcross2, hquad]
  field_simp [hlam]; ring

/-- Exact Lagrangian duality gap identity between the rewritten Hankel primal objective
(`hankelRewrittenPrimalObjective`) at $\Theta_k = U_k U_k^T$ and the constrained Hankel dual
objective (14) (`hankelInnerObjective`). -/
theorem hankelRewrittenPrimalObjective_sub_hankelInnerObjective {r : Fin K → ℕ}
    (hτ : IsValidHankelWindow n τ) {C : ℝ} (hC : C ≠ 0) {lam : Fin K → ℝ}
    (hlam : ∀ k : Fin K, lam k ≠ 0) (Ω : Set ((k : Fin K) → Fin (n k)))
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (U : (k : Fin K) → Matrix (Fin (n k - τ k + 1)) (Fin (r k)) ℝ)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ)
    (Z : ((k : Fin K) → Fin (n k)) → ℝ) (hZ : Z ∈ obsSubspace Ω)
    (S : ((k : Fin K) → Fin (τ k) × Fin (n k - τ k + 1)) → ℝ) (hS : IsHankelDualFeasible hτ Z S)
    (hrange : ∀ k : Fin K,
      factorizedTheta U k *
        ((factorizedTheta U k).hermitianPseudoInverse * hankelModeUnfold hτ k (W_comp k)) =
        hankelModeUnfold hτ k (W_comp k)) :
    hankelRewrittenPrimalObjective hτ C lam Ω Y_Ω (factorizedTheta U) W_comp -
      hankelInnerObjective C lam Y_Ω U Z S =
      C * Matrix.frobeniusNorm
          ((obsProj Ω (∑ k : Fin K, W_comp k) - Y_Ω) + (1 / (2 * C)) • Z) ^ 2 +
        ∑ k : Fin K, (1 / (2 * lam k)) *
          matInner ((factorizedTheta U k).hermitianPseudoInverse *
              (hankelModeUnfold hτ k (W_comp k) -
                lam k • (factorizedTheta U k * hankelEvenModeUnfold k S)))
            (hankelModeUnfold hτ k (W_comp k) -
              lam k • (factorizedTheta U k * hankelEvenModeUnfold k S)) := by
  have hZW : Matrix.frobeniusInner Z (obsProj Ω (∑ k : Fin K, W_comp k)) =
      ∑ k : Fin K, matInner (hankelEvenModeUnfold k S) (hankelModeUnfold hτ k (W_comp k)) := by
    rw [← frobeniusInner_eq_obsProj_right_of_mem_obsSubspace hZ,
      ← (isHankelDualFeasible_def hτ Z S).mp hS, Matrix.frobeniusInner_sum_right]
    exact Finset.sum_congr rfl fun k _ ↦ (matInner_hankelModeUnfold_right hτ k S (W_comp k)).symm
  have hobs := frobeniusNorm_sq_add_div_two_mul hC (obsProj Ω (∑ k : Fin K, W_comp k) - Y_Ω) Z
  rw [Matrix.frobeniusInner_sub_right, hZW] at hobs
  have hsum :
      (∑ k : Fin K, (1 / (2 * lam k)) *
        matInner ((factorizedTheta U k).hermitianPseudoInverse *
            (hankelModeUnfold hτ k (W_comp k) -
              lam k • (factorizedTheta U k * hankelEvenModeUnfold k S)))
          (hankelModeUnfold hτ k (W_comp k) -
            lam k • (factorizedTheta U k * hankelEvenModeUnfold k S))) =
      (∑ k : Fin K, (1 / (2 * lam k)) *
        matInner ((factorizedTheta U k).hermitianPseudoInverse *
            hankelModeUnfold hτ k (W_comp k))
          (hankelModeUnfold hτ k (W_comp k))) -
      (∑ k : Fin K, matInner (hankelEvenModeUnfold k S) (hankelModeUnfold hτ k (W_comp k))) +
      (∑ k : Fin K, (lam k / 2) * matNormSq ((U k)ᵀ * hankelEvenModeUnfold k S)) := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simpa [factorizedTheta_def] using matInner_hermitianPseudoInverse_sub_factorizedTheta
      (hlam k) (U k) (hankelModeUnfold hτ k (W_comp k)) (hankelEvenModeUnfold k S)
      (by simpa [factorizedTheta_def] using hrange k)
  rw [hankelRewrittenPrimalObjective_def, hankelInnerObjective_def, hobs, hsum]; ring

/-- Weak Lagrangian duality for Hankel tensor completion (Section 6.2, equations (12)–(14)). -/
theorem hankelInnerObjective_le_hankelRewrittenPrimalObjective {r : Fin K → ℕ}
    (hτ : IsValidHankelWindow n τ) {C : ℝ} (hC : 0 < C) {lam : Fin K → ℝ}
    (hlam : ∀ k : Fin K, 0 < lam k) (Ω : Set ((k : Fin K) → Fin (n k)))
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (U : (k : Fin K) → Matrix (Fin (n k - τ k + 1)) (Fin (r k)) ℝ)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ)
    (Z : ((k : Fin K) → Fin (n k)) → ℝ) (hZ : Z ∈ obsSubspace Ω)
    (S : ((k : Fin K) → Fin (τ k) × Fin (n k - τ k + 1)) → ℝ) (hS : IsHankelDualFeasible hτ Z S)
    (hrange : ∀ k : Fin K,
      factorizedTheta U k *
        ((factorizedTheta U k).hermitianPseudoInverse * hankelModeUnfold hτ k (W_comp k)) =
        hankelModeUnfold hτ k (W_comp k)) :
    hankelInnerObjective C lam Y_Ω U Z S ≤
      hankelRewrittenPrimalObjective hτ C lam Ω Y_Ω (factorizedTheta U) W_comp := by
  rw [← sub_nonneg, hankelRewrittenPrimalObjective_sub_hankelInnerObjective hτ hC.ne'
    (fun k ↦ (hlam k).ne') Ω Y_Ω U W_comp Z hZ S hS hrange]
  refine add_nonneg (mul_nonneg hC.le (sq_nonneg _)) (Finset.sum_nonneg fun k _ ↦ ?_)
  have hθpsd : (factorizedTheta U k).PosSemidef := by
    have hconj : (U k)ᵀ = (U k)ᴴ := by ext i j; simp [Matrix.conjTranspose_apply]
    rw [factorizedTheta_def, hconj]
    exact Matrix.posSemidef_self_mul_conjTranspose (U k)
  exact mul_nonneg (div_nonneg zero_le_one (mul_nonneg zero_le_two (hlam k).le))
    (matInner_posSemidef_mul_self_nonneg (Matrix.posSemidef_hermitianPseudoInverse hθpsd) _)

/-- Strong Lagrangian duality (zero duality gap) for Hankel tensor completion under the KKT
stationarity conditions $\mathcal{Z} = 2C (\mathcal{Y}_\Omega - \mathcal{W}_\Omega)$ and
$\mathcal{H}_{2k}(\mathcal{W}^{(k)}) = \lambda_k (U_k U_k^T) S_{2k}$. -/
theorem hankelInnerObjective_eq_hankelRewrittenPrimalObjective_of_kkt {r : Fin K → ℕ}
    (hτ : IsValidHankelWindow n τ) {C : ℝ} (hC : C ≠ 0) {lam : Fin K → ℝ}
    (hlam : ∀ k : Fin K, lam k ≠ 0) (Ω : Set ((k : Fin K) → Fin (n k)))
    (Y_Ω : ((k : Fin K) → Fin (n k)) → ℝ)
    (U : (k : Fin K) → Matrix (Fin (n k - τ k + 1)) (Fin (r k)) ℝ)
    (W_comp : Fin K → ((k : Fin K) → Fin (n k)) → ℝ)
    (Z : ((k : Fin K) → Fin (n k)) → ℝ) (hZ : Z ∈ obsSubspace Ω)
    (S : ((k : Fin K) → Fin (τ k) × Fin (n k - τ k + 1)) → ℝ) (hS : IsHankelDualFeasible hτ Z S)
    (hZ_kkt : Z = (2 * C) • (Y_Ω - obsProj Ω (∑ k : Fin K, W_comp k)))
    (hW_kkt : ∀ k : Fin K,
      hankelModeUnfold hτ k (W_comp k) =
        lam k • (factorizedTheta U k * hankelEvenModeUnfold k S)) :
    hankelInnerObjective C lam Y_Ω U Z S =
      hankelRewrittenPrimalObjective hτ C lam Ω Y_Ω (factorizedTheta U) W_comp := by
  have hrange : ∀ k : Fin K,
      factorizedTheta U k *
        ((factorizedTheta U k).hermitianPseudoInverse * hankelModeUnfold hτ k (W_comp k)) =
        hankelModeUnfold hτ k (W_comp k) := by
    intro k
    have hΘherm : (factorizedTheta U k).IsHermitian := by
      have hsymm : (factorizedTheta U k).IsSymm := by
        rw [factorizedTheta_def, Matrix.IsSymm, transpose_mul, transpose_transpose]
      simpa using hsymm
    rw [hW_kkt k, Matrix.mul_smul, Matrix.mul_smul, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      Matrix.mul_hermitianPseudoInverse_mul hΘherm]
  have hgap := hankelRewrittenPrimalObjective_sub_hankelInnerObjective hτ hC hlam Ω Y_Ω U W_comp
    Z hZ S hS hrange
  have hobs0 : (obsProj Ω (∑ k : Fin K, W_comp k) - Y_Ω) + (1 / (2 * C)) • Z = 0 := by
    rw [hZ_kkt, smul_smul]
    have h1 : (1 / (2 * C)) * (2 * C) = (1 : ℝ) := by field_simp [hC]
    rw [h1, one_smul, sub_add_sub_cancel, sub_self]
  have hsum0 : ∀ k : Fin K,
      hankelModeUnfold hτ k (W_comp k) -
        lam k • (factorizedTheta U k * hankelEvenModeUnfold k S) = 0 := fun k ↦ by
    rw [hW_kkt k, sub_self]
  simp only [hobs0, hsum0, Matrix.frobeniusNorm_zero, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, mul_zero, Matrix.mul_zero, matInner_zero_left,
    Finset.sum_const_zero, add_zero] at hgap
  linarith

end HankelTensorCompletion

/-! ### 3. Concrete Non-Vacuity and Duality-Cone Discrepancy Witnesses -/

section ConcreteWitnesses

/-- Concrete $2 \times 2$ mode dimension profile $n = (2, 2)$ for order-$2$ witnesses. -/
abbrev twoByTwoDim : Fin 2 → ℕ := fun _ ↦ 2

/-- Concrete rank-$1$ factor dimension profile $r = (1, 1)$ for order-$2$ witnesses. -/
abbrev rankOneDim : Fin 2 → ℕ := fun _ ↦ 1

private def e00Tensor : ((k : Fin 2) → Fin (twoByTwoDim k)) → ℝ :=
  fun i ↦ if (i 0).1 = 0 ∧ (i 1).1 = 0 then 1 else 0

private def unitFactor2x1 : (k : Fin 2) → Matrix (Fin (twoByTwoDim k)) (Fin (rankOneDim k)) ℝ :=
  fun _ i _ ↦ if i.1 = 0 then 1 else 0

private theorem isManifoldFeasible_unitFactor2x1 : IsManifoldFeasible unitFactor2x1 := by
  rw [isManifoldFeasible_def]; intro k
  rw [isUnitFrobenius_iff, matNormSq_eq_sum_sq, Fin.sum_univ_two, Fin.sum_univ_one]
  norm_num [unitFactor2x1]

private theorem factorizedTheta_unitFactor2x1_mem_spectrahedron (k : Fin 2) :
    factorizedTheta unitFactor2x1 k ∈ unitTraceSpectrahedron := by
  rw [mem_unitTraceSpectrahedron_iff, isUnitTracePSD_iff]
  refine ⟨?_, ?_⟩
  · have hconj : (unitFactor2x1 k)ᵀ = (unitFactor2x1 k)ᴴ := by
      ext i j; simp [Matrix.conjTranspose_apply]
    rw [factorizedTheta_def, hconj]
    exact Matrix.posSemidef_self_mul_conjTranspose (unitFactor2x1 k)
  · simp [factorizedTheta_def, Matrix.trace, Matrix.mul_apply, unitFactor2x1]

private theorem hermitianPseudoInverse_factorizedTheta_unitFactor2x1 (k : Fin 2) :
    (factorizedTheta unitFactor2x1 k).hermitianPseudoInverse = factorizedTheta unitFactor2x1 k := by
  set Θ := factorizedTheta unitFactor2x1 k
  have hmem : IsUnitTracePSD Θ :=
    mem_unitTraceSpectrahedron_iff.mp (factorizedTheta_unitFactor2x1_mem_spectrahedron k)
  have hherm : Θ.IsHermitian := hmem.isHermitian
  have hidem : Θ * Θ = Θ := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Θ, factorizedTheta_def, Matrix.mul_apply, unitFactor2x1]
  have hpen : Θ * Θ * Θ = Θ := by rw [hidem, hidem]
  have h2 : (Θ * Θ).IsHermitian := by rw [hidem]; exact hherm
  exact (Matrix.eq_hermitianPseudoInverse_of_penrose hherm hpen hpen h2 h2).symm

private theorem modeEndo_factorizedTheta_e00Tensor (k : Fin 2) :
    Matrix.modeEndo k (factorizedTheta unitFactor2x1 k) e00Tensor = e00Tensor := by
  ext i
  rw [Matrix.modeEndo_apply]
  fin_cases k <;>
  · simp only [Fin.sum_univ_two, factorizedTheta_def, Matrix.mul_apply, Fin.sum_univ_one,
      Matrix.transpose_apply, unitFactor2x1, e00Tensor]
    by_cases h0 : (i 0).1 = 0 <;> by_cases h1 : (i 1).1 = 0 <;> simp [h0, h1]

private theorem frobeniusInner_e00Tensor_e00Tensor :
    Matrix.frobeniusInner e00Tensor e00Tensor = 1 := by
  let e : Fin 2 × Fin 2 ≃ ((k : Fin 2) → Fin (twoByTwoDim k)) :=
    { toFun := fun p k ↦ if k = 0 then p.1 else p.2
      invFun := fun i ↦ (i 0, i 1)
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun i ↦ by ext k; fin_cases k <;> rfl }
  rw [Matrix.frobeniusInner_def, ← Fintype.sum_equiv e _ _ (fun _ ↦ rfl), Fintype.sum_prod_type]
  simp [Fin.sum_univ_two, e, e00Tensor]

private theorem frobeniusNorm_sq_smul_e00Tensor (c : ℝ) :
    Matrix.frobeniusNorm (c • e00Tensor) ^ 2 = c ^ 2 := by
  rw [Matrix.sq_frobeniusNorm, Matrix.frobeniusInner_smul_left, Matrix.frobeniusInner_smul_right,
    frobeniusInner_e00Tensor_e00Tensor]; ring

private theorem matNormSq_unitFactor_modeUnfold_smul_e00Tensor (k : Fin 2) (c : ℝ) :
    matNormSq ((unitFactor2x1 k)ᵀ * Matrix.modeUnfold k (c • e00Tensor)) = c ^ 2 := by
  rw [← matInner_mul_transpose_mul_self, ← factorizedTheta_def, ← modeUnfold_modeEndo,
    Matrix.modeEndo_smul, modeEndo_factorizedTheta_e00Tensor, matInner_modeUnfold,
    Matrix.frobeniusInner_smul_left, Matrix.frobeniusInner_smul_right,
    frobeniusInner_e00Tensor_e00Tensor]; ring

private theorem matNormSq_unitFactor_modeUnfold_e00Tensor (k : Fin 2) :
    matNormSq ((unitFactor2x1 k)ᵀ * Matrix.modeUnfold k e00Tensor) = 1 := by
  simpa using matNormSq_unitFactor_modeUnfold_smul_e00Tensor k 1

/-- Concrete non-degenerate $2 \times 2$ (order-$2$) tensor completion witness demonstrating
joint satisfiability of the manifold constraints $U_k \in S_{r_k}^{n_k}$, spectrahedron membership
$\Theta_k = U_k U_k^T \in P^{n_k}$, nonnegative structural feasibility $\bar{\mathcal{W}} \ge 0$
with $\bar{\mathcal{W}} \ne 0$, primal-dual reconstruction, and zero duality gap between
`rewrittenPrimalObjective`, `partialDualObjective`, and `nonnegInnerObjective`. -/
theorem exists_nondegenerate_tensor_completion_witness :
    ∃ (C : ℝ) (lam : Fin 2 → ℝ) (Ω : Set ((k : Fin 2) → Fin (twoByTwoDim k)))
      (Y_Ω Z S : ((k : Fin 2) → Fin (twoByTwoDim k)) → ℝ)
      (U : (k : Fin 2) → Matrix (Fin (twoByTwoDim k)) (Fin (rankOneDim k)) ℝ)
      (W_comp : Fin 2 → ((k : Fin 2) → Fin (twoByTwoDim k)) → ℝ),
      0 < C ∧ (∀ k : Fin 2, 0 < lam k) ∧ IsManifoldFeasible U ∧
      (∀ k : Fin 2, factorizedTheta U k ∈ unitTraceSpectrahedron) ∧
      Z ∈ obsSubspace Ω ∧ S ∈ nonnegTensorCone ∧
      IsStructurallyFeasible
        (LinearMap.id :
          (((k : Fin 2) → Fin (twoByTwoDim k)) → ℝ) →ₗ[ℝ]
            (((k : Fin 2) → Fin (twoByTwoDim k)) → ℝ))
        W_comp ∧
      primalDualReconstruction lam LinearMap.id (factorizedTheta U) Z S = ∑ k : Fin 2, W_comp k ∧
      (∑ k : Fin 2, W_comp k) ≠ 0 ∧
      rewrittenPrimalObjective C lam Ω Y_Ω (factorizedTheta U) W_comp =
        partialDualObjective C lam Y_Ω LinearMap.id (factorizedTheta U) Z S ∧
      partialDualObjective C lam Y_Ω LinearMap.id (factorizedTheta U) Z S =
        nonnegInnerObjective C lam Y_Ω U Z S := by
  have hcomp : ∀ k : Fin 2,
      primalDualComponent (fun _ ↦ 1) LinearMap.id (factorizedTheta unitFactor2x1)
        ((2 : ℝ) • e00Tensor) 0 k = (2 : ℝ) • e00Tensor := fun k ↦ by
    rw [primalDualComponent_def, map_zero, add_zero, one_smul, Matrix.modeEndo_smul,
      modeEndo_factorizedTheta_e00Tensor]
  have hsumW : (∑ k : Fin 2,
      primalDualComponent (fun _ ↦ 1) LinearMap.id (factorizedTheta unitFactor2x1)
        ((2 : ℝ) • e00Tensor) 0 k) = (4 : ℝ) • e00Tensor := by
    rw [Fin.sum_univ_two, hcomp 0, hcomp 1]; ext i; simp [Pi.add_apply, Pi.smul_apply]; ring
  refine ⟨1, fun _ ↦ 1, Set.univ, (5 : ℝ) • e00Tensor, (2 : ℝ) • e00Tensor, 0, unitFactor2x1,
    fun k ↦ primalDualComponent (fun _ ↦ 1) LinearMap.id (factorizedTheta unitFactor2x1)
      ((2 : ℝ) • e00Tensor) 0 k,
    by norm_num, fun _ ↦ by norm_num, isManifoldFeasible_unitFactor2x1,
    factorizedTheta_unitFactor2x1_mem_spectrahedron, ?_, zero_mem_nonnegTensorCone, ?_,
    by rw [primalDualReconstruction_def], ?_, ?_, ?_⟩
  · rw [mem_obsSubspace_iff]; ext i; simp
  · rw [isStructurallyFeasible_id_iff_isNonnegTensor, hsumW, isNonnegTensor_iff_forall]
    intro i; simp [e00Tensor]; split_ifs <;> norm_num
  · rw [hsumW]; intro hzero
    have hval := congr_fun hzero (fun _ ↦ 0)
    simp [e00Tensor] at hval
  · have hobs : obsProj Set.univ ((4 : ℝ) • e00Tensor) - (5 : ℝ) • e00Tensor =
        (-1 : ℝ) • e00Tensor := by
      ext i; simp [Pi.sub_apply, Pi.smul_apply]; ring
    have hreg : ∀ k : Fin 2,
        matInner
          ((factorizedTheta unitFactor2x1 k).hermitianPseudoInverse *
            Matrix.modeUnfold k ((2 : ℝ) • e00Tensor))
          (Matrix.modeUnfold k ((2 : ℝ) • e00Tensor)) = 4 := fun k ↦ by
      rw [hermitianPseudoInverse_factorizedTheta_unitFactor2x1 k, ← modeUnfold_modeEndo,
        Matrix.modeEndo_smul, modeEndo_factorizedTheta_e00Tensor, matInner_modeUnfold,
        Matrix.frobeniusInner_smul_left, Matrix.frobeniusInner_smul_right,
        frobeniusInner_e00Tensor_e00Tensor]; norm_num
    rw [rewrittenPrimalObjective_def, partialDualObjective_factorizedTheta,
      fixedRankInnerObjective_def, hsumW, hobs, frobeniusNorm_sq_smul_e00Tensor (-1),
      frobeniusNorm_sq_smul_e00Tensor 2, Matrix.frobeniusInner_smul_left,
      Matrix.frobeniusInner_smul_right, frobeniusInner_e00Tensor_e00Tensor, Fin.sum_univ_two,
      Fin.sum_univ_two, hcomp 0, hcomp 1, hreg 0, hreg 1]
    simp [modeUnfold_zero, matNormSq_unitFactor_modeUnfold_smul_e00Tensor]; norm_num
  · rw [partialDualObjective_factorizedTheta, fixedRankInnerObjective_id_eq_nonnegInnerObjective]

/-- Discrepancy witness for Theorem 2 equation (4): for an
inequality-constrained primal problem $A(\mathcal{W}) \ge 0$ (here $A = \mathrm{id}$, nonnegativity
$\mathcal{W} \ge 0$) satisfying all standing hypotheses of equation (3) including
$\mathcal{Y}_\Omega \in \mathcal{C}(\Omega)$ and
$\mathrm{range}(W_k^{(k)}) \subseteq \mathrm{range}(\Theta_k)$, evaluating `partialDualObjective`
at an unconstrained negative multiplier $s \notin \mathbb{R}_+^{2 \times 2}$ strictly exceeds the
feasible primal value $5$ ($25 > 5$) uniformly for every $\Theta' \in P^2 \times P^2$, showing $s$
must be restricted to the dual nonnegative cone $\mathbb{R}_+^m$ (as in equation (11)). -/
theorem exists_unconstrained_dual_multiplier_violates_inequality_duality :
    ∃ (C : ℝ) (lam : Fin 2 → ℝ) (Ω : Set ((k : Fin 2) → Fin (twoByTwoDim k)))
      (Y_Ω Z_opt Z s_cone s_unconstrained : ((k : Fin 2) → Fin (twoByTwoDim k)) → ℝ)
      (Θ : (k : Fin 2) → Matrix (Fin (twoByTwoDim k)) (Fin (twoByTwoDim k)) ℝ)
      (W_comp : Fin 2 → ((k : Fin 2) → Fin (twoByTwoDim k)) → ℝ),
      0 < C ∧ (∀ k : Fin 2, 0 < lam k) ∧
      Y_Ω ∈ obsSubspace Ω ∧
      (∀ k : Fin 2, Θ k ∈ unitTraceSpectrahedron) ∧
      (∀ k : Fin 2,
        LinearMap.range (Matrix.modeUnfold k (W_comp k)).toEuclideanLin ≤
          LinearMap.range (Θ k).toEuclideanLin) ∧
      IsStructurallyFeasible
        (LinearMap.id :
          (((k : Fin 2) → Fin (twoByTwoDim k)) → ℝ) →ₗ[ℝ]
            (((k : Fin 2) → Fin (twoByTwoDim k)) → ℝ))
        W_comp ∧
      Z_opt ∈ obsSubspace Ω ∧ Z ∈ obsSubspace Ω ∧
      s_cone ∈ nonnegTensorCone ∧ s_unconstrained ∉ nonnegTensorCone ∧
      partialDualObjective C lam Y_Ω LinearMap.id Θ Z_opt s_cone =
        rewrittenPrimalObjective C lam Ω Y_Ω Θ W_comp ∧
      ∀ (Θ' : (k : Fin 2) → Matrix (Fin (twoByTwoDim k)) (Fin (twoByTwoDim k)) ℝ),
        (∀ k : Fin 2, Θ' k ∈ unitTraceSpectrahedron) →
        rewrittenPrimalObjective C lam Ω Y_Ω Θ W_comp <
          partialDualObjective C lam Y_Ω LinearMap.id Θ' Z s_unconstrained := by
  have hsumW : (∑ _ : Fin 2, (2 : ℝ) • e00Tensor) = (4 : ℝ) • e00Tensor := by
    rw [Fin.sum_univ_two]; ext i; simp [Pi.add_apply, Pi.smul_apply]; ring
  have hobs : obsProj Set.univ ((4 : ℝ) • e00Tensor) - (5 : ℝ) • e00Tensor =
      (-1 : ℝ) • e00Tensor := by
    ext i; simp [Pi.sub_apply, Pi.smul_apply]; ring
  have hreg : ∀ k : Fin 2,
      matInner
        ((factorizedTheta unitFactor2x1 k).hermitianPseudoInverse *
          Matrix.modeUnfold k ((2 : ℝ) • e00Tensor))
        (Matrix.modeUnfold k ((2 : ℝ) • e00Tensor)) = 4 := fun k ↦ by
    rw [hermitianPseudoInverse_factorizedTheta_unitFactor2x1 k, ← modeUnfold_modeEndo,
      Matrix.modeEndo_smul, modeEndo_factorizedTheta_e00Tensor, matInner_modeUnfold,
      Matrix.frobeniusInner_smul_left, Matrix.frobeniusInner_smul_right,
      frobeniusInner_e00Tensor_e00Tensor]; norm_num
  have hrange : ∀ k : Fin 2,
      LinearMap.range (Matrix.modeUnfold k ((2 : ℝ) • e00Tensor)).toEuclideanLin ≤
        LinearMap.range (factorizedTheta unitFactor2x1 k).toEuclideanLin := fun k ↦ by
    rintro y ⟨x, rfl⟩
    refine ⟨(Matrix.modeUnfold k ((2 : ℝ) • e00Tensor)).toEuclideanLin x, ?_⟩
    have hmul : factorizedTheta unitFactor2x1 k * Matrix.modeUnfold k ((2 : ℝ) • e00Tensor) =
        Matrix.modeUnfold k ((2 : ℝ) • e00Tensor) := by
      rw [← modeUnfold_modeEndo, Matrix.modeEndo_smul, modeEndo_factorizedTheta_e00Tensor]
    ext i
    change (factorizedTheta unitFactor2x1 k *ᵥ
        (Matrix.modeUnfold k ((2 : ℝ) • e00Tensor) *ᵥ x.ofLp)) i =
      (Matrix.modeUnfold k ((2 : ℝ) • e00Tensor) *ᵥ x.ofLp) i
    rw [Matrix.mulVec_mulVec, hmul]
  refine ⟨1, fun _ ↦ 1, Set.univ, (5 : ℝ) • e00Tensor, (2 : ℝ) • e00Tensor, (10 : ℝ) • e00Tensor,
    0, ((-10 : ℝ) • e00Tensor), factorizedTheta unitFactor2x1,
    fun _ ↦ (2 : ℝ) • e00Tensor, by norm_num, fun _ ↦ by norm_num, ?_,
    factorizedTheta_unitFactor2x1_mem_spectrahedron, hrange, ?_, ?_, ?_, zero_mem_nonnegTensorCone,
    ?_, ?_, ?_⟩
  · rw [mem_obsSubspace_iff]; ext i; simp
  · rw [isStructurallyFeasible_id_iff_isNonnegTensor, hsumW, isNonnegTensor_iff_forall]
    intro i; simp [e00Tensor]; split_ifs <;> norm_num
  · rw [mem_obsSubspace_iff]; ext i; simp
  · rw [mem_obsSubspace_iff]; ext i; simp
  · rw [mem_nonnegTensorCone_iff, isNonnegTensor_iff_forall]
    intro h; have h0 := h (fun _ ↦ 0); norm_num [e00Tensor] at h0
  · rw [partialDualObjective_factorizedTheta, fixedRankInnerObjective_def,
      rewrittenPrimalObjective_def, hsumW, hobs, frobeniusNorm_sq_smul_e00Tensor (-1),
      frobeniusNorm_sq_smul_e00Tensor 2, Matrix.frobeniusInner_smul_left,
      Matrix.frobeniusInner_smul_right, frobeniusInner_e00Tensor_e00Tensor, Fin.sum_univ_two,
      Fin.sum_univ_two, hreg 0, hreg 1]
    simp [modeUnfold_zero, matNormSq_unitFactor_modeUnfold_smul_e00Tensor]; norm_num
  · intro Θ' _
    have hcancel : (10 : ℝ) • e00Tensor + (-10 : ℝ) • e00Tensor = 0 := by
      ext i; simp [Pi.add_apply, Pi.smul_apply]
    rw [partialDualObjective_def, rewrittenPrimalObjective_def, hsumW, hobs,
      frobeniusNorm_sq_smul_e00Tensor (-1), frobeniusNorm_sq_smul_e00Tensor 10,
      Matrix.frobeniusInner_smul_left, Matrix.frobeniusInner_smul_right,
      frobeniusInner_e00Tensor_e00Tensor, Fin.sum_univ_two, Fin.sum_univ_two, hreg 0, hreg 1]
    simp only [LinearMap.id_apply, ← modeUnfold_add, hcancel, modeUnfold_zero, Matrix.mul_zero,
      matInner_zero_left]
    norm_num

/-- Concrete witness documenting the factor-of-$1/2$ regularizer discrepancy between equation (2)
(`unhalvedSquaredNuclearNormReg`, weight $1/\lambda_k$) and equations (3), (4), (16)
(`primalObjective` / `rewrittenPrimalObjective`, weight $1/(2\lambda_k)$): on a nonzero feasible
$2 \times 2$ tensor, the minimum over $\Theta \in P^2 \times P^2$ of `rewrittenPrimalObjective`
equals `primalObjective` and is strictly smaller than the unhalved primal objective. -/
theorem exists_unhalved_primal_ne_rewritten_primal :
    ∃ (C : ℝ) (lam : Fin 2 → ℝ) (Ω : Set ((k : Fin 2) → Fin (twoByTwoDim k)))
      (Y_Ω : ((k : Fin 2) → Fin (twoByTwoDim k)) → ℝ)
      (Θ : (k : Fin 2) → Matrix (Fin (twoByTwoDim k)) (Fin (twoByTwoDim k)) ℝ)
      (W_comp : Fin 2 → ((k : Fin 2) → Fin (twoByTwoDim k)) → ℝ),
      0 < C ∧ (∀ k : Fin 2, 0 < lam k) ∧ Y_Ω ∈ obsSubspace Ω ∧
      (∀ k : Fin 2, Θ k ∈ unitTraceSpectrahedron) ∧
      (∀ k : Fin 2,
        LinearMap.range (Matrix.modeUnfold k (W_comp k)).toEuclideanLin ≤
          LinearMap.range (Θ k).toEuclideanLin) ∧
      rewrittenPrimalObjective C lam Ω Y_Ω Θ W_comp = primalObjective C lam Ω Y_Ω W_comp ∧
      rewrittenPrimalObjective C lam Ω Y_Ω Θ W_comp <
        C * Matrix.frobeniusNorm (obsProj Ω (∑ k : Fin 2, W_comp k) - Y_Ω) ^ 2 +
          unhalvedSquaredNuclearNormReg lam W_comp := by
  let W_comp : Fin 2 → ((k : Fin 2) → Fin (twoByTwoDim k)) → ℝ := fun _ ↦ (2 : ℝ) • e00Tensor
  obtain ⟨Θ, hΘ, hrange, hEq⟩ :=
    exists_isUnitTracePSD_rewrittenPrimalObjective_eq_primalObjective (n := twoByTwoDim)
      (fun _ ↦ by norm_num) 1 (fun _ ↦ 1) Set.univ ((5 : ℝ) • e00Tensor) W_comp
  refine ⟨1, fun _ ↦ 1, Set.univ, (5 : ℝ) • e00Tensor, Θ, W_comp, by norm_num,
    fun _ ↦ by norm_num, ?_, fun k ↦ mem_unitTraceSpectrahedron_iff.mpr (hΘ k), hrange, hEq, ?_⟩
  · rw [mem_obsSubspace_iff]; ext i; simp
  · rw [hEq, primalObjective_def, squaredNuclearNormReg_eq_half_unhalved]
    have hpos : 0 < unhalvedSquaredNuclearNormReg (fun _ : Fin 2 ↦ (1 : ℝ)) W_comp := by
      rw [unhalvedSquaredNuclearNormReg_def, Fin.sum_univ_two]
      have hne : Matrix.modeUnfold (0 : Fin 2) (W_comp 0) ≠ 0 := by
        intro h0
        have hval := congrArg (fun M ↦ M 0 (fun _ ↦ 0)) h0
        simp [W_comp, Matrix.modeUnfold_apply, e00Tensor] at hval
      have hnn0 : 0 < Matrix.nuclearNorm (Matrix.modeUnfold (0 : Fin 2) (W_comp 0)) :=
        lt_of_le_of_ne (Matrix.nuclearNorm_nonneg _)
          (Ne.symm (mt Matrix.nuclearNorm_eq_zero_iff.mp hne))
      have hnn1 : 0 ≤ Matrix.nuclearNorm (Matrix.modeUnfold (1 : Fin 2) (W_comp 1)) ^ 2 :=
        sq_nonneg _
      have hsq0 : 0 < Matrix.nuclearNorm (Matrix.modeUnfold (0 : Fin 2) (W_comp 0)) ^ 2 :=
        sq_pos_of_pos hnn0
      norm_num
      linarith
    linarith

end ConcreteWitnesses

end Papers.arxiv_2305_07967
