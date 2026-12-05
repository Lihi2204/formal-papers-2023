module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alan Edelman, Ekin Akyurek, Yuyang Wang,
   "Backpropagation through Back Substitution with a Backslash", arXiv:2303.15449 (v2),
   https://arxiv.org/abs/2303.15449. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_15449.WeightedDAG

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Examples of Weighted DAGs: Complete 4-Node DAG, Bipartite Block Form, and MLP Spine

Formalization of Sections 3.2.1–3.2.2 of Edelman, Akyürek, and Wang,
*Backpropagation through Back Substitution with a Backslash* (`arXiv:2303.15449v2`), under standard
Lean axioms (including the `v2` `Mᵀ` block notation `Lᵀ = [[0, Mᵀ], [0, L̃ᵀ]]`):

1. **The complete DAG on 4 nodes**: strictly upper-triangular edge-weight matrix
   `completeDag4EdgeMatrix`, explicit path-weights inverse `completeDag4PathMatrix`,
   equivalence of forward and backward substitution (`completeDag4_forward_eq_backward`),
   acyclic digraph `completeDag4Digraph`, walk-weight sum identification via
   `one_sub_inv_apply_eq_sum_walkWeight`, and exact 4-path count.
2. **Bipartite source-internal block formula**: block upper-triangular adjacency matrix
   `bipartiteDagMatrix`, explicit block inverses `one_sub_bipartiteDagMatrix_inv` and
   `one_sub_bipartiteDagMatrix_transpose_inv` (with `Mᵀ` block notation in `v2`, and their
   strictly upper-triangular specializations), and source-to-sink path-weight formulas
   (`bipartiteDag_pathWeights_eq`, `bipartiteDag_transpose_pathWeights_eq`).
3. **General `n`-layer MLP spine DAG and multiplication complexity**: superdiagonal spine
   matrix `mlpSpineMatrix`, closed-form suffix-product inverse `mlpSpinePathMatrix`,
   source-to-sink path weights (`mlpSpine_pathWeights_eq`, `mlpSpine_transpose_pathWeights_eq`),
   the 4-layer concrete specializations (`mlpSpine4_pathWeights_eq`,
   `mlpSpine4_transpose_pathWeights_eq`), and exact forward vs. reverse multiplication counts
   (`mlpForwardMultCount`, `mlpReverseMultCount`).
-/

public section

open Matrix Finset

namespace Papers.arxiv_2303_15449

/-! ### 1. The Complete DAG on Four Nodes -/

section CompleteDag4

variable {R : Type*}

/-- Strictly upper-triangular edge-weight matrix `Lᵀ` of the complete DAG on four nodes. -/
def completeDag4EdgeMatrix [Zero R] (a₁ b₁ c₁ b₂ c₂ c₃ : R) : Matrix (Fin 4) (Fin 4) R :=
  !![0, a₁, b₁, c₁; 0, 0, b₂, c₂; 0, 0, 0, c₃; 0, 0, 0, 0]

/-- Definitional unfolding of `completeDag4EdgeMatrix`. -/
theorem completeDag4EdgeMatrix_def [Zero R] (a₁ b₁ c₁ b₂ c₂ c₃ : R) :
    completeDag4EdgeMatrix a₁ b₁ c₁ b₂ c₂ c₃ =
      !![0, a₁, b₁, c₁; 0, 0, b₂, c₂; 0, 0, 0, c₃; 0, 0, 0, 0] := by rfl

/-- Entry formula for `completeDag4EdgeMatrix`. -/
@[simp]
theorem completeDag4EdgeMatrix_apply [Zero R] (a₁ b₁ c₁ b₂ c₂ c₃ : R) (i j : Fin 4) :
    completeDag4EdgeMatrix a₁ b₁ c₁ b₂ c₂ c₃ i j =
      ![![0, a₁, b₁, c₁], ![0, 0, b₂, c₂], ![0, 0, 0, c₃], ![0, 0, 0, 0]] i j := by rfl

/-- Explicit path-weights matrix `(1 - Lᵀ)⁻¹` of the complete DAG on four nodes. -/
def completeDag4PathMatrix [Zero R] [One R] [Add R] [Mul R] (a₁ b₁ c₁ b₂ c₂ c₃ : R) :
    Matrix (Fin 4) (Fin 4) R :=
  !![1, a₁, a₁ * b₂ + b₁, a₁ * b₂ * c₃ + a₁ * c₂ + b₁ * c₃ + c₁;
     0, 1, b₂, b₂ * c₃ + c₂;
     0, 0, 1, c₃;
     0, 0, 0, 1]

/-- Definitional unfolding of `completeDag4PathMatrix`. -/
theorem completeDag4PathMatrix_def [Zero R] [One R] [Add R] [Mul R] (a₁ b₁ c₁ b₂ c₂ c₃ : R) :
    completeDag4PathMatrix a₁ b₁ c₁ b₂ c₂ c₃ =
      !![1, a₁, a₁ * b₂ + b₁, a₁ * b₂ * c₃ + a₁ * c₂ + b₁ * c₃ + c₁;
         0, 1, b₂, b₂ * c₃ + c₂;
         0, 0, 1, c₃;
         0, 0, 0, 1] := by rfl

/-- Entry formula for `completeDag4PathMatrix`. -/
@[simp]
theorem completeDag4PathMatrix_apply [Zero R] [One R] [Add R] [Mul R]
    (a₁ b₁ c₁ b₂ c₂ c₃ : R) (i j : Fin 4) :
    completeDag4PathMatrix a₁ b₁ c₁ b₂ c₂ c₃ i j =
      ![![1, a₁, a₁ * b₂ + b₁, a₁ * b₂ * c₃ + a₁ * c₂ + b₁ * c₃ + c₁],
        ![0, 1, b₂, b₂ * c₃ + c₂],
        ![0, 0, 1, c₃],
        ![0, 0, 0, 1]] i j := by rfl

/-- The complete 4-node DAG edge-weight matrix is strictly upper triangular. -/
theorem isStrictlyUpperTriangular_completeDag4EdgeMatrix [Zero R] (a₁ b₁ c₁ b₂ c₂ c₃ : R) :
    (completeDag4EdgeMatrix a₁ b₁ c₁ b₂ c₂ c₃).IsStrictlyUpperTriangular := by
  rw [Matrix.isStrictlyUpperTriangular_iff]
  intro i j hlt
  fin_cases i <;> fin_cases j <;> simp at hlt ⊢

/-- Explicit inverse `(1 - Lᵀ)⁻¹ = completeDag4PathMatrix` for the complete 4-node DAG. -/
theorem one_sub_completeDag4EdgeMatrix_inv [CommRing R] (a₁ b₁ c₁ b₂ c₂ c₃ : R) :
    (1 - completeDag4EdgeMatrix a₁ b₁ c₁ b₂ c₂ c₃)⁻¹ =
      completeDag4PathMatrix a₁ b₁ c₁ b₂ c₂ c₃ := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_four]
  ring

/-- Forward path-weights vector `(1 - L)⁻¹ *ᵥ e₀` of the complete 4-node DAG. -/
theorem completeDag4_forward_vec [CommRing R] (a₁ b₁ c₁ b₂ c₂ c₃ : R) :
    (1 - (completeDag4EdgeMatrix a₁ b₁ c₁ b₂ c₂ c₃)ᵀ)⁻¹ *ᵥ Pi.single 0 1 =
      ![1, a₁, a₁ * b₂ + b₁, a₁ * b₂ * c₃ + a₁ * c₂ + b₁ * c₃ + c₁] := by
  have hsub : 1 - (completeDag4EdgeMatrix a₁ b₁ c₁ b₂ c₂ c₃)ᵀ =
      (1 - completeDag4EdgeMatrix a₁ b₁ c₁ b₂ c₂ c₃)ᵀ := by simp
  rw [hsub, ← Matrix.transpose_nonsing_inv, one_sub_completeDag4EdgeMatrix_inv]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Backward path-weights vector `(1 - Lᵀ)⁻¹ *ᵥ e₃` of the complete 4-node DAG. -/
theorem completeDag4_backward_vec [CommRing R] (a₁ b₁ c₁ b₂ c₂ c₃ : R) :
    (1 - completeDag4EdgeMatrix a₁ b₁ c₁ b₂ c₂ c₃)⁻¹ *ᵥ Pi.single 3 1 =
      ![a₁ * b₂ * c₃ + a₁ * c₂ + b₁ * c₃ + c₁, b₂ * c₃ + c₂, c₃, 1] := by
  rw [one_sub_completeDag4EdgeMatrix_inv]
  ext i
  fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_four]

/-- Forward substitution on the complete 4-node DAG yields the first row of `(1 - Lᵀ)⁻¹`. -/
theorem completeDag4_forwardSubst_eq [CommRing R] (a₁ b₁ c₁ b₂ c₂ c₃ : R) :
    forwardSubst (completeDag4EdgeMatrix a₁ b₁ c₁ b₂ c₂ c₃)ᵀ (Pi.single 0 1) =
      ![1, a₁, a₁ * b₂ + b₁, a₁ * b₂ * c₃ + a₁ * c₂ + b₁ * c₃ + c₁] := by
  have hL : (completeDag4EdgeMatrix a₁ b₁ c₁ b₂ c₂ c₃)ᵀᵀ.IsStrictlyUpperTriangular := by
    simpa using isStrictlyUpperTriangular_completeDag4EdgeMatrix a₁ b₁ c₁ b₂ c₂ c₃
  rw [forwardSubst_eq_inv_mulVec hL, completeDag4_forward_vec]

/-- Back substitution on the complete 4-node DAG yields the last column of `(1 - Lᵀ)⁻¹`. -/
theorem completeDag4_backSubst_eq [CommRing R] (a₁ b₁ c₁ b₂ c₂ c₃ : R) :
    backSubst (completeDag4EdgeMatrix a₁ b₁ c₁ b₂ c₂ c₃) (Pi.single 3 1) =
      ![a₁ * b₂ * c₃ + a₁ * c₂ + b₁ * c₃ + c₁, b₂ * c₃ + c₂, c₃, 1] := by
  rw [backSubst_eq_inv_mulVec (isStrictlyUpperTriangular_completeDag4EdgeMatrix _ _ _ _ _ _),
    completeDag4_backward_vec]

/-- Forward path weight at sink `3` equals backward path weight at source `0` on the complete
4-node DAG, and both equal `a₁ * b₂ * c₃ + a₁ * c₂ + b₁ * c₃ + c₁`. -/
theorem completeDag4_forward_eq_backward [CommRing R] (a₁ b₁ c₁ b₂ c₂ c₃ : R) :
    ((1 - (completeDag4EdgeMatrix a₁ b₁ c₁ b₂ c₂ c₃)ᵀ)⁻¹ *ᵥ Pi.single 0 1) 3 =
        ((1 - completeDag4EdgeMatrix a₁ b₁ c₁ b₂ c₂ c₃)⁻¹ *ᵥ Pi.single 3 1) 0 ∧
      ((1 - completeDag4EdgeMatrix a₁ b₁ c₁ b₂ c₂ c₃)⁻¹ *ᵥ Pi.single 3 1) 0 =
        a₁ * b₂ * c₃ + a₁ * c₂ + b₁ * c₃ + c₁ := by
  rw [completeDag4_forward_vec, completeDag4_backward_vec]
  exact ⟨rfl, rfl⟩

/-- The complete directed acyclic graph on four ordered nodes (`i → j` iff `i < j`). -/
def completeDag4Digraph : Digraph (Fin 4) := ⟨(· < ·)⟩

/-- Definitional unfolding of `completeDag4Digraph`. -/
theorem completeDag4Digraph_def : completeDag4Digraph = ⟨(· < ·)⟩ := by rfl

/-- Adjacency in `completeDag4Digraph` holds iff `i < j`. -/
@[simp]
theorem completeDag4Digraph_adj (i j : Fin 4) : completeDag4Digraph.Adj i j ↔ i < j := by rfl

/-- The complete 4-node digraph is acyclic. -/
theorem isAcyclic_completeDag4Digraph : completeDag4Digraph.IsAcyclic :=
  Digraph.isAcyclic_iff_exists_linearOrder.mpr ⟨inferInstance, fun _ _ h ↦ h⟩

/-- Node `0` is the unique source of `completeDag4Digraph`. -/
theorem isSource_completeDag4Digraph_iff (v : Fin 4) :
    completeDag4Digraph.IsSource v ↔ v = 0 := by
  rw [Digraph.isSource_iff]
  simp only [completeDag4Digraph_adj]
  fin_cases v <;> decide

/-- Node `3` is the unique sink of `completeDag4Digraph`. -/
theorem isSink_completeDag4Digraph_iff (v : Fin 4) :
    completeDag4Digraph.IsSink v ↔ v = 3 := by
  rw [Digraph.isSink_iff]
  simp only [completeDag4Digraph_adj]
  fin_cases v <;> decide

/-- Finiteness of directed walks between any two vertices of `completeDag4Digraph`. -/
noncomputable scoped instance instFintypeCompleteDag4ArrowWalk (u v : Fin 4) :
    Fintype (TauCeti.ArrowWalk completeDag4Digraph.AdjHom u v) :=
  have := finite_arrowWalk_of_isAcyclic isAcyclic_completeDag4Digraph u v
  Fintype.ofFinite _

/-- Entry `(0, 3)` of `(1 - Lᵀ)⁻¹` equals the sum of directed walk weights from `0` to `3` in
`completeDag4Digraph`, and evaluates to `a₁ * b₂ * c₃ + a₁ * c₂ + b₁ * c₃ + c₁`. -/
theorem completeDag4_sum_walkWeight_eq [CommRing R] (a₁ b₁ c₁ b₂ c₂ c₃ : R) :
    ((1 - completeDag4EdgeMatrix a₁ b₁ c₁ b₂ c₂ c₃)⁻¹) 0 3 =
        ∑ p : TauCeti.ArrowWalk completeDag4Digraph.AdjHom 0 3,
          walkWeight (completeDag4EdgeMatrix a₁ b₁ c₁ b₂ c₂ c₃) p ∧
      ∑ p : TauCeti.ArrowWalk completeDag4Digraph.AdjHom 0 3,
          walkWeight (completeDag4EdgeMatrix a₁ b₁ c₁ b₂ c₂ c₃) p =
        a₁ * b₂ * c₃ + a₁ * c₂ + b₁ * c₃ + c₁ := by
  have hW : ∀ u v : Fin 4, ¬ completeDag4Digraph.Adj u v →
      completeDag4EdgeMatrix a₁ b₁ c₁ b₂ c₂ c₃ u v = 0 := fun u v hnot ↦
    Matrix.isStrictlyUpperTriangular_iff.mp
      (isStrictlyUpperTriangular_completeDag4EdgeMatrix a₁ b₁ c₁ b₂ c₂ c₃) hnot
  have hsum := one_sub_inv_apply_eq_sum_walkWeight isAcyclic_completeDag4Digraph hW 0 3
  refine ⟨hsum, ?_⟩
  rw [← hsum, one_sub_completeDag4EdgeMatrix_inv]
  rfl

/-- There are exactly `4` directed walks from `0` to `3` in `completeDag4Digraph`. -/
theorem card_completeDag4_walks_zero_three :
    Fintype.card (TauCeti.ArrowWalk completeDag4Digraph.AdjHom 0 3) = 4 := by
  have hone : ∀ {u v : Fin 4} (p : TauCeti.ArrowWalk completeDag4Digraph.AdjHom u v),
      walkWeight (completeDag4EdgeMatrix (1 : ℤ) 1 1 1 1 1) p = 1 := by
    intro u v p
    induction p with
    | nil => simp
    | cons q e ih =>
      rename_i x y
      rw [walkWeight_cons, ih, one_mul]
      have hlt : x < y := e.down
      fin_cases x <;> fin_cases y <;> simp at hlt ⊢
  have hsum := (completeDag4_sum_walkWeight_eq (1 : ℤ) 1 1 1 1 1).2
  have hcard :
      (∑ p : TauCeti.ArrowWalk completeDag4Digraph.AdjHom 0 3,
        walkWeight (completeDag4EdgeMatrix (1 : ℤ) 1 1 1 1 1) p) =
      (Fintype.card (TauCeti.ArrowWalk completeDag4Digraph.AdjHom 0 3) : ℤ) := by
    simp [hone]
  rw [hcard] at hsum
  omega

end CompleteDag4

/-! ### 2. Bipartite Source-Internal Block Formula -/

section BipartiteBlock

variable {s m R : Type*}

/-- Block upper-triangular edge-weight matrix `Matrix.fromBlocks 0 M 0 LtildeT` separating
sources `s` (with no inter-source edges) from internal nodes `m`. -/
def bipartiteDagMatrix [Zero R] (M : Matrix s m R) (LtildeT : Matrix m m R) :
    Matrix (s ⊕ m) (s ⊕ m) R :=
  Matrix.fromBlocks 0 M 0 LtildeT

/-- Definitional unfolding of `bipartiteDagMatrix`. -/
theorem bipartiteDagMatrix_def [Zero R] (M : Matrix s m R) (LtildeT : Matrix m m R) :
    bipartiteDagMatrix M LtildeT = Matrix.fromBlocks 0 M 0 LtildeT := by rfl

/-- Top-left block of `bipartiteDagMatrix` is zero. -/
@[simp]
theorem bipartiteDagMatrix_inl_inl [Zero R] (M : Matrix s m R) (LtildeT : Matrix m m R)
    (i j : s) : bipartiteDagMatrix M LtildeT (Sum.inl i) (Sum.inl j) = 0 := by rfl

/-- Top-right block of `bipartiteDagMatrix` is `M`. -/
@[simp]
theorem bipartiteDagMatrix_inl_inr [Zero R] (M : Matrix s m R) (LtildeT : Matrix m m R)
    (i : s) (j : m) : bipartiteDagMatrix M LtildeT (Sum.inl i) (Sum.inr j) = M i j := by rfl

/-- Bottom-left block of `bipartiteDagMatrix` is zero. -/
@[simp]
theorem bipartiteDagMatrix_inr_inl [Zero R] (M : Matrix s m R) (LtildeT : Matrix m m R)
    (i : m) (j : s) : bipartiteDagMatrix M LtildeT (Sum.inr i) (Sum.inl j) = 0 := by rfl

/-- Bottom-right block of `bipartiteDagMatrix` is `LtildeT`. -/
@[simp]
theorem bipartiteDagMatrix_inr_inr [Zero R] (M : Matrix s m R) (LtildeT : Matrix m m R)
    (i j : m) : bipartiteDagMatrix M LtildeT (Sum.inr i) (Sum.inr j) = LtildeT i j := by rfl

/-- Block inverse formula for a bipartite source-to-internal DAG matrix when `1 - LtildeT` is
a unit. -/
theorem one_sub_bipartiteDagMatrix_inv [Fintype s] [DecidableEq s] [Fintype m] [DecidableEq m]
    [CommRing R] (M : Matrix s m R) {LtildeT : Matrix m m R} (hL : IsUnit (1 - LtildeT)) :
    (1 - bipartiteDagMatrix M LtildeT)⁻¹ =
      Matrix.fromBlocks 1 (M * (1 - LtildeT)⁻¹) 0 (1 - LtildeT)⁻¹ := by
  refine Matrix.inv_eq_right_inv ?_
  have hdet : IsUnit (1 - LtildeT).det := (Matrix.isUnit_iff_isUnit_det _).mp hL
  have hsub : 1 - bipartiteDagMatrix M LtildeT = Matrix.fromBlocks 1 (-M) 0 (1 - LtildeT) := by
    ext (i | i) (j | j) <;> simp [Matrix.one_apply]
  rw [hsub, Matrix.fromBlocks_multiply]
  simp [Matrix.mul_nonsing_inv _ hdet, Matrix.fromBlocks_one]

/-- Block inverse formula specialized to strictly upper-triangular internal matrix `LtildeT`. -/
theorem one_sub_bipartiteDagMatrix_inv_of_isStrictlyUpperTriangular
    [Fintype s] [DecidableEq s] [Fintype m] [DecidableEq m] [CommRing R] [Preorder m]
    (M : Matrix s m R) {LtildeT : Matrix m m R} (hL : LtildeT.IsStrictlyUpperTriangular) :
    (1 - bipartiteDagMatrix M LtildeT)⁻¹ =
      Matrix.fromBlocks 1 (M * (1 - LtildeT)⁻¹) 0 (1 - LtildeT)⁻¹ :=
  one_sub_bipartiteDagMatrix_inv M (isUnit_one_sub_of_isStrictlyUpperTriangular hL)

/-- Extracting the source entries of `(1 - bipartiteDagMatrix M LtildeT)⁻¹ *ᵥ Sum.elim 0 t`
yields `(M * (1 - LtildeT)⁻¹) *ᵥ t`. -/
theorem bipartiteDag_pathWeights_eq [Fintype s] [DecidableEq s] [Fintype m] [DecidableEq m]
    [CommRing R] (M : Matrix s m R) {LtildeT : Matrix m m R} (hL : IsUnit (1 - LtildeT))
    (t : m → R) :
    (fun i : s ↦ ((1 - bipartiteDagMatrix M LtildeT)⁻¹ *ᵥ Sum.elim 0 t) (Sum.inl i)) =
      (M * (1 - LtildeT)⁻¹) *ᵥ t := by
  rw [one_sub_bipartiteDagMatrix_inv M hL]
  ext i
  simp [Matrix.mulVec, dotProduct]

/-- Associative reverse-mode form of `bipartiteDag_pathWeights_eq`: source-to-sink path weights
equal `M *ᵥ ((1 - LtildeT)⁻¹ *ᵥ t)`. -/
theorem bipartiteDag_pathWeights_eq_mulVec [Fintype s] [DecidableEq s] [Fintype m]
    [DecidableEq m] [CommRing R] (M : Matrix s m R) {LtildeT : Matrix m m R}
    (hL : IsUnit (1 - LtildeT)) (t : m → R) :
    (fun i : s ↦ ((1 - bipartiteDagMatrix M LtildeT)⁻¹ *ᵥ Sum.elim 0 t) (Sum.inl i)) =
      M *ᵥ ((1 - LtildeT)⁻¹ *ᵥ t) := by
  rw [bipartiteDag_pathWeights_eq M hL t, Matrix.mulVec_mulVec]

/-- Block inverse formula in `Mᵀ` form for a bipartite source-to-internal DAG matrix when
`1 - LtildeT` is a unit. -/
theorem one_sub_bipartiteDagMatrix_transpose_inv [Fintype s] [DecidableEq s] [Fintype m]
    [DecidableEq m] [CommRing R] (M : Matrix m s R) {LtildeT : Matrix m m R}
    (hL : IsUnit (1 - LtildeT)) :
    (1 - bipartiteDagMatrix Mᵀ LtildeT)⁻¹ =
      Matrix.fromBlocks 1 (Mᵀ * (1 - LtildeT)⁻¹) 0 (1 - LtildeT)⁻¹ :=
  one_sub_bipartiteDagMatrix_inv Mᵀ hL

/-- Block inverse formula in `Mᵀ` form specialized to a strictly upper-triangular internal matrix
`LtildeT`. -/
theorem one_sub_bipartiteDagMatrix_transpose_inv_of_isStrictlyUpperTriangular
    [Fintype s] [DecidableEq s] [Fintype m] [DecidableEq m] [CommRing R] [Preorder m]
    (M : Matrix m s R) {LtildeT : Matrix m m R} (hL : LtildeT.IsStrictlyUpperTriangular) :
    (1 - bipartiteDagMatrix Mᵀ LtildeT)⁻¹ =
      Matrix.fromBlocks 1 (Mᵀ * (1 - LtildeT)⁻¹) 0 (1 - LtildeT)⁻¹ :=
  one_sub_bipartiteDagMatrix_inv_of_isStrictlyUpperTriangular Mᵀ hL

/-- Extracting the source entries of `(1 - bipartiteDagMatrix Mᵀ LtildeT)⁻¹ *ᵥ Sum.elim 0 t`
yields `(Mᵀ * (1 - LtildeT)⁻¹) *ᵥ t`. -/
theorem bipartiteDag_transpose_pathWeights_eq [Fintype s] [DecidableEq s] [Fintype m]
    [DecidableEq m] [CommRing R] (M : Matrix m s R) {LtildeT : Matrix m m R}
    (hL : IsUnit (1 - LtildeT)) (t : m → R) :
    (fun i : s ↦ ((1 - bipartiteDagMatrix Mᵀ LtildeT)⁻¹ *ᵥ Sum.elim 0 t) (Sum.inl i)) =
      (Mᵀ * (1 - LtildeT)⁻¹) *ᵥ t :=
  bipartiteDag_pathWeights_eq Mᵀ hL t

/-- Associative reverse-mode form of `bipartiteDag_transpose_pathWeights_eq`: source-to-sink path
weights equal `Mᵀ *ᵥ ((1 - LtildeT)⁻¹ *ᵥ t)`. -/
theorem bipartiteDag_transpose_pathWeights_eq_mulVec [Fintype s] [DecidableEq s] [Fintype m]
    [DecidableEq m] [CommRing R] (M : Matrix m s R) {LtildeT : Matrix m m R}
    (hL : IsUnit (1 - LtildeT)) (t : m → R) :
    (fun i : s ↦ ((1 - bipartiteDagMatrix Mᵀ LtildeT)⁻¹ *ᵥ Sum.elim 0 t) (Sum.inl i)) =
      Mᵀ *ᵥ ((1 - LtildeT)⁻¹ *ᵥ t) :=
  bipartiteDag_pathWeights_eq_mulVec Mᵀ hL t

end BipartiteBlock

/-! ### 3. General `n`-Layer MLP Spine DAG and Multiplication Complexity -/

section MLPSpine

variable {n : ℕ} {R : Type*}

/-- Superdiagonal edge-weight matrix `L̃ᵀ` of an `n`-node linear MLP spine, with weight `a i`
on the directed edge from node `i` to node `i + 1`. -/
def mlpSpineMatrix [Zero R] (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦ if i.val + 1 = j.val then a i else 0

/-- Definitional unfolding of `mlpSpineMatrix`. -/
theorem mlpSpineMatrix_def [Zero R] (a : Fin n → R) :
    mlpSpineMatrix a = Matrix.of fun i j ↦ if i.val + 1 = j.val then a i else 0 := by rfl

/-- Entry formula for `mlpSpineMatrix`. -/
@[simp]
theorem mlpSpineMatrix_apply [Zero R] (a : Fin n → R) (i j : Fin n) :
    mlpSpineMatrix a i j = if i.val + 1 = j.val then a i else 0 := by rfl

/-- Upper-triangular path-weights matrix of an `n`-node linear MLP spine, whose `(i, j)` entry
for `i ≤ j` is the product of spine weights `a k` over `i ≤ k < j`. -/
def mlpSpinePathMatrix [CommMonoidWithZero R] (a : Fin n → R) : Matrix (Fin n) (Fin n) R :=
  Matrix.of fun i j ↦
    if i ≤ j then ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i ≤ k ∧ k < j), a k else 0

/-- Definitional unfolding of `mlpSpinePathMatrix`. -/
theorem mlpSpinePathMatrix_def [CommMonoidWithZero R] (a : Fin n → R) :
    mlpSpinePathMatrix a =
      Matrix.of fun i j ↦
        if i ≤ j then ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i ≤ k ∧ k < j), a k else 0 := by
  rfl

/-- Entry formula for `mlpSpinePathMatrix`. -/
@[simp]
theorem mlpSpinePathMatrix_apply [CommMonoidWithZero R] (a : Fin n → R) (i j : Fin n) :
    mlpSpinePathMatrix a i j =
      if i ≤ j then ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i ≤ k ∧ k < j), a k else 0 := by
  rfl

/-- The MLP spine matrix `mlpSpineMatrix a` is strictly upper triangular. -/
theorem isStrictlyUpperTriangular_mlpSpineMatrix [Zero R] (a : Fin n → R) :
    (mlpSpineMatrix a).IsStrictlyUpperTriangular := by
  rw [Matrix.isStrictlyUpperTriangular_iff]
  intro i j hlt
  have hne : i.val + 1 ≠ j.val := by
    have : ¬ (i.val < j.val) := hlt
    omega
  simp [hne]

/-- Closed-form inverse `(1 - mlpSpineMatrix a)⁻¹ = mlpSpinePathMatrix a` for arbitrary `n`. -/
theorem one_sub_mlpSpineMatrix_inv [CommRing R] (a : Fin n → R) :
    (1 - mlpSpineMatrix a)⁻¹ = mlpSpinePathMatrix a := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  have hsum :
      ∑ k : Fin n, (1 - mlpSpineMatrix a) i k * mlpSpinePathMatrix a k j =
        mlpSpinePathMatrix a i j -
          ∑ k : Fin n, mlpSpineMatrix a i k * mlpSpinePathMatrix a k j := by
    simp only [Matrix.sub_apply, Matrix.one_apply, sub_mul, Finset.sum_sub_distrib, ite_mul,
      one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
  have hempty : Finset.univ.filter (fun k : Fin n ↦ i ≤ k ∧ k < i) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun _ _ h ↦ not_lt_of_ge h.1 h.2
  rw [hsum]
  by_cases hnext : i.val + 1 < n
  · let i' : Fin n := ⟨i.val + 1, hnext⟩
    have hstep :
        ∑ k : Fin n, mlpSpineMatrix a i k * mlpSpinePathMatrix a k j =
          a i * mlpSpinePathMatrix a i' j := by
      rw [Finset.sum_eq_single i']
      · simp [i']
      · intro k _ hne
        have hval : i.val + 1 ≠ k.val := fun h ↦ hne (Fin.ext h.symm)
        simp [hval]
      · exact fun hmem ↦ (hmem (Finset.mem_univ i')).elim
    rw [hstep]
    rcases lt_trichotomy i j with hij | rfl | hji
    · have hi'_le : i' ≤ j := by
        change i.val + 1 ≤ j.val
        have : i.val < j.val := hij
        omega
      have hfilter :
          Finset.univ.filter (fun k : Fin n ↦ i ≤ k ∧ k < j) =
            insert i (Finset.univ.filter (fun k : Fin n ↦ i' ≤ k ∧ k < j)) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
          Fin.le_def, Fin.lt_def, Fin.ext_iff, i']
        have : i.val < j.val := hij
        omega
      have hnotmem : i ∉ Finset.univ.filter (fun k : Fin n ↦ i' ≤ k ∧ k < j) := by
        simp [i', Fin.le_def]
      simp [ne_of_lt hij, le_of_lt hij, hi'_le, hfilter, Finset.prod_insert hnotmem]
    · have hnotle : ¬ (i' ≤ i) := by
        change ¬ (i.val + 1 ≤ i.val)
        omega
      simp [hnotle, hempty]
    · have hnot2 : ¬ (i' ≤ j) := by
        change ¬ (i.val + 1 ≤ j.val)
        have : j.val < i.val := hji
        omega
      simp [ne_of_gt hji, not_le.mpr hji, hnot2]
  · have hstep : ∑ k : Fin n, mlpSpineMatrix a i k * mlpSpinePathMatrix a k j = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hne : i.val + 1 ≠ k.val := by have hk := k.isLt; omega
      simp [hne]
    rw [hstep, sub_zero]
    by_cases hij : i = j
    · subst hij; simp [hempty]
    · have hnotle : ¬ (i ≤ j) := by
        change ¬ (i.val ≤ j.val)
        have hne : i.val ≠ j.val := fun h ↦ hij (Fin.ext h)
        have hj := j.isLt
        omega
      simp [hij, hnotle]

/-- Source-to-node path weights for a diagonal feed matrix `Matrix.diagonal m` and linear spine
`mlpSpineMatrix a`. -/
theorem mlpSpine_pathWeights_single [CommRing R] (m a : Fin n → R) (i j : Fin n) :
    ((Matrix.diagonal m * (1 - mlpSpineMatrix a)⁻¹) *ᵥ Pi.single j 1) i =
      if i ≤ j then
        m i * ∏ k ∈ Finset.univ.filter (fun k : Fin n ↦ i ≤ k ∧ k < j), a k
      else 0 := by
  rw [one_sub_mlpSpineMatrix_inv, ← Matrix.mulVec_mulVec]
  by_cases hij : i ≤ j <;>
    simp [hij, Matrix.mulVec_diagonal, Matrix.mulVec_single]

/-- Source-to-sink path weights of an `(n + 1)`-layer MLP spine with sink `Fin.last n`. -/
theorem mlpSpine_pathWeights_eq [CommRing R] (m a : Fin (n + 1) → R) (i : Fin (n + 1)) :
    ((Matrix.diagonal m * (1 - mlpSpineMatrix a)⁻¹) *ᵥ Pi.single (Fin.last n) 1) i =
      m i * ∏ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ i ≤ k ∧ k < Fin.last n), a k := by
  simp [mlpSpine_pathWeights_single, Fin.le_last]

/-- Source-to-sink path weights extracted from the full bipartite MLP DAG matrix
`bipartiteDagMatrix (Matrix.diagonal m) (mlpSpineMatrix a)`. -/
theorem mlp_bipartite_pathWeights_eq [CommRing R] (m a : Fin (n + 1) → R) (i : Fin (n + 1)) :
    ((1 - bipartiteDagMatrix (Matrix.diagonal m) (mlpSpineMatrix a))⁻¹ *ᵥ
        Sum.elim 0 (Pi.single (Fin.last n) 1)) (Sum.inl i) =
      m i * ∏ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ i ≤ k ∧ k < Fin.last n), a k := by
  have hU : IsUnit (1 - mlpSpineMatrix a) :=
    isUnit_one_sub_of_isStrictlyUpperTriangular (isStrictlyUpperTriangular_mlpSpineMatrix a)
  have h := congrFun
    (bipartiteDag_pathWeights_eq (Matrix.diagonal m) hU (Pi.single (Fin.last n) 1)) i
  simpa [mlpSpine_pathWeights_eq] using h

/-- Concrete 4-layer MLP spine path weights: multiplying `diagonal ![w, x, y, z] * (1 - L̃ᵀ)⁻¹`
by `![0, 0, 0, 1]` yields `![w * a₀ * b₀ * c₀, x * b₀ * c₀, y * c₀, z]`. -/
theorem mlpSpine4_pathWeights_eq [CommRing R] (w x y z a₀ b₀ c₀ : R) :
    (Matrix.diagonal ![w, x, y, z] * (1 - mlpSpineMatrix ![a₀, b₀, c₀, 0])⁻¹) *ᵥ
        ![0, 0, 0, 1] =
      ![w * a₀ * b₀ * c₀, x * b₀ * c₀, y * c₀, z] := by
  have hsingle : (![0, 0, 0, 1] : Fin 4 → R) = Pi.single (Fin.last 3) 1 := by
    ext i
    fin_cases i <;> simp [Fin.last]
  rw [hsingle]
  ext i
  rw [mlpSpine_pathWeights_eq]
  fin_cases i <;> simp [Finset.prod_filter, Fin.prod_univ_four, Fin.last, mul_assoc]

/-- Source-to-sink path weights in `Mᵀ` form for an `(n + 1)`-layer MLP spine with sink
`Fin.last n` and diagonal source-to-internal matrix `(Matrix.diagonal m)ᵀ`. -/
theorem mlpSpine_transpose_pathWeights_eq [CommRing R] (m a : Fin (n + 1) → R)
    (i : Fin (n + 1)) :
    (((Matrix.diagonal m)ᵀ * (1 - mlpSpineMatrix a)⁻¹) *ᵥ Pi.single (Fin.last n) 1) i =
      m i * ∏ k ∈ Finset.univ.filter (fun k : Fin (n + 1) ↦ i ≤ k ∧ k < Fin.last n), a k := by
  rw [Matrix.diagonal_transpose, mlpSpine_pathWeights_eq]

/-- Concrete 4-layer MLP spine path weights in `Mᵀ` form: multiplying
`(Matrix.diagonal ![w, x, y, z])ᵀ * (1 - L̃ᵀ)⁻¹` by `![0, 0, 0, 1]` yields
`![w * a₀ * b₀ * c₀, x * b₀ * c₀, y * c₀, z]`. -/
theorem mlpSpine4_transpose_pathWeights_eq [CommRing R] (w x y z a₀ b₀ c₀ : R) :
    ((Matrix.diagonal ![w, x, y, z])ᵀ * (1 - mlpSpineMatrix ![a₀, b₀, c₀, 0])⁻¹) *ᵥ
        ![0, 0, 0, 1] =
      ![w * a₀ * b₀ * c₀, x * b₀ * c₀, y * c₀, z] := by
  rw [Matrix.diagonal_transpose, mlpSpine4_pathWeights_eq]

/-- Forward-mode multiplication count for an `n`-layer MLP spine: source `i` performs
`n - 1 - i` multiplications along the spine to reach the sink. -/
def mlpForwardMultCount (n : ℕ) : ℕ :=
  ∑ i : Fin n, (n - 1 - i.val)

/-- Definitional unfolding of `mlpForwardMultCount`. -/
theorem mlpForwardMultCount_def (n : ℕ) :
    mlpForwardMultCount n = ∑ i : Fin n, (n - 1 - i.val) := by rfl

/-- Reverse-mode multiplication count for an `n`-layer MLP spine: `n - 2` suffix products
along the spine plus `n - 1` parameter-feed multiplications. -/
def mlpReverseMultCount (n : ℕ) : ℕ :=
  (n - 2) + (n - 1)

/-- Definitional unfolding of `mlpReverseMultCount`. -/
theorem mlpReverseMultCount_def (n : ℕ) :
    mlpReverseMultCount n = (n - 2) + (n - 1) := by rfl

/-- Closed-form forward-mode multiplication count `n * (n - 1) / 2`. -/
@[simp]
theorem mlpForwardMultCount_eq (n : ℕ) :
    mlpForwardMultCount n = n * (n - 1) / 2 := by
  have h2 : 2 * mlpForwardMultCount n = n * (n - 1) := by
    induction n with
    | zero => simp [mlpForwardMultCount_def]
    | succ k ih =>
      have hstep : mlpForwardMultCount (k + 1) = k + mlpForwardMultCount k := by
        simp only [mlpForwardMultCount_def, Fin.sum_univ_succ, Fin.val_zero, Fin.val_succ,
          Nat.add_sub_cancel, Nat.sub_zero]
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        omega
      rw [hstep, mul_add, ih]
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        ring
  omega

/-- Closed-form reverse-mode multiplication count `2 * n - 3` for `n ≥ 2`. -/
theorem mlpReverseMultCount_eq (n : ℕ) (hn : 2 ≤ n) :
    mlpReverseMultCount n = 2 * n - 3 := by
  rw [mlpReverseMultCount_def]
  omega

/-- For `n ≥ 4`, reverse mode uses strictly fewer multiplications than forward mode on the
`n`-layer MLP spine. -/
theorem mlpReverseMultCount_lt_forward (n : ℕ) (hn : 4 ≤ n) :
    mlpReverseMultCount n < mlpForwardMultCount n := by
  rw [mlpReverseMultCount_eq n (by omega), mlpForwardMultCount_eq]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hmul : (4 + k) * (4 + k - 1) = 12 + 7 * k + k * k := by
    have : 4 + k - 1 = 3 + k := by omega
    rw [this]
    ring
  rw [hmul]
  omega

/-- For `n = 4`, forward mode requires `6` multiplications. -/
theorem mlpForwardMultCount_four : mlpForwardMultCount 4 = 6 := by
  simp

/-- For `n = 4`, reverse mode requires `5` multiplications. -/
theorem mlpReverseMultCount_four : mlpReverseMultCount 4 = 5 := by
  decide

end MLPSpine

end Papers.arxiv_2303_15449
