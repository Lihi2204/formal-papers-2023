module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Silvia Noschese and Lothar Reichel, "Network analysis with the aid of the path length matrix",
arXiv:2305.07978 (staged 2023-05-13), https://arxiv.org/abs/2305.07978. Original paper
copyright (c) 2023 Silvia Noschese and Lothar Reichel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements,
algorithms, and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import Papers.arxiv_2305_07978.MinPlusPathLength
public import Mathlib.Combinatorics.SimpleGraph.Diam

import Papers.arxiv_2305_07978.BellmanFordAndGraphDist
import Papers.arxiv_2305_07978.PathGraphWiener

/-!
# Network Centrality, Eccentricity, Radius, Diameter, and Average Shortest Path Length

Formalization of Sections 3.1–3.3 and the closeness, eccentricity, and radius/center portions of
Section 3.6 of Silvia Noschese and Lothar Reichel, *Network analysis with the aid of the path
length matrix* (`arXiv:2305.07978v1`): `pathLengthMatrixReal` and reindexing equivariance,
closeness out- and in-centrality (`closenessOut`, `closenessIn`), extended and real eccentricity,
diameter, out- and in-radius, and out- and in-centers (`r ≤ d ≤ 2r`), average shortest path length
and the Wiener upper bound `(n + 1) / 3`, and exact bridges to `SimpleGraph.adjMatrix ℝ`.

## Main declarations

- `pathLengthMatrixReal`, `pathLengthMatrix_submatrix_equiv`,
  `pathLengthMatrixReal_submatrix_equiv`, `reciprocalPathLengthMatrix_submatrix_equiv`,
  `isStronglyConnected_pathLengthMatrix_lt_top`, `isStronglyConnected_coe_pathLengthMatrixReal`
- `closenessOut`, `closenessIn`, `closenessOut_pos`, `closenessIn_pos`,
  `closenessIn_eq_closenessOut_transpose`, `isSymm_closenessIn_eq_closenessOut`,
  `closenessOut_eq_inv_mulVec_ones`, `closenessIn_eq_inv_ones_dotProduct_mulVec_single`,
  `closenessOut_eq_inv_ones_dotProduct_mulVec_single`, `reindex_closenessOut`,
  `reindex_closenessIn`
- `eccentOutTop`, `eccentInTop`, `eccentOutTop_eq_sup'_erase`, `eccentInTop_eq_sup'_erase`,
  `graphDiamTop`, `graphRadiusOutTop`, `graphRadiusInTop`, `eccentOut`, `eccentIn`, `graphDiam`,
  `graphRadiusOut`, `graphRadiusIn`, `graphCenterOut`, `graphCenterIn`,
  `graphRadiusOutTop_le_and_diamTop_le_two_mul`, `graphRadiusOut_le_and_diam_le_two_mul`,
  `isSymm_graphRadiusIn_eq_graphRadiusOut`, `isSymm_graphCenterIn_eq_graphCenterOut`
- `avgShortestPathLength`, `avgShortestPathLength_transpose`,
  `avgShortestPathLength_eq_quadForm`, `reindex_avgShortestPathLength`
- `connected_isStronglyConnected_adjMatrix`, `pathLengthMatrixReal_adjMatrix_eq_dist`,
  `reciprocalPathLengthMatrix_adjMatrix_eq`, `closenessOut_adjMatrix`, `eccentOutTop_adjMatrix`,
  `eccentOut_adjMatrix`, `connected_eccentOut_adjMatrix`, `graphDiamTop_adjMatrix`,
  `graphDiam_adjMatrix`, `graphRadiusOutTop_adjMatrix`, `graphRadiusOut_adjMatrix`,
  `connected_graphRadiusOut_adjMatrix`, `graphCenterOut_adjMatrix`,
  `avgShortestPathLength_adjMatrix_eq_avgDist`, `avgShortestPathLength_adjMatrix_pathGraph`,
  `avgShortestPathLength_adjMatrix_le`

## Source correspondence

- `main.tex` (`\label{s3}`, lines 457–506 and 611–636):
  Sections 3.1–3.3 and out- and in-centrality for closeness, eccentricity, radius, and center in
  Section 3.6.

## Formalization Notes

- Line 465 writes `[A^{n-1,\star}\mathbf{1}_i]^{-1}` (a column vector); intended scalar formulas
  are `[(A^{n-1,\star}\mathbf{1})_i]^{-1}` (`closenessOut_eq_inv_mulVec_ones`) and
  `[\mathbf{1}^T A^{n-1,\star}\mathbf{1}_i]^{-1}`
  (`closenessOut_eq_inv_ones_dotProduct_mulVec_single`).
-/

public section

namespace Papers.arxiv_2305_07978

open Matrix SimpleGraph

/-! ### Real path length matrix, positivity, finiteness, and reindexing -/

section Helpers

private lemma sum_erase_equiv {V W R : Type*} [Fintype V] [Fintype W] [DecidableEq V]
    [DecidableEq W] [AddCommMonoid R] (e : W ≃ V) (i : W) (f : V → R) :
    ∑ j ∈ Finset.univ.erase i, f (e j) = ∑ j ∈ Finset.univ.erase (e i), f j :=
  Finset.sum_bij (fun j _ ↦ e j)
    (fun j hj ↦ Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hj).1 (e.injective h), Finset.mem_univ _⟩)
    (fun _ _ _ _ h ↦ e.injective h)
    (fun y hy ↦ ⟨e.symm y, Finset.mem_erase.mpr
      ⟨fun h ↦ (Finset.mem_erase.mp hy).1 (by rw [← h, e.apply_symm_apply]), Finset.mem_univ _⟩,
      e.apply_symm_apply y⟩) (fun _ _ ↦ rfl)

private lemma sum_erase_transpose {V : Type*} [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) :
    (∑ i : V, ∑ j ∈ Finset.univ.erase i, M j i) =
      ∑ i : V, ∑ j ∈ Finset.univ.erase i, M i j := by
  have hrow : ∀ N : Matrix V V ℝ, (∑ i : V, ∑ j ∈ Finset.univ.erase i, N i j) =
      (∑ i : V, ∑ j : V, N i j) - ∑ i : V, N i i := fun N ↦ by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ ↦
      eq_sub_of_add_eq (Finset.sum_erase_add _ (fun j ↦ N i j) (Finset.mem_univ i))
  change (∑ i : V, ∑ j ∈ Finset.univ.erase i, Mᵀ i j) = _
  rw [hrow Mᵀ, hrow M]; simp_rw [transpose_apply]; rw [Finset.sum_comm]

private lemma sup'_univ_equiv {V W α : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    [SemilatticeSup α] (e : W ≃ V) (f : V → α) :
    Finset.univ.sup' Finset.univ_nonempty (fun j : W ↦ f (e j)) =
      Finset.univ.sup' Finset.univ_nonempty f :=
  le_antisymm (Finset.sup'_le _ _ fun j _ ↦ Finset.le_sup' f (Finset.mem_univ (e j)))
    (Finset.sup'_le _ _ fun j _ ↦ by
      simpa using Finset.le_sup' (fun k : W ↦ f (e k)) (Finset.mem_univ (e.symm j)))

private lemma inf'_univ_equiv {V W α : Type*} [Fintype V] [Fintype W] [Nonempty V] [Nonempty W]
    [SemilatticeInf α] (e : W ≃ V) (f : V → α) :
    Finset.univ.inf' Finset.univ_nonempty (fun j : W ↦ f (e j)) =
      Finset.univ.inf' Finset.univ_nonempty f :=
  le_antisymm (Finset.le_inf' _ _ fun j _ ↦ by
      simpa using Finset.inf'_le (fun k : W ↦ f (e k)) (Finset.mem_univ (e.symm j)))
    (Finset.le_inf' _ _ fun j _ ↦ Finset.inf'_le f (Finset.mem_univ (e j)))

private lemma coe_untopD_of_lt_top {x : WithTop ℝ} (hx : x < ⊤) :
    WithTop.some (WithTop.untopD 0 x) = x := by
  cases x with | top => exact (lt_irrefl (⊤ : WithTop ℝ) hx).elim | coe r => rfl

private lemma two_mul_withTop (x : WithTop ℝ) : (2 : WithTop ℝ) * x = x + x := by
  cases x with
  | top =>
    have h2 : (2 : WithTop ℝ) ≠ 0 := WithTop.coe_ne_zero.mpr two_ne_zero
    simp [WithTop.mul_top' (2 : WithTop ℝ), h2]
  | coe r =>
    rw [show (2 : WithTop ℝ) = ((2 : ℝ) : WithTop ℝ) from rfl, ← WithTop.coe_mul,
      ← WithTop.coe_add, two_mul]

end Helpers

section RealAndReindex

variable {V W : Type*} [Fintype V] [DecidableEq V]

/-- Real-valued projection of `pathLengthMatrix A k`, sending `⊤` to `0` via
`WithTop.untopD 0`. -/
noncomputable def pathLengthMatrixReal (A : Matrix V V ℝ) (k : ℕ) : Matrix V V ℝ :=
  Matrix.of fun i j ↦ WithTop.untopD 0 (pathLengthMatrix A k i j)
/-- Definitional unfolding of `pathLengthMatrixReal`. -/
theorem pathLengthMatrixReal_def (A : Matrix V V ℝ) (k : ℕ) :
    pathLengthMatrixReal A k =
      Matrix.of fun i j ↦ WithTop.untopD 0 (pathLengthMatrix A k i j) := by rfl
/-- Entrywise evaluation of `pathLengthMatrixReal`. -/
@[simp, grind =]
theorem pathLengthMatrixReal_apply (A : Matrix V V ℝ) (k : ℕ) (i j : V) :
    pathLengthMatrixReal A k i j = WithTop.untopD 0 (pathLengthMatrix A k i j) := by rfl

/-- Diagonal entries of `pathLengthMatrixReal A k` vanish for any simple weight matrix `A`. -/
theorem pathLengthMatrixReal_diag {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A) (k : ℕ)
    (i : V) : pathLengthMatrixReal A k i i = 0 := by
  rw [pathLengthMatrixReal_apply, pathLengthMatrix_diag_eq_zero hA k i]; rfl

/-- Every entry of `pathLengthMatrixReal A k` is nonnegative for any simple weight matrix `A`. -/
theorem pathLengthMatrixReal_nonneg {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A) (k : ℕ)
    (i j : V) : 0 ≤ pathLengthMatrixReal A k i j := by
  rw [pathLengthMatrixReal_apply]; cases h : pathLengthMatrix A k i j with
  | top => simp
  | coe r => exact WithTop.coe_le_coe.mp (h ▸ pathLengthMatrix_nonneg hA.nonneg k i j)

/-- Transposing `A` commutes with taking `pathLengthMatrixReal A k`. -/
theorem pathLengthMatrixReal_transpose (A : Matrix V V ℝ) (k : ℕ) :
    pathLengthMatrixReal Aᵀ k = (pathLengthMatrixReal A k)ᵀ := by
  ext i j; rw [transpose_apply, pathLengthMatrixReal_apply, pathLengthMatrixReal_apply,
    pathLengthMatrix_transpose, transpose_apply]

/-- The real path length matrix of a symmetric matrix is symmetric. -/
theorem isSymm_pathLengthMatrixReal {A : Matrix V V ℝ} (hA : A.IsSymm) (k : ℕ) :
    (pathLengthMatrixReal A k).IsSymm := by
  rw [Matrix.IsSymm, ← pathLengthMatrixReal_transpose, hA]

/-- Off-diagonal path lengths in a simple weight matrix are strictly positive in `WithTop ℝ`. -/
theorem pathLengthMatrix_pos_of_ne {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A) (k : ℕ)
    {i j : V} (hij : i ≠ j) : (0 : WithTop ℝ) < pathLengthMatrix A k i j := by
  by_cases htop : pathLengthMatrix A k i j = ⊤
  · rw [htop]; exact WithTop.coe_lt_top (0 : ℝ)
  · obtain ⟨p, -, -, hwt⟩ :=
      exists_isPath_arrowWalkWeight_eq_pathLengthMatrix hA (lt_top_iff_ne_top.mpr htop)
    rw [← hwt]; refine WithTop.coe_lt_coe.mpr ?_; cases p with
    | nil => exact (hij rfl).elim
    | @cons _ _ q e =>
      rw [arrowWalkWeight_cons]
      exact add_pos_of_nonneg_of_pos (arrowWalkWeight_nonneg hA.nonneg q) e.down

/-- Reachability in `A.supportDigraph` guarantees finite path length at step `|V| - 1`. -/
theorem pathLengthMatrix_lt_top_of_reflTransGen {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A)
    {i j : V} (hreach : Relation.ReflTransGen A.supportDigraph.Adj i j) :
    pathLengthMatrix A (Fintype.card V - 1) i j < ⊤ := by
  classical
  obtain ⟨r⟩ := Digraph.nonempty_arrowWalk_iff_reflTransGen.mpr hreach
  obtain ⟨q, -, -, hqlen, -⟩ := exists_isPath_arrowWalkWeight_le hA.nonneg r
  exact (pathLengthMatrix_le_arrowWalkWeight hA q hqlen).trans_lt (WithTop.coe_lt_top _)

/-- Every entry of `pathLengthMatrix A (|V| - 1)` is finite when `A` is strongly connected. -/
theorem isStronglyConnected_pathLengthMatrix_lt_top {A : Matrix V V ℝ}
    (hA : IsSimpleWeightMatrix A) (hconn : A.IsStronglyConnected) (i j : V) :
    pathLengthMatrix A (Fintype.card V - 1) i j < ⊤ :=
  pathLengthMatrix_lt_top_of_reflTransGen hA (hconn i j)

/-- Under strong connectivity, `pathLengthMatrixReal` embeds back into `pathLengthMatrix`. -/
theorem isStronglyConnected_coe_pathLengthMatrixReal {A : Matrix V V ℝ}
    (hA : IsSimpleWeightMatrix A) (hconn : A.IsStronglyConnected) (i j : V) :
    (pathLengthMatrixReal A (Fintype.card V - 1) i j : WithTop ℝ) =
      pathLengthMatrix A (Fintype.card V - 1) i j := by
  rw [pathLengthMatrixReal_apply]
  exact coe_untopD_of_lt_top (isStronglyConnected_pathLengthMatrix_lt_top hA hconn i j)

/-- Off-diagonal entries of `pathLengthMatrixReal A (|V| - 1)` are positive under strong
connectivity. -/
theorem isStronglyConnected_pathLengthMatrixReal_pos_of_ne {A : Matrix V V ℝ}
    (hA : IsSimpleWeightMatrix A) (hconn : A.IsStronglyConnected) {i j : V} (hij : i ≠ j) :
    0 < pathLengthMatrixReal A (Fintype.card V - 1) i j := by
  rw [← WithTop.coe_lt_coe, isStronglyConnected_coe_pathLengthMatrixReal hA hconn i j]
  exact pathLengthMatrix_pos_of_ne hA _ hij

/-- Real triangle inequality for `pathLengthMatrixReal` under strong connectivity. -/
theorem isStronglyConnected_pathLengthMatrixReal_triangle {A : Matrix V V ℝ}
    (hA : IsSimpleWeightMatrix A) (hconn : A.IsStronglyConnected) (i h j : V) :
    pathLengthMatrixReal A (Fintype.card V - 1) i j ≤
      pathLengthMatrixReal A (Fintype.card V - 1) i h +
        pathLengthMatrixReal A (Fintype.card V - 1) h j := by
  rw [← WithTop.coe_le_coe, WithTop.coe_add,
    isStronglyConnected_coe_pathLengthMatrixReal hA hconn i j,
    isStronglyConnected_coe_pathLengthMatrixReal hA hconn i h,
    isStronglyConnected_coe_pathLengthMatrixReal hA hconn h j]
  exact pathLengthMatrix_triangle hA i h j

omit [Fintype V] in
/-- Reindexing `A` by an equivalence `e : W ≃ V` commutes with `tropAdjMatrix`. -/
theorem tropAdjMatrix_submatrix_equiv [DecidableEq W] (A : Matrix V V ℝ) (e : W ≃ V) :
    tropAdjMatrix (A.submatrix e e) = (tropAdjMatrix A).submatrix e e := by
  ext i j; by_cases hij : i = j <;> by_cases h0 : A (e i) (e j) = 0 <;>
    simp [tropAdjMatrix_apply, hij, h0, e.apply_eq_iff_eq]

private theorem pow_submatrix_equiv {R : Type*} [Semiring R] [Fintype W] [DecidableEq W]
    (M : Matrix V V R) (e : W ≃ V) (k : ℕ) : (M.submatrix e e) ^ k = (M ^ k).submatrix e e := by
  induction k with
  | zero => simp [Matrix.submatrix_one_equiv]
  | succ k ih => rw [pow_succ, pow_succ, ih, Matrix.submatrix_mul_equiv]

/-- Reindexing `A` by an equivalence `e : W ≃ V` commutes with `pathLengthMatrix`. -/
theorem pathLengthMatrix_submatrix_equiv [Fintype W] [DecidableEq W] (A : Matrix V V ℝ)
    (e : W ≃ V) (k : ℕ) : pathLengthMatrix (A.submatrix e e) k =
      (pathLengthMatrix A k).submatrix e e := by
  ext i j; rw [pathLengthMatrix_apply, submatrix_apply, pathLengthMatrix_apply,
    tropAdjMatrix_submatrix_equiv, pow_submatrix_equiv, submatrix_apply]

/-- Reindexing `A` by an equivalence `e : W ≃ V` commutes with `pathLengthMatrixReal`. -/
theorem pathLengthMatrixReal_submatrix_equiv [Fintype W] [DecidableEq W] (A : Matrix V V ℝ)
    (e : W ≃ V) (k : ℕ) : pathLengthMatrixReal (A.submatrix e e) k =
      (pathLengthMatrixReal A k).submatrix e e := by
  ext i j; rw [pathLengthMatrixReal_apply, submatrix_apply, pathLengthMatrixReal_apply,
    pathLengthMatrix_submatrix_equiv, submatrix_apply]

/-- Reindexing `A` by an equivalence `e : W ≃ V` commutes with `reciprocalPathLengthMatrix`. -/
theorem reciprocalPathLengthMatrix_submatrix_equiv [Fintype W] [DecidableEq W] (A : Matrix V V ℝ)
    (e : W ≃ V) (k : ℕ) : reciprocalPathLengthMatrix (A.submatrix e e) k =
      (reciprocalPathLengthMatrix A k).submatrix e e := by
  ext i j; rw [reciprocalPathLengthMatrix_def, submatrix_apply, reciprocalPathLengthMatrix_def,
    Matrix.of_apply, Matrix.of_apply, pathLengthMatrix_submatrix_equiv, submatrix_apply]
  by_cases hij : i = j
  · simp [hij]
  · have he : e i ≠ e j := fun h ↦ hij (e.injective h); simp [hij, he]

end RealAndReindex

/-! ### Closeness out- and in-centrality -/

section Closeness

variable {V W : Type*} [Fintype V] [DecidableEq V]

/-- Closeness out-centrality of `i` (`⊤` projected via `WithTop.untopD 0`). -/
noncomputable def closenessOut (A : Matrix V V ℝ) (i : V) : ℝ :=
  (∑ j ∈ Finset.univ.erase i, WithTop.untopD 0 (pathLengthMatrix A (Fintype.card V - 1) i j))⁻¹
/-- Definitional unfolding of `closenessOut`. -/
theorem closenessOut_def (A : Matrix V V ℝ) (i : V) : closenessOut A i =
    (∑ j ∈ Finset.univ.erase i,
      WithTop.untopD 0 (pathLengthMatrix A (Fintype.card V - 1) i j))⁻¹ := by rfl

/-- Closeness in-centrality of `j` (`⊤` projected via `WithTop.untopD 0`). -/
noncomputable def closenessIn (A : Matrix V V ℝ) (j : V) : ℝ :=
  (∑ i ∈ Finset.univ.erase j, WithTop.untopD 0 (pathLengthMatrix A (Fintype.card V - 1) i j))⁻¹
/-- Definitional unfolding of `closenessIn`. -/
theorem closenessIn_def (A : Matrix V V ℝ) (j : V) : closenessIn A j =
    (∑ i ∈ Finset.univ.erase j,
      WithTop.untopD 0 (pathLengthMatrix A (Fintype.card V - 1) i j))⁻¹ := by rfl

/-- Closeness out-centrality is nonnegative for any simple weight matrix `A`. -/
theorem closenessOut_nonneg {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A) (i : V) :
    0 ≤ closenessOut A i :=
  inv_nonneg.mpr (Finset.sum_nonneg fun j _ ↦ pathLengthMatrixReal_nonneg hA _ i j)

/-- Closeness in-centrality is nonnegative for any simple weight matrix `A`. -/
theorem closenessIn_nonneg {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A) (j : V) :
    0 ≤ closenessIn A j :=
  inv_nonneg.mpr (Finset.sum_nonneg fun i _ ↦ pathLengthMatrixReal_nonneg hA _ i j)

/-- Closeness out-centrality is positive on a nontrivial strongly connected simple weight
matrix. -/
theorem closenessOut_pos [Nontrivial V] {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A)
    (hconn : A.IsStronglyConnected) (i : V) : 0 < closenessOut A i := by
  rw [closenessOut_def, inv_pos]; obtain ⟨j, hj⟩ := exists_ne i
  exact Finset.sum_pos' (fun k _ ↦ pathLengthMatrixReal_nonneg hA _ i k)
    ⟨j, Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩,
      isStronglyConnected_pathLengthMatrixReal_pos_of_ne hA hconn hj.symm⟩

/-- Closeness in-centrality of `A` equals closeness out-centrality of `Aᵀ`. -/
theorem closenessIn_eq_closenessOut_transpose (A : Matrix V V ℝ) (j : V) :
    closenessIn A j = closenessOut Aᵀ j := by
  rw [closenessIn_def, closenessOut_def]; congr 1
  exact Finset.sum_congr rfl fun i _ ↦ by rw [pathLengthMatrix_transpose, transpose_apply]

/-- Closeness in-centrality is positive on a nontrivial strongly connected simple weight
matrix. -/
theorem closenessIn_pos [Nontrivial V] {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A)
    (hconn : A.IsStronglyConnected) (j : V) : 0 < closenessIn A j := by
  rw [closenessIn_eq_closenessOut_transpose]
  exact closenessOut_pos hA.transpose (isStronglyConnected_transpose_iff.mpr hconn) j

/-- For symmetric matrices, closeness in-centrality equals closeness out-centrality. -/
theorem isSymm_closenessIn_eq_closenessOut {A : Matrix V V ℝ} (hA : A.IsSymm) (i : V) :
    closenessIn A i = closenessOut A i := by rw [closenessIn_eq_closenessOut_transpose, hA]

/-- Matrix-vector formula for closeness out-centrality: `[(M *ᵥ 1) i]⁻¹`. -/
theorem closenessOut_eq_inv_mulVec_ones {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A) (i : V) :
    closenessOut A i =
      ((pathLengthMatrixReal A (Fintype.card V - 1) *ᵥ fun _ ↦ 1) i)⁻¹ := by
  rw [closenessOut_def, mulVec]; congr 1
  simp only [dotProduct, mul_one, ← pathLengthMatrixReal_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), pathLengthMatrixReal_diag hA, zero_add]

/-- Matrix-vector formula for closeness in-centrality: `[1ᵀ M 1_j]⁻¹`. -/
theorem closenessIn_eq_inv_ones_dotProduct_mulVec_single {A : Matrix V V ℝ}
    (hA : IsSimpleWeightMatrix A) (j : V) : closenessIn A j =
      ((fun _ ↦ 1) ⬝ᵥ (pathLengthMatrixReal A (Fintype.card V - 1) *ᵥ Pi.single j 1))⁻¹ := by
  rw [closenessIn_def, mulVec_single_one]; congr 1
  simp only [dotProduct, one_mul, col_apply, ← pathLengthMatrixReal_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j), pathLengthMatrixReal_diag hA, zero_add]

/-- Symmetric matrix-vector formula for closeness out-centrality (`[1ᵀ A^{n-1,⋆} 1_i]⁻¹`). -/
theorem closenessOut_eq_inv_ones_dotProduct_mulVec_single {A : Matrix V V ℝ}
    (hA : IsSimpleWeightMatrix A) (hsym : A.IsSymm) (i : V) : closenessOut A i =
      ((fun _ ↦ 1) ⬝ᵥ (pathLengthMatrixReal A (Fintype.card V - 1) *ᵥ Pi.single i 1))⁻¹ := by
  rw [← isSymm_closenessIn_eq_closenessOut hsym i]
  exact closenessIn_eq_inv_ones_dotProduct_mulVec_single hA i

/-- Reindexing equivariance for `closenessOut`. -/
theorem reindex_closenessOut [Fintype W] [DecidableEq W] (A : Matrix V V ℝ) (e : W ≃ V)
    (i : W) : closenessOut (A.submatrix e e) i = closenessOut A (e i) := by
  rw [closenessOut_def, closenessOut_def, Fintype.card_congr e]; congr 1
  simp_rw [pathLengthMatrix_submatrix_equiv, submatrix_apply]
  exact sum_erase_equiv e i
    (fun j ↦ WithTop.untopD 0 (pathLengthMatrix A (Fintype.card V - 1) (e i) j))

/-- Reindexing equivariance for `closenessIn`. -/
theorem reindex_closenessIn [Fintype W] [DecidableEq W] (A : Matrix V V ℝ) (e : W ≃ V)
    (j : W) : closenessIn (A.submatrix e e) j = closenessIn A (e j) := by
  rw [closenessIn_eq_closenessOut_transpose, closenessIn_eq_closenessOut_transpose,
    transpose_submatrix, reindex_closenessOut]

end Closeness

/-! ### Eccentricity, diameter, radius, center, and `r ≤ d ≤ 2r` -/

section EccentricityRadiusDiam

variable {V W : Type*} [Fintype V] [DecidableEq V]

/-- Extended (`WithTop ℝ`-valued) out-eccentricity of vertex `i` in `A`. -/
noncomputable def eccentOutTop (A : Matrix V V ℝ) (i : V) : WithTop ℝ :=
  Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun j ↦ pathLengthMatrix A (Fintype.card V - 1) i j
/-- Definitional unfolding of `eccentOutTop`. -/
theorem eccentOutTop_def (A : Matrix V V ℝ) (i : V) : eccentOutTop A i =
    Finset.univ.sup' ⟨i, Finset.mem_univ i⟩ fun j ↦ pathLengthMatrix A (Fintype.card V - 1) i j :=
  by rfl

/-- Extended (`WithTop ℝ`-valued) in-eccentricity of vertex `j` in `A`. -/
noncomputable def eccentInTop (A : Matrix V V ℝ) (j : V) : WithTop ℝ :=
  Finset.univ.sup' ⟨j, Finset.mem_univ j⟩ fun i ↦ pathLengthMatrix A (Fintype.card V - 1) i j
/-- Definitional unfolding of `eccentInTop`. -/
theorem eccentInTop_def (A : Matrix V V ℝ) (j : V) : eccentInTop A j =
    Finset.univ.sup' ⟨j, Finset.mem_univ j⟩ fun i ↦ pathLengthMatrix A (Fintype.card V - 1) i j :=
  by rfl

/-- On a nontrivial vertex type, `eccentOutTop A i` equals the supremum over `j ≠ i`. -/
theorem eccentOutTop_eq_sup'_erase [Nontrivial V] {A : Matrix V V ℝ}
    (hA : IsSimpleWeightMatrix A) (i : V) : eccentOutTop A i = (Finset.univ.erase i).sup'
      (let ⟨k, hk⟩ := exists_ne i; ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩)
      fun j ↦ pathLengthMatrix A (Fintype.card V - 1) i j := by
  obtain ⟨k, hk⟩ := exists_ne i
  refine le_antisymm ?_ (Finset.sup'_le _ _ fun j _ ↦ Finset.le_sup' _ (Finset.mem_univ j))
  rw [eccentOutTop_def]; refine Finset.sup'_le _ _ fun j _ ↦ ?_
  by_cases hji : j = i
  · rw [hji, pathLengthMatrix_diag_eq_zero hA]
    exact (pathLengthMatrix_nonneg hA.nonneg _ i k).trans
      (Finset.le_sup' _ (Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩))
  · exact Finset.le_sup' _ (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)

/-- Extended out-eccentricity is nonnegative for any simple weight matrix `A`. -/
theorem eccentOutTop_nonneg {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A) (i : V) :
    (0 : WithTop ℝ) ≤ eccentOutTop A i := by
  rw [eccentOutTop_def, ← pathLengthMatrix_diag_eq_zero hA (Fintype.card V - 1) i]
  exact Finset.le_sup' _ (Finset.mem_univ i)

/-- In-eccentricity of `A` equals out-eccentricity of `Aᵀ` in `WithTop ℝ`. -/
theorem eccentInTop_eq_eccentOutTop_transpose (A : Matrix V V ℝ) (j : V) :
    eccentInTop A j = eccentOutTop Aᵀ j := by
  simp only [eccentInTop_def, eccentOutTop_def, pathLengthMatrix_transpose, transpose_apply]

/-- Extended in-eccentricity is nonnegative for any simple weight matrix `A`. -/
theorem eccentInTop_nonneg {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A) (j : V) :
    (0 : WithTop ℝ) ≤ eccentInTop A j := by
  rw [eccentInTop_eq_eccentOutTop_transpose]; exact eccentOutTop_nonneg hA.transpose j

/-- For symmetric matrices, in-eccentricity equals out-eccentricity in `WithTop ℝ`. -/
theorem isSymm_eccentInTop_eq_eccentOutTop {A : Matrix V V ℝ} (hA : A.IsSymm) (i : V) :
    eccentInTop A i = eccentOutTop A i := by rw [eccentInTop_eq_eccentOutTop_transpose, hA]

/-- On a nontrivial vertex type, `eccentInTop A j` equals the supremum over `i ≠ j`. -/
theorem eccentInTop_eq_sup'_erase [Nontrivial V] {A : Matrix V V ℝ}
    (hA : IsSimpleWeightMatrix A) (j : V) : eccentInTop A j = (Finset.univ.erase j).sup'
      (let ⟨k, hk⟩ := exists_ne j; ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩⟩)
      fun i ↦ pathLengthMatrix A (Fintype.card V - 1) i j := by
  rw [eccentInTop_eq_eccentOutTop_transpose, eccentOutTop_eq_sup'_erase hA.transpose j]
  exact Finset.sup'_congr (H := _) rfl fun i _ ↦ by rw [pathLengthMatrix_transpose, transpose_apply]

/-- Extended (`WithTop ℝ`-valued) diameter of `A`. -/
noncomputable def graphDiamTop [Nonempty V] (A : Matrix V V ℝ) : WithTop ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ eccentOutTop A i
/-- Definitional unfolding of `graphDiamTop`. -/
theorem graphDiamTop_def [Nonempty V] (A : Matrix V V ℝ) :
    graphDiamTop A = Finset.univ.sup' Finset.univ_nonempty fun i ↦ eccentOutTop A i := by rfl

/-- Extended (`WithTop ℝ`-valued) out-radius of `A`. -/
noncomputable def graphRadiusOutTop [Nonempty V] (A : Matrix V V ℝ) : WithTop ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun i ↦ eccentOutTop A i
/-- Definitional unfolding of `graphRadiusOutTop`. -/
theorem graphRadiusOutTop_def [Nonempty V] (A : Matrix V V ℝ) :
    graphRadiusOutTop A = Finset.univ.inf' Finset.univ_nonempty fun i ↦ eccentOutTop A i := by
  rfl

/-- Extended (`WithTop ℝ`-valued) in-radius of `A`. -/
noncomputable def graphRadiusInTop [Nonempty V] (A : Matrix V V ℝ) : WithTop ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun j ↦ eccentInTop A j
/-- Definitional unfolding of `graphRadiusInTop`. -/
theorem graphRadiusInTop_def [Nonempty V] (A : Matrix V V ℝ) :
    graphRadiusInTop A = Finset.univ.inf' Finset.univ_nonempty fun j ↦ eccentInTop A j := by rfl

/-- Extended in-radius of `A` equals extended out-radius of `Aᵀ`. -/
theorem graphRadiusInTop_eq_graphRadiusOutTop_transpose [Nonempty V] (A : Matrix V V ℝ) :
    graphRadiusInTop A = graphRadiusOutTop Aᵀ := by
  rw [graphRadiusInTop_def, graphRadiusOutTop_def]
  exact Finset.inf'_congr (H := _) rfl fun j _ ↦ eccentInTop_eq_eccentOutTop_transpose A j

/-- For symmetric matrices, extended in-radius equals extended out-radius. -/
theorem isSymm_graphRadiusInTop_eq_graphRadiusOutTop [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsSymm) : graphRadiusInTop A = graphRadiusOutTop A := by
  rw [graphRadiusInTop_eq_graphRadiusOutTop_transpose, hA]

/-- Real projection of out-eccentricity (`⊤` mapped to `0`). -/
noncomputable def eccentOut (A : Matrix V V ℝ) (i : V) : ℝ := WithTop.untopD 0 (eccentOutTop A i)
/-- Definitional unfolding of `eccentOut`. -/
theorem eccentOut_def (A : Matrix V V ℝ) (i : V) :
    eccentOut A i = WithTop.untopD 0 (eccentOutTop A i) := by rfl

/-- Real projection of in-eccentricity (`⊤` mapped to `0`). -/
noncomputable def eccentIn (A : Matrix V V ℝ) (j : V) : ℝ := WithTop.untopD 0 (eccentInTop A j)
/-- Definitional unfolding of `eccentIn`. -/
theorem eccentIn_def (A : Matrix V V ℝ) (j : V) :
    eccentIn A j = WithTop.untopD 0 (eccentInTop A j) := by rfl

/-- Real projection of graph diameter (`⊤` mapped to `0`). -/
noncomputable def graphDiam [Nonempty V] (A : Matrix V V ℝ) : ℝ :=
  WithTop.untopD 0 (graphDiamTop A)
/-- Definitional unfolding of `graphDiam`. -/
theorem graphDiam_def [Nonempty V] (A : Matrix V V ℝ) :
    graphDiam A = WithTop.untopD 0 (graphDiamTop A) := by rfl

/-- Real projection of graph out-radius (`⊤` mapped to `0`). -/
noncomputable def graphRadiusOut [Nonempty V] (A : Matrix V V ℝ) : ℝ :=
  WithTop.untopD 0 (graphRadiusOutTop A)
/-- Definitional unfolding of `graphRadiusOut`. -/
theorem graphRadiusOut_def [Nonempty V] (A : Matrix V V ℝ) :
    graphRadiusOut A = WithTop.untopD 0 (graphRadiusOutTop A) := by rfl

/-- Real projection of graph in-radius (`⊤` mapped to `0`). -/
noncomputable def graphRadiusIn [Nonempty V] (A : Matrix V V ℝ) : ℝ :=
  WithTop.untopD 0 (graphRadiusInTop A)
/-- Definitional unfolding of `graphRadiusIn`. -/
theorem graphRadiusIn_def [Nonempty V] (A : Matrix V V ℝ) :
    graphRadiusIn A = WithTop.untopD 0 (graphRadiusInTop A) := by rfl

/-- Real graph in-radius of `A` equals real graph out-radius of `Aᵀ`. -/
theorem graphRadiusIn_eq_graphRadiusOut_transpose [Nonempty V] (A : Matrix V V ℝ) :
    graphRadiusIn A = graphRadiusOut Aᵀ := by
  rw [graphRadiusIn_def, graphRadiusOut_def, graphRadiusInTop_eq_graphRadiusOutTop_transpose]

/-- For symmetric matrices, real in-radius equals real out-radius. -/
theorem isSymm_graphRadiusIn_eq_graphRadiusOut [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsSymm) : graphRadiusIn A = graphRadiusOut A := by
  rw [graphRadiusIn_eq_graphRadiusOut_transpose, hA]

/-- Out-center of `A`: vertices whose extended out-eccentricity equals `graphRadiusOutTop A`. -/
def graphCenterOut [Nonempty V] (A : Matrix V V ℝ) : Set V :=
  {i | eccentOutTop A i = graphRadiusOutTop A}
/-- Membership characterization for `graphCenterOut`. -/
@[simp, grind =]
theorem mem_graphCenterOut_iff [Nonempty V] (A : Matrix V V ℝ) (i : V) :
    i ∈ graphCenterOut A ↔ eccentOutTop A i = graphRadiusOutTop A := by rfl

/-- In-center of `A`: vertices whose extended in-eccentricity equals `graphRadiusInTop A`. -/
def graphCenterIn [Nonempty V] (A : Matrix V V ℝ) : Set V :=
  {j | eccentInTop A j = graphRadiusInTop A}
/-- Membership characterization for `graphCenterIn`. -/
@[simp, grind =]
theorem mem_graphCenterIn_iff [Nonempty V] (A : Matrix V V ℝ) (j : V) :
    j ∈ graphCenterIn A ↔ eccentInTop A j = graphRadiusInTop A := by rfl

/-- `graphCenterOut A` is nonempty whenever `V` is nonempty. -/
theorem graphCenterOut_nonempty [Nonempty V] (A : Matrix V V ℝ) : (graphCenterOut A).Nonempty := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun u ↦ eccentOutTop A u)
  exact ⟨i, hi.symm⟩

/-- `graphCenterIn A` is nonempty whenever `V` is nonempty. -/
theorem graphCenterIn_nonempty [Nonempty V] (A : Matrix V V ℝ) : (graphCenterIn A).Nonempty := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun u ↦ eccentInTop A u)
  exact ⟨j, hj.symm⟩

/-- The in-center of `A` equals the out-center of `Aᵀ`. -/
theorem graphCenterIn_eq_graphCenterOut_transpose [Nonempty V] (A : Matrix V V ℝ) :
    graphCenterIn A = graphCenterOut Aᵀ := by
  ext j; rw [mem_graphCenterIn_iff, mem_graphCenterOut_iff,
    eccentInTop_eq_eccentOutTop_transpose, graphRadiusInTop_eq_graphRadiusOutTop_transpose]

/-- For symmetric matrices, the in-center equals the out-center. -/
theorem isSymm_graphCenterIn_eq_graphCenterOut [Nonempty V] {A : Matrix V V ℝ}
    (hA : A.IsSymm) : graphCenterIn A = graphCenterOut A := by
  rw [graphCenterIn_eq_graphCenterOut_transpose, hA]

/-- Extended radius-diameter inequality `r ≤ d ≤ 2r` in `WithTop ℝ` for symmetric simple weight
matrices. -/
theorem graphRadiusOutTop_le_and_diamTop_le_two_mul [Nonempty V] {A : Matrix V V ℝ}
    (hA : IsSimpleWeightMatrix A) (hsym : A.IsSymm) :
    graphRadiusOutTop A ≤ graphDiamTop A ∧ graphDiamTop A ≤ 2 * graphRadiusOutTop A := by
  refine ⟨?_, ?_⟩
  · obtain ⟨i⟩ := ‹Nonempty V›
    exact (Finset.inf'_le (fun u ↦ eccentOutTop A u) (Finset.mem_univ i)).trans
      (Finset.le_sup' (fun u ↦ eccentOutTop A u) (Finset.mem_univ i))
  · obtain ⟨w, -, hw⟩ :=
      Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun u ↦ eccentOutTop A u)
    rw [graphRadiusOutTop_def, hw, graphDiamTop_def]
    refine Finset.sup'_le _ _ fun i _ ↦ ?_; rw [eccentOutTop_def]
    refine Finset.sup'_le _ _ fun j _ ↦ ?_; rw [two_mul_withTop]
    calc pathLengthMatrix A (Fintype.card V - 1) i j
        ≤ pathLengthMatrix A (Fintype.card V - 1) i w +
            pathLengthMatrix A (Fintype.card V - 1) w j := pathLengthMatrix_triangle hA i w j
      _ = pathLengthMatrix A (Fintype.card V - 1) w i +
            pathLengthMatrix A (Fintype.card V - 1) w j := by
          rw [(isSymm_pathLengthMatrix hsym (Fintype.card V - 1)).apply w i]
      _ ≤ eccentOutTop A w + eccentOutTop A w :=
          add_le_add (Finset.le_sup' _ (Finset.mem_univ i)) (Finset.le_sup' _ (Finset.mem_univ j))

/-- Under strong connectivity, `eccentOutTop A i` is finite (`< ⊤`). -/
theorem isStronglyConnected_eccentOutTop_lt_top {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A)
    (hconn : A.IsStronglyConnected) (i : V) : eccentOutTop A i < ⊤ := by
  obtain ⟨j, -, hj⟩ := Finset.exists_mem_eq_sup' ⟨i, Finset.mem_univ i⟩
    fun j ↦ pathLengthMatrix A (Fintype.card V - 1) i j
  rw [eccentOutTop_def, hj]; exact isStronglyConnected_pathLengthMatrix_lt_top hA hconn i j

/-- Under strong connectivity, `graphDiamTop A` is finite (`< ⊤`). -/
theorem isStronglyConnected_graphDiamTop_lt_top [Nonempty V] {A : Matrix V V ℝ}
    (hA : IsSimpleWeightMatrix A) (hconn : A.IsStronglyConnected) : graphDiamTop A < ⊤ := by
  obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun u ↦ eccentOutTop A u)
  rw [graphDiamTop_def, hi]; exact isStronglyConnected_eccentOutTop_lt_top hA hconn i

/-- Under strong connectivity, `graphRadiusOutTop A` is finite (`< ⊤`). -/
theorem isStronglyConnected_graphRadiusOutTop_lt_top [Nonempty V] {A : Matrix V V ℝ}
    (hA : IsSimpleWeightMatrix A) (hconn : A.IsStronglyConnected) : graphRadiusOutTop A < ⊤ := by
  obtain ⟨i⟩ := ‹Nonempty V›
  exact (Finset.inf'_le (fun u ↦ eccentOutTop A u) (Finset.mem_univ i)).trans_lt
    (isStronglyConnected_eccentOutTop_lt_top hA hconn i)

/-- Under strong connectivity, `eccentOut A i` embeds into `eccentOutTop A i`. -/
theorem isStronglyConnected_coe_eccentOut {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A)
    (hconn : A.IsStronglyConnected) (i : V) : (eccentOut A i : WithTop ℝ) = eccentOutTop A i := by
  rw [eccentOut_def]
  exact coe_untopD_of_lt_top (isStronglyConnected_eccentOutTop_lt_top hA hconn i)

/-- Under strong connectivity, `graphDiam A` embeds into `graphDiamTop A`. -/
theorem isStronglyConnected_coe_graphDiam [Nonempty V] {A : Matrix V V ℝ}
    (hA : IsSimpleWeightMatrix A) (hconn : A.IsStronglyConnected) :
    (graphDiam A : WithTop ℝ) = graphDiamTop A := by
  rw [graphDiam_def]; exact coe_untopD_of_lt_top (isStronglyConnected_graphDiamTop_lt_top hA hconn)

/-- Under strong connectivity, `graphRadiusOut A` embeds into `graphRadiusOutTop A`. -/
theorem isStronglyConnected_coe_graphRadiusOut [Nonempty V] {A : Matrix V V ℝ}
    (hA : IsSimpleWeightMatrix A) (hconn : A.IsStronglyConnected) :
    (graphRadiusOut A : WithTop ℝ) = graphRadiusOutTop A := by
  rw [graphRadiusOut_def]
  exact coe_untopD_of_lt_top (isStronglyConnected_graphRadiusOutTop_lt_top hA hconn)

/-- Real radius-diameter inequality `r ≤ d ≤ 2r` for strongly connected symmetric simple weight
matrices. -/
theorem graphRadiusOut_le_and_diam_le_two_mul [Nonempty V] {A : Matrix V V ℝ}
    (hA : IsSimpleWeightMatrix A) (hsym : A.IsSymm) (hconn : A.IsStronglyConnected) :
    graphRadiusOut A ≤ graphDiam A ∧ graphDiam A ≤ 2 * graphRadiusOut A := by
  obtain ⟨hle1, hle2⟩ := graphRadiusOutTop_le_and_diamTop_le_two_mul hA hsym
  refine ⟨?_, ?_⟩
  · rw [← WithTop.coe_le_coe, isStronglyConnected_coe_graphRadiusOut hA hconn,
      isStronglyConnected_coe_graphDiam hA hconn]
    exact hle1
  · rw [← WithTop.coe_le_coe, isStronglyConnected_coe_graphDiam hA hconn, WithTop.coe_mul,
      isStronglyConnected_coe_graphRadiusOut hA hconn]
    exact hle2

/-- Reindexing equivariance for `eccentOutTop`. -/
theorem reindex_eccentOutTop [Fintype W] [DecidableEq W] (A : Matrix V V ℝ) (e : W ≃ V)
    (i : W) : eccentOutTop (A.submatrix e e) i = eccentOutTop A (e i) := by
  have : Nonempty V := ⟨e i⟩; have : Nonempty W := ⟨i⟩
  rw [eccentOutTop_def, eccentOutTop_def, Fintype.card_congr e]
  refine Eq.trans ?_
    (sup'_univ_equiv e (fun j : V ↦ pathLengthMatrix A (Fintype.card V - 1) (e i) j))
  exact Finset.sup'_congr (H := _) rfl fun j _ ↦ by
    rw [pathLengthMatrix_submatrix_equiv, submatrix_apply]

/-- Reindexing equivariance for `eccentOut`. -/
theorem reindex_eccentOut [Fintype W] [DecidableEq W] (A : Matrix V V ℝ) (e : W ≃ V) (i : W) :
    eccentOut (A.submatrix e e) i = eccentOut A (e i) := by
  simp [eccentOut_def, reindex_eccentOutTop]

/-- Reindexing equivariance for `graphDiamTop`. -/
theorem reindex_graphDiamTop [Nonempty V] [Nonempty W] [Fintype W] [DecidableEq W]
    (A : Matrix V V ℝ) (e : W ≃ V) : graphDiamTop (A.submatrix e e) = graphDiamTop A := by
  rw [graphDiamTop_def, graphDiamTop_def]; simpa [reindex_eccentOutTop] using sup'_univ_equiv e _

/-- Reindexing equivariance for `graphDiam`. -/
theorem reindex_graphDiam [Nonempty V] [Nonempty W] [Fintype W] [DecidableEq W]
    (A : Matrix V V ℝ) (e : W ≃ V) : graphDiam (A.submatrix e e) = graphDiam A := by
  simp [graphDiam_def, reindex_graphDiamTop]

/-- Reindexing equivariance for `graphRadiusOutTop`. -/
theorem reindex_graphRadiusOutTop [Nonempty V] [Nonempty W] [Fintype W] [DecidableEq W]
    (A : Matrix V V ℝ) (e : W ≃ V) :
    graphRadiusOutTop (A.submatrix e e) = graphRadiusOutTop A := by
  rw [graphRadiusOutTop_def, graphRadiusOutTop_def]
  simpa [reindex_eccentOutTop] using inf'_univ_equiv e _

/-- Reindexing equivariance for `graphRadiusOut`. -/
theorem reindex_graphRadiusOut [Nonempty V] [Nonempty W] [Fintype W] [DecidableEq W]
    (A : Matrix V V ℝ) (e : W ≃ V) : graphRadiusOut (A.submatrix e e) = graphRadiusOut A := by
  simp [graphRadiusOut_def, reindex_graphRadiusOutTop]

/-- Reindexing equivariance for `graphCenterOut`. -/
theorem reindex_graphCenterOut [Nonempty V] [Nonempty W] [Fintype W] [DecidableEq W]
    (A : Matrix V V ℝ) (e : W ≃ V) (i : W) :
    i ∈ graphCenterOut (A.submatrix e e) ↔ e i ∈ graphCenterOut A := by
  simp [mem_graphCenterOut_iff, reindex_eccentOutTop, reindex_graphRadiusOutTop]

end EccentricityRadiusDiam

/-! ### Average shortest path length -/

section AvgShortestPathLength

variable {V W : Type*} [Fintype V] [DecidableEq V]

/-- Average shortest path length of `A` over ordered distinct pairs (`⊤` mapped to `0`). -/
noncomputable def avgShortestPathLength (A : Matrix V V ℝ) : ℝ :=
  (∑ i : V, ∑ j ∈ Finset.univ.erase i,
      WithTop.untopD 0 (pathLengthMatrix A (Fintype.card V - 1) i j)) /
    ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))
/-- Definitional unfolding of `avgShortestPathLength`. -/
theorem avgShortestPathLength_def (A : Matrix V V ℝ) : avgShortestPathLength A =
    (∑ i : V, ∑ j ∈ Finset.univ.erase i,
        WithTop.untopD 0 (pathLengthMatrix A (Fintype.card V - 1) i j)) /
      ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by rfl

/-- Average shortest path length is nonnegative for any simple weight matrix `A`. -/
theorem avgShortestPathLength_nonneg {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A) :
    0 ≤ avgShortestPathLength A := by
  rw [avgShortestPathLength_def]
  refine div_nonneg (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
    pathLengthMatrixReal_nonneg hA _ i j) ?_
  by_cases h0 : Fintype.card V = 0
  · simp [h0]
  · exact mul_nonneg (Nat.cast_nonneg _)
      (sub_nonneg.mpr (by exact_mod_cast Nat.succ_le_of_lt (Nat.pos_of_ne_zero h0)))

/-- Average shortest path length is invariant under transposition. -/
theorem avgShortestPathLength_transpose (A : Matrix V V ℝ) :
    avgShortestPathLength Aᵀ = avgShortestPathLength A := by
  rw [avgShortestPathLength_def, avgShortestPathLength_def]; congr 1
  simp only [pathLengthMatrix_transpose, transpose_apply]
  exact sum_erase_transpose (pathLengthMatrixReal A (Fintype.card V - 1))

/-- Quadratic-form formula `1ᵀ A^{n-1,⋆} 1 / (n(n - 1))` for `avgShortestPathLength`. -/
theorem avgShortestPathLength_eq_quadForm {A : Matrix V V ℝ} (hA : IsSimpleWeightMatrix A) :
    avgShortestPathLength A =
      ((fun _ ↦ 1) ⬝ᵥ (pathLengthMatrixReal A (Fintype.card V - 1) *ᵥ (fun _ ↦ 1))) /
        ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
  rw [avgShortestPathLength_def]; congr 1
  simp only [dotProduct, mulVec, one_mul, mul_one, ← pathLengthMatrixReal_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), pathLengthMatrixReal_diag hA, zero_add]

/-- Reindexing equivariance for `avgShortestPathLength`. -/
theorem reindex_avgShortestPathLength [Fintype W] [DecidableEq W] (A : Matrix V V ℝ)
    (e : W ≃ V) : avgShortestPathLength (A.submatrix e e) = avgShortestPathLength A := by
  rw [avgShortestPathLength_def, avgShortestPathLength_def, Fintype.card_congr e]; congr 1
  calc ∑ i : W, ∑ j ∈ Finset.univ.erase i,
        WithTop.untopD 0 (pathLengthMatrix (A.submatrix e e) (Fintype.card V - 1) i j)
      = ∑ i : W, ∑ j ∈ Finset.univ.erase (e i),
          WithTop.untopD 0 (pathLengthMatrix A (Fintype.card V - 1) (e i) j) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        simp_rw [pathLengthMatrix_submatrix_equiv, submatrix_apply]
        exact sum_erase_equiv e i
          (fun j ↦ WithTop.untopD 0 (pathLengthMatrix A (Fintype.card V - 1) (e i) j))
    _ = ∑ i : V, ∑ j ∈ Finset.univ.erase i,
          WithTop.untopD 0 (pathLengthMatrix A (Fintype.card V - 1) i j) :=
        Equiv.sum_comp e (fun i ↦ ∑ j ∈ Finset.univ.erase i,
          WithTop.untopD 0 (pathLengthMatrix A (Fintype.card V - 1) i j))

end AvgShortestPathLength

/-! ### SimpleGraph bridges -/

section GraphBridges

/-- A connected simple graph has a strongly connected real adjacency matrix. -/
theorem connected_isStronglyConnected_adjMatrix {V : Type*} {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) : (G.adjMatrix ℝ).IsStronglyConnected := by
  rw [isStronglyConnected_iff]; intro u v
  refine Relation.ReflTransGen.mono ?_ _ _ ((G.reachable_iff_reflTransGen u v).mp (hG u v))
  intro x y hxy; rw [supportDigraph_adj, adjMatrix_apply]; simp [hxy]

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Exact distance bridge for `pathLengthMatrixReal`. -/
theorem pathLengthMatrixReal_adjMatrix_eq_dist (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : Fintype.card V - 1 ≤ k) (i j : V) :
    pathLengthMatrixReal (G.adjMatrix ℝ) k i j = (G.dist i j : ℝ) := by
  rw [pathLengthMatrixReal_apply, pathLengthMatrix_adjMatrix_eq_edist G hk i j, SimpleGraph.dist]
  cases G.edist i j with | top => simp | coe n => rfl

/-- Exact bridge between `reciprocalPathLengthMatrix (G.adjMatrix ℝ)` and `G.dist`. -/
theorem reciprocalPathLengthMatrix_adjMatrix_eq (G : SimpleGraph V) [DecidableRel G.Adj]
    {k : ℕ} (hk : Fintype.card V - 1 ≤ k) (i j : V) :
    reciprocalPathLengthMatrix (G.adjMatrix ℝ) k i j =
      if i = j then 0 else if G.Reachable i j then ((G.dist i j : ℝ))⁻¹ else 0 := by
  rw [reciprocalPathLengthMatrix_def, Matrix.of_apply, pathLengthMatrix_adjMatrix_eq_edist G hk i j]
  by_cases hij : i = j
  · simp [hij]
  · simp only [hij, ↓reduceIte]; by_cases hr : G.Reachable i j
    · simp only [hr, ↓reduceIte]; rw [← hr.coe_dist_eq_edist]
      have hne : (G.dist i j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hr.pos_dist_of_ne hij).ne'
      change (if (G.dist i j : ℝ) = 0 then (0 : ℝ) else ((G.dist i j : ℝ))⁻¹) = _; simp [hne]
    · simp [hr, G.edist_eq_top_of_not_reachable hr]

/-- Closeness out-centrality of `G.adjMatrix ℝ` in terms of `SimpleGraph.dist`. -/
theorem closenessOut_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (i : V) :
    closenessOut (G.adjMatrix ℝ) i = (∑ j : V, (G.dist i j : ℝ))⁻¹ := by
  rw [closenessOut_def]; congr 1
  simp_rw [← pathLengthMatrixReal_apply, pathLengthMatrixReal_adjMatrix_eq_dist G le_rfl]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), dist_self, Nat.cast_zero, zero_add]

private lemma map_natCast_mono : Monotone (WithTop.map (Nat.cast : ℕ → ℝ)) := by
  intro a b hab; cases a with
  | top => simp [top_le_iff.mp hab]
  | coe m => cases b with
    | top => simp
    | coe n => exact WithTop.coe_le_coe.mpr (Nat.cast_le.mpr (WithTop.coe_le_coe.mp hab))

private lemma map_natCast_sup'_univ {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℕ∞) :
    (Finset.univ.sup' Finset.univ_nonempty f).map (Nat.cast : ℕ → ℝ) =
      Finset.univ.sup' Finset.univ_nonempty fun x ↦ (f x).map (Nat.cast : ℕ → ℝ) := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty f; rw [ha]
  exact le_antisymm (Finset.le_sup' (fun x ↦ (f x).map (Nat.cast : ℕ → ℝ)) (Finset.mem_univ a))
    (Finset.sup'_le _ _ fun x _ ↦ map_natCast_mono (ha ▸ Finset.le_sup' f (Finset.mem_univ x)))

private lemma map_natCast_inf'_univ {ι : Type*} [Fintype ι] [Nonempty ι] (f : ι → ℕ∞) :
    (Finset.univ.inf' Finset.univ_nonempty f).map (Nat.cast : ℕ → ℝ) =
      Finset.univ.inf' Finset.univ_nonempty fun x ↦ (f x).map (Nat.cast : ℕ → ℝ) := by
  obtain ⟨a, -, ha⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty f; rw [ha]
  exact le_antisymm
    (Finset.le_inf' _ _ fun x _ ↦ map_natCast_mono (ha ▸ Finset.inf'_le f (Finset.mem_univ x)))
    (Finset.inf'_le (fun x ↦ (f x).map (Nat.cast : ℕ → ℝ)) (Finset.mem_univ a))

private lemma map_natCast_injective : Function.Injective (WithTop.map (Nat.cast : ℕ → ℝ)) := by
  intro a b hab; cases a with
  | top => cases b with | top => rfl | coe n => simp at hab
  | coe m => cases b with
    | top => simp at hab
    | coe n => exact congrArg Nat.cast (Nat.cast_injective (WithTop.coe_eq_coe.mp hab))

/-- Exact bridge between `eccentOutTop (G.adjMatrix ℝ)` and `SimpleGraph.eccent`. -/
theorem eccentOutTop_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    eccentOutTop (G.adjMatrix ℝ) u = (G.eccent u).map Nat.cast := by
  have : Nonempty V := ⟨u⟩; rw [eccentOutTop_def]
  have hecc : G.eccent u = Finset.univ.sup' Finset.univ_nonempty (G.edist u) := by
    rw [eccent, ← Finset.sup_univ_eq_ciSup, Finset.sup'_eq_sup Finset.univ_nonempty]
  rw [hecc, map_natCast_sup'_univ]
  exact Finset.sup'_congr (H := _) rfl fun v _ ↦ pathLengthMatrix_adjMatrix_eq_edist G le_rfl u v

/-- Exact bridge between `eccentOut (G.adjMatrix ℝ)` and `SimpleGraph.eccent`. -/
theorem eccentOut_adjMatrix (G : SimpleGraph V) [DecidableRel G.Adj] (u : V) :
    eccentOut (G.adjMatrix ℝ) u = ((G.eccent u).toNat : ℝ) := by
  rw [eccentOut_def, eccentOutTop_adjMatrix]; cases G.eccent u with | top => simp | coe n => rfl

/-- Under `G.Connected`, `G.eccent u` embeds without truncation into `eccentOut`. -/
theorem connected_eccentOut_adjMatrix {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected)
    (u : V) : (eccentOut (G.adjMatrix ℝ) u : WithTop ℝ) = (G.eccent u).map Nat.cast := by
  rw [← eccentOutTop_adjMatrix G u]
  exact isStronglyConnected_coe_eccentOut (isSimpleWeightMatrix_adjMatrix G)
    (connected_isStronglyConnected_adjMatrix hG) u

/-- Exact bridge between `graphDiamTop (G.adjMatrix ℝ)` and `SimpleGraph.ediam`. -/
theorem graphDiamTop_adjMatrix [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphDiamTop (G.adjMatrix ℝ) = G.ediam.map Nat.cast := by
  rw [graphDiamTop_def]
  have hed : G.ediam = Finset.univ.sup' Finset.univ_nonempty G.eccent := by
    rw [ediam, ← Finset.sup_univ_eq_ciSup, Finset.sup'_eq_sup Finset.univ_nonempty]
  rw [hed, map_natCast_sup'_univ]
  exact Finset.sup'_congr (H := _) rfl fun u _ ↦ eccentOutTop_adjMatrix G u

/-- Exact bridge between `graphDiam (G.adjMatrix ℝ)` and `SimpleGraph.diam`. -/
theorem graphDiam_adjMatrix [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphDiam (G.adjMatrix ℝ) = (G.diam : ℝ) := by
  rw [graphDiam_def, graphDiamTop_adjMatrix, SimpleGraph.diam]
  cases G.ediam with | top => simp | coe n => rfl

/-- Exact bridge between `graphRadiusOutTop (G.adjMatrix ℝ)` and `SimpleGraph.radius`. -/
theorem graphRadiusOutTop_adjMatrix [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphRadiusOutTop (G.adjMatrix ℝ) = G.radius.map Nat.cast := by
  rw [graphRadiusOutTop_def]
  have hrad : G.radius = Finset.univ.inf' Finset.univ_nonempty G.eccent := by
    rw [radius]; exact le_antisymm (Finset.le_inf' _ _ fun u _ ↦ iInf_le G.eccent u)
      (le_iInf fun u ↦ Finset.inf'_le G.eccent (Finset.mem_univ u))
  rw [hrad, map_natCast_inf'_univ]
  exact Finset.inf'_congr (H := _) rfl fun u _ ↦ eccentOutTop_adjMatrix G u

/-- Exact bridge between `graphRadiusOut (G.adjMatrix ℝ)` and `SimpleGraph.radius`. -/
theorem graphRadiusOut_adjMatrix [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphRadiusOut (G.adjMatrix ℝ) = (G.radius.toNat : ℝ) := by
  rw [graphRadiusOut_def, graphRadiusOutTop_adjMatrix]
  cases G.radius with | top => simp | coe n => rfl

/-- Under `G.Connected`, `SimpleGraph.radius` embeds without truncation into
`graphRadiusOut (G.adjMatrix ℝ)`. -/
theorem connected_graphRadiusOut_adjMatrix [Nonempty V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.Connected) :
    (graphRadiusOut (G.adjMatrix ℝ) : WithTop ℝ) = G.radius.map Nat.cast := by
  rw [← graphRadiusOutTop_adjMatrix G]
  exact isStronglyConnected_coe_graphRadiusOut (isSimpleWeightMatrix_adjMatrix G)
    (connected_isStronglyConnected_adjMatrix hG)

/-- Exact bridge between `graphCenterOut (G.adjMatrix ℝ)` and `SimpleGraph.center`. -/
theorem graphCenterOut_adjMatrix [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    graphCenterOut (G.adjMatrix ℝ) = G.center := by
  ext u; rw [mem_graphCenterOut_iff, mem_center_iff, eccentOutTop_adjMatrix,
    graphRadiusOutTop_adjMatrix]
  exact map_natCast_injective.eq_iff

/-- Exact bridge between `avgShortestPathLength (G.adjMatrix ℝ)` and `SimpleGraph.dist`. -/
theorem avgShortestPathLength_adjMatrix_eq_avgDist (G : SimpleGraph V) [DecidableRel G.Adj] :
    avgShortestPathLength (G.adjMatrix ℝ) = (∑ u : V, ∑ v : V, (G.dist u v : ℝ)) /
      ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1)) := by
  rw [avgShortestPathLength_def]; congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  simp_rw [← pathLengthMatrixReal_apply, pathLengthMatrixReal_adjMatrix_eq_dist G le_rfl]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ u), dist_self, Nat.cast_zero, zero_add]

/-- Average shortest path length of `SimpleGraph.pathGraph n` (`n ≥ 2`) equals `(n + 1) / 3`. -/
theorem avgShortestPathLength_adjMatrix_pathGraph (n : ℕ) (hn : 2 ≤ n) :
    avgShortestPathLength ((pathGraph n).adjMatrix ℝ) = ((n : ℝ) + 1) / 3 := by
  rw [avgShortestPathLength_adjMatrix_eq_avgDist, Fintype.card_fin]; exact avgDist_pathGraph n hn

/-- Extremal Wiener upper bound: `avgShortestPathLength (G.adjMatrix ℝ) ≤ (|V| + 1) / 3` for any
finite connected simple graph `G` on `|V| ≥ 2` vertices. -/
theorem avgShortestPathLength_adjMatrix_le {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    avgShortestPathLength (G.adjMatrix ℝ) ≤ ((Fintype.card V : ℝ) + 1) / 3 := by
  rw [avgShortestPathLength_adjMatrix_eq_avgDist]; exact connected_avgDist_le hG hn

end GraphBridges

end Papers.arxiv_2305_07978
