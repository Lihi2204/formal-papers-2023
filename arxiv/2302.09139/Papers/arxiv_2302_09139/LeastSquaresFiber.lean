module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marc Stromberg, "A Class of Algorithms for
   Quadratic Minimization", arXiv:2302.09139, https://arxiv.org/abs/2302.09139v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Papers.arxiv_2302_09139.LinearImage
public import Papers.arxiv_2302_09139.NearestPointOptimality
import PaperLib.Analysis.Matrix.Cholesky

/-!
# Back-Substitution Fiber Polyhedra and Singular Constrained Least Squares

Affine-linear nullspace/pivot structure of unit-echelon back-substitution, free-parameter fiber
polyhedra, complete solution-set characterization for rank-deficient constrained least squares, and
unconstrained rank-drop / minimum-distance selection from Section 2.1 of Marc Stromberg,
*A Class of Algorithms for Quadratic Minimization* (`arXiv:2302.09139v1`, lines 461–502 and
522–566).

## Main declarations

- `backSubPivotMatrix`, `backSubNullMatrix`, `backSubstitute_eq_add_mulVec`,
  `mul_backSubNullMatrix`, `mul_backSubPivotMatrix`, `backSubNullMatrix_mulVec_freeColEquiv`,
  `injective_backSubNullMatrix_mulVecLin`, `rank_backSubNullMatrix`,
  `range_backSubNullMatrix_mulVecLin_eq_ker`, `isUnit_transpose_mul_backSubNullMatrix`,
  `exists_cholesky_transpose_mul_backSubNullMatrix`, `backSubFiberMatrix`, `backSubFiberRhs`,
  `backSubFiberPolyhedron`, `backSubstitute_mem_halfspacePolyhedron_iff`,
  `mem_halfspacePolyhedron_and_mulVec_eq_iff`, `nonempty_backSubFiberPolyhedron_iff`,
  `isConvexPolyhedron_image_corankReduced`, `existsUnique_isNearestPoint_corankReduced`,
  `singularLeastSquares_minimizer_characterization`,
  `isMinOn_singularLeastSquares_halfspacePolyhedron_iff`, `inv_transpose_mul_self_mulVec_eq`,
  `nonempty_backSubFiberPolyhedron_of_isEmpty`, `unconstrained_singularLeastSquares_of_isEmpty`,
  `norm_leastSquares_pinv_le`, `mulVec_pinv_eq_of_plu`, `norm_backSubstitute_sub_sq_eq`,
  `isMinOn_backSubstitute_dist_iff_isNearestPoint`, `existsUnique_isMinOn_backSubstitute_dist`,
  `existsUnique_unconstrained_minDist_of_isEmpty`,
  `existsUnique_unconstrained_minDist_pinv_of_isEmpty`.
- `backSubstitute_rank2WitnessMatrix`, `backSubFiberPolyhedron_rank2Witness_eq`,
  `nonempty_backSubFiberPolyhedron_rank2Witness`,
  `exists_ne_mem_backSubFiberPolyhedron_rank2Witness`,
  `existsUnique_rank2Witness_leastSquares_minDist`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2302.09139v1`, Section 2.1):
- `\label{eq:qm2p0}`, `\label{eq:qm2p13}`:
  `backSubPivotMatrix`, `backSubNullMatrix`, `backSubstitute_eq_add_mulVec`,
  `mul_backSubNullMatrix`, `mul_backSubPivotMatrix`, `backSubNullMatrix_mulVec_freeColEquiv`,
  `injective_backSubNullMatrix_mulVecLin`, `rank_backSubNullMatrix`,
  `range_backSubNullMatrix_mulVecLin_eq_ker`, `isUnit_transpose_mul_backSubNullMatrix`,
  `exists_cholesky_transpose_mul_backSubNullMatrix`.
- Singular Case 1, lines 461–502, `\label{eq:qm2p5}`–`\label{eq:qm2p9}`:
  `backSubFiberMatrix`, `backSubFiberRhs`, `backSubFiberPolyhedron`,
  `backSubstitute_mem_halfspacePolyhedron_iff`, `nonempty_backSubFiberPolyhedron_iff`,
  `singularLeastSquares_minimizer_characterization`,
  `isMinOn_singularLeastSquares_halfspacePolyhedron_iff`.
- Singular Case 2, lines 522–566, `\label{eq:qm2p10}`–`\label{eq:qm2p14}`:
  `inv_transpose_mul_self_mulVec_eq`, `nonempty_backSubFiberPolyhedron_of_isEmpty`,
  `unconstrained_singularLeastSquares_of_isEmpty`, `norm_leastSquares_pinv_le`,
  `mulVec_pinv_eq_of_plu`, `norm_backSubstitute_sub_sq_eq`,
  `isMinOn_backSubstitute_dist_iff_isNearestPoint`, `existsUnique_isMinOn_backSubstitute_dist`,
  `existsUnique_unconstrained_minDist_of_isEmpty`,
  `existsUnique_unconstrained_minDist_pinv_of_isEmpty`,
  `backSubstitute_rank2WitnessMatrix`, `backSubFiberPolyhedron_rank2Witness_eq`,
  `nonempty_backSubFiberPolyhedron_rank2Witness`,
  `existsUnique_rank2Witness_leastSquares_minDist`.
-/

public section

namespace Papers.arxiv_2302_09139

open Convex Matrix Set Filter Topology
open scoped Matrix InnerProductSpace ComplexOrder

/-! ### Affine-linear decomposition and nullspace basis properties of back-substitution -/

section BackSubBasisMatrices
variable {r n : ℕ}
private lemma transpose_mulVec_inv_transpose {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUnit K) (v : Fin d → ℝ) : Kᵀ *ᵥ ((Kᵀ)⁻¹ *ᵥ v) = v := by
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_det_transpose K ((isUnit_iff_isUnit_det K).mp hK)),
    one_mulVec]
private lemma inv_transpose_mulVec_transpose {d : ℕ} {K : Matrix (Fin d) (Fin d) ℝ}
    (hK : IsUnit K) (v : Fin d → ℝ) : (Kᵀ)⁻¹ *ᵥ (Kᵀ *ᵥ v) = v := by
  rw [mulVec_mulVec, nonsing_inv_mul _ (isUnit_det_transpose K ((isUnit_iff_isUnit_det K).mp hK)),
    one_mulVec]
/-- Pivot-lift matrix $\tilde{U}^{-1}_{*, \gamma} \in \mathbb{R}^{n \times r}$ mapping target pivot
values $z \in \mathbb{R}^r$ to the zero-free-parameter back-substitution vector in
$\mathbb{R}^n$. -/
noncomputable def backSubPivotMatrix (U : Matrix (Fin r) (Fin n) ℝ) (γ : Fin r → Fin n) :
    Matrix (Fin n) (Fin r) ℝ := (suspensionMatrix U γ)⁻¹.submatrix id γ
lemma backSubPivotMatrix_def (U : Matrix (Fin r) (Fin n) ℝ) (γ : Fin r → Fin n) :
    backSubPivotMatrix U γ = (suspensionMatrix U γ)⁻¹.submatrix id γ := by rfl
@[simp, grind =] lemma backSubPivotMatrix_apply (U : Matrix (Fin r) (Fin n) ℝ) (γ : Fin r → Fin n)
    (i : Fin n) (k : Fin r) :
    backSubPivotMatrix U γ i k = (suspensionMatrix U γ)⁻¹ i (γ k) := by rfl
/-- Free-parameter nullspace basis matrix
$\tilde{U}^{-1}_{*, \nu} \in \mathbb{R}^{n \times (n - r)}$ extracting the free-column columns of
$\tilde{U}^{-1}$. -/
noncomputable def backSubNullMatrix (U : Matrix (Fin r) (Fin n) ℝ) (γ : Fin r → Fin n) :
    Matrix (Fin n) (Fin (n - r)) ℝ := (suspensionMatrix U γ)⁻¹.submatrix id (freeColIndex γ)
lemma backSubNullMatrix_def (U : Matrix (Fin r) (Fin n) ℝ) (γ : Fin r → Fin n) :
    backSubNullMatrix U γ = (suspensionMatrix U γ)⁻¹.submatrix id (freeColIndex γ) := by rfl
@[simp, grind =] lemma backSubNullMatrix_apply (U : Matrix (Fin r) (Fin n) ℝ) (γ : Fin r → Fin n)
    (i : Fin n) (l : Fin (n - r)) :
    backSubNullMatrix U γ i l = (suspensionMatrix U γ)⁻¹ i (freeColIndex γ l) := by rfl
/-- Exact affine-linear decomposition of unit-echelon back-substitution into its pivot-lift term
and free-parameter nullspace term. -/
theorem backSubstitute_eq_add_mulVec {U : Matrix (Fin r) (Fin n) ℝ} {γ : Fin r → Fin n}
    (hU : IsUnitEchelon U γ) (z : Fin r → ℝ) (xFree : Fin (n - r) → ℝ) :
    backSubstitute U γ z xFree =
      backSubPivotMatrix U γ *ᵥ z + backSubNullMatrix U γ *ᵥ xFree := by
  let x := backSubstitute U γ z xFree; let xTilde := suspensionMatrix U γ *ᵥ x
  have hdet : IsUnit (suspensionMatrix U γ).det := by
    rw [det_suspensionMatrix hU]; exact isUnit_one
  have hx : x = (suspensionMatrix U γ)⁻¹ *ᵥ xTilde := by
    dsimp only [xTilde]; rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
  change x = _; rw [hx]; ext i
  simp only [Pi.add_apply, mulVec, dotProduct, backSubPivotMatrix_apply, backSubNullMatrix_apply]
  rw [show (Finset.univ : Finset (Fin n)) = Finset.univ.image γ ∪ freeCols γ from by
    rw [freeCols_def, Finset.union_comm, Finset.sdiff_union_of_subset (Finset.subset_univ _)],
    Finset.sum_union (freeCols_def γ ▸ Finset.sdiff_disjoint.symm)]
  congr 1
  · rw [Finset.sum_image fun _ _ _ _ h ↦ hU.1.injective h]
    exact Finset.sum_congr rfl fun k _ ↦ by
      simp [xTilde, x, mulVec_suspensionMatrix_pivot hU, mulVec_backSubstitute hU]
  · rw [Finset.sum_subtype (freeCols γ) (fun _ ↦ mem_freeCols_iff) _,
      ← (freeColEquiv hU.1).sum_comp]
    exact Finset.sum_congr rfl fun l _ ↦ by
      simp [xTilde, x, mulVec_suspensionMatrix_free U (freeColEquiv hU.1 l).2,
        backSubstitute_freeColEquiv hU z xFree l, freeColIndex_of_strictMono hU.1]
/-- With $z = 0$, `backSubstitute` reduces to multiplication by `backSubNullMatrix U γ`. -/
theorem backSubstitute_zero_left {U : Matrix (Fin r) (Fin n) ℝ} {γ : Fin r → Fin n}
    (hU : IsUnitEchelon U γ) (xFree : Fin (n - r) → ℝ) :
    backSubstitute U γ 0 xFree = backSubNullMatrix U γ *ᵥ xFree := by
  rw [backSubstitute_eq_add_mulVec hU, mulVec_zero, zero_add]
/-- With `xFree = 0`, `backSubstitute` reduces to multiplication by `backSubPivotMatrix U γ`. -/
theorem backSubstitute_zero_right {U : Matrix (Fin r) (Fin n) ℝ} {γ : Fin r → Fin n}
    (hU : IsUnitEchelon U γ) (z : Fin r → ℝ) :
    backSubstitute U γ z 0 = backSubPivotMatrix U γ *ᵥ z := by
  rw [backSubstitute_eq_add_mulVec hU, mulVec_zero, add_zero]
theorem mulVec_backSubNullMatrix {U : Matrix (Fin r) (Fin n) ℝ}
    {γ : Fin r → Fin n} (hU : IsUnitEchelon U γ) (xFree : Fin (n - r) → ℝ) :
    U *ᵥ (backSubNullMatrix U γ *ᵥ xFree) = 0 := by
  rw [← backSubstitute_zero_left hU, mulVec_backSubstitute hU]
/-- Every column of `backSubNullMatrix U γ` lies in the right kernel of $U$. -/
@[simp, grind =] theorem mul_backSubNullMatrix {U : Matrix (Fin r) (Fin n) ℝ} {γ : Fin r → Fin n}
    (hU : IsUnitEchelon U γ) : U * backSubNullMatrix U γ = 0 :=
  toLin'.injective <| LinearMap.ext fun v ↦ by
    rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, zero_mulVec]
    exact mulVec_backSubNullMatrix hU v
theorem mulVec_backSubPivotMatrix {U : Matrix (Fin r) (Fin n) ℝ}
    {γ : Fin r → Fin n} (hU : IsUnitEchelon U γ) (z : Fin r → ℝ) :
    U *ᵥ (backSubPivotMatrix U γ *ᵥ z) = z := by
  rw [← backSubstitute_zero_right hU, mulVec_backSubstitute hU]
/-- `backSubPivotMatrix U γ` is a right inverse of the unit-echelon matrix $U$. -/
@[simp, grind =] theorem mul_backSubPivotMatrix {U : Matrix (Fin r) (Fin n) ℝ} {γ : Fin r → Fin n}
    (hU : IsUnitEchelon U γ) : U * backSubPivotMatrix U γ = 1 :=
  toLin'.injective <| LinearMap.ext fun v ↦ by
    rw [toLin'_apply, toLin'_apply, ← mulVec_mulVec, one_mulVec]
    exact mulVec_backSubPivotMatrix hU v
/-- Evaluating `backSubNullMatrix U γ *ᵥ xFree` at the $l$-th free column recovers `xFree l`. -/
@[simp, grind =] theorem backSubNullMatrix_mulVec_freeColEquiv {U : Matrix (Fin r) (Fin n) ℝ}
    {γ : Fin r → Fin n} (hU : IsUnitEchelon U γ) (xFree : Fin (n - r) → ℝ) (l : Fin (n - r)) :
    (backSubNullMatrix U γ *ᵥ xFree) (freeColEquiv hU.1 l).1 = xFree l := by
  rw [← backSubstitute_zero_left hU, backSubstitute_freeColEquiv hU]
@[simp, grind =] theorem backSubPivotMatrix_mulVec_freeColEquiv {U : Matrix (Fin r) (Fin n) ℝ}
    {γ : Fin r → Fin n} (hU : IsUnitEchelon U γ) (z : Fin r → ℝ) (l : Fin (n - r)) :
    (backSubPivotMatrix U γ *ᵥ z) (freeColEquiv hU.1 l).1 = 0 := by
  rw [← backSubstitute_zero_right hU, backSubstitute_freeColEquiv hU]; rfl
/-- Matrix-vector multiplication by `backSubNullMatrix U γ` is injective for any unit-echelon $U$.
-/
theorem injective_backSubNullMatrix_mulVec {U : Matrix (Fin r) (Fin n) ℝ} {γ : Fin r → Fin n}
    (hU : IsUnitEchelon U γ) : Function.Injective (backSubNullMatrix U γ).mulVec := by
  intro u v huv; ext l; have h := congrFun huv (freeColEquiv hU.1 l).1
  rwa [backSubNullMatrix_mulVec_freeColEquiv hU, backSubNullMatrix_mulVec_freeColEquiv hU] at h
/-- The linear map `(backSubNullMatrix U γ).mulVecLin` is injective for any unit-echelon $U$. -/
theorem injective_backSubNullMatrix_mulVecLin {U : Matrix (Fin r) (Fin n) ℝ} {γ : Fin r → Fin n}
    (hU : IsUnitEchelon U γ) : Function.Injective (backSubNullMatrix U γ).mulVecLin :=
  injective_backSubNullMatrix_mulVec hU
/-- The nullspace basis matrix `backSubNullMatrix U γ` has full column rank $n - r$. -/
theorem rank_backSubNullMatrix {U : Matrix (Fin r) (Fin n) ℝ} {γ : Fin r → Fin n}
    (hU : IsUnitEchelon U γ) : (backSubNullMatrix U γ).rank = n - r := by
  have hsum := LinearMap.finrank_range_add_finrank_ker (backSubNullMatrix U γ).mulVecLin
  have hker : Module.finrank ℝ (LinearMap.ker (backSubNullMatrix U γ).mulVecLin) = 0 :=
    Submodule.finrank_eq_zero.mpr
      (LinearMap.ker_eq_bot.mpr (injective_backSubNullMatrix_mulVecLin hU))
  change (backSubNullMatrix U γ).rank + _ = Module.finrank ℝ (Fin (n - r) → ℝ) at hsum
  rw [hker, add_zero, Module.finrank_pi, Fintype.card_fin] at hsum; exact hsum
/-- The columns of `backSubNullMatrix U γ` span the exact nullspace $\ker(U)$. -/
theorem range_backSubNullMatrix_mulVecLin_eq_ker {U : Matrix (Fin r) (Fin n) ℝ} {γ : Fin r → Fin n}
    (hU : IsUnitEchelon U γ) :
    LinearMap.range (backSubNullMatrix U γ).mulVecLin = LinearMap.ker U.mulVecLin := by
  ext x; simp only [LinearMap.mem_range, LinearMap.mem_ker, mulVecLin_apply]
  refine ⟨fun ⟨xFree, h⟩ ↦ h ▸ mulVec_backSubNullMatrix hU xFree,
    fun hx ↦ ⟨fun l ↦ x (freeColEquiv hU.1 l).1, ?_⟩⟩
  rw [← backSubstitute_zero_left hU]; exact (eq_backSubstitute_of_mulVec_eq hU hx).symm
/-- The Gram matrix `(backSubNullMatrix U γ)ᵀ * backSubNullMatrix U γ` is invertible (`IsUnit`). -/
theorem isUnit_transpose_mul_backSubNullMatrix {U : Matrix (Fin r) (Fin n) ℝ} {γ : Fin r → Fin n}
    (hU : IsUnitEchelon U γ) : IsUnit ((backSubNullMatrix U γ)ᵀ * backSubNullMatrix U γ) :=
  isUnit_transpose_mul_self_of_rank_eq (rank_backSubNullMatrix hU)
/-- Every real matrix $L \in \mathbb{R}^{m \times d}$ of full column rank $d$ admits an invertible
lower-triangular Cholesky factor $K \in \mathbb{R}^{d \times d}$ with
$L^{\mathsf{T}} L = K K^{\mathsf{T}}$. -/
theorem exists_isUnit_isLowerTriangular_transpose_mul_self_of_rank_eq {m d : ℕ}
    {L : Matrix (Fin m) (Fin d) ℝ} (hL : L.rank = d) :
    ∃ K : Matrix (Fin d) (Fin d) ℝ, IsUnit K ∧ K.IsLowerTriangular ∧ Lᵀ * L = K * Kᵀ := by
  have hpsd : (Lᵀ * L).PosSemidef := by
    simpa only [conjTranspose_eq_transpose_of_trivial] using posSemidef_conjTranspose_mul_self L
  obtain ⟨K, hKtri, _, hLK⟩ := hpsd.exists_isLowerTriangular_mul_transpose_self
  have hdet_prod : IsUnit (K.det * K.det) := by
    have hdet := (isUnit_iff_isUnit_det _).mp (isUnit_transpose_mul_self_of_rank_eq hL)
    rwa [hLK, det_mul, det_transpose] at hdet
  refine ⟨K, (isUnit_iff_isUnit_det K).mpr (isUnit_iff_ne_zero.mpr fun h0 ↦ ?_), hKtri, hLK⟩
  rw [h0, zero_mul] at hdet_prod; exact not_isUnit_zero hdet_prod
/-- For any unit-echelon matrix $U$, the nullspace Gram matrix
`(backSubNullMatrix U γ)ᵀ * backSubNullMatrix U γ` admits an invertible lower-triangular Cholesky
factor $K_N$. -/
theorem exists_cholesky_transpose_mul_backSubNullMatrix {U : Matrix (Fin r) (Fin n) ℝ}
    {γ : Fin r → Fin n} (hU : IsUnitEchelon U γ) :
    ∃ K_N : Matrix (Fin (n - r)) (Fin (n - r)) ℝ,
      IsUnit K_N ∧ K_N.IsLowerTriangular ∧
        (backSubNullMatrix U γ)ᵀ * backSubNullMatrix U γ = K_N * K_Nᵀ :=
  exists_isUnit_isLowerTriangular_transpose_mul_self_of_rank_eq (rank_backSubNullMatrix hU)
end BackSubBasisMatrices

/-! ### Free-parameter back-substitution fiber polyhedron -/

section BackSubFiberPolyhedron
variable {k : Type*} {r n : ℕ}
/-- Constraint matrix $B \tilde{U}^{-1}_{*, \nu}$ of the free-parameter fiber polyhedron in
$\mathbb{R}^{n - r}$. -/
noncomputable def backSubFiberMatrix (B : Matrix k (Fin n) ℝ) (U : Matrix (Fin r) (Fin n) ℝ)
    (γ : Fin r → Fin n) : Matrix k (Fin (n - r)) ℝ := B * backSubNullMatrix U γ
lemma backSubFiberMatrix_def (B : Matrix k (Fin n) ℝ) (U : Matrix (Fin r) (Fin n) ℝ)
    (γ : Fin r → Fin n) : backSubFiberMatrix B U γ = B * backSubNullMatrix U γ := by rfl
/-- Right-hand side vector $c - B \tilde{U}^{-1}_{*, \gamma} z$ of the free-parameter fiber
polyhedron at target vector $z \in \mathbb{R}^r$. -/
noncomputable def backSubFiberRhs (B : Matrix k (Fin n) ℝ) (c : k → ℝ)
    (U : Matrix (Fin r) (Fin n) ℝ) (γ : Fin r → Fin n) (z : Fin r → ℝ) : k → ℝ :=
  c - (B * backSubPivotMatrix U γ) *ᵥ z
lemma backSubFiberRhs_def (B : Matrix k (Fin n) ℝ) (c : k → ℝ) (U : Matrix (Fin r) (Fin n) ℝ)
    (γ : Fin r → Fin n) (z : Fin r → ℝ) :
    backSubFiberRhs B c U γ z = c - (B * backSubPivotMatrix U γ) *ᵥ z := by rfl
@[simp, grind =] lemma backSubFiberRhs_apply (B : Matrix k (Fin n) ℝ) (c : k → ℝ)
    (U : Matrix (Fin r) (Fin n) ℝ) (γ : Fin r → Fin n) (z : Fin r → ℝ) (i : k) :
    backSubFiberRhs B c U γ z i = c i - ((B * backSubPivotMatrix U γ) *ᵥ z) i := by rfl
/-- Free-parameter fiber polyhedron in $\mathbb{R}^{n - r}$ consisting of all free parameter
vectors whose back-substitution with $z$ satisfies $B x \le c$. -/
noncomputable def backSubFiberPolyhedron (B : Matrix k (Fin n) ℝ) (c : k → ℝ)
    (U : Matrix (Fin r) (Fin n) ℝ) (γ : Fin r → Fin n) (z : Fin r → ℝ) : Set (Fin (n - r) → ℝ) :=
  (backSubFiberMatrix B U γ).halfspacePolyhedron (backSubFiberRhs B c U γ z)
lemma backSubFiberPolyhedron_def (B : Matrix k (Fin n) ℝ) (c : k → ℝ)
    (U : Matrix (Fin r) (Fin n) ℝ) (γ : Fin r → Fin n) (z : Fin r → ℝ) :
    backSubFiberPolyhedron B c U γ z =
      (backSubFiberMatrix B U γ).halfspacePolyhedron (backSubFiberRhs B c U γ z) := by rfl
@[simp, grind =] theorem mem_backSubFiberPolyhedron_iff {B : Matrix k (Fin n) ℝ} {c : k → ℝ}
    {U : Matrix (Fin r) (Fin n) ℝ} {γ : Fin r → Fin n} {z : Fin r → ℝ}
    {xFree : Fin (n - r) → ℝ} :
    xFree ∈ backSubFiberPolyhedron B c U γ z ↔
      backSubFiberMatrix B U γ *ᵥ xFree ≤ backSubFiberRhs B c U γ z :=
  mem_halfspacePolyhedron_iff
/-- Every back-substitution fiber polyhedron is convex. -/
theorem convex_backSubFiberPolyhedron (B : Matrix k (Fin n) ℝ) (c : k → ℝ)
    (U : Matrix (Fin r) (Fin n) ℝ) (γ : Fin r → Fin n) (z : Fin r → ℝ) :
    Convex ℝ (backSubFiberPolyhedron B c U γ z) := convex_halfspacePolyhedron _ _
/-- Every back-substitution fiber polyhedron is closed. -/
theorem isClosed_backSubFiberPolyhedron (B : Matrix k (Fin n) ℝ) (c : k → ℝ)
    (U : Matrix (Fin r) (Fin n) ℝ) (γ : Fin r → Fin n) (z : Fin r → ℝ) :
    IsClosed (backSubFiberPolyhedron B c U γ z) := isClosed_halfspacePolyhedron _ _
/-- Exact fiber membership: `backSubstitute U γ z xFree` satisfies $B x \le c$ if and only if
`xFree` belongs to `backSubFiberPolyhedron B c U γ z`. -/
theorem backSubstitute_mem_halfspacePolyhedron_iff {U : Matrix (Fin r) (Fin n) ℝ}
    {γ : Fin r → Fin n} (hU : IsUnitEchelon U γ) (B : Matrix k (Fin n) ℝ) (c : k → ℝ)
    (z : Fin r → ℝ) (xFree : Fin (n - r) → ℝ) :
    backSubstitute U γ z xFree ∈ B.halfspacePolyhedron c ↔
      xFree ∈ backSubFiberPolyhedron B c U γ z := by
  rw [mem_halfspacePolyhedron_iff, mem_backSubFiberPolyhedron_iff,
    backSubstitute_eq_add_mulVec hU, mulVec_add, mulVec_mulVec, mulVec_mulVec,
    ← backSubFiberMatrix_def, Pi.le_def, Pi.le_def]
  exact forall_congr' fun i ↦ by
    simp only [Pi.add_apply, backSubFiberRhs_apply]; constructor <;> intro h <;> linarith
/-- Parametrization of the constrained fiber $\{x \in \mathbb{R}^n \mid B x \le c \land U x = z\}$
by `backSubFiberPolyhedron B c U γ z`. -/
theorem mem_halfspacePolyhedron_and_mulVec_eq_iff {U : Matrix (Fin r) (Fin n) ℝ}
    {γ : Fin r → Fin n} (hU : IsUnitEchelon U γ) (B : Matrix k (Fin n) ℝ) (c : k → ℝ)
    (z : Fin r → ℝ) (x : Fin n → ℝ) :
    (x ∈ B.halfspacePolyhedron c ∧ U *ᵥ x = z) ↔
      ∃ xFree ∈ backSubFiberPolyhedron B c U γ z, x = backSubstitute U γ z xFree := by
  refine ⟨fun ⟨hx, hUx⟩ ↦ ?_, fun ⟨xFree, hxFree, hxeq⟩ ↦
    hxeq ▸ ⟨(backSubstitute_mem_halfspacePolyhedron_iff hU B c z xFree).mpr hxFree,
      mulVec_backSubstitute hU z xFree⟩⟩
  have hx_eq := eq_backSubstitute_of_mulVec_eq hU hUx
  exact ⟨fun l ↦ x (freeColEquiv hU.1 l).1,
    (backSubstitute_mem_halfspacePolyhedron_iff hU B c z _).mp (hx_eq ▸ hx), hx_eq⟩
/-- For finite constraint systems, `backSubFiberPolyhedron B c U γ z` is nonempty if and only if
$z$ satisfies the corank-reduced constraints $B'' z \le c'$. -/
theorem nonempty_backSubFiberPolyhedron_iff [Finite k] {U : Matrix (Fin r) (Fin n) ℝ}
    {γ : Fin r → Fin n} (hU : IsUnitEchelon U γ) (B : Matrix k (Fin n) ℝ) (c : k → ℝ)
    (z : Fin r → ℝ) :
    (backSubFiberPolyhedron B c U γ z).Nonempty ↔
      z ∈ (corankReducedMatrix B U γ).halfspacePolyhedron (corankReducedRhs B c U γ) := by
  rw [← mem_image_echelon_iff_corankReduced hU B c z]
  simp only [Set.mem_image, mem_halfspacePolyhedron_and_mulVec_eq_iff hU B c z]
  exact ⟨fun ⟨xFree, hxFree⟩ ↦ ⟨backSubstitute U γ z xFree, xFree, hxFree, rfl⟩,
    fun ⟨_, xFree, hxFree, _⟩ ↦ ⟨xFree, hxFree⟩⟩
end BackSubFiberPolyhedron

/-! ### Polyhedrality helpers and singular constrained least-squares recovery -/

section SingularConstrainedLeastSquares
private lemma euclideanImage_halfspacePolyhedron_eq {k : Type*} {d : ℕ}
    (M : Matrix k (Fin d) ℝ) (rhs : k → ℝ) (K : Matrix (Fin d) (Fin d) ℝ) :
    {WithLp.toLp 2 (Kᵀ *ᵥ z) | z ∈ M.halfspacePolyhedron rhs} =
      ((WithLp.linearEquiv 2 ℝ (Fin d → ℝ)).symm.toLinearMap ∘ₗ Kᵀ.mulVecLin) ''
        M.halfspacePolyhedron rhs := by
  ext y; constructor <;> rintro ⟨z, hz, rfl⟩ <;> exact ⟨z, hz, rfl⟩
private lemma isConvexPolyhedron_euclideanImage_halfspacePolyhedron {k : Type*} [Finite k]
    {d : ℕ} (M : Matrix k (Fin d) ℝ) (rhs : k → ℝ) (K : Matrix (Fin d) (Fin d) ℝ) :
    TauCeti.IsConvexPolyhedron {WithLp.toLp 2 (Kᵀ *ᵥ z) | z ∈ M.halfspacePolyhedron rhs} := by
  obtain ⟨s, ⟨e⟩⟩ := Finite.exists_equiv_fin k
  have heq : M.halfspacePolyhedron rhs =
      (M.submatrix e.symm id).halfspacePolyhedron (rhs ∘ e.symm) := by
    ext z; simp only [mem_halfspacePolyhedron_iff, Pi.le_def]
    exact ⟨fun h i ↦ by simpa [mulVec, dotProduct] using h (e.symm i),
      fun h row ↦ by simpa [mulVec, dotProduct] using h (e row)⟩
  have hP := Convex.isConvexPolyhedron_pi_iff_exists_halfspacePolyhedron.mpr ⟨s, _, _, heq⟩
  rw [euclideanImage_halfspacePolyhedron_eq]; exact hP.image_linearMap _
private lemma convex_euclideanImage_halfspacePolyhedron {k : Type*} {d : ℕ}
    (M : Matrix k (Fin d) ℝ) (rhs : k → ℝ) (K : Matrix (Fin d) (Fin d) ℝ) :
    Convex ℝ {WithLp.toLp 2 (Kᵀ *ᵥ z) | z ∈ M.halfspacePolyhedron rhs} := by
  rw [euclideanImage_halfspacePolyhedron_eq]
  exact (convex_halfspacePolyhedron M rhs).linear_image _
/-- For a finite constraint system, the Cholesky-transformed corank-reduced polyhedron
$\{K^{\mathsf{T}} z \mid B'' z \le c'\} \subseteq \mathbb{R}^r$ is a `TauCeti.IsConvexPolyhedron`.
-/
theorem isConvexPolyhedron_image_corankReduced {k : Type*} [Finite k] {r n : ℕ}
    (B : Matrix k (Fin n) ℝ) (c : k → ℝ) (U : Matrix (Fin r) (Fin n) ℝ) (γ : Fin r → Fin n)
    (K : Matrix (Fin r) (Fin r) ℝ) :
    TauCeti.IsConvexPolyhedron
      {WithLp.toLp 2 (Kᵀ *ᵥ z) |
        z ∈ (corankReducedMatrix B U γ).halfspacePolyhedron (corankReducedRhs B c U γ)} :=
  isConvexPolyhedron_euclideanImage_halfspacePolyhedron _ _ K
/-- When `B.halfspacePolyhedron c` is nonempty and $k$ is finite, the Cholesky-transformed
corank-reduced polyhedron admits a unique nearest point to any target $p \in \mathbb{R}^r$. -/
theorem existsUnique_isNearestPoint_corankReduced {k : Type*} [Finite k] {r n : ℕ}
    (B : Matrix k (Fin n) ℝ) (c : k → ℝ) {U : Matrix (Fin r) (Fin n) ℝ} {γ : Fin r → Fin n}
    (hU : IsUnitEchelon U γ) (K : Matrix (Fin r) (Fin r) ℝ)
    (hne : (B.halfspacePolyhedron c).Nonempty) (p : EuclideanSpace ℝ (Fin r)) :
    ∃! yStar : EuclideanSpace ℝ (Fin r),
      IsNearestPoint
        {WithLp.toLp 2 (Kᵀ *ᵥ z) |
          z ∈ (corankReducedMatrix B U γ).halfspacePolyhedron (corankReducedRhs B c U γ)}
        p yStar := by
  obtain ⟨x₀, hx₀⟩ := hne
  exact existsUnique_isNearestPoint_of_isConvexPolyhedron
    (isConvexPolyhedron_image_corankReduced B c U γ K)
    ⟨_, U *ᵥ x₀, (mem_image_echelon_iff_corankReduced hU B c (U *ᵥ x₀)).mp ⟨x₀, hx₀, rfl⟩, rfl⟩ p

section Characterization
variable {k : Type*} [Finite k] {m n r : ℕ} (B : Matrix k (Fin n) ℝ) (c : k → ℝ)
  {A : Matrix (Fin m) (Fin n) ℝ} {P : Matrix (Fin m) (Fin m) ℝ}
  {L : Matrix (Fin m) (Fin r) ℝ} {U : Matrix (Fin r) (Fin n) ℝ} {γ : Fin r → Fin n}
  {K : Matrix (Fin r) (Fin r) ℝ}
/-- Complete characterization of singular constrained least-squares minimizers via the nearest
point `yStar` in the Cholesky-transformed corank-reduced polyhedron and back-substitution over
`backSubFiberPolyhedron`. -/
theorem singularLeastSquares_minimizer_characterization
    (hP : P * Pᵀ = 1) (hU : IsUnitEchelon U γ) (hLK : Lᵀ * L = K * Kᵀ) (hK : IsUnit K)
    (hA : A = Pᵀ * L * U) (b : EuclideanSpace ℝ (Fin m)) {yStar : EuclideanSpace ℝ (Fin r)}
    (hyStar : IsNearestPoint
      {WithLp.toLp 2 (Kᵀ *ᵥ z) |
        z ∈ (corankReducedMatrix B U γ).halfspacePolyhedron (corankReducedRhs B c U γ)}
      (WithLp.toLp 2 (K⁻¹ *ᵥ (Lᵀ *ᵥ (P *ᵥ b.ofLp)))) yStar) :
    let zStar : Fin r → ℝ := (Kᵀ)⁻¹ *ᵥ yStar.ofLp
    (backSubFiberPolyhedron B c U γ zStar).Nonempty ∧
      (∀ xFree ∈ backSubFiberPolyhedron B c U γ zStar,
        backSubstitute U γ zStar xFree ∈ B.halfspacePolyhedron c ∧
          IsMinOn (fun x' : Fin n → ℝ ↦ ‖WithLp.toLp 2 (A *ᵥ x') - b‖)
            (B.halfspacePolyhedron c) (backSubstitute U γ zStar xFree)) ∧
      (∀ x ∈ B.halfspacePolyhedron c,
        IsMinOn (fun x' : Fin n → ℝ ↦ ‖WithLp.toLp 2 (A *ᵥ x') - b‖)
          (B.halfspacePolyhedron c) x →
        U *ᵥ x = zStar ∧
          x = backSubstitute U γ zStar (fun l ↦ x (freeColEquiv hU.1 l).1) ∧
          (fun l ↦ x (freeColEquiv hU.1 l).1) ∈ backSubFiberPolyhedron B c U γ zStar) := by
  intro zStar
  let p : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (K⁻¹ *ᵥ (Lᵀ *ᵥ (P *ᵥ b.ofLp)))
  let Qz := (corankReducedMatrix B U γ).halfspacePolyhedron (corankReducedRhs B c U γ)
  let Qy : Set (EuclideanSpace ℝ (Fin r)) := {WithLp.toLp 2 (Kᵀ *ᵥ z) | z ∈ Qz}
  obtain ⟨⟨z₀, hz₀, hz₀_eq⟩, hyStar_min⟩ := isNearestPoint_iff.mp hyStar
  have hzStar_eq : zStar = z₀ := by
    dsimp only [zStar]; rw [← congrArg WithLp.ofLp hz₀_eq, inv_transpose_mulVec_transpose hK]
  have hKt_zStar : WithLp.toLp 2 (Kᵀ *ᵥ zStar) = yStar :=
    WithLp.ofLp_injective 2 (transpose_mulVec_inv_transpose hK yStar.ofLp)
  have hne : (backSubFiberPolyhedron B c U γ zStar).Nonempty :=
    (nonempty_backSubFiberPolyhedron_iff hU B c zStar).mpr (hzStar_eq ▸ hz₀)
  have hUx_mem {x' : Fin n → ℝ} (hx' : x' ∈ B.halfspacePolyhedron c) :
      WithLp.toLp 2 (Kᵀ *ᵥ (U *ᵥ x')) ∈ Qy :=
    ⟨U *ᵥ x', (mem_image_echelon_iff_corankReduced hU B c (U *ᵥ x')).mp ⟨x', hx', rfl⟩, rfl⟩
  have hfwd : ∀ xFree ∈ backSubFiberPolyhedron B c U γ zStar,
      backSubstitute U γ zStar xFree ∈ B.halfspacePolyhedron c ∧
        IsMinOn (fun x' : Fin n → ℝ ↦ ‖WithLp.toLp 2 (A *ᵥ x') - b‖)
          (B.halfspacePolyhedron c) (backSubstitute U γ zStar xFree) := by
    intro xFree hxFree; let x := backSubstitute U γ zStar xFree
    refine ⟨(backSubstitute_mem_halfspacePolyhedron_iff hU B c zStar xFree).mpr hxFree,
      fun x' hx' ↦ ?_⟩
    have hle_sq_y := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hyStar_min _ (hUx_mem hx'))
    have hsq_x := norm_singularLeastSquares_sub_sq_eq hP hLK hK hA b (WithLp.toLp 2 x)
    have hsq_x' := norm_singularLeastSquares_sub_sq_eq hP hLK hK hA b (WithLp.toLp 2 x')
    dsimp only [x] at hsq_x hsq_x'; rw [mulVec_backSubstitute hU, hKt_zStar] at hsq_x
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using by linarith)
  refine ⟨hne, hfwd, fun x hx hxmin ↦ ?_⟩
  obtain ⟨xFree₀, hxFree₀⟩ := hne; let x₀ := backSubstitute U γ zStar xFree₀
  have hle_Ax_sq :=
    (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hxmin (hfwd xFree₀ hxFree₀).1)
  have hsq_x := norm_singularLeastSquares_sub_sq_eq hP hLK hK hA b (WithLp.toLp 2 x)
  have hsq_x₀ := norm_singularLeastSquares_sub_sq_eq hP hLK hK hA b (WithLp.toLp 2 x₀)
  dsimp only [x₀] at hsq_x hsq_x₀; rw [mulVec_backSubstitute hU, hKt_zStar] at hsq_x₀
  have hle_yp : ‖WithLp.toLp 2 (Kᵀ *ᵥ (U *ᵥ x)) - p‖ ≤ ‖yStar - p‖ :=
    nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using by linarith)
  have hx_near : IsNearestPoint Qy p (WithLp.toLp 2 (Kᵀ *ᵥ (U *ᵥ x))) :=
    isNearestPoint_iff.mpr ⟨hUx_mem hx, fun y hy ↦ hle_yp.trans (hyStar_min y hy)⟩
  have hy_eq : WithLp.toLp 2 (Kᵀ *ᵥ (U *ᵥ x)) = yStar :=
    hx_near.unique (convex_euclideanImage_halfspacePolyhedron _ _ K) hyStar
  have hUx_eq : U *ᵥ x = zStar := by
    dsimp only [zStar]; rw [← congrArg WithLp.ofLp hy_eq, inv_transpose_mulVec_transpose hK]
  have hx_bs := eq_backSubstitute_of_mulVec_eq hU hUx_eq
  exact ⟨hUx_eq, hx_bs,
    (backSubstitute_mem_halfspacePolyhedron_iff hU B c zStar _).mp (hx_bs ▸ hx)⟩
/-- Pointwise iff form: $x \in \mathcal{P}$ minimizes $\|A x' - b\|$ on $\mathcal{P}$ if and only
if $x$ is the back-substitution of `zStar := (Kᵀ)⁻¹ *ᵥ yStar.ofLp` with some free parameter vector
in `backSubFiberPolyhedron`. -/
theorem isMinOn_singularLeastSquares_halfspacePolyhedron_iff
    (hP : P * Pᵀ = 1) (hU : IsUnitEchelon U γ) (hLK : Lᵀ * L = K * Kᵀ) (hK : IsUnit K)
    (hA : A = Pᵀ * L * U) (b : EuclideanSpace ℝ (Fin m)) {yStar : EuclideanSpace ℝ (Fin r)}
    (hyStar : IsNearestPoint
      {WithLp.toLp 2 (Kᵀ *ᵥ z) |
        z ∈ (corankReducedMatrix B U γ).halfspacePolyhedron (corankReducedRhs B c U γ)}
      (WithLp.toLp 2 (K⁻¹ *ᵥ (Lᵀ *ᵥ (P *ᵥ b.ofLp)))) yStar) (x : Fin n → ℝ) :
    (x ∈ B.halfspacePolyhedron c ∧
      IsMinOn (fun x' : Fin n → ℝ ↦ ‖WithLp.toLp 2 (A *ᵥ x') - b‖) (B.halfspacePolyhedron c) x) ↔
      ∃ xFree ∈ backSubFiberPolyhedron B c U γ ((Kᵀ)⁻¹ *ᵥ yStar.ofLp),
        x = backSubstitute U γ ((Kᵀ)⁻¹ *ᵥ yStar.ofLp) xFree := by
  obtain ⟨_, hfwd, hconv⟩ :=
    singularLeastSquares_minimizer_characterization B c hP hU hLK hK hA b hyStar
  exact ⟨fun ⟨hx, hmin⟩ ↦ ⟨_, (hconv x hx hmin).2.2, (hconv x hx hmin).2.1⟩,
    fun ⟨xFree, hxFree, hxeq⟩ ↦ hxeq ▸ hfwd xFree hxFree⟩
end Characterization
end SingularConstrainedLeastSquares

/-! ### Unconstrained rank-$r$ polyhedral image and minimum-distance selection -/

section SingularCaseTwoAndMinDist
private lemma dotProduct_mulVec_eq' {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (u : Fin a → ℝ)
    (v : Fin b → ℝ) : u ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose]
private lemma inner_toLp_eq_dotProduct' {d : ℕ} (u w : Fin d → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 w⟫_ℝ = u ⬝ᵥ w := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]
/-- Under a Cholesky factorization $L^{\mathsf{T}} L = K K^{\mathsf{T}}$ with $K$ invertible,
$(L^{\mathsf{T}} L)^{-1} v = (K^{\mathsf{T}})^{-1} K^{-1} v$. -/
theorem inv_transpose_mul_self_mulVec_eq {m r : ℕ} {L : Matrix (Fin m) (Fin r) ℝ}
    {K : Matrix (Fin r) (Fin r) ℝ} (hLK : Lᵀ * L = K * Kᵀ) (hK : IsUnit K) (v : Fin r → ℝ) :
    (Lᵀ * L)⁻¹ *ᵥ v = (Kᵀ)⁻¹ *ᵥ (K⁻¹ *ᵥ v) := by
  have hKdet : IsUnit K.det := (isUnit_iff_isUnit_det K).mp hK
  have hinv : (K * Kᵀ)⁻¹ = (Kᵀ)⁻¹ * K⁻¹ := inv_eq_right_inv <| by
    calc (K * Kᵀ) * ((Kᵀ)⁻¹ * K⁻¹)
        = K * (Kᵀ * (Kᵀ)⁻¹) * K⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [mul_nonsing_inv _ (isUnit_det_transpose K hKdet), Matrix.mul_one,
          mul_nonsing_inv _ hKdet]
  rw [hLK, hinv, mulVec_mulVec]
/-- When `CorankReducedRow B U γ` is empty (`U(P) = ℝ^r`), the back-substitution fiber polyhedron
is nonempty for every target $z \in \mathbb{R}^r$. -/
theorem nonempty_backSubFiberPolyhedron_of_isEmpty {k : Type*} [Finite k] {r n : ℕ}
    (B : Matrix k (Fin n) ℝ) (c : k → ℝ) {U : Matrix (Fin r) (Fin n) ℝ} {γ : Fin r → Fin n}
    [IsEmpty (CorankReducedRow B U γ)] (hU : IsUnitEchelon U γ) (z : Fin r → ℝ) :
    (backSubFiberPolyhedron B c U γ z).Nonempty := by
  rw [nonempty_backSubFiberPolyhedron_iff hU B c z,
    halfspacePolyhedron_corankReduced_eq_univ_of_isEmpty]; exact Set.mem_univ z
/-- When `CorankReducedRow B U γ` is empty, `zStar := (Lᵀ * L)⁻¹ *ᵥ (Lᵀ *ᵥ (P *ᵥ b.ofLp))` has a
nonempty free-parameter fiber polyhedron, every free vector in that fiber yields a constrained
solution achieving the global unconstrained least-squares minimum over all $\mathbb{R}^n$, and a
vector $x' \in \mathbb{R}^n$ achieves the global unconstrained minimum iff $U x' = z^*$. -/
theorem unconstrained_singularLeastSquares_of_isEmpty {k : Type*} [Finite k] {m n r : ℕ}
    (B : Matrix k (Fin n) ℝ) (c : k → ℝ) {A : Matrix (Fin m) (Fin n) ℝ}
    {P : Matrix (Fin m) (Fin m) ℝ} {L : Matrix (Fin m) (Fin r) ℝ} {U : Matrix (Fin r) (Fin n) ℝ}
    {γ : Fin r → Fin n} [IsEmpty (CorankReducedRow B U γ)]
    (hP : P * Pᵀ = 1) (hL : L.rank = r) (hU : IsUnitEchelon U γ) (hA : A = Pᵀ * L * U)
    (b : EuclideanSpace ℝ (Fin m)) :
    let zStar : Fin r → ℝ := (Lᵀ * L)⁻¹ *ᵥ (Lᵀ *ᵥ (P *ᵥ b.ofLp))
    (backSubFiberPolyhedron B c U γ zStar).Nonempty ∧
      (∀ xFree ∈ backSubFiberPolyhedron B c U γ zStar,
        backSubstitute U γ zStar xFree ∈ B.halfspacePolyhedron c ∧
          ∀ x' : Fin n → ℝ,
            ‖WithLp.toLp 2 (A *ᵥ backSubstitute U γ zStar xFree) - b‖ ≤
              ‖WithLp.toLp 2 (A *ᵥ x') - b‖) ∧
      (∀ x' : Fin n → ℝ,
        (∀ w : Fin n → ℝ, ‖WithLp.toLp 2 (A *ᵥ x') - b‖ ≤ ‖WithLp.toLp 2 (A *ᵥ w) - b‖) ↔
          U *ᵥ x' = zStar) := by
  intro zStar
  obtain ⟨K, hK, _, hLK⟩ := exists_isUnit_isLowerTriangular_transpose_mul_self_of_rank_eq hL
  let p : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (K⁻¹ *ᵥ (Lᵀ *ᵥ (P *ᵥ b.ofLp)))
  have hzStar_K : zStar = (Kᵀ)⁻¹ *ᵥ p.ofLp := inv_transpose_mul_self_mulVec_eq hLK hK _
  have hKt_zStar : WithLp.toLp 2 (Kᵀ *ᵥ zStar) = p :=
    WithLp.ofLp_injective 2 (by rw [hzStar_K]; exact transpose_mulVec_inv_transpose hK p.ofLp)
  have hne : (backSubFiberPolyhedron B c U γ zStar).Nonempty :=
    nonempty_backSubFiberPolyhedron_of_isEmpty B c hU zStar
  have hnorm_at {x : Fin n → ℝ} (hUx : U *ᵥ x = zStar) :
      ‖WithLp.toLp 2 (A *ᵥ x) - b‖ ^ 2 = ‖b‖ ^ 2 - ‖p‖ ^ 2 := by
    have hsq := norm_singularLeastSquares_sub_sq_eq hP hLK hK hA b (WithLp.toLp 2 x)
    dsimp only at hsq; rw [hUx, hKt_zStar, sub_self, norm_zero] at hsq; linarith
  have hglobal_le {x : Fin n → ℝ} (hUx : U *ᵥ x = zStar) (x' : Fin n → ℝ) :
      ‖WithLp.toLp 2 (A *ᵥ x) - b‖ ≤ ‖WithLp.toLp 2 (A *ᵥ x') - b‖ := by
    have hsq' := norm_singularLeastSquares_sub_sq_eq hP hLK hK hA b (WithLp.toLp 2 x')
    dsimp only at hsq'
    have hle_sq : ‖WithLp.toLp 2 (A *ᵥ x) - b‖ ^ 2 ≤ ‖WithLp.toLp 2 (A *ᵥ x') - b‖ ^ 2 := by
      rw [hnorm_at hUx, hsq']; nlinarith [sq_nonneg ‖WithLp.toLp 2 (Kᵀ *ᵥ (U *ᵥ x')) - p‖]
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hle_sq)
  refine ⟨hne, fun xFree hxFree ↦
    ⟨(backSubstitute_mem_halfspacePolyhedron_iff hU B c zStar xFree).mpr hxFree,
      hglobal_le (mulVec_backSubstitute hU zStar xFree)⟩, fun x' ↦ ⟨fun hmin ↦ ?_, hglobal_le⟩⟩
  obtain ⟨xFree₀, _⟩ := hne
  have hle0 := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    (hmin (backSubstitute U γ zStar xFree₀))
  have hsq' := norm_singularLeastSquares_sub_sq_eq hP hLK hK hA b (WithLp.toLp 2 x')
  dsimp only at hsq'; rw [hnorm_at (mulVec_backSubstitute hU zStar xFree₀), hsq'] at hle0
  have hp_eq : WithLp.toLp 2 (Kᵀ *ᵥ (U *ᵥ x')) = p :=
    sub_eq_zero.mp (norm_le_zero_iff.mp (nonneg_le_nonneg_of_sq_le_sq (by positivity)
      (by simpa only [sq, mul_zero] using (by linarith :
        ‖WithLp.toLp 2 (Kᵀ *ᵥ (U *ᵥ x')) - p‖ ^ 2 ≤ 0))))
  rw [hzStar_K, ← congrArg WithLp.ofLp hp_eq, inv_transpose_mulVec_transpose hK]
/-- For every real matrix $A$ and vector $b$, the Moore–Penrose pseudoinverse solution
`A.pinv *ᵥ b.ofLp` achieves the global unconstrained minimum of $\|A x' - b\|$. -/
theorem norm_leastSquares_pinv_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (b : EuclideanSpace ℝ (Fin m)) (x' : Fin n → ℝ) :
    ‖WithLp.toLp 2 (A *ᵥ (A.pinv *ᵥ b.ofLp)) - b‖ ≤ ‖WithLp.toLp 2 (A *ᵥ x') - b‖ := by
  let u : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (A *ᵥ (x' - A.pinv *ᵥ b.ofLp))
  let rVec : EuclideanSpace ℝ (Fin m) := WithLp.toLp 2 (A *ᵥ (A.pinv *ᵥ b.ofLp)) - b
  have horth : ⟪u, rVec⟫_ℝ = 0 := by
    change ⟪u, WithLp.toLp 2 (A *ᵥ (A.pinv *ᵥ b.ofLp) - b.ofLp)⟫_ℝ = 0
    rw [inner_toLp_eq_dotProduct', dotProduct_comm, dotProduct_mulVec_eq', mulVec_sub,
      mulVec_mulVec]
    have hnormEq : (Aᵀ * A) *ᵥ (A.pinv *ᵥ b.ofLp) = Aᵀ *ᵥ b.ofLp := by
      simpa only [conjTranspose_eq_transpose_of_trivial] using
        conjTranspose_mul_self_mulVec_pinv A b.ofLp
    rw [hnormEq, sub_self, zero_dotProduct]
  have hsplit : WithLp.toLp 2 (A *ᵥ x') - b = u + rVec := by ext i; simp [u, rVec, mulVec_sub]
  have hsq : ‖rVec‖ ^ 2 ≤ ‖WithLp.toLp 2 (A *ᵥ x') - b‖ ^ 2 := by
    rw [hsplit, sq, sq, norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero u rVec horth]
    linarith [mul_self_nonneg ‖u‖]
  exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using hsq)
/-- Under a rank factorization $A = P^{\mathsf{T}} L U$ with $P P^{\mathsf{T}} = I_m$,
$\mathrm{rank}(L) = r$, and $U$ unit-echelon, the Moore–Penrose pseudoinverse solution satisfies
$U (A^+ b) = (L^{\mathsf{T}} L)^{-1} L^{\mathsf{T}} P b$. -/
theorem mulVec_pinv_eq_of_plu {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
    {P : Matrix (Fin m) (Fin m) ℝ} {L : Matrix (Fin m) (Fin r) ℝ} {U : Matrix (Fin r) (Fin n) ℝ}
    {γ : Fin r → Fin n} (hP : P * Pᵀ = 1) (hL : L.rank = r) (hU : IsUnitEchelon U γ)
    (hA : A = Pᵀ * L * U) (b : EuclideanSpace ℝ (Fin m)) :
    U *ᵥ (A.pinv *ᵥ b.ofLp) = (Lᵀ * L)⁻¹ *ᵥ (Lᵀ *ᵥ (P *ᵥ b.ofLp)) :=
  ((unconstrained_singularLeastSquares_of_isEmpty (0 : Matrix Empty (Fin n) ℝ) 0
    hP hL hU hA b).2.2 (A.pinv *ᵥ b.ofLp)).mp (norm_leastSquares_pinv_le A b)
/-- Cholesky squared-distance identity reducing $\|x - x_{\mathrm{unc}}\|^2$ along the
back-substitution fiber $x = \tilde{U}^{-1}_{*, \gamma} z^* + \tilde{U}^{-1}_{*, \nu} w$ to
$\|K_N^{\mathsf{T}} w - p_{\mathrm{free}}\|^2$ up to a $w$-independent constant. -/
theorem norm_backSubstitute_sub_sq_eq {r n : ℕ} {U : Matrix (Fin r) (Fin n) ℝ}
    {γ : Fin r → Fin n} {K_N : Matrix (Fin (n - r)) (Fin (n - r)) ℝ}
    (hU : IsUnitEchelon U γ) (hKN : IsUnit K_N)
    (hN_gram : (backSubNullMatrix U γ)ᵀ * backSubNullMatrix U γ = K_N * K_Nᵀ)
    (zStar : Fin r → ℝ) (xUnc : EuclideanSpace ℝ (Fin n)) (xFree : Fin (n - r) → ℝ) :
    let pFree : EuclideanSpace ℝ (Fin (n - r)) :=
      WithLp.toLp 2 (K_N⁻¹ *ᵥ ((backSubNullMatrix U γ)ᵀ *ᵥ
        (xUnc.ofLp - backSubPivotMatrix U γ *ᵥ zStar)))
    ‖WithLp.toLp 2 (backSubstitute U γ zStar xFree) - xUnc‖ ^ 2 =
      ‖WithLp.toLp 2 (K_Nᵀ *ᵥ xFree) - pFree‖ ^ 2 +
        ‖WithLp.toLp 2 (xUnc.ofLp - backSubPivotMatrix U γ *ᵥ zStar)‖ ^ 2 - ‖pFree‖ ^ 2 := by
  intro pFree
  let d : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (xUnc.ofLp - backSubPivotMatrix U γ *ᵥ zStar)
  have hvec : WithLp.toLp 2 (backSubstitute U γ zStar xFree) - xUnc =
      WithLp.toLp 2 (backSubNullMatrix U γ *ᵥ xFree) - d := by
    ext i
    simp only [WithLp.ofLp_sub, d, backSubstitute_eq_add_mulVec hU, Pi.add_apply, Pi.sub_apply]
    ring
  rw [hvec]; exact norm_leastSquares_sub_sq_eq hN_gram hKN d (WithLp.toLp 2 xFree)
/-- Equivalence via $K_N^{\mathsf{T}}$ between minimizing
$\|\mathrm{backSubstitute}\,U\,\gamma\,z^*\,w - x_{\mathrm{unc}}\|$ over
`backSubFiberPolyhedron B c U γ zStar` and `IsNearestPoint` on the Cholesky-transformed
fiber polyhedron toward `pFree`. -/
theorem isMinOn_backSubstitute_dist_iff_isNearestPoint {k : Type*} {r n : ℕ}
    (B : Matrix k (Fin n) ℝ) (c : k → ℝ) {U : Matrix (Fin r) (Fin n) ℝ} {γ : Fin r → Fin n}
    {K_N : Matrix (Fin (n - r)) (Fin (n - r)) ℝ} (hU : IsUnitEchelon U γ) (hKN : IsUnit K_N)
    (hN_gram : (backSubNullMatrix U γ)ᵀ * backSubNullMatrix U γ = K_N * K_Nᵀ)
    (zStar : Fin r → ℝ) (xUnc : EuclideanSpace ℝ (Fin n)) (xFree : Fin (n - r) → ℝ) :
    let pFree : EuclideanSpace ℝ (Fin (n - r)) :=
      WithLp.toLp 2 (K_N⁻¹ *ᵥ ((backSubNullMatrix U γ)ᵀ *ᵥ
        (xUnc.ofLp - backSubPivotMatrix U γ *ᵥ zStar)))
    (xFree ∈ backSubFiberPolyhedron B c U γ zStar ∧
      IsMinOn (fun w : Fin (n - r) → ℝ ↦ ‖WithLp.toLp 2 (backSubstitute U γ zStar w) - xUnc‖)
        (backSubFiberPolyhedron B c U γ zStar) xFree) ↔
      IsNearestPoint
        {WithLp.toLp 2 (K_Nᵀ *ᵥ w) | w ∈ backSubFiberPolyhedron B c U γ zStar}
        pFree (WithLp.toLp 2 (K_Nᵀ *ᵥ xFree)) := by
  intro pFree
  have hKNt_inj : Function.Injective (fun w : Fin (n - r) → ℝ ↦ K_Nᵀ *ᵥ w) :=
    mulVec_injective_iff_isUnit.mpr ((isUnit_iff_isUnit_det K_Nᵀ).mpr
      (isUnit_det_transpose K_N ((isUnit_iff_isUnit_det K_N).mp hKN)))
  rw [isNearestPoint_iff, isMinOn_iff]
  refine and_congr
    ⟨fun hx ↦ ⟨xFree, hx, rfl⟩, fun ⟨w, hw, heq⟩ ↦ hKNt_inj (congrArg WithLp.ofLp heq) ▸ hw⟩
    ⟨?_, ?_⟩
  · rintro hmin _ ⟨w, hw, rfl⟩
    have hle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hmin w hw)
    have h1 := norm_backSubstitute_sub_sq_eq hU hKN hN_gram zStar xUnc xFree
    have h2 := norm_backSubstitute_sub_sq_eq hU hKN hN_gram zStar xUnc w
    dsimp only at h1 h2
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using by linarith)
  · intro hmin w hw
    have hle := (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr (hmin _ ⟨w, hw, rfl⟩)
    have h1 := norm_backSubstitute_sub_sq_eq hU hKN hN_gram zStar xUnc xFree
    have h2 := norm_backSubstitute_sub_sq_eq hU hKN hN_gram zStar xUnc w
    dsimp only at h1 h2
    exact nonneg_le_nonneg_of_sq_le_sq (norm_nonneg _) (by simpa only [sq] using by linarith)
/-- For a finite constraint system and nonempty fiber `backSubFiberPolyhedron B c U γ zStar`,
minimizing distance to any reference vector `xUnc` admits both a unique optimal free-parameter
vector `xFree` and a unique optimal constrained vector $x \in \mathcal{P}$ with $U x = z^*$. -/
theorem existsUnique_isMinOn_backSubstitute_dist {k : Type*} [Finite k] {r n : ℕ}
    (B : Matrix k (Fin n) ℝ) (c : k → ℝ) {U : Matrix (Fin r) (Fin n) ℝ} {γ : Fin r → Fin n}
    (hU : IsUnitEchelon U γ) {zStar : Fin r → ℝ}
    (hne : (backSubFiberPolyhedron B c U γ zStar).Nonempty) (xUnc : EuclideanSpace ℝ (Fin n)) :
    (∃! xFree : Fin (n - r) → ℝ,
      xFree ∈ backSubFiberPolyhedron B c U γ zStar ∧
        IsMinOn (fun w : Fin (n - r) → ℝ ↦ ‖WithLp.toLp 2 (backSubstitute U γ zStar w) - xUnc‖)
          (backSubFiberPolyhedron B c U γ zStar) xFree) ∧
    (∃! x : Fin n → ℝ,
      (x ∈ B.halfspacePolyhedron c ∧ U *ᵥ x = zStar) ∧
        IsMinOn (fun x' : Fin n → ℝ ↦ ‖WithLp.toLp 2 x' - xUnc‖)
          {x' ∈ B.halfspacePolyhedron c | U *ᵥ x' = zStar} x) := by
  obtain ⟨K_N, hKN, _, hN_gram⟩ := exists_cholesky_transpose_mul_backSubNullMatrix hU
  let pFree : EuclideanSpace ℝ (Fin (n - r)) :=
    WithLp.toLp 2 (K_N⁻¹ *ᵥ ((backSubNullMatrix U γ)ᵀ *ᵥ
      (xUnc.ofLp - backSubPivotMatrix U γ *ᵥ zStar)))
  obtain ⟨w₀, hw₀⟩ := hne
  obtain ⟨eStar, heStar, heStar_uniq⟩ := existsUnique_isNearestPoint_of_isConvexPolyhedron
    (isConvexPolyhedron_euclideanImage_halfspacePolyhedron _ _ K_N) ⟨_, w₀, hw₀, rfl⟩ pFree
  let xFreeStar : Fin (n - r) → ℝ := (K_Nᵀ)⁻¹ *ᵥ eStar.ofLp
  have hKNt_xFreeStar : WithLp.toLp 2 (K_Nᵀ *ᵥ xFreeStar) = eStar :=
    WithLp.ofLp_injective 2 (transpose_mulVec_inv_transpose hKN eStar.ofLp)
  have hxFreeStar_opt :=
    (isMinOn_backSubstitute_dist_iff_isNearestPoint B c hU hKN hN_gram zStar xUnc xFreeStar).mpr
      (hKNt_xFreeStar.symm ▸ heStar)
  have hxFreeStar_uniq : ∀ w : Fin (n - r) → ℝ,
      (w ∈ backSubFiberPolyhedron B c U γ zStar ∧
        IsMinOn (fun w' : Fin (n - r) → ℝ ↦ ‖WithLp.toLp 2 (backSubstitute U γ zStar w') - xUnc‖)
          (backSubFiberPolyhedron B c U γ zStar) w) → w = xFreeStar := by
    intro w hw
    have hw_near :=
      (isMinOn_backSubstitute_dist_iff_isNearestPoint B c hU hKN hN_gram zStar xUnc w).mp hw
    dsimp only [xFreeStar]
    rw [← congrArg WithLp.ofLp (heStar_uniq _ hw_near), inv_transpose_mulVec_transpose hKN]
  refine ⟨⟨xFreeStar, hxFreeStar_opt, hxFreeStar_uniq⟩, backSubstitute U γ zStar xFreeStar,
    ⟨(mem_halfspacePolyhedron_and_mulVec_eq_iff hU B c zStar _).mpr
      ⟨xFreeStar, hxFreeStar_opt.1, rfl⟩, fun x' hx' ↦ ?_⟩, fun x ⟨hx_mem, hx_min⟩ ↦ ?_⟩
  · obtain ⟨w', hw', rfl⟩ := (mem_halfspacePolyhedron_and_mulVec_eq_iff hU B c zStar x').mp hx'
    exact hxFreeStar_opt.2 hw'
  · obtain ⟨w, hw, rfl⟩ := (mem_halfspacePolyhedron_and_mulVec_eq_iff hU B c zStar x).mp hx_mem
    rw [hxFreeStar_uniq w ⟨hw, fun w' hw' ↦ hx_min
      ((mem_halfspacePolyhedron_and_mulVec_eq_iff hU B c zStar
        (backSubstitute U γ zStar w')).mpr ⟨w', hw', rfl⟩)⟩]
/-- Singular Case 2 unique minimum-distance constrained least-squares selection: when
`CorankReducedRow B U γ` is empty, for any reference vector `xUnc` there is a unique constrained
vector $x \in \mathcal{P}$ achieving the global unconstrained least-squares minimum of
$\|A x' - b\|$ and minimizing $\|x - x_{\mathrm{unc}}\|$ among all such constrained global
minimizers. -/
theorem existsUnique_unconstrained_minDist_of_isEmpty {k : Type*} [Finite k] {m n r : ℕ}
    (B : Matrix k (Fin n) ℝ) (c : k → ℝ) {A : Matrix (Fin m) (Fin n) ℝ}
    {P : Matrix (Fin m) (Fin m) ℝ} {L : Matrix (Fin m) (Fin r) ℝ} {U : Matrix (Fin r) (Fin n) ℝ}
    {γ : Fin r → Fin n} [IsEmpty (CorankReducedRow B U γ)]
    (hP : P * Pᵀ = 1) (hL : L.rank = r) (hU : IsUnitEchelon U γ) (hA : A = Pᵀ * L * U)
    (b : EuclideanSpace ℝ (Fin m)) (xUnc : EuclideanSpace ℝ (Fin n)) :
    let Sol : Set (Fin n → ℝ) :=
      {x' ∈ B.halfspacePolyhedron c |
        ∀ w : Fin n → ℝ, ‖WithLp.toLp 2 (A *ᵥ x') - b‖ ≤ ‖WithLp.toLp 2 (A *ᵥ w) - b‖}
    ∃! x : Fin n → ℝ, x ∈ Sol ∧ IsMinOn (fun x' : Fin n → ℝ ↦ ‖WithLp.toLp 2 x' - xUnc‖) Sol x := by
  intro Sol
  obtain ⟨hne, _, hglobal_iff⟩ := unconstrained_singularLeastSquares_of_isEmpty B c hP hL hU hA b
  have hSol_eq : Sol =
      {x' ∈ B.halfspacePolyhedron c | U *ᵥ x' = (Lᵀ * L)⁻¹ *ᵥ (Lᵀ *ᵥ (P *ᵥ b.ofLp))} := by
    ext x'; exact and_congr_right fun _ ↦ hglobal_iff x'
  rw [hSol_eq]; exact (existsUnique_isMinOn_backSubstitute_dist B c hU hne xUnc).2
/-- Specialization of `existsUnique_unconstrained_minDist_of_isEmpty` to the canonical
Moore–Penrose unconstrained least-squares solution `WithLp.toLp 2 (A.pinv *ᵥ b.ofLp)`. -/
theorem existsUnique_unconstrained_minDist_pinv_of_isEmpty {k : Type*} [Finite k] {m n r : ℕ}
    (B : Matrix k (Fin n) ℝ) (c : k → ℝ) {A : Matrix (Fin m) (Fin n) ℝ}
    {P : Matrix (Fin m) (Fin m) ℝ} {L : Matrix (Fin m) (Fin r) ℝ} {U : Matrix (Fin r) (Fin n) ℝ}
    {γ : Fin r → Fin n} [IsEmpty (CorankReducedRow B U γ)]
    (hP : P * Pᵀ = 1) (hL : L.rank = r) (hU : IsUnitEchelon U γ) (hA : A = Pᵀ * L * U)
    (b : EuclideanSpace ℝ (Fin m)) :
    let Sol : Set (Fin n → ℝ) :=
      {x' ∈ B.halfspacePolyhedron c |
        ∀ w : Fin n → ℝ, ‖WithLp.toLp 2 (A *ᵥ x') - b‖ ≤ ‖WithLp.toLp 2 (A *ᵥ w) - b‖}
    ∃! x : Fin n → ℝ, x ∈ Sol ∧
      IsMinOn (fun x' : Fin n → ℝ ↦ ‖WithLp.toLp 2 x' - WithLp.toLp 2 (A.pinv *ᵥ b.ofLp)‖) Sol x :=
  existsUnique_unconstrained_minDist_of_isEmpty B c hP hL hU hA b
    (WithLp.toLp 2 (A.pinv *ᵥ b.ofLp))
end SingularCaseTwoAndMinDist

/-! ### Concrete 2D free-parameter fiber witness on `rank2WitnessMatrix` -/

section Rank2FiberWitness
private lemma rank2WitnessMatrix_row0 :
    rank2WitnessMatrix 0 0 = 1 ∧ rank2WitnessMatrix 0 1 = 0 ∧
      rank2WitnessMatrix 0 2 = -1 ∧ rank2WitnessMatrix 0 3 = -1 := ⟨rfl, rfl, rfl, rfl⟩
private lemma rank2WitnessMatrix_row1 :
    rank2WitnessMatrix 1 0 = 0 ∧ rank2WitnessMatrix 1 1 = 1 ∧
      rank2WitnessMatrix 1 2 = -1 ∧ rank2WitnessMatrix 1 3 = -1 := ⟨rfl, rfl, rfl, rfl⟩
private lemma rank2WitnessPivots_vals :
    rank2WitnessPivots 0 = 0 ∧ rank2WitnessPivots 1 = 1 := ⟨rfl, rfl⟩
private lemma freeColEquiv_rank2Witness_vals :
    (freeColEquiv isUnitEchelon_rank2WitnessMatrix.1 0).1 = 2 ∧
      (freeColEquiv isUnitEchelon_rank2WitnessMatrix.1 1).1 = 3 := by
  have hge0 : 2 ≤ (freeColEquiv isUnitEchelon_rank2WitnessMatrix.1 0).1.val := by
    by_contra hlt; push Not at hlt
    have hnot := (freeColEquiv isUnitEchelon_rank2WitnessMatrix.1 0).2
    interval_cases hval : (freeColEquiv isUnitEchelon_rank2WitnessMatrix.1 0).1.val
    · exact hnot ⟨0, rank2WitnessPivots_vals.1.trans (Fin.ext hval.symm)⟩
    · exact hnot ⟨1, rank2WitnessPivots_vals.2.trans (Fin.ext hval.symm)⟩
  have hlt01 : (freeColEquiv isUnitEchelon_rank2WitnessMatrix.1 0).1.val <
      (freeColEquiv isUnitEchelon_rank2WitnessMatrix.1 1).1.val :=
    strictMono_freeColEquiv isUnitEchelon_rank2WitnessMatrix.1 (by decide)
  have hlt1 := (freeColEquiv isUnitEchelon_rank2WitnessMatrix.1 1).1.isLt
  exact ⟨Fin.ext (by omega), Fin.ext (by omega)⟩
/-- Explicit back-substitution formula on `rank2WitnessMatrix` for any target $z \in \mathbb{R}^2$
and free parameter vector $w \in \mathbb{R}^2$. -/
theorem backSubstitute_rank2WitnessMatrix (z : Fin 2 → ℝ) (w : Fin 2 → ℝ) :
    backSubstitute rank2WitnessMatrix rank2WitnessPivots z w =
      ![z 0 + w 0 + w 1, z 1 + w 0 + w 1, w 0, w 1] := by
  let x : Fin 4 → ℝ := ![z 0 + w 0 + w 1, z 1 + w 0 + w 1, w 0, w 1]
  have hUx : rank2WitnessMatrix *ᵥ x = z := by
    ext i; rw [Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    obtain ⟨h00, h01, h02, h03⟩ := rank2WitnessMatrix_row0
    obtain ⟨h10, h11, h12, h13⟩ := rank2WitnessMatrix_row1
    fin_cases i
    · simp only [Fin.isValue, Fin.zero_eta, h00, h01, h02, h03, x, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; ring
    · simp only [Fin.isValue, Fin.mk_one, h10, h11, h12, h13, x, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]; ring
  have hfree : (fun l : Fin 2 ↦ x (freeColEquiv isUnitEchelon_rank2WitnessMatrix.1 l).1) = w := by
    ext l; obtain ⟨hf0, hf1⟩ := freeColEquiv_rank2Witness_vals
    fin_cases l
    · rw [Fin.zero_eta, hf0]; rfl
    · rw [Fin.mk_one, hf1]; rfl
  have heq := eq_backSubstitute_of_mulVec_eq isUnitEchelon_rank2WitnessMatrix hUx
  rw [hfree] at heq; exact heq.symm
/-- Explicit 2D free-parameter fiber polyhedron in `Fin 2 → ℝ` for `rank2WitnessMatrix` and
`upperBoundPolyhedron4` at any target $z \in \mathbb{R}^2$. -/
theorem backSubFiberPolyhedron_rank2Witness_eq (z : Fin 2 → ℝ) :
    backSubFiberPolyhedron (1 : Matrix (Fin 4) (Fin 4) ℝ) (fun _ ↦ 2)
        rank2WitnessMatrix rank2WitnessPivots z =
      {w : Fin 2 → ℝ | w 0 + w 1 ≤ 2 - z 0 ∧ w 0 + w 1 ≤ 2 - z 1 ∧ w 0 ≤ 2 ∧ w 1 ≤ 2} := by
  ext w
  rw [← backSubstitute_mem_halfspacePolyhedron_iff isUnitEchelon_rank2WitnessMatrix,
    ← upperBoundPolyhedron4_eq_halfspacePolyhedron, mem_upperBoundPolyhedron4_iff,
    backSubstitute_rank2WitnessMatrix, Fin.forall_fin_succ, Fin.forall_fin_succ,
    Fin.forall_fin_two, Set.mem_ofPred_eq]
  simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_succ, Matrix.cons_val_one]
  exact ⟨fun ⟨h0, h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, h2, h3⟩,
    fun ⟨h0, h1, h2, h3⟩ ↦ ⟨by linarith, by linarith, h2, h3⟩⟩
/-- For every target $z \in \mathbb{R}^2$, the 2D free-parameter fiber polyhedron of
`rank2WitnessMatrix` on `upperBoundPolyhedron4` is nonempty. -/
theorem nonempty_backSubFiberPolyhedron_rank2Witness (z : Fin 2 → ℝ) :
    (backSubFiberPolyhedron (1 : Matrix (Fin 4) (Fin 4) ℝ) (fun _ ↦ 2)
      rank2WitnessMatrix rank2WitnessPivots z).Nonempty := by
  let _ := isEmpty_corankReducedRow_rank2Witness
  exact nonempty_backSubFiberPolyhedron_of_isEmpty
    (1 : Matrix (Fin 4) (Fin 4) ℝ) (fun _ ↦ 2) isUnitEchelon_rank2WitnessMatrix z
/-- For every target $z \in \mathbb{R}^2$, the 2D free-parameter fiber polyhedron of
`rank2WitnessMatrix` on `upperBoundPolyhedron4` contains distinct vectors, confirming that the
free-parameter fiber is non-singleton and minimum-distance selection is non-vacuous. -/
theorem exists_ne_mem_backSubFiberPolyhedron_rank2Witness (z : Fin 2 → ℝ) :
    ∃ w₁ ∈ backSubFiberPolyhedron (1 : Matrix (Fin 4) (Fin 4) ℝ) (fun _ ↦ 2)
        rank2WitnessMatrix rank2WitnessPivots z,
      ∃ w₂ ∈ backSubFiberPolyhedron (1 : Matrix (Fin 4) (Fin 4) ℝ) (fun _ ↦ 2)
          rank2WitnessMatrix rank2WitnessPivots z, w₁ ≠ w₂ := by
  obtain ⟨w₁, hw₁⟩ := nonempty_backSubFiberPolyhedron_rank2Witness z
  rw [backSubFiberPolyhedron_rank2Witness_eq] at hw₁ ⊢
  refine ⟨w₁, hw₁, ![w₁ 0 - 1, w₁ 1], ?_, fun heq ↦ ?_⟩
  · simp only [Set.mem_ofPred_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at hw₁ ⊢
    exact ⟨by linarith [hw₁.1], by linarith [hw₁.2.1], by linarith [hw₁.2.2.1], hw₁.2.2.2⟩
  · have h0 := congrFun heq 0; simp only [Matrix.cons_val_zero] at h0; linarith
/-- Intended-domain Singular Case 2 verification on `rank2WitnessMatrix` and
`upperBoundPolyhedron4`: for every $b \in \mathbb{R}^2$, there exists a unique constrained vector
$x \in \mathrm{upperBoundPolyhedron4}$ achieving exact residual zero ($U_2 x = b$, global
unconstrained least-squares optimality) and minimizing Euclidean distance to the Moore–Penrose
pseudoinverse solution $U_2^+ b$. -/
theorem existsUnique_rank2Witness_leastSquares_minDist (b : EuclideanSpace ℝ (Fin 2)) :
    ∃! x : Fin 4 → ℝ,
      (x ∈ upperBoundPolyhedron4 ∧
        ∀ w : Fin 4 → ℝ,
          ‖WithLp.toLp 2 (rank2WitnessMatrix *ᵥ x) - b‖ ≤
            ‖WithLp.toLp 2 (rank2WitnessMatrix *ᵥ w) - b‖) ∧
      IsMinOn (fun x' : Fin 4 → ℝ ↦
        ‖WithLp.toLp 2 x' - WithLp.toLp 2 (rank2WitnessMatrix.pinv *ᵥ b.ofLp)‖)
        {x' ∈ upperBoundPolyhedron4 |
          ∀ w : Fin 4 → ℝ,
            ‖WithLp.toLp 2 (rank2WitnessMatrix *ᵥ x') - b‖ ≤
              ‖WithLp.toLp 2 (rank2WitnessMatrix *ᵥ w) - b‖} x := by
  let _ := isEmpty_corankReducedRow_rank2Witness
  rw [upperBoundPolyhedron4_eq_halfspacePolyhedron]
  exact existsUnique_unconstrained_minDist_pinv_of_isEmpty
    (1 : Matrix (Fin 4) (Fin 4) ℝ) (fun _ ↦ 2)
    (P := (1 : Matrix (Fin 2) (Fin 2) ℝ)) (L := (1 : Matrix (Fin 2) (Fin 2) ℝ))
    (by simp) (by simp) isUnitEchelon_rank2WitnessMatrix (by simp) b
end Rank2FiberWitness

end Papers.arxiv_2302_09139
