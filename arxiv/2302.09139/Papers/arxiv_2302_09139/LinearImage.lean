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

import PaperLib.Analysis.Matrix.Cholesky
public import PaperLib.Geometry.Convex.Polyhedron.FourierMotzkin
public import PaperLib.Optimization.LatticeFree.Polyhedron
public import Mathlib.Data.Matrix.PEquiv
public import Mathlib.LinearAlgebra.Matrix.Echelon.Pivot

/-!
# Linear Images of Polyhedra, Corank Reduction, and Constrained Least-Squares Reductions

Section 2 of Marc Stromberg, *A Class of Algorithms for Quadratic Minimization*
(`arXiv:2302.09139v1`): half-space systems for linear images of convex polyhedra via permuted rank
factorization, back-substitution, echelon suspension, and corank-indexed Fourier–Motzkin
elimination, with Euclidean $L^2$-norm Cholesky reductions and benchmark polyhedra.

## Main declarations

- `rightCorank`, `leftCorank`, `rightCorank_eq_finrank_ker`, `leftCorank_eq_finrank_ker_transpose`,
  `image_mulVec_halfspacePolyhedron_of_isUnit`, `IsUnitEchelon`, `PLURankDecomp`,
  `exists_pluRankDecomp`, `pluRankDecomp`, `freeCols`, `freeColEquiv`, `backSubstitute`,
  `backSubstitute_free`, `backSubstitute_pivot`, `mulVec_backSubstitute`,
  `eq_backSubstitute_of_mulVec_eq`, `suspensionMatrix`, `det_suspensionMatrix`,
  `isUnit_suspensionMatrix`, `inv_suspensionMatrix_mulVec`,
  `image_suspensionMatrix_halfspacePolyhedron`, `CorankReducedRow`, `corankReducedMatrix`,
  `corankReducedRhs`, `mem_image_echelon_iff_corankReduced`, `image_echelon_eq_corankReduced`,
  `isUnit_transpose_mul_self_of_rank_eq`, `ImagePolyhedronRow`, `imagePolyhedronMatrix`,
  `imagePolyhedronRhs`, `mem_image_linear_iff_completeConstraints`,
  `image_linear_eq_completeConstraints`, `image_pluRankDecomp_eq_completeConstraints`.
- `norm_leastSquares_sub_sq_eq`, `isMinOn_leastSquares_iff`, `psd_quadratic_eq_half_norm_sub_sq`,
  `PosSemidef.exists_quadratic_eq_half_norm_sub_sq`, `norm_singularLeastSquares_sub_sq_eq`,
  `isMinOn_singularLeastSquares_iff`.
- `upperBoundPolyhedron4`, `isEmpty_corankReducedRow_rank2Witness`,
  `image_rank2Witness_upperBoundPolyhedron4`, `nonempty_corankReducedRow_rank3Witness`,
  `image_rank3Witness_upperBoundPolyhedron4_ne_univ`, `unitCube`, `isCompact_unitCube`,
  `isIrredundantHalfspaceRep_unitCube`, `unitSimplex`, `isCompact_unitSimplex`,
  `isIrredundantHalfspaceRep_unitSimplex`.

## Source correspondence

- Section 2, lines 389–392: `rightCorank`, `leftCorank`, `rightCorank_eq_finrank_ker`,
  `leftCorank_eq_finrank_ker_transpose`, `image_mulVec_halfspacePolyhedron_of_isUnit`,
  `IsUnitEchelon`, `PLURankDecomp`, `exists_pluRankDecomp`.
- `\label{eq:qm2p0}`–`\label{eq:qm2p2}`: `freeCols`, `freeColEquiv`, `backSubstitute`,
  `backSubstitute_free`, `backSubstitute_pivot`, `mulVec_backSubstitute`,
  `eq_backSubstitute_of_mulVec_eq`, `suspensionMatrix`, `mulVec_suspensionMatrix_pivot`,
  `mulVec_suspensionMatrix_free`, `det_suspensionMatrix`, `isUnit_suspensionMatrix`,
  `inv_suspensionMatrix_mulVec`, `image_suspensionMatrix_halfspacePolyhedron`.
- `\label{th:qm2p1}`, `\label{th:qm2p2}`: `CorankReducedRow`, `corankReducedMatrix`,
  `corankReducedRhs`, `corankReducedRhs_cast_of_le`, `isEmpty_corankReducedRow_of_activeCol_pos`,
  `isEmpty_corankReducedRow_of_activeCol_neg`, `image_echelon_eq_corankReduced`,
  `isUnit_transpose_mul_self_of_rank_eq`, `ImagePolyhedronRow`, `imagePolyhedronMatrix`,
  `imagePolyhedronRhs`, `image_linear_eq_completeConstraints`.
- `\label{eq:qm2p3}`–`\label{eq:qm2p10}`, Section 2.2: `norm_leastSquares_sub_sq_eq`,
  `isMinOn_leastSquares_iff`, `psd_quadratic_eq_half_norm_sub_sq`,
  `norm_singularLeastSquares_sub_sq_eq`, `isMinOn_singularLeastSquares_iff`,
  `upperBoundPolyhedron4`, `image_rank2Witness_upperBoundPolyhedron4`,
  `image_rank3Witness_upperBoundPolyhedron4_ne_univ`, `unitCube`, `unitSimplex`.
-/

public section

namespace Papers.arxiv_2302_09139

open Convex Matrix Set Filter Topology
open scoped Matrix InnerProductSpace ComplexOrder

private lemma dotProduct_mulVec_eq {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (u : Fin a → ℝ)
    (v : Fin b → ℝ) : u ⬝ᵥ (M *ᵥ v) = (Mᵀ *ᵥ u) ⬝ᵥ v := by
  rw [dotProduct_mulVec, ← mulVec_transpose]
private lemma mulVec_dotProduct_eq {a b : ℕ} (M : Matrix (Fin a) (Fin b) ℝ) (v : Fin b → ℝ)
    (u : Fin a → ℝ) : (M *ᵥ v) ⬝ᵥ u = v ⬝ᵥ (Mᵀ *ᵥ u) := by
  rw [dotProduct_comm, dotProduct_mulVec_eq, dotProduct_comm]

section CoranksAndInvertibleImage
variable {n m : ℕ} (Λ : Matrix (Fin n) (Fin m) ℝ)
/-- Right corank $\rho_m(\Lambda) = m - \mathrm{rank}(\Lambda)$ of an $n \times m$ real matrix. -/
noncomputable def rightCorank : ℕ := m - Λ.rank
lemma rightCorank_def : rightCorank Λ = m - Λ.rank := by rfl
/-- Left corank $\rho_n(\Lambda) = n - \mathrm{rank}(\Lambda)$ of an $n \times m$ real matrix. -/
noncomputable def leftCorank : ℕ := n - Λ.rank
lemma leftCorank_def : leftCorank Λ = n - Λ.rank := by rfl
/-- The right corank of $\Lambda$ equals the dimension of its nullspace $\ker(\Lambda)$. -/
theorem rightCorank_eq_finrank_ker :
    rightCorank Λ = Module.finrank ℝ (LinearMap.ker Λ.mulVecLin) := by
  have hsum := LinearMap.finrank_range_add_finrank_ker Λ.mulVecLin
  change Λ.rank + Module.finrank ℝ (LinearMap.ker Λ.mulVecLin) =
    Module.finrank ℝ (Fin m → ℝ) at hsum
  rw [Module.finrank_pi, Fintype.card_fin] at hsum; rw [rightCorank_def]; omega
/-- The left corank of $\Lambda$ equals the dimension of $\ker(\Lambda^{\mathsf{T}})$. -/
theorem leftCorank_eq_finrank_ker_transpose :
    leftCorank Λ = Module.finrank ℝ (LinearMap.ker Λᵀ.mulVecLin) := by
  rw [leftCorank_def, ← rank_transpose Λ, ← rightCorank_def, rightCorank_eq_finrank_ker]
end CoranksAndInvertibleImage
section InvertibleImage
/-- Invertible linear image of $\{x \mid B x \le c\}$ equals $\{y \mid B \Lambda^{-1} y \le c\}$. -/
theorem image_mulVec_halfspacePolyhedron_of_isUnit {k : Type*} {n : ℕ}
    (B : Matrix k (Fin n) ℝ) (c : k → ℝ) {Λ : Matrix (Fin n) (Fin n) ℝ} (hΛ : IsUnit Λ) :
    (fun x : Fin n → ℝ ↦ Λ *ᵥ x) '' B.halfspacePolyhedron c = (B * Λ⁻¹).halfspacePolyhedron c := by
  have hdet : IsUnit Λ.det := (isUnit_iff_isUnit_det Λ).mp hΛ
  ext y; simp only [Set.mem_image, mem_halfspacePolyhedron_iff]
  refine ⟨?_, fun hy ↦ ⟨Λ⁻¹ *ᵥ y, by rwa [mulVec_mulVec],
    by rw [mulVec_mulVec, mul_nonsing_inv _ hdet, one_mulVec]⟩⟩
  rintro ⟨x, hx, rfl⟩
  simpa only [mulVec_mulVec, Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one] using hx
end InvertibleImage
section UnitEchelon
variable {r m : ℕ} {U : Matrix (Fin r) (Fin m) ℝ} {γ : Fin r → Fin m}
/-- Unit-pivot row echelon form: strictly increasing $\gamma$, $U_{i,\gamma(i)} = 1$, and zeros
strictly left of $\gamma(i)$. -/
@[expose] def IsUnitEchelon (U : Matrix (Fin r) (Fin m) ℝ) (γ : Fin r → Fin m) : Prop :=
  StrictMono γ ∧ (∀ i, U i (γ i) = 1) ∧ ∀ i j, j < γ i → U i j = 0
lemma isUnitEchelon_def (U : Matrix (Fin r) (Fin m) ℝ) (γ : Fin r → Fin m) :
    IsUnitEchelon U γ = (StrictMono γ ∧ (∀ i, U i (γ i) = 1) ∧ ∀ i j, j < γ i → U i j = 0) := rfl
lemma isUnitEchelon_iff :
    IsUnitEchelon U γ ↔ StrictMono γ ∧ (∀ i, U i (γ i) = 1) ∧ ∀ i j, j < γ i → U i j = 0 := Iff.rfl
/-- Each $\gamma(i)$ is the leading nonzero entry of row $i$ of $U$. -/
theorem IsUnitEchelon.isLeadingEntry (hU : IsUnitEchelon U γ) (i : Fin r) :
    U.IsLeadingEntry i (γ i) := ⟨fun j hj ↦ hU.2.2 i j hj, by rw [hU.2.1 i]; exact one_ne_zero⟩
/-- Every `IsUnitEchelon U γ` matrix is pivoted by `fun i ↦ (γ i : WithTop (Fin m))`. -/
theorem IsUnitEchelon.isPivotedBy (hU : IsUnitEchelon U γ) :
    U.IsPivotedBy (fun i ↦ (γ i : WithTop (Fin m))) :=
  isPivotedBy_iff'.mpr ⟨fun _ _ h ↦ WithTop.coe_le_coe.mpr (hU.1.monotone h),
    fun _ _ _ _ h ↦ WithTop.coe_lt_coe.mpr (hU.1 h), fun i ↦ Or.inr ⟨γ i, rfl, hU.isLeadingEntry i⟩⟩
/-- Every unit-pivot echelon matrix satisfies `Matrix.IsRowEchelon`. -/
theorem IsUnitEchelon.isRowEchelon (hU : IsUnitEchelon U γ) : U.IsRowEchelon :=
  hU.isPivotedBy.isRowEchelon
/-- Every $r \times m$ unit-pivot echelon matrix has full row rank $r$. -/
theorem IsUnitEchelon.rank_eq (hU : IsUnitEchelon U γ) : U.rank = r := by
  rw [hU.isPivotedBy.rank_eq]; simp
/-- The linear map $x \mapsto U x$ of a unit-pivot echelon matrix is surjective. -/
theorem IsUnitEchelon.surjective_mulVecLin (hU : IsUnitEchelon U γ) :
    Function.Surjective U.mulVecLin := by
  rw [← LinearMap.range_eq_top]; apply Submodule.eq_top_of_finrank_eq
  change U.rank = Module.finrank ℝ (Fin r → ℝ); rw [hU.rank_eq, Module.finrank_pi, Fintype.card_fin]
end UnitEchelon
section PLU
/-- Permuted truncated-lower-triangular / unit-echelon rank decomposition
$\Lambda = P^{\mathsf{T}} L U$. -/
@[ext] structure PLURankDecomp {n m : ℕ} (Λ : Matrix (Fin n) (Fin m) ℝ) (r : ℕ) where
  /-- Row permutation $\sigma \in S_n$ defining $P = P_\sigma$. -/
  perm : Equiv.Perm (Fin n)
  /-- Truncated $n \times r$ lower-triangular factor $L$ of full column rank $r$. -/
  lower : Matrix (Fin n) (Fin r) ℝ
  /-- Row-echelon $r \times m$ factor $U$ with unit leading entries. -/
  upper : Matrix (Fin r) (Fin m) ℝ
  /-- Strictly increasing pivot-column map $\gamma$ of $U$. -/
  pivots : Fin r → Fin m
  /-- Above-diagonal entries of $L$ vanish ($L_{ij} = 0$ for $i < j$). -/
  lower_eq_zero : ∀ (i : Fin n) (j : Fin r), i.val < j.val → lower i j = 0
  /-- $L$ has full column rank $r$. -/
  rank_lower : lower.rank = r
  /-- $U$ is in unit-pivot row echelon form with pivot columns `pivots`. -/
  isUnitEchelon_upper : IsUnitEchelon upper pivots
  /-- Exact factorization $\Lambda = P^{\mathsf{T}} L U$. -/
  eq_perm_transpose_mul_lower_mul_upper :
    Λ = (perm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℝ)ᵀ * lower * upper
private lemma perm_toMatrix_mul_transpose {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℝ) *
      (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℝ)ᵀ = 1 := by
  rw [← PEquiv.toMatrix_symm, ← Equiv.toPEquiv_symm, ← PEquiv.toMatrix_trans,
    ← Equiv.toPEquiv_trans, Equiv.self_trans_symm, Equiv.toPEquiv_refl, PEquiv.toMatrix_refl]
private lemma perm_transpose_mul_toMatrix {n : ℕ} (σ : Equiv.Perm (Fin n)) :
    (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℝ)ᵀ *
      (σ.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℝ) = 1 := by
  simpa [← PEquiv.toMatrix_symm, ← Equiv.toPEquiv_symm] using perm_toMatrix_mul_transpose σ.symm
private lemma rank_eq_iff_ker_eq_bot {n r : ℕ} (L : Matrix (Fin n) (Fin r) ℝ) :
    L.rank = r ↔ LinearMap.ker L.mulVecLin = ⊥ := by
  have hsum := LinearMap.finrank_range_add_finrank_ker L.mulVecLin
  change L.rank + Module.finrank ℝ (LinearMap.ker L.mulVecLin) =
    Module.finrank ℝ (Fin r → ℝ) at hsum
  rw [Module.finrank_pi, Fintype.card_fin] at hsum; rw [← Submodule.finrank_eq_zero]; omega
/-- Any `PLURankDecomp Λ r` forces $r = \mathrm{rank}(\Lambda)$. -/
theorem PLURankDecomp.rank_eq {n m r : ℕ} {Λ : Matrix (Fin n) (Fin m) ℝ}
    (d : PLURankDecomp Λ r) : Λ.rank = r := by
  let P : Matrix (Fin n) (Fin n) ℝ := d.perm.toPEquiv.toMatrix
  have hPt_det : Pᵀ.det ≠ 0 := isUnit_iff_ne_zero.mp
    ((isUnit_iff_isUnit_det Pᵀ).mp (IsUnit.of_mul_eq_one P (perm_transpose_mul_toMatrix d.perm)))
  have hPt_rank : Pᵀ.rank = n := by rw [rank_of_det_ne_zero hPt_det, Fintype.card_fin]
  rw [d.eq_perm_transpose_mul_lower_mul_upper, Matrix.mul_assoc,
    Optimization.LatticeFree.rank_mul_eq_right_of_full_col_rank _ hPt_rank,
    Optimization.LatticeFree.rank_mul_eq_right_of_full_col_rank _ d.rank_lower,
    d.isUnitEchelon_upper.rank_eq]
private def liftPerm0 {n' : ℕ} (σ' : Equiv.Perm (Fin n')) : Equiv.Perm (Fin (n' + 1)) :=
  ⟨Fin.cases 0 fun i ↦ (σ' i).succ, Fin.cases 0 fun i ↦ (σ'.symm i).succ,
    Fin.cases rfl fun i ↦ by simp, Fin.cases rfl fun i ↦ by simp⟩
private lemma rank_of_lower_diag_ne_zero {n r : ℕ} (hrn : r ≤ n) (L : Matrix (Fin n) (Fin r) ℝ)
    (hzero : ∀ (i : Fin n) (j : Fin r), i.val < j.val → L i j = 0)
    (hdiag : ∀ j : Fin r, L (Fin.castLE hrn j) j ≠ 0) : L.rank = r := by
  let L₀ : Matrix (Fin r) (Fin r) ℝ := L.submatrix (Fin.castLE hrn) id
  have hdet : L₀.det ≠ 0 := by
    rw [det_of_isLowerTriangular L₀ fun i j hij ↦ hzero (Fin.castLE hrn i) j hij]
    exact Finset.prod_ne_zero_iff.mpr fun j _ ↦ hdiag j
  refine (rank_eq_iff_ker_eq_bot L).mpr ((Submodule.eq_bot_iff _).mpr fun v hv ↦
    eq_zero_of_mulVec_eq_zero hdet <| funext fun j ↦ ?_)
  simpa [L₀, mulVec, dotProduct] using congrFun (LinearMap.mem_ker.mp hv) (Fin.castLE hrn j)
private theorem pluAux : ∀ (n : ℕ) {m : ℕ} (Λ : Matrix (Fin n) (Fin m) ℝ),
    ∃ (r : ℕ) (d : PLURankDecomp Λ r) (hrn : r ≤ n),
      ∀ j : Fin r, d.lower (Fin.castLE hrn j) j ≠ 0 := by
  intro n; induction n with
  | zero => exact fun _ ↦ ⟨0, ⟨Equiv.refl _, 0, 0, Fin.elim0, fun i ↦ i.elim0, by simp,
      ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩, by ext i; exact i.elim0⟩,
      le_rfl, fun j ↦ j.elim0⟩
  | succ n' ih =>
      intro m Λ; classical
      by_cases hΛ0 : Λ = 0
      · exact ⟨0, ⟨Equiv.refl _, 0, 0, Fin.elim0, fun _ j ↦ j.elim0, by simp,
          ⟨fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩, by simp [hΛ0]⟩,
          Nat.zero_le _, fun j ↦ j.elim0⟩
      · let S := Finset.univ.filter fun j : Fin m ↦ ∃ i : Fin (n' + 1), Λ i j ≠ 0
        have hSne : S.Nonempty := by
          by_contra hno; rw [Finset.not_nonempty_iff_eq_empty] at hno; apply hΛ0; ext i j
          by_contra hij
          exact Finset.notMem_empty j (hno ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨i, hij⟩⟩)
        let c₀ : Fin m := S.min' hSne
        have hc₀_ex : ∃ i : Fin (n' + 1), Λ i c₀ ≠ 0 := (Finset.mem_filter.mp (S.min'_mem hSne)).2
        have hc₀_zero (i : Fin (n' + 1)) (j : Fin m) (hj : j < c₀) : Λ i j = 0 := by
          by_contra hne
          exact not_le_of_gt hj (S.min'_le j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, ⟨i, hne⟩⟩))
        let τ : Equiv.Perm (Fin (n' + 1)) := Equiv.swap 0 hc₀_ex.choose
        let Λ₁ : Matrix (Fin (n' + 1)) (Fin m) ℝ := Λ.submatrix τ id
        let p₀ : ℝ := Λ₁ 0 c₀
        have hp₀ : p₀ ≠ 0 := by simpa [p₀, Λ₁, τ] using hc₀_ex.choose_spec
        let u₀ : Fin m → ℝ := p₀⁻¹ • Λ₁ 0
        have hu₀_c₀ : u₀ c₀ = 1 := by simp [u₀, p₀, inv_mul_cancel₀ hp₀]
        have hu₀_lt (j : Fin m) (hj : j < c₀) : u₀ j = 0 := by simp [u₀, Λ₁, hc₀_zero (τ 0) j hj]
        let Λ' : Matrix (Fin n') (Fin m) ℝ :=
          Matrix.of fun i j ↦ Λ₁ i.succ j - Λ₁ i.succ c₀ * u₀ j
        have hΛ'_le (i : Fin n') (j : Fin m) (hj : j ≤ c₀) : Λ' i j = 0 := by
          rcases lt_or_eq_of_le hj with hlt | rfl
          · simp [Λ', Λ₁, hc₀_zero (τ i.succ) j hlt, hu₀_lt j hlt]
          · simp [Λ', hu₀_c₀]
        obtain ⟨r', d', hr'n, hdiag'⟩ := ih Λ'
        have hsub' : Λ'.submatrix d'.perm id = d'.lower * d'.upper := by
          let P' : Matrix (Fin n') (Fin n') ℝ := d'.perm.toPEquiv.toMatrix
          rw [← PEquiv.toMatrix_toPEquiv_mul]
          exact (congrArg (P' * ·) d'.eq_perm_transpose_mul_lower_mul_upper).trans
            (by simp only [P', ← Matrix.mul_assoc, perm_toMatrix_mul_transpose, Matrix.one_mul])
        have hc₀_lt_γ' (k : Fin r') : c₀ < d'.pivots k := by
          by_contra hle; push Not at hle
          have hmul0 : d'.lower.mulVecLin (fun b : Fin r' ↦ d'.upper b (d'.pivots k)) = 0 := by
            ext i; simpa [mulVec, dotProduct, Matrix.mul_apply, hΛ'_le (d'.perm i) _ hle] using
              (congrFun (congrFun hsub' i) (d'.pivots k)).symm
          have hv0 :=
            (Submodule.eq_bot_iff _).mp ((rank_eq_iff_ker_eq_bot _).mp d'.rank_lower) _ hmul0
          exact one_ne_zero (d'.isUnitEchelon_upper.2.1 k ▸ congrFun hv0 k)
        let σ : Equiv.Perm (Fin (n' + 1)) := (liftPerm0 d'.perm).trans τ
        let L : Matrix (Fin (n' + 1)) (Fin (r' + 1)) ℝ := Matrix.of fun a b ↦
          Fin.cases (Fin.cases p₀ (fun _ ↦ 0) b)
            (fun i ↦ Fin.cases (Λ₁ (d'.perm i).succ c₀) (fun k ↦ d'.lower i k) b) a
        let U : Matrix (Fin (r' + 1)) (Fin m) ℝ := Matrix.of (Fin.cons u₀ fun k ↦ d'.upper k)
        have hL_zero : ∀ (a : Fin (n' + 1)) (b : Fin (r' + 1)), a.val < b.val → L a b = 0 :=
          Fin.cases (Fin.cases (fun h ↦ absurd h (lt_irrefl 0)) fun _ _ ↦ rfl) fun i ↦
            Fin.cases (fun h ↦ absurd h (Nat.not_lt_zero _)) fun k hlt ↦
              d'.lower_eq_zero i k (Nat.lt_of_succ_lt_succ hlt)
        have hL_diag : ∀ b : Fin (r' + 1), L (Fin.castLE (Nat.succ_le_succ hr'n) b) b ≠ 0 :=
          Fin.cases (by simpa [L] using hp₀) fun k ↦ by
            rw [show Fin.castLE (Nat.succ_le_succ hr'n) k.succ = (Fin.castLE hr'n k).succ from
              Fin.ext rfl]; simpa [L] using hdiag' k
        have hγ_strict : StrictMono (Fin.cons c₀ d'.pivots) := by
          intro a b; refine Fin.cases (Fin.cases (fun h ↦ absurd h (lt_irrefl 0))
            (fun k _ ↦ hc₀_lt_γ' k) b) (fun k₁ ↦ Fin.cases (fun h ↦ absurd h (Nat.not_lt_zero _))
              (fun k₂ hlt ↦ d'.isUnitEchelon_upper.1 (Fin.succ_lt_succ_iff.mp hlt)) b) a
        have hU_ech : IsUnitEchelon U (Fin.cons c₀ d'.pivots) :=
          ⟨hγ_strict, Fin.cases hu₀_c₀ fun k ↦ d'.isUnitEchelon_upper.2.1 k,
            Fin.cases (fun j hj ↦ hu₀_lt j hj) fun k j hj ↦ d'.isUnitEchelon_upper.2.2 k j hj⟩
        have hsub : Λ.submatrix σ id = L * U := by
          ext a j; rw [Matrix.mul_apply, Fin.sum_univ_succ]
          refine Fin.cases (by simp [σ, liftPerm0, L, U, u₀, mul_inv_cancel_left₀ hp₀, Λ₁])
            (fun i ↦ ?_) a
          have hLU' : ∑ k : Fin r', d'.lower i k * d'.upper k j = Λ' (d'.perm i) j := by
            simpa [Matrix.mul_apply] using (congrFun (congrFun hsub' i) j).symm
          simp [σ, liftPerm0, L, U, Λ₁, hLU', Λ']
        let Pσ : Matrix (Fin (n' + 1)) (Fin (n' + 1)) ℝ := σ.toPEquiv.toMatrix
        have hfac : Λ = Pσᵀ * L * U := by
          rw [← PEquiv.toMatrix_toPEquiv_mul] at hsub
          rw [← Matrix.one_mul Λ, ← perm_transpose_mul_toMatrix σ, Matrix.mul_assoc, hsub,
            Matrix.mul_assoc]
        exact ⟨r' + 1, ⟨σ, L, U, Fin.cons c₀ d'.pivots, hL_zero,
          rank_of_lower_diag_ne_zero (Nat.succ_le_succ hr'n) L hL_zero hL_diag, hU_ech, hfac⟩,
          Nat.succ_le_succ hr'n, hL_diag⟩
/-- Every real $n \times m$ matrix $\Lambda$ admits a `PLURankDecomp Λ Λ.rank` factorization. -/
theorem exists_pluRankDecomp {n m : ℕ} (Λ : Matrix (Fin n) (Fin m) ℝ) :
    Nonempty (PLURankDecomp Λ Λ.rank) := by obtain ⟨_, d, _, _⟩ := pluAux n Λ; exact ⟨d.rank_eq ▸ d⟩
/-- Canonical chosen `PLURankDecomp Λ Λ.rank` for an arbitrary real matrix $\Lambda$. -/
noncomputable def pluRankDecomp {n m : ℕ} (Λ : Matrix (Fin n) (Fin m) ℝ) :
    PLURankDecomp Λ Λ.rank := (exists_pluRankDecomp Λ).some
end PLU

section BackSubstitutionAndSuspension
variable {r m : ℕ} {U : Matrix (Fin r) (Fin m) ℝ} {γ : Fin r → Fin m}
/-- Complement `Finset.univ \ Finset.univ.image γ` of the pivot columns in `Fin m`. -/
@[expose] def freeCols (γ : Fin r → Fin m) : Finset (Fin m) := Finset.univ \ Finset.univ.image γ
lemma freeCols_def (γ : Fin r → Fin m) : freeCols γ = Finset.univ \ Finset.univ.image γ := rfl
@[simp, grind =] lemma mem_freeCols_iff {j : Fin m} : j ∈ freeCols γ ↔ j ∉ Set.range γ := by
  simp [freeCols_def]
/-- For strictly increasing $\gamma$, `#(freeCols γ) = m - r`. -/
theorem card_freeCols (hγ : StrictMono γ) : (freeCols γ).card = m - r := by
  rw [freeCols_def, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, Finset.card_image_of_injective _ hγ.injective, Finset.card_univ,
    Fintype.card_fin]
/-- Canonical order-preserving equivalence between `Fin (m - r)` and non-pivot columns. -/
@[expose] def freeColEquiv (hγ : StrictMono γ) : Fin (m - r) ≃ {j : Fin m // j ∉ Set.range γ} :=
  ((freeCols γ).orderIsoOfFin (card_freeCols hγ)).toEquiv.trans
    (Equiv.subtypeEquivRight fun _ ↦ mem_freeCols_iff)
/-- The canonical free-column enumeration `k ↦ (freeColEquiv hγ k).1` is strictly increasing. -/
theorem strictMono_freeColEquiv (hγ : StrictMono γ) :
    StrictMono fun k : Fin (m - r) ↦ (freeColEquiv hγ k).1 :=
  fun _ _ hlt ↦ ((freeCols γ).orderIsoOfFin (card_freeCols hγ)).strictMono hlt
/-- Recursive back-substitution computing $x \in \mathbb{R}^m$ from $y \in \mathbb{R}^r$ and
`xFree : Fin (m - r) → ℝ` via $x_{\gamma(i)} = y_i - \sum_{k > \gamma(i)} U_{ik} x_k$. -/
@[expose] noncomputable def backSubstitute (U : Matrix (Fin r) (Fin m) ℝ) (γ : Fin r → Fin m)
    (y : Fin r → ℝ) (xFree : Fin (m - r) → ℝ) (j : Fin m) : ℝ :=
  if hγ : StrictMono γ then
    if hj : ∃ i : Fin r, γ i = j then
      y hj.choose - ∑ k : {k : Fin m // j < k}, U hj.choose k.1 * backSubstitute U γ y xFree k.1
    else xFree ((freeColEquiv hγ).symm ⟨j, by simpa [Set.mem_range] using hj⟩)
  else 0
termination_by m - j.val
decreasing_by have := k.1.isLt; have := k.2; omega
/-- On any non-pivot column $j \notin \mathrm{range}(\gamma)$, `backSubstitute` reads `xFree`. -/
theorem backSubstitute_free (hU : IsUnitEchelon U γ) (y : Fin r → ℝ) (xFree : Fin (m - r) → ℝ)
    {j : Fin m} (hj : j ∉ Set.range γ) :
    backSubstitute U γ y xFree j = xFree ((freeColEquiv hU.1).symm ⟨j, hj⟩) := by
  have hj' : ¬ ∃ i : Fin r, γ i = j := by simpa [Set.mem_range] using hj
  rw [backSubstitute]; simp [hU.1, hj']
@[simp, grind =] lemma backSubstitute_freeColEquiv (hU : IsUnitEchelon U γ) (y : Fin r → ℝ)
    (xFree : Fin (m - r) → ℝ) (k : Fin (m - r)) :
    backSubstitute U γ y xFree (freeColEquiv hU.1 k).1 = xFree k := by
  rw [backSubstitute_free hU y xFree (freeColEquiv hU.1 k).2]; simp
/-- On each pivot column $\gamma(i)$, $x_{\gamma(i)} = y_i - \sum_{k > \gamma(i)} U_{ik} x_k$. -/
theorem backSubstitute_pivot (hU : IsUnitEchelon U γ) (y : Fin r → ℝ) (xFree : Fin (m - r) → ℝ)
    (i : Fin r) : backSubstitute U γ y xFree (γ i) =
      y i - ∑ k with γ i < k, U i k * backSubstitute U γ y xFree k := by
  have hmem : ∃ i' : Fin r, γ i' = γ i := ⟨i, rfl⟩
  conv_lhs => rw [backSubstitute]
  simp only [hU.1, ↓reduceDIte, hmem, hU.1.injective hmem.choose_spec]; congr 1
  exact (Finset.sum_subtype (Finset.univ.filter fun k : Fin m ↦ γ i < k)
    (fun _ ↦ by simp) (fun k ↦ U i k * backSubstitute U γ y xFree k)).symm
private lemma mulVec_unitEchelon_row_split (hU : IsUnitEchelon U γ) (x : Fin m → ℝ) (i : Fin r) :
    (U *ᵥ x) i = x (γ i) + ∑ k with γ i < k, U i k * x k := by
  have hsplit := (Finset.sum_filter_add_sum_filter_not Finset.univ (fun k : Fin m ↦ γ i < k)
    fun k ↦ U i k * x k).symm
  have hle : (∑ k with ¬ γ i < k, U i k * x k) = x (γ i) := by
    rw [Finset.sum_eq_single (γ i), hU.2.1 i, one_mul]
    · exact fun k hk hne ↦ by
        rw [hU.2.2 i k (lt_of_le_of_ne (not_lt.mp (Finset.mem_filter.mp hk).2) hne), zero_mul]
    · exact fun hnot ↦ False.elim (hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_irrefl _⟩))
  simpa only [mulVec, dotProduct, add_comm] using hsplit.trans (congrArg _ hle)
/-- For any unit-pivot echelon matrix $U$, `backSubstitute U γ y xFree` solves $U x = y$. -/
@[simp, grind =] theorem mulVec_backSubstitute (hU : IsUnitEchelon U γ) (y : Fin r → ℝ)
    (xFree : Fin (m - r) → ℝ) : U *ᵥ backSubstitute U γ y xFree = y := by
  ext i; rw [mulVec_unitEchelon_row_split hU _ i, backSubstitute_pivot hU y xFree i, sub_add_cancel]
/-- Every solution $x$ of $U x = y$ equals `backSubstitute U γ y` on its free coordinates. -/
theorem eq_backSubstitute_of_mulVec_eq (hU : IsUnitEchelon U γ) {x : Fin m → ℝ} {y : Fin r → ℝ}
    (hx : U *ᵥ x = y) : x = backSubstitute U γ y (fun k ↦ x (freeColEquiv hU.1 k)) := by
  let x' := backSubstitute U γ y (fun k ↦ x (freeColEquiv hU.1 k))
  have key : ∀ d : ℕ, ∀ j : Fin m, m - j.val ≤ d → x j = x' j := fun d ↦ by
    induction d with
    | zero => intro j hd; omega
    | succ d ih =>
        intro j hd; by_cases hj : j ∈ Set.range γ
        · rcases hj with ⟨i, rfl⟩
          have hrow : x (γ i) + ∑ k with γ i < k, U i k * x k = y i := by
            rw [← mulVec_unitEchelon_row_split hU x i, hx]
          have hsum_eq : (∑ k with γ i < k, U i k * x k) = ∑ k with γ i < k, U i k * x' k :=
            Finset.sum_congr rfl fun k hk ↦ by
              have hlt : (γ i).val < k.val := (Finset.mem_filter.mp hk).2; rw [ih k (by omega)]
          rw [show x' (γ i) = y i - ∑ k with γ i < k, U i k * x' k from
            backSubstitute_pivot hU y _ i, ← hsum_eq]; linarith
        · simp [x', backSubstitute_free hU y _ hj]
  ext j; exact key (m - j.val) j le_rfl
/-- Suspension matrix $\tilde{U}$ placing row $k$ of $U$ at $\gamma(k)$ and $\delta_{ij}$ on free
rows. -/
@[expose] def suspensionMatrix (U : Matrix (Fin r) (Fin m) ℝ) (γ : Fin r → Fin m) :
    Matrix (Fin m) (Fin m) ℝ := Matrix.of fun i j ↦
  if ∃ k : Fin r, γ k = i then ∑ k : Fin r, (if γ k = i then U k j else 0)
  else if i = j then 1 else 0
lemma suspensionMatrix_def (U : Matrix (Fin r) (Fin m) ℝ) (γ : Fin r → Fin m) :
    suspensionMatrix U γ = Matrix.of fun i j ↦
      if ∃ k : Fin r, γ k = i then ∑ k : Fin r, (if γ k = i then U k j else 0)
      else if i = j then 1 else 0 := rfl
lemma suspensionMatrix_pivot_apply (U : Matrix (Fin r) (Fin m) ℝ) (hγ : StrictMono γ) (k : Fin r)
    (j : Fin m) : suspensionMatrix U γ (γ k) j = U k j := by
  have hmem : ∃ k' : Fin r, γ k' = γ k := ⟨k, rfl⟩
  simp only [suspensionMatrix_def, of_apply, hmem, ↓reduceIte]
  rw [Finset.sum_eq_single k
    (fun _ _ hne ↦ ite_eq_right_iff.mpr fun h ↦ absurd (hγ.injective h) hne)
    fun hk ↦ False.elim (hk (Finset.mem_univ k))]; simp
@[simp, grind =] lemma suspensionMatrix_free_apply (U : Matrix (Fin r) (Fin m) ℝ) {i : Fin m}
    (hi : i ∉ Set.range γ) (j : Fin m) : suspensionMatrix U γ i j = if i = j then 1 else 0 := by
  have hi' : ¬ ∃ k : Fin r, γ k = i := by simpa [Set.mem_range] using hi
  simp [suspensionMatrix_def, hi']
/-- At each pivot index $\gamma(k)$, $(\tilde{U} x)_{\gamma(k)} = (U x)_k$. -/
theorem mulVec_suspensionMatrix_pivot (hU : IsUnitEchelon U γ) (x : Fin m → ℝ) (k : Fin r) :
    (suspensionMatrix U γ *ᵥ x) (γ k) = (U *ᵥ x) k := by
  simp [mulVec, dotProduct, suspensionMatrix_pivot_apply U hU.1 k]
/-- At each free index $i \notin \mathrm{range}(\gamma)$, $(\tilde{U} x)_i = x_i$. -/
@[simp, grind =] theorem mulVec_suspensionMatrix_free (U : Matrix (Fin r) (Fin m) ℝ) {i : Fin m}
    (hi : i ∉ Set.range γ) (x : Fin m → ℝ) : (suspensionMatrix U γ *ᵥ x) i = x i := by
  simp [mulVec, dotProduct, suspensionMatrix_free_apply U hi]
private lemma suspensionMatrix_diag (hU : IsUnitEchelon U γ) (i : Fin m) :
    suspensionMatrix U γ i i = 1 := by
  by_cases hi : i ∈ Set.range γ
  · rcases hi with ⟨k, rfl⟩; rw [suspensionMatrix_pivot_apply U hU.1 k (γ k), hU.2.1 k]
  · simp [suspensionMatrix_free_apply U hi]
private lemma isUpperTriangular_suspensionMatrix (hU : IsUnitEchelon U γ) :
    (suspensionMatrix U γ).IsUpperTriangular := fun i j hji ↦ by
  by_cases hi : i ∈ Set.range γ
  · rcases hi with ⟨k, rfl⟩; rw [suspensionMatrix_pivot_apply U hU.1 k j]; exact hU.2.2 k j hji
  · rw [suspensionMatrix_free_apply U hi j, ite_eq_right_iff]; exact fun hij ↦ absurd hij hji.ne'
/-- The suspension matrix $\tilde{U}$ of a unit-pivot echelon matrix has determinant $1$. -/
@[simp, grind =] theorem det_suspensionMatrix (hU : IsUnitEchelon U γ) :
    (suspensionMatrix U γ).det = 1 := by
  rw [det_of_isUpperTriangular (isUpperTriangular_suspensionMatrix hU)]
  exact Finset.prod_eq_one fun i _ ↦ suspensionMatrix_diag hU i
/-- The suspension matrix $\tilde{U}$ of a unit-pivot echelon matrix is invertible (`IsUnit`). -/
theorem isUnit_suspensionMatrix (hU : IsUnitEchelon U γ) : IsUnit (suspensionMatrix U γ) := by
  rw [isUnit_iff_isUnit_det, det_suspensionMatrix hU]; exact isUnit_one
/-- Applying $\tilde{U}^{-1}$ performs back-substitution from pivot and free coordinates. -/
theorem inv_suspensionMatrix_mulVec (hU : IsUnitEchelon U γ) (xTilde : Fin m → ℝ) :
    (suspensionMatrix U γ)⁻¹ *ᵥ xTilde =
      backSubstitute U γ (fun k ↦ xTilde (γ k)) (fun l ↦ xTilde (freeColEquiv hU.1 l).1) := by
  let x := backSubstitute U γ (fun k ↦ xTilde (γ k)) (fun l ↦ xTilde (freeColEquiv hU.1 l).1)
  have hx : suspensionMatrix U γ *ᵥ x = xTilde := by
    ext i; by_cases hi : i ∈ Set.range γ
    · rcases hi with ⟨k, rfl⟩; rw [mulVec_suspensionMatrix_pivot hU x k, mulVec_backSubstitute hU]
    · rw [mulVec_suspensionMatrix_free U hi x]; dsimp only [x]; rw [backSubstitute_free hU _ _ hi]
      simp
  have hdet : IsUnit (suspensionMatrix U γ).det := by rw [det_suspensionMatrix hU]; exact isUnit_one
  calc (suspensionMatrix U γ)⁻¹ *ᵥ xTilde
      = (suspensionMatrix U γ)⁻¹ *ᵥ (suspensionMatrix U γ *ᵥ x) := by rw [hx]
    _ = x := by rw [mulVec_mulVec, nonsing_inv_mul _ hdet, one_mulVec]
/-- Transformed half-space system for $\tilde{U}(\mathcal{P})$. -/
theorem image_suspensionMatrix_halfspacePolyhedron {k : Type*} (hU : IsUnitEchelon U γ)
    (B : Matrix k (Fin m) ℝ) (c : k → ℝ) :
    (fun x : Fin m → ℝ ↦ suspensionMatrix U γ *ᵥ x) '' B.halfspacePolyhedron c =
      (B * (suspensionMatrix U γ)⁻¹).halfspacePolyhedron c :=
  image_mulVec_halfspacePolyhedron_of_isUnit B c (isUnit_suspensionMatrix hU)
end BackSubstitutionAndSuspension

section CorankReducedConstraints
variable {k : Type*} {r m : ℕ}
/-- Totalized free-column index map `Fin (m - r) → Fin m` agreeing with `freeColEquiv`. -/
@[expose] noncomputable def freeColIndex (γ : Fin r → Fin m) (l : Fin (m - r)) : Fin m := by
  classical exact if hγ : StrictMono γ then (freeColEquiv hγ l).1
    else ⟨l.val, Nat.lt_of_lt_of_le l.isLt (Nat.sub_le m r)⟩
@[simp, grind =] lemma freeColIndex_of_strictMono {γ : Fin r → Fin m} (hγ : StrictMono γ)
    (l : Fin (m - r)) : freeColIndex γ l = (freeColEquiv hγ l).1 := by
  classical simp [freeColIndex, hγ]
private lemma fourierMotzkinElimRow_eq_of_eq_zero {d : ℕ} (hd : d = 0) (B₁ : Matrix k (Fin d) ℝ) :
    FourierMotzkinElimRow d B₁ = k := by cases hd; rfl
private lemma fourierMotzkinElimRhs_cast_of_eq_zero {d : ℕ} (hd : d = 0) (B₁ : Matrix k (Fin d) ℝ)
    (c : k → ℝ) (i : k) : fourierMotzkinElimRhs d B₁ c
      (cast (fourierMotzkinElimRow_eq_of_eq_zero hd B₁).symm i) = c i := by cases hd; rfl
section
variable (B : Matrix k (Fin m) ℝ) (U : Matrix (Fin r) (Fin m) ℝ) (γ : Fin r → Fin m)
/-- Row index type of the corank-reduced system $B'' y \le c'$ after $m - r$ FME steps. -/
abbrev CorankReducedRow : Type _ :=
  FourierMotzkinElimRow (m - r) ((B * (suspensionMatrix U γ)⁻¹).submatrix id (freeColIndex γ))
/-- Corank-reduced constraint matrix $B''$ on $\mathbb{R}^r$. -/
@[expose] noncomputable def corankReducedMatrix : Matrix (CorankReducedRow B U γ) (Fin r) ℝ :=
  fourierMotzkinElimMatrix (m - r) ((B * (suspensionMatrix U γ)⁻¹).submatrix id (freeColIndex γ))
    ((B * (suspensionMatrix U γ)⁻¹).submatrix id γ)
lemma corankReducedMatrix_def : corankReducedMatrix B U γ = fourierMotzkinElimMatrix (m - r)
    ((B * (suspensionMatrix U γ)⁻¹).submatrix id (freeColIndex γ))
    ((B * (suspensionMatrix U γ)⁻¹).submatrix id γ) := rfl
/-- When $m \le r$ (e.g. $m = r$), zero FME steps apply and `CorankReducedRow B U γ = k`. -/
theorem corankReducedRow_eq_of_le (hmr : m ≤ r) : CorankReducedRow B U γ = k :=
  fourierMotzkinElimRow_eq_of_eq_zero (Nat.sub_eq_zero_of_le hmr) _
/-- Active free-variable column eliminated at step $s < m - r$ of corank FME. -/
noncomputable abbrev corankActiveCol (s : ℕ) (hs : s < m - r) :
    FourierMotzkinPrefixRow s hs.le
      ((B * (suspensionMatrix U γ)⁻¹).submatrix id (freeColIndex γ)) → ℝ :=
  fourierMotzkinActiveCol s hs ((B * (suspensionMatrix U γ)⁻¹).submatrix id (freeColIndex γ))
end
/-- Corank-reduced right-hand side vector $c'$ on `CorankReducedRow B U γ`. -/
@[expose] noncomputable def corankReducedRhs (B : Matrix k (Fin m) ℝ) (c : k → ℝ)
    (U : Matrix (Fin r) (Fin m) ℝ) (γ : Fin r → Fin m) : CorankReducedRow B U γ → ℝ :=
  fourierMotzkinElimRhs (m - r) ((B * (suspensionMatrix U γ)⁻¹).submatrix id (freeColIndex γ)) c
lemma corankReducedRhs_def (B : Matrix k (Fin m) ℝ) (c : k → ℝ) (U : Matrix (Fin r) (Fin m) ℝ)
    (γ : Fin r → Fin m) : corankReducedRhs B c U γ = fourierMotzkinElimRhs (m - r)
      ((B * (suspensionMatrix U γ)⁻¹).submatrix id (freeColIndex γ)) c := rfl
/-- When $m \le r$ (e.g. $m = r$), `corankReducedRhs` leaves $c$ unchanged. -/
theorem corankReducedRhs_cast_of_le (B : Matrix k (Fin m) ℝ) (c : k → ℝ)
    (U : Matrix (Fin r) (Fin m) ℝ) (γ : Fin r → Fin m) (hmr : m ≤ r) (i : k) :
    corankReducedRhs B c U γ (cast (corankReducedRow_eq_of_le B U γ hmr).symm i) = c i :=
  fourierMotzkinElimRhs_cast_of_eq_zero (Nat.sub_eq_zero_of_le hmr) _ c i
/-- Strictly positive active free column at step $s < m - r$ forces `IsEmpty CorankReducedRow`. -/
theorem isEmpty_corankReducedRow_of_activeCol_pos {B : Matrix k (Fin m) ℝ}
    {U : Matrix (Fin r) (Fin m) ℝ} {γ : Fin r → Fin m} {s : ℕ} (hs : s < m - r)
    (hpos : ∀ row, 0 < corankActiveCol B U γ s hs row) : IsEmpty (CorankReducedRow B U γ) :=
  isEmpty_fourierMotzkinElimRow_of_activeCol_pos hs hpos
/-- Strictly negative active free column at step $s < m - r$ forces `IsEmpty CorankReducedRow`. -/
theorem isEmpty_corankReducedRow_of_activeCol_neg {B : Matrix k (Fin m) ℝ}
    {U : Matrix (Fin r) (Fin m) ℝ} {γ : Fin r → Fin m} {s : ℕ} (hs : s < m - r)
    (hneg : ∀ row, corankActiveCol B U γ s hs row < 0) : IsEmpty (CorankReducedRow B U γ) :=
  isEmpty_fourierMotzkinElimRow_of_activeCol_neg hs hneg
/-- When `CorankReducedRow B U γ` is empty, its half-space polyhedron is `Set.univ`. -/
theorem halfspacePolyhedron_corankReduced_eq_univ_of_isEmpty (B : Matrix k (Fin m) ℝ) (c : k → ℝ)
    (U : Matrix (Fin r) (Fin m) ℝ) (γ : Fin r → Fin m) [IsEmpty (CorankReducedRow B U γ)] :
    (corankReducedMatrix B U γ).halfspacePolyhedron (corankReducedRhs B c U γ) = Set.univ := by
  ext y; simp only [mem_halfspacePolyhedron_iff, Set.mem_univ, iff_true]; exact isEmptyElim
private lemma mulVec_backSubstitute_eq_corankBlocks {U : Matrix (Fin r) (Fin m) ℝ}
    {γ : Fin r → Fin m} (hU : IsUnitEchelon U γ) (B : Matrix k (Fin m) ℝ) (y : Fin r → ℝ)
    (xFree : Fin (m - r) → ℝ) :
    B *ᵥ backSubstitute U γ y xFree =
      (B * (suspensionMatrix U γ)⁻¹).submatrix id (freeColIndex γ) *ᵥ xFree +
        (B * (suspensionMatrix U γ)⁻¹).submatrix id γ *ᵥ y := by
  let x := backSubstitute U γ y xFree; let xTilde := suspensionMatrix U γ *ᵥ x
  have hdet : IsUnit (suspensionMatrix U γ).det := by rw [det_suspensionMatrix hU]; exact isUnit_one
  have hBx : B *ᵥ x = (B * (suspensionMatrix U γ)⁻¹) *ᵥ xTilde := by
    calc B *ᵥ x = B *ᵥ (((suspensionMatrix U γ)⁻¹ * suspensionMatrix U γ) *ᵥ x) := by
          rw [nonsing_inv_mul _ hdet, one_mulVec]
      _ = (B * (suspensionMatrix U γ)⁻¹) *ᵥ xTilde := by
          dsimp only [xTilde]; rw [← mulVec_mulVec, mulVec_mulVec]
  rw [hBx]; ext row; simp only [Pi.add_apply, mulVec, dotProduct]
  rw [show (Finset.univ : Finset (Fin m)) = freeCols γ ∪ Finset.univ.image γ from by
    rw [freeCols_def, Finset.sdiff_union_of_subset (Finset.subset_univ _)],
    Finset.sum_union (freeCols_def γ ▸ Finset.sdiff_disjoint)]; congr 1
  · rw [Finset.sum_subtype (freeCols γ) (fun _ ↦ mem_freeCols_iff) _,
      ← (freeColEquiv hU.1).sum_comp]
    exact Finset.sum_congr rfl fun l _ ↦ by
      simp [xTilde, x, mulVec_suspensionMatrix_free U (freeColEquiv hU.1 l).2,
        backSubstitute_freeColEquiv hU y xFree l, freeColIndex_of_strictMono hU.1]
  · rw [Finset.sum_image fun _ _ _ _ h ↦ hU.1.injective h]
    exact Finset.sum_congr rfl fun i _ ↦ by
      simp [xTilde, x, mulVec_suspensionMatrix_pivot hU, mulVec_backSubstitute hU]
/-- Pointwise completeness of corank-reduced constraints: $y \in U(\{x \mid B x \le c\})$ iff
$B'' y \le c'$. -/
theorem mem_image_echelon_iff_corankReduced [Finite k] {U : Matrix (Fin r) (Fin m) ℝ}
    {γ : Fin r → Fin m} (hU : IsUnitEchelon U γ) (B : Matrix k (Fin m) ℝ) (c : k → ℝ)
    (y : Fin r → ℝ) :
    y ∈ (fun x : Fin m → ℝ ↦ U *ᵥ x) '' B.halfspacePolyhedron c ↔
      y ∈ (corankReducedMatrix B U γ).halfspacePolyhedron (corankReducedRhs B c U γ) := by
  rw [mem_halfspacePolyhedron_iff, corankReducedMatrix_def, corankReducedRhs_def,
    ← exists_fin_mulVec_add_mulVec_le_iff (m - r) _ _ c y]
  simp only [Set.mem_image, mem_halfspacePolyhedron_iff,
    ← mulVec_backSubstitute_eq_corankBlocks hU B y]
  exact ⟨fun ⟨x, hx, hUx⟩ ↦
      ⟨fun l ↦ x (freeColEquiv hU.1 l).1, by rwa [← eq_backSubstitute_of_mulVec_eq hU hUx]⟩,
    fun ⟨xFree, hxFree⟩ ↦ ⟨backSubstitute U γ y xFree, hxFree, mulVec_backSubstitute hU y xFree⟩⟩
/-- Set-equality form: $U(\{x \mid B x \le c\}) = \{y \mid B'' y \le c'\}$. -/
theorem image_echelon_eq_corankReduced [Finite k] {U : Matrix (Fin r) (Fin m) ℝ}
    {γ : Fin r → Fin m} (hU : IsUnitEchelon U γ) (B : Matrix k (Fin m) ℝ) (c : k → ℝ) :
    (fun x : Fin m → ℝ ↦ U *ᵥ x) '' B.halfspacePolyhedron c =
      (corankReducedMatrix B U γ).halfspacePolyhedron (corankReducedRhs B c U γ) :=
  Set.ext (mem_image_echelon_iff_corankReduced hU B c)
end CorankReducedConstraints

section CompleteImageConstraints
variable {k ι : Type*} {n r m : ℕ}
/-- If $L : \mathrm{Matrix}\,(\mathrm{Fin}\,n)\,(\mathrm{Fin}\,r)\,\mathbb{R}$ has rank $r$, then
$L^{\mathsf{T}} L$ is invertible (`IsUnit`). -/
theorem isUnit_transpose_mul_self_of_rank_eq {L : Matrix (Fin n) (Fin r) ℝ} (hL : L.rank = r) :
    IsUnit (Lᵀ * L) := by
  rw [← mulVec_injective_iff_isUnit]; intro u v huv
  have h0 : (Lᵀ * L) *ᵥ (u - v) = 0 := by rw [mulVec_sub, huv, sub_self]
  have hdot : (L *ᵥ (u - v)) ⬝ᵥ (L *ᵥ (u - v)) = 0 := by
    rw [mulVec_dotProduct_eq, mulVec_mulVec, h0, dotProduct_zero]
  exact sub_eq_zero.mp ((Submodule.eq_bot_iff _).mp
    ((rank_eq_iff_ker_eq_bot _).mp hL) _ (dotProduct_self_eq_zero.mp hdot))
/-- Row index type `CorankReducedRow B U γ ⊕ (ι ⊕ ι)` of the complete system $B''' z \le c''$. -/
abbrev ImagePolyhedronRow (B : Matrix k (Fin m) ℝ) (U : Matrix (Fin r) (Fin m) ℝ)
    (γ : Fin r → Fin m) (ι : Type*) : Type _ := CorankReducedRow B U γ ⊕ (ι ⊕ ι)
/-- Combined constraint matrix $B'''$ stacking $B'' (L^{\mathsf{T}} L)^{-1} L^{\mathsf{T}} P$ above
$\zeta_i^{\mathsf{T}}$ and $-\zeta_i^{\mathsf{T}}$. -/
@[expose] noncomputable def imagePolyhedronMatrix (B : Matrix k (Fin m) ℝ)
    (P : Matrix (Fin n) (Fin n) ℝ) (L : Matrix (Fin n) (Fin r) ℝ) (U : Matrix (Fin r) (Fin m) ℝ)
    (γ : Fin r → Fin m) (ζ : ι → Fin n → ℝ) :
    Matrix (ImagePolyhedronRow B U γ ι) (Fin n) ℝ := Matrix.of fun row j ↦
  row.casesOn (fun r₀ ↦ (corankReducedMatrix B U γ * (Lᵀ * L)⁻¹ * Lᵀ * P) r₀ j)
    fun s ↦ s.casesOn (fun i ↦ ζ i j) fun i ↦ -ζ i j
lemma imagePolyhedronMatrix_def (B : Matrix k (Fin m) ℝ) (P : Matrix (Fin n) (Fin n) ℝ)
    (L : Matrix (Fin n) (Fin r) ℝ) (U : Matrix (Fin r) (Fin m) ℝ) (γ : Fin r → Fin m)
    (ζ : ι → Fin n → ℝ) : imagePolyhedronMatrix B P L U γ ζ = Matrix.of fun row j ↦
      row.casesOn (fun r₀ ↦ (corankReducedMatrix B U γ * (Lᵀ * L)⁻¹ * Lᵀ * P) r₀ j)
        fun s ↦ s.casesOn (fun i ↦ ζ i j) fun i ↦ -ζ i j := rfl
/-- Combined right-hand side vector $c''$ pairing `corankReducedRhs B c U γ` with `0`. -/
@[expose] noncomputable def imagePolyhedronRhs (B : Matrix k (Fin m) ℝ) (c : k → ℝ)
    (U : Matrix (Fin r) (Fin m) ℝ) (γ : Fin r → Fin m) (ι : Type*) :
    ImagePolyhedronRow B U γ ι → ℝ := Sum.elim (corankReducedRhs B c U γ) fun _ ↦ 0
@[simp] lemma imagePolyhedronRhs_inl (B : Matrix k (Fin m) ℝ) (c : k → ℝ)
    (U : Matrix (Fin r) (Fin m) ℝ) (γ : Fin r → Fin m) (ι : Type*) (r₀ : CorankReducedRow B U γ) :
    imagePolyhedronRhs B c U γ ι (Sum.inl r₀) = corankReducedRhs B c U γ r₀ := rfl
@[simp] lemma imagePolyhedronRhs_inr (B : Matrix k (Fin m) ℝ) (c : k → ℝ)
    (U : Matrix (Fin r) (Fin m) ℝ) (γ : Fin r → Fin m) (ι : Type*) (s : ι ⊕ ι) :
    imagePolyhedronRhs B c U γ ι (Sum.inr s) = 0 := rfl
private lemma dotProduct_perm_transpose_mul_eq_zero {P : Matrix (Fin n) (Fin n) ℝ}
    {L : Matrix (Fin n) (Fin r) ℝ} {v : Fin n → ℝ} (hv : (Lᵀ * P) *ᵥ v = 0) (y : Fin r → ℝ) :
    v ⬝ᵥ (Pᵀ *ᵥ (L *ᵥ y)) = 0 := by
  rw [dotProduct_mulVec_eq, transpose_transpose, dotProduct_mulVec_eq, mulVec_mulVec, hv,
    zero_dotProduct]
/-- Pointwise completeness of $(B''', c'')$: for $\Lambda = P^{\mathsf{T}} L U$ with
$P P^{\mathsf{T}} = I_n$, $\mathrm{rank}(L) = r$, `IsUnitEchelon U γ`, and $\zeta$ spanning
$\ker(L^{\mathsf{T}} P)$, $z \in \Lambda(\{x \mid B x \le c\})$ iff $B''' z \le c''$. -/
theorem mem_image_linear_iff_completeConstraints [Finite k] (B : Matrix k (Fin m) ℝ) (c : k → ℝ)
    {Λ : Matrix (Fin n) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin r) ℝ}
    {U : Matrix (Fin r) (Fin m) ℝ} {γ : Fin r → Fin m} {ζ : ι → Fin n → ℝ}
    (hP : P * Pᵀ = 1) (hL : L.rank = r) (hU : IsUnitEchelon U γ) (hΛ : Λ = Pᵀ * L * U)
    (hζ : Submodule.span ℝ (Set.range ζ) = LinearMap.ker (Lᵀ * P).mulVecLin) (z : Fin n → ℝ) :
    z ∈ (fun x : Fin m → ℝ ↦ Λ *ᵥ x) '' B.halfspacePolyhedron c ↔
      imagePolyhedronMatrix B P L U γ ζ *ᵥ z ≤ imagePolyhedronRhs B c U γ ι := by
  have hLL_det : IsUnit (Lᵀ * L).det :=
    (isUnit_iff_isUnit_det (Lᵀ * L)).mp (isUnit_transpose_mul_self_of_rank_eq hL)
  have hinl (w : Fin n → ℝ) (r₀ : CorankReducedRow B U γ) :
      (imagePolyhedronMatrix B P L U γ ζ *ᵥ w) (Sum.inl r₀) =
        (corankReducedMatrix B U γ *ᵥ (((Lᵀ * L)⁻¹ * Lᵀ * P) *ᵥ w)) r₀ := by
    rw [mulVec_mulVec w (corankReducedMatrix B U γ) ((Lᵀ * L)⁻¹ * Lᵀ * P)]
    simp [imagePolyhedronMatrix_def, Matrix.mul_assoc, mulVec]
  constructor
  · rintro ⟨x, hx, rfl⟩; let y : Fin r → ℝ := U *ᵥ x
    have hy := (mem_image_echelon_iff_corankReduced hU B c y).mp ⟨x, hx, rfl⟩
    have hz_eq : Λ *ᵥ x = Pᵀ *ᵥ (L *ᵥ y) := by
      dsimp only [y]; rw [hΛ, Matrix.mul_assoc, ← mulVec_mulVec _ Pᵀ, ← mulVec_mulVec _ L]
    have hproj : ((Lᵀ * L)⁻¹ * Lᵀ * P) *ᵥ (Λ *ᵥ x) = y := by
      rw [hz_eq, ← mulVec_mulVec _ ((Lᵀ * L)⁻¹ * Lᵀ) P, mulVec_mulVec _ P Pᵀ, hP, one_mulVec,
        ← mulVec_mulVec _ (Lᵀ * L)⁻¹ Lᵀ, mulVec_mulVec _ Lᵀ L, mulVec_mulVec,
        nonsing_inv_mul _ hLL_det, one_mulVec]
    have hζ_dot (i : ι) : ζ i ⬝ᵥ (Λ *ᵥ x) = 0 := by
      have hmem : ζ i ∈ LinearMap.ker (Lᵀ * P).mulVecLin :=
        hζ ▸ Submodule.subset_span (Set.mem_range_self i)
      rw [hz_eq]; exact dotProduct_perm_transpose_mul_eq_zero (LinearMap.mem_ker.mp hmem) y
    rintro (r₀ | (i | i))
    · change _ ≤ imagePolyhedronRhs B c U γ ι (Sum.inl r₀)
      rw [hinl, hproj, imagePolyhedronRhs_inl]; exact hy r₀
    · change (imagePolyhedronMatrix B P L U γ ζ *ᵥ (Λ *ᵥ x)) (Sum.inr (Sum.inl i)) ≤ _
      simp only [imagePolyhedronMatrix_def, mulVec, of_apply, imagePolyhedronRhs_inr]
      exact (hζ_dot i).le
    · change (imagePolyhedronMatrix B P L U γ ζ *ᵥ (Λ *ᵥ x)) (Sum.inr (Sum.inr i)) ≤ _
      simp only [imagePolyhedronMatrix_def, mulVec, of_apply, imagePolyhedronRhs_inr]
      change (-ζ i) ⬝ᵥ (Λ *ᵥ x) ≤ 0; rw [neg_dotProduct, hζ_dot i, neg_zero]
  · intro hz; let y : Fin r → ℝ := ((Lᵀ * L)⁻¹ * Lᵀ * P) *ᵥ z
    have hy : corankReducedMatrix B U γ *ᵥ y ≤ corankReducedRhs B c U γ := fun r₀ ↦ by
      rw [show (corankReducedMatrix B U γ *ᵥ y) r₀ = _ from (hinl z r₀).symm]; exact hz (Sum.inl r₀)
    obtain ⟨x, hx, hUx⟩ := (mem_image_echelon_iff_corankReduced hU B c y).mpr hy
    let v : Fin n → ℝ := z - Pᵀ *ᵥ (L *ᵥ y)
    have hv_ker : v ∈ LinearMap.ker (Lᵀ * P).mulVecLin := by
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVec_sub]
      have h1 : (Lᵀ * P) *ᵥ (Pᵀ *ᵥ (L *ᵥ y)) = (Lᵀ * P) *ᵥ z := by
        rw [← mulVec_mulVec _ Lᵀ P, mulVec_mulVec _ P Pᵀ, hP, one_mulVec, mulVec_mulVec]
        simp only [y, ← Matrix.mul_assoc, mulVec_mulVec, mul_nonsing_inv _ hLL_det, Matrix.one_mul]
      rw [h1, sub_self]
    have hv_dot_z : v ⬝ᵥ z = 0 := by
      have hv_span : v ∈ Submodule.span ℝ (Set.range ζ) := hζ.symm ▸ hv_ker
      refine Submodule.span_induction ?_ (zero_dotProduct z)
        (fun _ _ _ _ h₁ h₂ ↦ by rw [add_dotProduct, h₁, h₂, add_zero])
        (fun a _ _ h₁ ↦ by rw [smul_dotProduct, h₁, smul_zero]) hv_span
      rintro _ ⟨i, rfl⟩
      have hpos : ζ i ⬝ᵥ z ≤ 0 := hz (Sum.inr (Sum.inl i))
      have hneg : (-ζ i) ⬝ᵥ z ≤ 0 := hz (Sum.inr (Sum.inr i))
      rw [neg_dotProduct] at hneg; linarith
    have hv_self : v ⬝ᵥ v = 0 := by
      change v ⬝ᵥ (z - Pᵀ *ᵥ (L *ᵥ y)) = 0
      rw [dotProduct_sub, hv_dot_z,
        dotProduct_perm_transpose_mul_eq_zero (LinearMap.mem_ker.mp hv_ker) y, sub_self]
    have hz_eq : z = Pᵀ *ᵥ (L *ᵥ y) := sub_eq_zero.mp (dotProduct_self_eq_zero.mp hv_self)
    refine ⟨x, hx, ?_⟩; have hUx' : U *ᵥ x = y := hUx; change Λ *ᵥ x = z
    rw [hΛ, Matrix.mul_assoc, ← mulVec_mulVec _ Pᵀ, ← mulVec_mulVec _ L, hUx', hz_eq]
/-- Set-equality form: $\Lambda(\{x \mid B x \le c\}) = \{z \mid B''' z \le c''\}$. -/
theorem image_linear_eq_completeConstraints [Finite k] (B : Matrix k (Fin m) ℝ) (c : k → ℝ)
    {Λ : Matrix (Fin n) (Fin m) ℝ} {P : Matrix (Fin n) (Fin n) ℝ} {L : Matrix (Fin n) (Fin r) ℝ}
    {U : Matrix (Fin r) (Fin m) ℝ} {γ : Fin r → Fin m} {ζ : ι → Fin n → ℝ}
    (hP : P * Pᵀ = 1) (hL : L.rank = r) (hU : IsUnitEchelon U γ) (hΛ : Λ = Pᵀ * L * U)
    (hζ : Submodule.span ℝ (Set.range ζ) = LinearMap.ker (Lᵀ * P).mulVecLin) :
    (fun x : Fin m → ℝ ↦ Λ *ᵥ x) '' B.halfspacePolyhedron c =
      (imagePolyhedronMatrix B P L U γ ζ).halfspacePolyhedron (imagePolyhedronRhs B c U γ ι) :=
  Set.ext (mem_image_linear_iff_completeConstraints B c hP hL hU hΛ hζ)
/-- Specialization of `image_linear_eq_completeConstraints` to `PLURankDecomp`. -/
theorem image_pluRankDecomp_eq_completeConstraints [Finite k] (B : Matrix k (Fin m) ℝ) (c : k → ℝ)
    {Λ : Matrix (Fin n) (Fin m) ℝ} (d : PLURankDecomp Λ r)
    (b : Module.Basis ι ℝ (LinearMap.ker
      (d.lowerᵀ * (d.perm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℝ)).mulVecLin)) :
    (fun x : Fin m → ℝ ↦ Λ *ᵥ x) '' B.halfspacePolyhedron c =
      (imagePolyhedronMatrix B (d.perm.toPEquiv.toMatrix : Matrix (Fin n) (Fin n) ℝ)
        d.lower d.upper d.pivots (fun i ↦ (b i : Fin n → ℝ))).halfspacePolyhedron
        (imagePolyhedronRhs B c d.upper d.pivots ι) := by
  refine image_linear_eq_completeConstraints B c (perm_toMatrix_mul_transpose d.perm)
    d.rank_lower d.isUnitEchelon_upper d.eq_perm_transpose_mul_lower_mul_upper ?_
  have hmap := congrArg (Submodule.map (LinearMap.ker _).subtype) b.span_eq
  rw [Submodule.map_span, ← Set.range_comp, Submodule.map_top, Submodule.range_subtype] at hmap
  exact hmap
end CompleteImageConstraints

section LeastSquaresReductions
variable {m n r : ℕ} {A : Matrix (Fin m) (Fin n) ℝ}
private lemma inner_toLp_eq_dotProduct {d : ℕ} (u w : Fin d → ℝ) :
    ⟪WithLp.toLp 2 u, WithLp.toLp 2 w⟫_ℝ = u ⬝ᵥ w := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]
private lemma norm_toLp_sq_eq_dotProduct {d : ℕ} (u : Fin d → ℝ) :
    ‖WithLp.toLp 2 u‖ ^ 2 = u ⬝ᵥ u := by rw [← real_inner_self_eq_norm_sq, inner_toLp_eq_dotProduct]
private lemma isMinOn_image_norm_iff {d₁ d₂ d₃ : ℕ}
    {f : (Fin d₁ → ℝ) → EuclideanSpace ℝ (Fin d₂)} {g : (Fin d₁ → ℝ) → (Fin d₃ → ℝ)}
    {p : EuclideanSpace ℝ (Fin d₃)} (c : ℝ) {S : Set (Fin d₁ → ℝ)} {x₀ : Fin d₁ → ℝ}
    (hsq : ∀ z, ‖f z‖ ^ 2 = ‖WithLp.toLp 2 (g z) - p‖ ^ 2 + c) :
    IsMinOn (fun z ↦ ‖f z‖) S x₀ ↔ IsMinOn (fun y' ↦ ‖WithLp.toLp 2 y' - p‖) (g '' S) (g x₀) := by
  simp only [isMinOn_iff, Set.forall_mem_image]
  refine forall_congr' fun z ↦ imp_congr_right fun _ ↦ ?_
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), ← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _),
    hsq x₀, hsq z]; exact add_le_add_iff_right c
/-- Singular Cholesky + rank-drop least-squares norm identity. -/
theorem norm_singularLeastSquares_sub_sq_eq {P : Matrix (Fin m) (Fin m) ℝ}
    {L : Matrix (Fin m) (Fin r) ℝ} {U : Matrix (Fin r) (Fin n) ℝ} {K : Matrix (Fin r) (Fin r) ℝ}
    (hP : P * Pᵀ = 1) (hLK : Lᵀ * L = K * Kᵀ) (hK : IsUnit K) (hA : A = Pᵀ * L * U)
    (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    let y : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (Kᵀ *ᵥ (U *ᵥ x.ofLp))
    let p : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (K⁻¹ *ᵥ (Lᵀ *ᵥ (P *ᵥ b.ofLp)))
    ‖WithLp.toLp 2 (A *ᵥ x.ofLp) - b‖ ^ 2 = ‖y - p‖ ^ 2 + ‖b‖ ^ 2 - ‖p‖ ^ 2 := by
  intro y p; have hKdet : IsUnit K.det := (isUnit_iff_isUnit_det K).mp hK
  have hAx : A *ᵥ x.ofLp = Pᵀ *ᵥ (L *ᵥ (U *ᵥ x.ofLp)) := by
    rw [hA, Matrix.mul_assoc, ← mulVec_mulVec _ Pᵀ, ← mulVec_mulVec _ L]
  have hquad : ‖WithLp.toLp 2 (A *ᵥ x.ofLp)‖ ^ 2 = ‖y‖ ^ 2 := by
    rw [norm_toLp_sq_eq_dotProduct, norm_toLp_sq_eq_dotProduct, hAx, mulVec_dotProduct_eq,
      transpose_transpose, mulVec_mulVec _ P Pᵀ, hP, one_mulVec, mulVec_dotProduct_eq,
      mulVec_mulVec _ Lᵀ L, hLK, ← mulVec_mulVec _ K Kᵀ, dotProduct_mulVec_eq]
  have hKp : K *ᵥ p.ofLp = Lᵀ *ᵥ (P *ᵥ b.ofLp) := by
    dsimp only [p]; rw [mulVec_mulVec, mul_nonsing_inv _ hKdet, one_mulVec]
  have hcross : ⟪WithLp.toLp 2 (A *ᵥ x.ofLp), b⟫_ℝ = ⟪y, p⟫_ℝ := by
    rw [show b = WithLp.toLp 2 b.ofLp from rfl, inner_toLp_eq_dotProduct, inner_toLp_eq_dotProduct,
      hAx, mulVec_dotProduct_eq, transpose_transpose, mulVec_dotProduct_eq]
    conv_lhs => rw [← hKp, dotProduct_mulVec_eq]
  rw [norm_sub_sq_real, norm_sub_sq_real, hquad, hcross]; ring
/-- Singular rank-drop constrained least-squares minimization equivalence. -/
theorem isMinOn_singularLeastSquares_iff {P : Matrix (Fin m) (Fin m) ℝ}
    {L : Matrix (Fin m) (Fin r) ℝ} {U : Matrix (Fin r) (Fin n) ℝ} {K : Matrix (Fin r) (Fin r) ℝ}
    (hP : P * Pᵀ = 1) (hLK : Lᵀ * L = K * Kᵀ) (hK : IsUnit K) (hA : A = Pᵀ * L * U)
    (b : EuclideanSpace ℝ (Fin m)) (S : Set (Fin n → ℝ)) {xStar : EuclideanSpace ℝ (Fin n)}
    (hxStar : xStar.ofLp ∈ S) :
    let p : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (K⁻¹ *ᵥ (Lᵀ *ᵥ (P *ᵥ b.ofLp)))
    IsMinOn (fun z : Fin n → ℝ ↦ ‖WithLp.toLp 2 (A *ᵥ z) - b‖) S xStar.ofLp ↔
      ((Kᵀ *ᵥ (U *ᵥ xStar.ofLp)) ∈ (fun z : Fin n → ℝ ↦ Kᵀ *ᵥ (U *ᵥ z)) '' S ∧
        IsMinOn (fun y' : Fin r → ℝ ↦ ‖WithLp.toLp 2 y' - p‖)
          ((fun z : Fin n → ℝ ↦ Kᵀ *ᵥ (U *ᵥ z)) '' S) (Kᵀ *ᵥ (U *ᵥ xStar.ofLp))) := by
  intro p; rw [and_iff_right ⟨xStar.ofLp, hxStar, rfl⟩]
  refine isMinOn_image_norm_iff (‖b‖ ^ 2 - ‖p‖ ^ 2) fun z ↦ ?_
  have h := norm_singularLeastSquares_sub_sq_eq hP hLK hK hA b (WithLp.toLp 2 z)
  dsimp only at h; linarith
/-- Nonsingular Cholesky least-squares norm identity under $A^{\mathsf{T}} A = K K^{\mathsf{T}}$. -/
theorem norm_leastSquares_sub_sq_eq {K : Matrix (Fin n) (Fin n) ℝ} (hAK : Aᵀ * A = K * Kᵀ)
    (hK : IsUnit K) (b : EuclideanSpace ℝ (Fin m)) (x : EuclideanSpace ℝ (Fin n)) :
    let p : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (K⁻¹ *ᵥ (Aᵀ *ᵥ b.ofLp))
    let y : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (Kᵀ *ᵥ x.ofLp)
    ‖WithLp.toLp 2 (A *ᵥ x.ofLp) - b‖ ^ 2 = ‖y - p‖ ^ 2 + ‖b‖ ^ 2 - ‖p‖ ^ 2 := by
  simpa using norm_singularLeastSquares_sub_sq_eq (P := (1 : Matrix (Fin m) (Fin m) ℝ)) (L := A)
    (U := (1 : Matrix (Fin n) (Fin n) ℝ)) (by simp) hAK hK (by simp) b x
/-- Nonsingular Cholesky constrained least-squares minimization equivalence over $P$. -/
theorem isMinOn_leastSquares_iff {K : Matrix (Fin n) (Fin n) ℝ} (hAK : Aᵀ * A = K * Kᵀ)
    (hK : IsUnit K) (b : EuclideanSpace ℝ (Fin m)) (P : Set (Fin n → ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    let p : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (K⁻¹ *ᵥ (Aᵀ *ᵥ b.ofLp))
    (x.ofLp ∈ P ∧ IsMinOn (fun z : Fin n → ℝ ↦ ‖WithLp.toLp 2 (A *ᵥ z) - b‖) P x.ofLp) ↔
      ((Kᵀ *ᵥ x.ofLp) ∈ (fun z : Fin n → ℝ ↦ Kᵀ *ᵥ z) '' P ∧
        IsMinOn (fun y' : Fin n → ℝ ↦ ‖WithLp.toLp 2 y' - p‖)
          ((fun z : Fin n → ℝ ↦ Kᵀ *ᵥ z) '' P) (Kᵀ *ᵥ x.ofLp)) := by
  intro p
  have hKt_inj : Function.Injective (fun z : Fin n → ℝ ↦ Kᵀ *ᵥ z) :=
    mulVec_injective_iff_isUnit.mpr <| by
      rw [isUnit_iff_isUnit_det, det_transpose]; exact (isUnit_iff_isUnit_det K).mp hK
  refine and_congr ⟨fun hx ↦ ⟨x.ofLp, hx, rfl⟩, fun ⟨z, hz, heq⟩ ↦ hKt_inj heq ▸ hz⟩ ?_
  refine isMinOn_image_norm_iff (‖b‖ ^ 2 - ‖p‖ ^ 2) fun z ↦ ?_
  have h := norm_leastSquares_sub_sq_eq hAK hK b (WithLp.toLp 2 z); dsimp only at h; linarith
/-- Positive semidefinite quadratic objective reduction for $Q = K K^{\mathsf{T}}$, $c = Q x_0$. -/
theorem psd_quadratic_eq_half_norm_sub_sq {Q : Matrix (Fin n) (Fin n) ℝ}
    {K : Matrix (Fin n) (Fin r) ℝ} (hQ : Q = K * Kᵀ) {c x₀ : Fin n → ℝ} (hc : c = Q *ᵥ x₀)
    (x : Fin n → ℝ) :
    let p : EuclideanSpace ℝ (Fin r) := WithLp.toLp 2 (-Kᵀ *ᵥ x₀)
    (1 / 2 : ℝ) * (x ⬝ᵥ (Q *ᵥ x)) + c ⬝ᵥ x =
      (1 / 2 : ℝ) * ‖WithLp.toLp 2 (Kᵀ *ᵥ x) - p‖ ^ 2 - (1 / 2 : ℝ) * ‖p‖ ^ 2 := by
  intro p
  have hquad : ‖WithLp.toLp 2 (Kᵀ *ᵥ x)‖ ^ 2 = x ⬝ᵥ (Q *ᵥ x) := by
    rw [norm_toLp_sq_eq_dotProduct, mulVec_dotProduct_eq, transpose_transpose, mulVec_mulVec, hQ]
  have hlin : ⟪WithLp.toLp 2 (Kᵀ *ᵥ x), p⟫_ℝ = -(c ⬝ᵥ x) := by
    dsimp only [p]; rw [inner_toLp_eq_dotProduct, neg_mulVec, dotProduct_neg, mulVec_dotProduct_eq,
      transpose_transpose, mulVec_mulVec, ← hQ, ← hc, dotProduct_comm]
  rw [norm_sub_sq_real, hquad, hlin]; ring
/-- Specialization of `psd_quadratic_eq_half_norm_sub_sq` to `hQ : Q.PosSemidef`. -/
theorem PosSemidef.exists_quadratic_eq_half_norm_sub_sq {Q : Matrix (Fin n) (Fin n) ℝ}
    (hQ : Q.PosSemidef) {c : Fin n → ℝ} (hc : c ∈ LinearMap.range Q.mulVecLin) :
    ∃ (K : Matrix (Fin n) (Fin n) ℝ) (p : EuclideanSpace ℝ (Fin n)),
      K.IsLowerTriangular ∧ Q = K * Kᵀ ∧ ∀ x : Fin n → ℝ, (1 / 2 : ℝ) * (x ⬝ᵥ (Q *ᵥ x)) + c ⬝ᵥ x =
        (1 / 2 : ℝ) * ‖WithLp.toLp 2 (Kᵀ *ᵥ x) - p‖ ^ 2 - (1 / 2 : ℝ) * ‖p‖ ^ 2 := by
  obtain ⟨K, hKtri, _, hQK⟩ := hQ.exists_isLowerTriangular_mul_transpose_self
  obtain ⟨x₀, hx₀⟩ := LinearMap.mem_range.mp hc
  exact ⟨K, WithLp.toLp 2 (-Kᵀ *ᵥ x₀), hKtri, hQK,
    fun x ↦ psd_quadratic_eq_half_norm_sub_sq hQK hx₀.symm x⟩
end LeastSquaresReductions

section UpperBoundWitnesses
private lemma freeColIndex_ge_of_castLE {r : ℕ} {hr : r ≤ 4} (l : Fin (4 - r)) :
    r ≤ (freeColIndex (Fin.castLE hr) l).val := by
  by_contra hlt; push Not at hlt
  have hmem := (freeColEquiv (Fin.strictMono_castLE hr) l).2
  rw [← freeColIndex_of_strictMono (Fin.strictMono_castLE hr)] at hmem
  exact hmem ⟨⟨_, hlt⟩, Fin.ext rfl⟩
/-- Upper-orthant benchmark polyhedron $\{x \in \mathbb{R}^4 \mid \forall i,\, x_i \le 2\}$. -/
@[expose] def upperBoundPolyhedron4 : Set (Fin 4 → ℝ) := {x | ∀ i, x i ≤ 2}
lemma upperBoundPolyhedron4_def : upperBoundPolyhedron4 = {x : Fin 4 → ℝ | ∀ i, x i ≤ 2} := rfl
@[simp, grind =] lemma mem_upperBoundPolyhedron4_iff {x : Fin 4 → ℝ} :
    x ∈ upperBoundPolyhedron4 ↔ ∀ i, x i ≤ 2 := Iff.rfl
/-- Matrix half-space form $I_4 x \le (2, 2, 2, 2)^{\mathsf{T}}$ of `upperBoundPolyhedron4`. -/
theorem upperBoundPolyhedron4_eq_halfspacePolyhedron :
    upperBoundPolyhedron4 = (1 : Matrix (Fin 4) (Fin 4) ℝ).halfspacePolyhedron (fun _ ↦ 2) := by
  ext x; simp [upperBoundPolyhedron4_def, Matrix.mem_halfspacePolyhedron_iff, Pi.le_def]
/-- Rank-$2$ unit-echelon witness $U_2 \in \mathbb{R}^{2 \times 4}$ with unconstrained image. -/
@[expose] def rank2WitnessMatrix : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of ![![1, 0, -1, -1], ![0, 1, -1, -1]]
/-- Pivot-column map $(0, 1)$ of `rank2WitnessMatrix`. -/
abbrev rank2WitnessPivots : Fin 2 → Fin 4 := Fin.castLE (by decide)
/-- `rank2WitnessMatrix` satisfies `IsUnitEchelon` with pivots `rank2WitnessPivots`. -/
theorem isUnitEchelon_rank2WitnessMatrix : IsUnitEchelon rank2WitnessMatrix rank2WitnessPivots :=
  ⟨Fin.strictMono_castLE _, fun i ↦ by fin_cases i <;> rfl, fun i j hj ↦ by
    fin_cases i <;> fin_cases j <;> simp [rank2WitnessPivots, rank2WitnessMatrix] at hj ⊢⟩
private lemma inv_suspensionMatrix_rank2Witness :
    (suspensionMatrix rank2WitnessMatrix rank2WitnessPivots)⁻¹ =
      Matrix.of ![![1, 0, 1, 1], ![0, 1, 1, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]] := by
  refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;>
    norm_num [Matrix.mul_apply, Fin.sum_univ_four, rank2WitnessMatrix, rank2WitnessPivots,
      suspensionMatrix_def, Fin.exists_fin_two]
private lemma freeColIndex_rank2Witness : freeColIndex rank2WitnessPivots = ![2, 3] := by
  have h01 : (freeColIndex rank2WitnessPivots 0).val < (freeColIndex rank2WitnessPivots 1).val := by
    change freeColIndex rank2WitnessPivots 0 < freeColIndex rank2WitnessPivots 1
    rw [freeColIndex_of_strictMono isUnitEchelon_rank2WitnessMatrix.1,
      freeColIndex_of_strictMono isUnitEchelon_rank2WitnessMatrix.1]
    exact strictMono_freeColEquiv isUnitEchelon_rank2WitnessMatrix.1 (by decide)
  have : 2 ≤ (freeColIndex rank2WitnessPivots 0).val := freeColIndex_ge_of_castLE 0
  have := (freeColIndex rank2WitnessPivots 1).isLt; ext l; fin_cases l <;> simp <;> omega
/-- For `rank2WitnessMatrix` on `upperBoundPolyhedron4`, `CorankReducedRow` is empty. -/
theorem isEmpty_corankReducedRow_rank2Witness :
    IsEmpty (CorankReducedRow (1 : Matrix (Fin 4) (Fin 4) ℝ)
      rank2WitnessMatrix rank2WitnessPivots) := by
  have hB₁ : ((1 : Matrix (Fin 4) (Fin 4) ℝ) *
      (suspensionMatrix rank2WitnessMatrix rank2WitnessPivots)⁻¹).submatrix id
        (freeColIndex rank2WitnessPivots) =
      Matrix.of ![![1, 1], ![1, 1], ![1, 0], ![0, 1]] := by
    ext i l; simp only [Matrix.one_mul, inv_suspensionMatrix_rank2Witness,
      freeColIndex_rank2Witness, Matrix.submatrix_apply, id_eq]; fin_cases i <;> fin_cases l <;> rfl
  refine isEmpty_corankReducedRow_of_activeCol_pos (s := 1) (by decide) fun row ↦ ?_
  change 0 < Matrix.fourierMotzkinActiveCol 1 (by decide) _ row
  revert row; rw [hB₁]; rintro (⟨i, hi0⟩ | ⟨_, ⟨k, hk⟩⟩)
  · rcases eq_or_ne i 3 with rfl | hi3
    · rw [Matrix.fourierMotzkinActiveCol_succ, Matrix.fourierMotzkinActiveCol_zero,
        Matrix.fourierMotzkinStepMatrix_inl_apply]; norm_num
    · fin_cases i <;> simp at hi0 hi3
  · fin_cases k <;> norm_num at hk
/-- The image of `upperBoundPolyhedron4` under `rank2WitnessMatrix` is `Set.univ`. -/
theorem image_rank2Witness_upperBoundPolyhedron4 :
    (fun x : Fin 4 → ℝ ↦ rank2WitnessMatrix *ᵥ x) '' upperBoundPolyhedron4 = Set.univ := by
  let _ := isEmpty_corankReducedRow_rank2Witness
  rw [upperBoundPolyhedron4_eq_halfspacePolyhedron,
    image_echelon_eq_corankReduced isUnitEchelon_rank2WitnessMatrix,
    halfspacePolyhedron_corankReduced_eq_univ_of_isEmpty]
/-- Rank-$3$ unit-echelon witness $U_3 \in \mathbb{R}^{3 \times 4}$ with nonempty reduced system. -/
@[expose] def rank3WitnessMatrix : Matrix (Fin 3) (Fin 4) ℝ :=
  Matrix.of ![![1, 1, 0, 0], ![0, 1, 0, -1], ![0, 0, 1, -1]]
/-- Pivot-column map $(0, 1, 2)$ of `rank3WitnessMatrix`. -/
abbrev rank3WitnessPivots : Fin 3 → Fin 4 := Fin.castLE (by decide)
/-- `rank3WitnessMatrix` satisfies `IsUnitEchelon` with pivots `rank3WitnessPivots`. -/
theorem isUnitEchelon_rank3WitnessMatrix : IsUnitEchelon rank3WitnessMatrix rank3WitnessPivots :=
  ⟨Fin.strictMono_castLE _, fun i ↦ by fin_cases i <;> rfl, fun i j hj ↦ by
    fin_cases i <;> fin_cases j <;> simp [rank3WitnessPivots, rank3WitnessMatrix] at hj ⊢⟩
private lemma inv_suspensionMatrix_rank3Witness :
    (suspensionMatrix rank3WitnessMatrix rank3WitnessPivots)⁻¹ =
      Matrix.of ![![1, -1, 0, -1], ![0, 1, 0, 1], ![0, 0, 1, 1], ![0, 0, 0, 1]] := by
  refine Matrix.inv_eq_right_inv ?_; ext i j; fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, suspensionMatrix_def, rank3WitnessMatrix,
      rank3WitnessPivots, Fin.sum_univ_three, Fin.exists_fin_succ]
/-- For `rank3WitnessMatrix` on `upperBoundPolyhedron4`, `CorankReducedRow` is nonempty. -/
theorem nonempty_corankReducedRow_rank3Witness :
    Nonempty (CorankReducedRow (1 : Matrix (Fin 4) (Fin 4) ℝ)
      rank3WitnessMatrix rank3WitnessPivots) := by
  have : 3 ≤ (freeColIndex rank3WitnessPivots 0).val := freeColIndex_ge_of_castLE 0
  have := (freeColIndex rank3WitnessPivots 0).isLt
  have hfree : freeColIndex rank3WitnessPivots 0 = 3 := Fin.ext (by omega)
  exact ⟨Sum.inr (⟨1, by simp [inv_suspensionMatrix_rank3Witness, hfree]⟩,
    ⟨0, by simp [inv_suspensionMatrix_rank3Witness, hfree]⟩)⟩
/-- For `rank3WitnessMatrix`, the image of `upperBoundPolyhedron4` is nonempty and proper. -/
theorem image_rank3Witness_upperBoundPolyhedron4_ne_univ :
    ((fun x : Fin 4 → ℝ ↦ rank3WitnessMatrix *ᵥ x) '' upperBoundPolyhedron4).Nonempty ∧
      (fun x : Fin 4 → ℝ ↦ rank3WitnessMatrix *ᵥ x) '' upperBoundPolyhedron4 ≠ Set.univ := by
  refine ⟨⟨0, 0, fun _ ↦ by norm_num, by simp⟩, fun huniv ↦ ?_⟩
  rcases (huniv ▸ Set.mem_univ (![5, 0, 0] : Fin 3 → ℝ)) with ⟨x, hx, hUx⟩
  have h01 : x 0 + x 1 = 5 := by
    simpa [rank3WitnessMatrix, Matrix.mulVec, dotProduct, Fin.sum_univ_four] using congrFun hUx 0
  linarith [hx 0, hx 1]
end UpperBoundWitnesses
section CubeAndSimplex
/-- The $n$-dimensional unit cube $\{x \in \mathbb{R}^n \mid \forall i,\, 0 \le x_i \le 1\}$. -/
@[expose] def unitCube (n : ℕ) : Set (Fin n → ℝ) := {x | ∀ i, 0 ≤ x i ∧ x i ≤ 1}
lemma unitCube_def (n : ℕ) : unitCube n = {x : Fin n → ℝ | ∀ i, 0 ≤ x i ∧ x i ≤ 1} := rfl
@[simp, grind =] lemma mem_unitCube_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ unitCube n ↔ ∀ i, 0 ≤ x i ∧ x i ≤ 1 := Iff.rfl
/-- Half-space normal vectors `Fin n ⊕ Fin n → Fin n → ℝ` of `unitCube n`. -/
@[expose] def unitCubeRows (n : ℕ) : Fin n ⊕ Fin n → Fin n → ℝ :=
  Sum.elim (fun i ↦ -Pi.single i 1) fun i ↦ Pi.single i 1
/-- Half-space right-hand sides `Fin n ⊕ Fin n → ℝ` of `unitCube n`. -/
@[expose] def unitCubeRhs (n : ℕ) : Fin n ⊕ Fin n → ℝ := Sum.elim (fun _ ↦ 0) fun _ ↦ 1
/-- `unitCube n` equals `halfspaceInter (unitCubeRows n) (unitCubeRhs n)`. -/
theorem unitCube_eq_halfspaceInter (n : ℕ) :
    unitCube n = Optimization.LatticeFree.halfspaceInter (unitCubeRows n) (unitCubeRhs n) := by
  ext x; simp only [mem_unitCube_iff, Optimization.LatticeFree.mem_halfspaceInter_iff, Sum.forall,
    unitCubeRows, unitCubeRhs, Sum.elim_inl, Sum.elim_inr, neg_dotProduct, single_dotProduct,
    one_mul, neg_nonpos]; exact forall_and
/-- The unit cube `unitCube n` is compact for every $n$. -/
theorem isCompact_unitCube (n : ℕ) : IsCompact (unitCube n) := by
  rw [show unitCube n = Set.Icc (0 : Fin n → ℝ) 1 from by
    ext x; simp [mem_unitCube_iff, Set.mem_Icc, Pi.le_def, forall_and]]; exact isCompact_Icc
/-- `(unitCubeRows n, unitCubeRhs n)` is irredundant for `unitCube n`. -/
theorem isIrredundantHalfspaceRep_unitCube (n : ℕ) :
    Optimization.LatticeFree.IsIrredundantHalfspaceRep (unitCubeRows n) (unitCubeRhs n) := by
  rw [Optimization.LatticeFree.isIrredundantHalfspaceRep_iff]
  refine ⟨fun r h0 ↦ ?_, ⟨fun _ ↦ (1 / 2 : ℝ), fun r ↦ ?_⟩, fun r ↦ ?_⟩
  · rcases r with i | i <;> simpa [unitCubeRows] using congrFun h0 i
  · rcases r with i | i <;> norm_num [unitCubeRows, unitCubeRhs, single_dotProduct]
  · rcases r with i | i
    · refine ⟨fun k ↦ if k = i then 0 else (1 / 2 : ℝ),
        by simp [unitCubeRows, unitCubeRhs, single_dotProduct], fun r hne ↦ ?_⟩
      rcases r with j | j
      · have hji : j ≠ i := fun h ↦ hne (congrArg Sum.inl h)
        norm_num [unitCubeRows, unitCubeRhs, single_dotProduct, hji]
      · by_cases hji : j = i <;> norm_num [unitCubeRows, unitCubeRhs, single_dotProduct, hji]
    · refine ⟨fun k ↦ if k = i then 1 else (1 / 2 : ℝ),
        by simp [unitCubeRows, unitCubeRhs, single_dotProduct], fun r hne ↦ ?_⟩
      rcases r with j | j
      · by_cases hji : j = i <;> norm_num [unitCubeRows, unitCubeRhs, single_dotProduct, hji]
      · have hji : j ≠ i := fun h ↦ hne (congrArg Sum.inr h)
        norm_num [unitCubeRows, unitCubeRhs, single_dotProduct, hji]
/-- Standard unit simplex
$\{x \in \mathbb{R}^n \mid (\forall i,\, 0 \le x_i) \land \sum_i x_i \le 1\}$. -/
@[expose] def unitSimplex (n : ℕ) : Set (Fin n → ℝ) := {x | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1}
lemma unitSimplex_def (n : ℕ) :
    unitSimplex n = {x : Fin n → ℝ | (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1} := rfl
@[simp, grind =] lemma mem_unitSimplex_iff {n : ℕ} {x : Fin n → ℝ} :
    x ∈ unitSimplex n ↔ (∀ i, 0 ≤ x i) ∧ ∑ i, x i ≤ 1 := Iff.rfl
/-- Half-space normal vectors `Fin n ⊕ Unit → Fin n → ℝ` of `unitSimplex n`. -/
@[expose] def unitSimplexRows (n : ℕ) : Fin n ⊕ Unit → Fin n → ℝ :=
  Sum.elim (fun i ↦ -Pi.single i 1) fun _ _ ↦ 1
/-- Half-space right-hand sides `Fin n ⊕ Unit → ℝ` of `unitSimplex n`. -/
@[expose] def unitSimplexRhs (n : ℕ) : Fin n ⊕ Unit → ℝ := Sum.elim (fun _ ↦ 0) fun _ ↦ 1
/-- `unitSimplex n` equals `halfspaceInter (unitSimplexRows n) (unitSimplexRhs n)`. -/
theorem unitSimplex_eq_halfspaceInter (n : ℕ) :
    unitSimplex n =
      Optimization.LatticeFree.halfspaceInter (unitSimplexRows n) (unitSimplexRhs n) := by
  ext x; simp only [mem_unitSimplex_iff, Optimization.LatticeFree.mem_halfspaceInter_iff,
    Sum.forall, unitSimplexRows, unitSimplexRhs, Sum.elim_inl, Sum.elim_inr, neg_dotProduct,
    single_dotProduct, one_mul, neg_nonpos, forall_const]; simp [dotProduct]
/-- The unit simplex `unitSimplex n` is compact for every $n$. -/
theorem isCompact_unitSimplex (n : ℕ) : IsCompact (unitSimplex n) := by
  refine (isCompact_unitCube n).of_isClosed_subset ?_ fun x hx i ↦
    ⟨hx.1 i, (Finset.single_le_sum (fun j _ ↦ hx.1 j) (Finset.mem_univ i)).trans hx.2⟩
  rw [unitSimplex_eq_halfspaceInter]; exact Optimization.LatticeFree.isClosed_halfspaceInter _ _
/-- For $n \ge 1$, `(unitSimplexRows n, unitSimplexRhs n)` is irredundant for `unitSimplex n`. -/
theorem isIrredundantHalfspaceRep_unitSimplex {n : ℕ} (hn : 1 ≤ n) :
    Optimization.LatticeFree.IsIrredundantHalfspaceRep (unitSimplexRows n) (unitSimplexRhs n) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hinl (x : Fin n → ℝ) (i : Fin n) : unitSimplexRows n (Sum.inl i) ⬝ᵥ x = -x i := by
    simp [unitSimplexRows, single_dotProduct]
  have hinr (x : Fin n → ℝ) : unitSimplexRows n (Sum.inr ()) ⬝ᵥ x = ∑ k, x k := by
    simp [unitSimplexRows, dotProduct]
  rw [Optimization.LatticeFree.isIrredundantHalfspaceRep_iff]
  refine ⟨?_, ⟨fun _ ↦ 1 / ((n : ℝ) + 1), ?_⟩, ?_⟩
  · rintro (i | ⟨⟩) h0
    · simpa [unitSimplexRows] using congrFun h0 i
    · simpa [unitSimplexRows] using congrFun h0 ⟨0, hn⟩
  · rintro (i | ⟨⟩)
    · rw [hinl, unitSimplexRhs, Sum.elim_inl, neg_lt_zero]; positivity
    · rw [hinr, unitSimplexRhs, Sum.elim_inr, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one_div, div_lt_one (by positivity)]; linarith
  · rintro (i | ⟨⟩)
    · refine ⟨fun k ↦ if k = i then 0 else 1 / (2 * (n : ℝ)), by simp [hinl, unitSimplexRhs], ?_⟩
      rintro (j | ⟨⟩) hne
      · have hji : j ≠ i := fun h ↦ hne (congrArg Sum.inl h)
        rw [hinl, unitSimplexRhs, Sum.elim_inl, ite_eq_right hji, neg_lt_zero]; positivity
      · rw [hinr, unitSimplexRhs, Sum.elim_inr]
        have hle : (∑ k : Fin n, if k = i then (0 : ℝ) else 1 / (2 * (n : ℝ))) ≤
            ∑ _k : Fin n, 1 / (2 * (n : ℝ)) :=
          Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> [positivity; exact le_rfl]
        rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
        field_simp [hn_pos.ne'] at hle; linarith
    · refine ⟨fun _ ↦ 1 / (n : ℝ), ?_, ?_⟩
      · rw [hinr, unitSimplexRhs, Sum.elim_inr, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]; exact mul_one_div_cancel hn_pos.ne'
      · rintro (j | ⟨⟩) hne
        · rw [hinl, unitSimplexRhs, Sum.elim_inl, neg_lt_zero]; positivity
        · exact False.elim (hne rfl)
end CubeAndSimplex
end Papers.arxiv_2302_09139
