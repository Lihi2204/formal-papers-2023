/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Yan Li and Liping Zhang, "RIP-based Performance Guarantee for Low Rank Matrix Recovery via
L_{*-F} Minimization", arXiv:2308.03642v1 (2023-08-07), https://arxiv.org/abs/2308.03642v1.
Original paper copyright (c) 2023 the authors, licensed under Creative Commons Attribution 4.0
International (CC BY 4.0): https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
Section 5). Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
No endorsement by the original authors or licensor is implied.
See README.md. -/

public import Papers.arxiv_2308_03642.Defs

/-!
# Simultaneous Ordered SVD and Locally Sparse Exact Recovery (`arXiv:2308.03642v1`, Section 2.1)

Simultaneous ordered singular value decompositions, locally sparse feasible solutions
$\mathcal{F}_L$, inclusion of global minimum-rank and exact $L_{*-F}$ minimizers in $\mathcal{F}_L$,
and sufficient singular-value gap conditions under which a unique minimum-rank solution is also the
unique global minimizer of constrained $L_{*-F}$ minimization, inside `namespace LowRankLStarF`.

## Main declarations

* `LowRankLStarF.HaveSimultaneousOrderedSVDWith`, `LowRankLStarF.HaveSimultaneousOrderedSVD`,
  `LowRankLStarF.haveSimultaneousOrderedSVD_self`, `LowRankLStarF.HaveSimultaneousOrderedSVD.symm`,
  `LowRankLStarF.haveSimultaneousOrderedSVD_comm`,
  `LowRankLStarF.HaveSimultaneousOrderedSVDWith.mul_transpose_isSymm`,
  `LowRankLStarF.HaveSimultaneousOrderedSVDWith.transpose_mul_isSymm`.
* `LowRankLStarF.HaveColSetSimultaneousSVD`,
  `LowRankLStarF.HaveSimultaneousOrderedSVD.haveColSetSimultaneousSVD`.
* `LowRankLStarF.locallySparseSet`, `LowRankLStarF.mem_locallySparseSet_iff`,
  `LowRankLStarF.locallySparseSet_subset_feasibleSet`.
* `LowRankLStarF.exists_pos_ssubset_support_of_mem_locallySparseSet`.
* `LowRankLStarF.exists_rank_lt_and_lStarF_lt_of_not_mem_locallySparseSet`,
  `LowRankLStarF.mem_locallySparseSet_or_exists_mem_locallySparseSet_lStarF_lt`,
  `LowRankLStarF.mem_locallySparseSet_of_isExactLStarFSol`,
  `LowRankLStarF.mem_locallySparseSet_of_isMinRankSol`.
* `LowRankLStarF.lStarF_ge_half_rank_sub_one_mul_minPosSingularValueVec`,
  `LowRankLStarF.isUniqueExactLStarFSol_of_isUniqueMinRankSol`.
* `LowRankLStarF.exists_fin_two_locallySparseSet_uniqueExactLStarFSol_witness`,
  `LowRankLStarF.exists_fin_two_feasible_not_mem_locallySparseSet`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2308.03642v1`), Section 1.2
(line 904, simultaneous ordered SVD) and Section 2.1 (`\label{sec:learning_T}`, lines 1010–1121):
- Simultaneous ordered SVD (line 904): `HaveSimultaneousOrderedSVDWith`,
  `HaveSimultaneousOrderedSVD`, `HaveColSetSimultaneousSVD`.
- Locally sparse feasible set $\mathcal{F}_L$ (lines 1012–1014): `locallySparseSet`.
- Support lemma (lines 1016–1018): `exists_pos_ssubset_support_of_mem_locallySparseSet`.
- Lemma `\label{pd_gl}` (lines 1034–1036, with standing $b \ne 0$ from `(\ref{no-noise})`):
  `mem_locallySparseSet_of_isExactLStarFSol`.
- Lemma `\label{p0_gl}` (lines 1060–1062): `mem_locallySparseSet_of_isMinRankSol`.
- Exact recovery theorem and $L_{*-F}$ lower bound (lines 1094–1121, proved via finite-step strict
  rank/objective descent `exists_rank_lt_and_lStarF_lt_of_not_mem_locallySparseSet` under standing
  $b \ne 0$ without assuming a priori global attainment of `(\ref{exact_pro})`):
  `lStarF_ge_half_rank_sub_one_mul_minPosSingularValueVec`,
  `isUniqueExactLStarFSol_of_isUniqueMinRankSol`.

## Formalization Notes

See `README.md#formalization-notes`: Section 1.2 uncoupled column-set equality
(`HaveColSetSimultaneousSVD`) does not imply the coupled permutation factorizations
(`HaveSimultaneousOrderedSVD`) used in Section 2.1; both are formalized here alongside
`HaveSimultaneousOrderedSVD.haveColSetSimultaneousSVD`.
-/

@[expose] public section

namespace LowRankLStarF

open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. Simultaneous Ordered SVD and Locally Sparse Feasible Set -/

section SimultaneousSVDDefs

/-- Coupled simultaneous ordered singular value decomposition predicate for two `m × n` real
matrices `X` and `Y` sharing orthogonal factors `U ∈ O(m)`, `V ∈ O(n)`, and permutation `π` of
`Fin (min m n)`: `X = U * rectDiag m n (singularValuesVec X) * Vᵀ` and
`Y = U * rectDiag m n (singularValuesVec Y ∘ π) * Vᵀ`. -/
def HaveSimultaneousOrderedSVDWith {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (π : Equiv.Perm (Fin (min m n))) : Prop :=
  U ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧ V ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
    X = U * rectDiag m n (singularValuesVec X) * Vᵀ ∧
    Y = U * rectDiag m n (singularValuesVec Y ∘ π) * Vᵀ

/-- Definitional unfolding of `LowRankLStarF.HaveSimultaneousOrderedSVDWith`. -/
theorem haveSimultaneousOrderedSVDWith_def {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℝ)
    (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (π : Equiv.Perm (Fin (min m n))) :
    HaveSimultaneousOrderedSVDWith X Y U V π =
      (U ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧ V ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
        X = U * rectDiag m n (singularValuesVec X) * Vᵀ ∧
        Y = U * rectDiag m n (singularValuesVec Y ∘ π) * Vᵀ) := rfl

@[simp, grind =]
theorem haveSimultaneousOrderedSVDWith_iff {m n : ℕ} {X Y : Matrix (Fin m) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    {π : Equiv.Perm (Fin (min m n))} :
    HaveSimultaneousOrderedSVDWith X Y U V π ↔
      U ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧ V ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
        X = U * rectDiag m n (singularValuesVec X) * Vᵀ ∧
        Y = U * rectDiag m n (singularValuesVec Y ∘ π) * Vᵀ := Iff.rfl

/-- Two `m × n` real matrices `X` and `Y` have a coupled simultaneous ordered SVD if there exist
`U ∈ O(m)`, `V ∈ O(n)`, and `π : Equiv.Perm (Fin (min m n))` satisfying
`HaveSimultaneousOrderedSVDWith X Y U V π`. -/
def HaveSimultaneousOrderedSVD {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ U V π, HaveSimultaneousOrderedSVDWith X Y U V π

/-- Definitional unfolding of `LowRankLStarF.HaveSimultaneousOrderedSVD`. -/
theorem haveSimultaneousOrderedSVD_def {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℝ) :
    HaveSimultaneousOrderedSVD X Y = ∃ U V π, HaveSimultaneousOrderedSVDWith X Y U V π := rfl

@[simp, grind =]
theorem haveSimultaneousOrderedSVD_iff {m n : ℕ} {X Y : Matrix (Fin m) (Fin n) ℝ} :
    HaveSimultaneousOrderedSVD X Y ↔ ∃ U V π, HaveSimultaneousOrderedSVDWith X Y U V π := Iff.rfl

/-- Uncoupled column-set simultaneous SVD predicate: there exist ordered orthogonal SVD
factorizations `X = UX * rectDiag m n (singularValuesVec X) * VXᵀ` and
`Y = UY * rectDiag m n (singularValuesVec Y) * VYᵀ` whose left column sets agree and whose right
column sets agree. -/
def HaveColSetSimultaneousSVD {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℝ) : Prop :=
  ∃ (UX UY : Matrix (Fin m) (Fin m) ℝ) (VX VY : Matrix (Fin n) (Fin n) ℝ),
    UX ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧ UY ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
      VX ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ VY ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
      X = UX * rectDiag m n (singularValuesVec X) * VXᵀ ∧
      Y = UY * rectDiag m n (singularValuesVec Y) * VYᵀ ∧
      Set.range (fun j i ↦ UX i j) = Set.range (fun j i ↦ UY i j) ∧
      Set.range (fun j i ↦ VX i j) = Set.range (fun j i ↦ VY i j)

/-- Definitional unfolding of `LowRankLStarF.HaveColSetSimultaneousSVD`. -/
theorem haveColSetSimultaneousSVD_def {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℝ) :
    HaveColSetSimultaneousSVD X Y =
      ∃ (UX UY : Matrix (Fin m) (Fin m) ℝ) (VX VY : Matrix (Fin n) (Fin n) ℝ),
        UX ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧ UY ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
          VX ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ VY ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
          X = UX * rectDiag m n (singularValuesVec X) * VXᵀ ∧
          Y = UY * rectDiag m n (singularValuesVec Y) * VYᵀ ∧
          Set.range (fun j i ↦ UX i j) = Set.range (fun j i ↦ UY i j) ∧
          Set.range (fun j i ↦ VX i j) = Set.range (fun j i ↦ VY i j) := rfl

@[simp, grind =]
theorem haveColSetSimultaneousSVD_iff {m n : ℕ} {X Y : Matrix (Fin m) (Fin n) ℝ} :
    HaveColSetSimultaneousSVD X Y ↔
      ∃ (UX UY : Matrix (Fin m) (Fin m) ℝ) (VX VY : Matrix (Fin n) (Fin n) ℝ),
        UX ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧ UY ∈ Matrix.orthogonalGroup (Fin m) ℝ ∧
          VX ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧ VY ∈ Matrix.orthogonalGroup (Fin n) ℝ ∧
          X = UX * rectDiag m n (singularValuesVec X) * VXᵀ ∧
          Y = UY * rectDiag m n (singularValuesVec Y) * VYᵀ ∧
          Set.range (fun j i ↦ UX i j) = Set.range (fun j i ↦ UY i j) ∧
          Set.range (fun j i ↦ VX i j) = Set.range (fun j i ↦ VY i j) := Iff.rfl

/-- Every matrix has a coupled simultaneous ordered SVD with itself. -/
theorem haveSimultaneousOrderedSVD_self {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ) :
    HaveSimultaneousOrderedSVD X X := by
  obtain ⟨U, V, hU, hV, hX⟩ := exists_fullSVD_singularValuesVec X
  exact ⟨U, V, Equiv.refl _, hU, hV, hX, hX⟩

private def extendPerm {q p : ℕ} (hqp : q ≤ p) (σ : Equiv.Perm (Fin q)) : Equiv.Perm (Fin p) where
  toFun i := if h : i.1 < q then Fin.castLE hqp (σ ⟨i.1, h⟩) else i
  invFun i := if h : i.1 < q then Fin.castLE hqp (σ.symm ⟨i.1, h⟩) else i
  left_inv i := by
    by_cases h : i.1 < q
    · have h' : (Fin.castLE hqp (σ ⟨i.1, h⟩)).1 < q := (σ ⟨i.1, h⟩).2
      simp only [h, ↓reduceDIte, h']
      apply Fin.ext; change (σ.symm (σ ⟨i.1, h⟩)).1 = i.1; rw [Equiv.symm_apply_apply]
    · simp only [h, ↓reduceDIte]
  right_inv i := by
    by_cases h : i.1 < q
    · have h' : (Fin.castLE hqp (σ.symm ⟨i.1, h⟩)).1 < q := (σ.symm ⟨i.1, h⟩).2
      simp only [h, ↓reduceDIte, h']
      apply Fin.ext; change (σ (σ.symm ⟨i.1, h⟩)).1 = i.1; rw [Equiv.apply_symm_apply]
    · simp only [h, ↓reduceDIte]

private lemma extendPerm_castLE {q p : ℕ} (hqp : q ≤ p) (σ : Equiv.Perm (Fin q)) (k : Fin q) :
    extendPerm hqp σ (Fin.castLE hqp k) = Fin.castLE hqp (σ k) := by
  have hk : (Fin.castLE hqp k).1 < q := k.2
  simp only [extendPerm, Equiv.coe_fn_mk, hk, ↓reduceDIte]; rfl

private lemma submatrix_perm_mem_orthogonalGroup {p : ℕ} {Q : Matrix (Fin p) (Fin p) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin p) ℝ) (τ : Equiv.Perm (Fin p)) :
    Q.submatrix id τ ∈ Matrix.orthogonalGroup (Fin p) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff'] at hQ ⊢
  ext a b
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.submatrix_apply, id_eq,
    Matrix.one_apply, τ.injective.eq_iff] using congrFun (congrFun hQ (τ a)) (τ b)

private lemma mul_rectDiag_submatrix_extendPerm {m n : ℕ}
    (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
    (π : Equiv.Perm (Fin (min m n))) (w : Fin (min m n) → ℝ) :
    (U.submatrix id (extendPerm (min_le_left m n) π.symm)) * rectDiag m n w *
        (V.submatrix id (extendPerm (min_le_right m n) π.symm))ᵀ =
      U * rectDiag m n (w ∘ π) * Vᵀ := by
  ext i j
  rw [mul_rectDiag_mul_transpose_eq_compact, mul_rectDiag_mul_transpose_eq_compact,
    Matrix.FullSVD.toThin_def, Matrix.FullSVD.toThin_def, Matrix.CompactSVD.eval_apply,
    Matrix.CompactSVD.eval_apply]
  simp only [Matrix.submatrix_apply, id_eq, Function.comp_apply, extendPerm_castLE]
  exact (Equiv.sum_comp π fun x ↦
    U i (Fin.castLE (min_le_left m n) (π.symm x)) * w x *
      V j (Fin.castLE (min_le_right m n) (π.symm x))).symm.trans
    (Finset.sum_congr rfl fun _ _ ↦ by simp only [Equiv.symm_apply_apply])

/-- Symmetry of `LowRankLStarF.HaveSimultaneousOrderedSVD`: permuting the leading `min m n` columns
of `U` and `V` along `π.symm` exchanges the roles of `X` and `Y`. -/
theorem HaveSimultaneousOrderedSVD.symm {m n : ℕ} {X Y : Matrix (Fin m) (Fin n) ℝ}
    (h : HaveSimultaneousOrderedSVD X Y) : HaveSimultaneousOrderedSVD Y X := by
  rcases h with ⟨U, V, π, hU, hV, hX, hY⟩
  refine ⟨U.submatrix id (extendPerm (min_le_left m n) π.symm),
    V.submatrix id (extendPerm (min_le_right m n) π.symm), π.symm,
    submatrix_perm_mem_orthogonalGroup hU _, submatrix_perm_mem_orthogonalGroup hV _,
    by rw [mul_rectDiag_submatrix_extendPerm, ← hY], ?_⟩
  rw [mul_rectDiag_submatrix_extendPerm]
  have hcomp : (singularValuesVec X ∘ π.symm) ∘ π = singularValuesVec X := by ext k; simp
  rw [hcomp, ← hX]

/-- Commutativity equivalence for `LowRankLStarF.HaveSimultaneousOrderedSVD`. -/
theorem haveSimultaneousOrderedSVD_comm {m n : ℕ} {X Y : Matrix (Fin m) (Fin n) ℝ} :
    HaveSimultaneousOrderedSVD X Y ↔ HaveSimultaneousOrderedSVD Y X :=
  ⟨HaveSimultaneousOrderedSVD.symm, HaveSimultaneousOrderedSVD.symm⟩

/-- Every coupled simultaneous ordered SVD induces an uncoupled column-set simultaneous SVD by
applying the same leading-block column permutation to both `U` and `V`. -/
theorem HaveSimultaneousOrderedSVD.haveColSetSimultaneousSVD {m n : ℕ}
    {X Y : Matrix (Fin m) (Fin n) ℝ} (h : HaveSimultaneousOrderedSVD X Y) :
    HaveColSetSimultaneousSVD X Y := by
  rcases h with ⟨U, V, π, hU, hV, hX, hY⟩
  let τU := extendPerm (min_le_left m n) π.symm
  let τV := extendPerm (min_le_right m n) π.symm
  exact ⟨U, U.submatrix id τU, V, V.submatrix id τV, hU,
    submatrix_perm_mem_orthogonalGroup hU τU, hV, submatrix_perm_mem_orthogonalGroup hV τV,
    hX, by rw [mul_rectDiag_submatrix_extendPerm, ← hY],
    (τU.surjective.range_comp (fun j i ↦ U i j)).symm,
    (τV.surjective.range_comp (fun j i ↦ V i j)).symm⟩

private lemma isSymm_conj_rectDiag {p q : ℕ} (Q : Matrix (Fin p) (Fin p) ℝ)
    (u v : Fin (min p q) → ℝ) : (Q * (rectDiag p q u * (rectDiag p q v)ᵀ) * Qᵀ).IsSymm := by
  have hsymm : (rectDiag p q u * (rectDiag p q v)ᵀ)ᵀ = rectDiag p q u * (rectDiag p q v)ᵀ := by
    ext i₁ i₂; simp only [Matrix.transpose_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [rectDiag_apply, rectDiag_apply, rectDiag_apply, rectDiag_apply]
    by_cases h1 : i₁.1 = j.1 <;> by_cases h2 : i₂.1 = j.1
    · have hi : i₁ = i₂ := Fin.ext (h1.trans h2.symm); subst hi; rfl
    · rw [dite_eq_right h2, dite_eq_left h1, dite_eq_right h2, zero_mul, mul_zero]
    · rw [dite_eq_left h2, dite_eq_right h1, dite_eq_right h1, mul_zero, zero_mul]
    · rw [dite_eq_right h2, zero_mul, dite_eq_right h1, zero_mul]
  rw [Matrix.IsSymm]
  calc (Q * (rectDiag p q u * (rectDiag p q v)ᵀ) * Qᵀ)ᵀ
      = Q * (rectDiag p q u * (rectDiag p q v)ᵀ)ᵀ * Qᵀ := by
        simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    _ = Q * (rectDiag p q u * (rectDiag p q v)ᵀ) * Qᵀ := by rw [hsymm]

/-- Necessary symmetry invariant for coupled simultaneous ordered SVDs: `X * Yᵀ` is symmetric. -/
theorem HaveSimultaneousOrderedSVDWith.mul_transpose_isSymm {m n : ℕ}
    {X Y : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin m) ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} {π : Equiv.Perm (Fin (min m n))}
    (h : HaveSimultaneousOrderedSVDWith X Y U V π) : (X * Yᵀ).IsSymm := by
  rcases h with ⟨_, hV, hX, hY⟩
  have hVl : Vᵀ * V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hV
  have hprod : X * Yᵀ =
      U * (rectDiag m n (singularValuesVec X) *
        (rectDiag m n (singularValuesVec Y ∘ π))ᵀ) * Uᵀ := by
    conv_lhs => rw [hX, hY]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Vᵀ V, hVl, Matrix.one_mul]
  rw [hprod]; exact isSymm_conj_rectDiag U _ _

/-- Necessary symmetry invariant for coupled simultaneous ordered SVDs: `Xᵀ * Y` is symmetric. -/
theorem HaveSimultaneousOrderedSVDWith.transpose_mul_isSymm {m n : ℕ}
    {X Y : Matrix (Fin m) (Fin n) ℝ} {U : Matrix (Fin m) (Fin m) ℝ}
    {V : Matrix (Fin n) (Fin n) ℝ} {π : Equiv.Perm (Fin (min m n))}
    (h : HaveSimultaneousOrderedSVDWith X Y U V π) : (Xᵀ * Y).IsSymm := by
  rcases h with ⟨hU, _, hX, hY⟩
  have hUl : Uᵀ * U = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin m) ℝ).mp hU
  have hprod : Xᵀ * Y =
      V * (rectDiag n m (singularValuesVec X ∘ Fin.cast (min_comm n m)) *
        (rectDiag n m ((singularValuesVec Y ∘ π) ∘ Fin.cast (min_comm n m)))ᵀ) * Vᵀ := by
    conv_lhs => rw [hX, hY]
    simp only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc Uᵀ U, hUl, Matrix.one_mul, ← rectDiag_transpose, ← rectDiag_transpose,
      Matrix.transpose_transpose]
  rw [hprod]; exact isSymm_conj_rectDiag V _ _

/-- The set $\mathcal{F}_L$ of locally sparse feasible solutions of $A(X) = b$: matrices
`X ∈ feasibleSet A b` admitting no distinct `Y ∈ feasibleSet A b \ {X}` with a coupled
simultaneous ordered SVD `(U, V, π)` satisfying
`Function.support (singularValuesVec Y ∘ π) ⊆ Function.support (singularValuesVec X)`. -/
def locallySparseSet {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l))
    (b : EuclideanSpace ℝ (Fin l)) : Set (Matrix (Fin m) (Fin n) ℝ) :=
  {X ∈ feasibleSet A b |
    ¬ ∃ Y ∈ feasibleSet A b \ {X}, ∃ U V π, HaveSimultaneousOrderedSVDWith X Y U V π ∧
      Function.support (singularValuesVec Y ∘ π) ⊆ Function.support (singularValuesVec X)}

/-- Definitional unfolding of `LowRankLStarF.locallySparseSet`. -/
theorem locallySparseSet_def {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l))
    (b : EuclideanSpace ℝ (Fin l)) :
    locallySparseSet A b =
      {X ∈ feasibleSet A b |
        ¬ ∃ Y ∈ feasibleSet A b \ {X}, ∃ U V π, HaveSimultaneousOrderedSVDWith X Y U V π ∧
          Function.support (singularValuesVec Y ∘ π) ⊆
            Function.support (singularValuesVec X)} := rfl

@[simp, grind =]
theorem mem_locallySparseSet_iff {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} {X : Matrix (Fin m) (Fin n) ℝ} :
    X ∈ locallySparseSet A b ↔
      X ∈ feasibleSet A b ∧
        ¬ ∃ Y ∈ feasibleSet A b \ {X}, ∃ U V π, HaveSimultaneousOrderedSVDWith X Y U V π ∧
          Function.support (singularValuesVec Y ∘ π) ⊆
            Function.support (singularValuesVec X) := Iff.rfl

/-- Every locally sparse feasible matrix belongs to `feasibleSet A b`. -/
theorem locallySparseSet_subset_feasibleSet {m n l : ℕ}
    (A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l))
    (b : EuclideanSpace ℝ (Fin l)) : locallySparseSet A b ⊆ feasibleSet A b :=
  fun _ h ↦ h.1

end SimultaneousSVDDefs

/-! ### 2. Neighborhood Support Strictness for Locally Sparse Solutions -/

section NeighborhoodSupport

/-- For every locally sparse feasible matrix `X ∈ locallySparseSet A b`, there exists a radius
`δX > 0` such that any feasible `Y ∈ feasibleSet A b` sharing a coupled simultaneous ordered SVD
`(U, V, π)` with `X` and satisfying `0 < frobNorm (Y - X) < δX` strictly enlarges the singular
value support: `Function.support (singularValuesVec X) ⊂
Function.support (singularValuesVec Y ∘ π)`. -/
theorem exists_pos_ssubset_support_of_mem_locallySparseSet {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : X ∈ locallySparseSet A b) :
    ∃ δX > 0, ∀ Y ∈ feasibleSet A b,
      ∀ (U : Matrix (Fin m) (Fin m) ℝ) (V : Matrix (Fin n) (Fin n) ℝ)
        (π : Equiv.Perm (Fin (min m n))),
        HaveSimultaneousOrderedSVDWith X Y U V π →
          0 < frobNorm (Y - X) → frobNorm (Y - X) < δX →
            Function.support (singularValuesVec X) ⊂
              Function.support (singularValuesVec Y ∘ π) := by
  by_cases hX0 : X = 0
  · refine ⟨1, one_pos, fun Y _ U V π hSVD hpos _ ↦ ?_⟩
    subst hX0
    have hemp : Function.support (singularValuesVec (0 : Matrix (Fin m) (Fin n) ℝ)) = ∅ := by
      ext i; simp only [Set.mem_empty_iff_false, iff_false]; intro hi
      have hlt := (support_singularValuesVec_iff_lt_rank (0 : Matrix (Fin m) (Fin n) ℝ) i).mp hi
      simp at hlt
    rw [hemp]
    refine Set.ssubset_iff_subset_ne.mpr ⟨Set.empty_subset _, fun hEq ↦ ?_⟩
    have hY0 : Y ≠ 0 := by intro hYz; subst hYz; simp at hpos
    have hcomp0 : singularValuesVec Y ∘ π = 0 := by
      ext k; by_contra hne
      have hk : k ∈ Function.support (singularValuesVec Y ∘ π) := hne
      rw [← hEq] at hk; exact hk
    exact hY0 (by rw [hSVD.2.2.2, hcomp0, map_zero, Matrix.mul_zero, Matrix.zero_mul])
  · refine ⟨minPosSingularValueVec X, minPosSingularValueVec_pos hX0,
      fun Y hY U V π hSVD hpos hlt ↦ ?_⟩
    rcases hSVD with ⟨hU, hV, hXeq, hYeq⟩
    have hsub : Function.support (singularValuesVec X) ⊆
        Function.support (singularValuesVec Y ∘ π) := by
      intro i hi
      have hdiff : X - Y =
          U * rectDiag m n (singularValuesVec X - singularValuesVec Y ∘ π) * Vᵀ := by
        conv_lhs => rw [hXeq, hYeq]
        rw [← Matrix.sub_mul, ← Matrix.mul_sub, ← map_sub]
      have hsq_le :
          (singularValuesVec X i - (singularValuesVec Y ∘ π) i) ^ 2 ≤ frobNorm (Y - X) ^ 2 := by
        rw [← frobNorm_sub_comm X Y, hdiff, frobNorm_sq_mul_rectDiag_mul_transpose hU hV]
        exact Finset.single_le_sum (f := fun k ↦
          (singularValuesVec X k - (singularValuesVec Y ∘ π) k) ^ 2)
          (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      have habs_le : |singularValuesVec X i - (singularValuesVec Y ∘ π) i| ≤ frobNorm (Y - X) := by
        have hsqrt := Real.sqrt_le_sqrt hsq_le
        rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq (frobNorm_nonneg _)] at hsqrt
      have hy_pos : 0 < (singularValuesVec Y ∘ π) i := by
        linarith [minPosSingularValueVec_le_of_mem_support hi,
          le_abs_self (singularValuesVec X i - (singularValuesVec Y ∘ π) i)]
      exact Function.mem_support.mpr (ne_of_gt hy_pos)
    refine Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun heq ↦ ?_⟩
    have hYX : Y ≠ X := by intro hEq; subst hEq; simp [sub_self] at hpos
    exact hX.2 ⟨Y, ⟨hY, hYX⟩, U, V, π, ⟨hU, hV, hXeq, hYeq⟩, heq.symm.subset⟩

end NeighborhoodSupport

/-! ### 3. Optimality Inclusions and Strict Rank-$L_{*-F}$ Descent into $\mathcal{F}_L$ -/

section OptimalityAndDescent

private lemma card_filter_ne_zero_lt_of_ssubset_support {d : ℕ} {w u : Fin d → ℝ}
    (hsub : Function.support w ⊂ Function.support u) :
    (Finset.univ.filter fun k : Fin d ↦ w k ≠ 0).card <
      (Finset.univ.filter fun k : Fin d ↦ u k ≠ 0).card := by
  refine Finset.card_lt_card ⟨fun k hk ↦ ?_, fun hle ↦ hsub.2 fun k hk ↦ ?_⟩
  · rw [Finset.mem_filter] at hk ⊢; exact ⟨Finset.mem_univ _, hsub.1 hk.2⟩
  · exact (Finset.mem_filter.mp (hle (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩))).2

private lemma exists_feasible_rank_lt_of_ray {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} {X Y : Matrix (Fin m) (Fin n) ℝ}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    {π : Equiv.Perm (Fin (min m n))} {dir : Fin (min m n) → ℝ}
    (hX_feas : X ∈ feasibleSet A b) (hY_feas : Y ∈ feasibleSet A b)
    (hSVD : HaveSimultaneousOrderedSVDWith X Y U V π)
    (hsupp : Function.support (singularValuesVec Y ∘ π) ⊆ Function.support (singularValuesVec X))
    (hdir : dir = singularValuesVec X - singularValuesVec Y ∘ π ∨
      dir = singularValuesVec Y ∘ π - singularValuesVec X)
    (hex : ∃ k, 0 < dir k) :
    ∃ (t : ℝ) (w : Fin (min m n) → ℝ),
      0 < t ∧ (∀ k, 0 ≤ w k) ∧ (∀ k, w k = singularValuesVec X k - t * dir k) ∧
        U * rectDiag m n w * Vᵀ ∈ feasibleSet A b ∧
        (U * rectDiag m n w * Vᵀ).rank < X.rank := by
  classical
  let u := singularValuesVec X
  let v := singularValuesVec Y ∘ π
  have hu_nn : ∀ k, 0 ≤ u k := singularValuesVec_nonneg X
  have hsupp0 : ∀ k, u k = 0 → dir k = 0 := fun k hu0 ↦ by
    have hv0 : v k = 0 := Function.notMem_support.mp fun hv ↦ absurd hu0 (hsupp hv)
    have hu0' : singularValuesVec X k = 0 := hu0
    have hv0' : (singularValuesVec Y ∘ π) k = 0 := hv0
    rcases hdir with rfl | rfl <;> simp only [Pi.sub_apply, hu0', hv0', sub_self]
  let S := Finset.univ.filter fun k : Fin (min m n) ↦ 0 < dir k
  rcases hex with ⟨k₀, hk₀⟩
  have hSne : S.Nonempty := ⟨k₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk₀⟩⟩
  obtain ⟨kstar, hk_mem, hk_min⟩ := Finset.exists_min_image S (fun k ↦ u k / dir k) hSne
  have hk_dir : 0 < dir kstar := (Finset.mem_filter.mp hk_mem).2
  have hk_u : 0 < u kstar :=
    lt_of_le_of_ne (hu_nn kstar) fun h0 ↦ absurd (hsupp0 kstar h0.symm) hk_dir.ne'
  let t : ℝ := u kstar / dir kstar
  have ht_pos : 0 < t := div_pos hk_u hk_dir
  let w : Fin (min m n) → ℝ := fun k ↦ u k - t * dir k
  have hw_nn : ∀ k, 0 ≤ w k := fun k ↦ by
    by_cases hlt : 0 < dir k
    · have htle : t ≤ u k / dir k := hk_min k (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
      exact sub_nonneg.mpr ((le_div_iff₀ hlt).mp htle)
    · nlinarith [hu_nn k, le_of_not_gt hlt]
  have hw_ssub : Function.support w ⊂ Function.support u := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨fun k hk ↦ ?_, fun heq ↦ ?_⟩
    · by_contra hu0
      have huk : u k = 0 := Function.notMem_support.mp hu0
      exact hk (by simp [w, huk, hsupp0 k huk])
    · have hkw : kstar ∈ Function.support w := heq ▸ (ne_of_gt hk_u : kstar ∈ Function.support u)
      exact hkw (by simp [w, t, div_mul_cancel₀ _ hk_dir.ne'])
  have hwv : w = u - t • dir := by ext k; rfl
  have hM : U * rectDiag m n w * Vᵀ = X - t • (U * rectDiag m n dir * Vᵀ) := by
    conv_rhs => rw [hSVD.2.2.1]
    change U * rectDiag m n w * Vᵀ = U * rectDiag m n u * Vᵀ - t • (U * rectDiag m n dir * Vᵀ)
    rw [hwv, map_sub, map_smul]
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hZ_feas : U * rectDiag m n w * Vᵀ ∈ feasibleSet A b := by
    rw [mem_feasibleSet_iff, hM, map_sub, map_smul, mem_feasibleSet_iff.mp hX_feas]
    rcases hdir with rfl | rfl
    · have hd : U * rectDiag m n (u - v) * Vᵀ = X - Y := by
        rw [hSVD.2.2.1, hSVD.2.2.2, ← Matrix.sub_mul, ← Matrix.mul_sub, ← map_sub]
      rw [hd, map_sub, mem_feasibleSet_iff.mp hX_feas, mem_feasibleSet_iff.mp hY_feas,
        sub_self, smul_zero, sub_zero]
    · have hd : U * rectDiag m n (v - u) * Vᵀ = Y - X := by
        rw [hSVD.2.2.1, hSVD.2.2.2, ← Matrix.sub_mul, ← Matrix.mul_sub, ← map_sub]
      rw [hd, map_sub, mem_feasibleSet_iff.mp hY_feas, mem_feasibleSet_iff.mp hX_feas,
        sub_self, smul_zero, sub_zero]
  have hZ_rk : (U * rectDiag m n w * Vᵀ).rank < X.rank := by
    rw [rank_mul_rectDiag_mul_transpose hSVD.1 hSVD.2.1, rank_eq_card_support_singularValuesVec]
    exact card_filter_ne_zero_lt_of_ssubset_support hw_ssub
  exact ⟨t, w, ht_pos, hw_nn, fun _ ↦ rfl, hZ_feas, hZ_rk⟩

private lemma frobNorm_sq_eq_sum_sq_entries {m n : ℕ} (M : Matrix (Fin m) (Fin n) ℝ) :
    frobNorm M ^ 2 = ∑ i : Fin m, ∑ j : Fin n, M i j ^ 2 := by
  rw [frobNorm_def, ← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
  simp only [sq]

private lemma frobNorm_smul_eq_of_frobNorm_add_eq {m n : ℕ}
    {P Q : Matrix (Fin m) (Fin n) ℝ} (heq : frobNorm (P + Q) = frobNorm P + frobNorm Q) :
    frobNorm Q • P = frobNorm P • Q := by
  let a := frobNorm P
  let b := frobNorm Q
  have hP : ∑ i, ∑ j, P i j ^ 2 = a ^ 2 := (frobNorm_sq_eq_sum_sq_entries P).symm
  have hQ : ∑ i, ∑ j, Q i j ^ 2 = b ^ 2 := (frobNorm_sq_eq_sum_sq_entries Q).symm
  have hPQ : ∑ i, ∑ j, (P i j + Q i j) ^ 2 = (a + b) ^ 2 := by
    rw [← heq, frobNorm_sq_eq_sum_sq_entries]; rfl
  have hdiff_sq : frobNorm (b • P - a • Q) ^ 2 = 0 := by
    calc frobNorm (b • P - a • Q) ^ 2
        = ∑ i, ∑ j, (b ^ 2 * P i j ^ 2 + a ^ 2 * Q i j ^ 2 -
            a * b * ((P i j + Q i j) ^ 2 - P i j ^ 2 - Q i j ^ 2)) := by
          rw [frobNorm_sq_eq_sum_sq_entries]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
      _ = b ^ 2 * (∑ i, ∑ j, P i j ^ 2) + a ^ 2 * (∑ i, ∑ j, Q i j ^ 2) -
            a * b * ((∑ i, ∑ j, (P i j + Q i j) ^ 2) -
              (∑ i, ∑ j, P i j ^ 2) - (∑ i, ∑ j, Q i j ^ 2)) := by
          simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 0 := by rw [hP, hQ, hPQ]; ring
  exact sub_eq_zero.mp (frobNorm_eq_zero_iff.mp (sq_eq_zero_iff.mp hdiff_sq))

private lemma frobNorm_add_lt_of_feasible_ker {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} {Z D : Matrix (Fin m) (Fin n) ℝ} {c : ℝ}
    (hb : b ≠ 0) (hZ : A Z = b) (hD_ker : A D = 0) (hD_ne : D ≠ 0) (hc : 0 < c) :
    frobNorm (Z + c • D) < frobNorm Z + c * frobNorm D := by
  have hsmul : frobNorm (c • D) = c * frobNorm D := by rw [frobNorm_smul, abs_of_pos hc]
  rw [← hsmul]
  refine lt_of_le_of_ne (frobNorm_add_le Z (c • D)) fun heq ↦ ?_
  have hA := congrArg A (frobNorm_smul_eq_of_frobNorm_add_eq heq)
  rw [map_smul, map_smul, map_smul, hZ, hD_ker, smul_zero, smul_zero] at hA
  have hnorm_ne : frobNorm (c • D) ≠ 0 := frobNorm_eq_zero_iff.not.mpr (smul_ne_zero hc.ne' hD_ne)
  exact hb ((smul_eq_zero.mp hA).resolve_left hnorm_ne)

private lemma frobNorm_convex_lt_of_feasible_ne {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} {Z₁ Z₂ : Matrix (Fin m) (Fin n) ℝ} {θ : ℝ}
    (hb : b ≠ 0) (hZ₁ : A Z₁ = b) (hZ₂ : A Z₂ = b) (hne : Z₁ ≠ Z₂)
    (hθ₀ : 0 < θ) (hθ₁ : θ < 1) :
    frobNorm (θ • Z₁ + (1 - θ) • Z₂) < θ * frobNorm Z₁ + (1 - θ) * frobNorm Z₂ := by
  have h1θ : 0 < 1 - θ := sub_pos.mpr hθ₁
  have hs1 : frobNorm (θ • Z₁) = θ * frobNorm Z₁ := by rw [frobNorm_smul, abs_of_pos hθ₀]
  have hs2 : frobNorm ((1 - θ) • Z₂) = (1 - θ) * frobNorm Z₂ := by
    rw [frobNorm_smul, abs_of_pos h1θ]
  rw [← hs1, ← hs2]
  refine lt_of_le_of_ne (frobNorm_add_le (θ • Z₁) ((1 - θ) • Z₂)) fun heq ↦ ?_
  have hrel := frobNorm_smul_eq_of_frobNorm_add_eq heq
  rw [smul_smul, smul_smul] at hrel
  have hA := congrArg A hrel
  rw [map_smul, map_smul, hZ₁, hZ₂, ← sub_eq_zero, ← sub_smul] at hA
  have hscalar_eq : frobNorm ((1 - θ) • Z₂) * θ = frobNorm (θ • Z₁) * (1 - θ) :=
    sub_eq_zero.mp ((smul_eq_zero.mp hA).resolve_right hb)
  have hZ₂_ne : Z₂ ≠ 0 := by intro h0; subst h0; simp at hZ₂; exact hb hZ₂.symm
  have hcoef_ne : frobNorm ((1 - θ) • Z₂) * θ ≠ 0 :=
    mul_ne_zero (frobNorm_eq_zero_iff.not.mpr (smul_ne_zero h1θ.ne' hZ₂_ne)) hθ₀.ne'
  rw [← hscalar_eq] at hrel
  exact hne ((smul_right_inj hcoef_ne).mp hrel)

private lemma lStarF_lt_of_nonneg_ray {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)}
    {U : Matrix (Fin m) (Fin m) ℝ} {V : Matrix (Fin n) (Fin n) ℝ}
    {u w d : Fin (min m n) → ℝ} {c : ℝ}
    (hb : b ≠ 0)
    (hU : U ∈ Matrix.orthogonalGroup (Fin m) ℝ) (hV : V ∈ Matrix.orthogonalGroup (Fin n) ℝ)
    (hu_nn : ∀ k, 0 ≤ u k) (hw_nn : ∀ k, 0 ≤ w k) (hd_nn : ∀ k, 0 ≤ d k)
    (hdecomp : ∀ k, u k = w k + c * d k) (hc : 0 < c)
    (hZ_feas : A (U * rectDiag m n w * Vᵀ) = b)
    (hD_ker : A (U * rectDiag m n d * Vᵀ) = 0)
    (hD_ne : U * rectDiag m n d * Vᵀ ≠ 0) :
    lStarF (U * rectDiag m n w * Vᵀ) < lStarF (U * rectDiag m n u * Vᵀ) := by
  let Z := U * rectDiag m n w * Vᵀ
  let D := U * rectDiag m n d * Vᵀ
  let Y := U * rectDiag m n u * Vᵀ
  have hY_eq : Y = Z + c • D := by
    have hu_vec : u = w + c • d := by ext k; exact hdecomp k
    change U * rectDiag m n u * Vᵀ = Z + c • D
    rw [hu_vec, map_add, map_smul]
    simp only [Z, D, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hnuc_Y : Matrix.nuclearNorm Y = Matrix.nuclearNorm Z + c * Matrix.nuclearNorm D := by
    rw [nuclearNorm_mul_rectDiag_mul_transpose hU hV hu_nn,
      nuclearNorm_mul_rectDiag_mul_transpose hU hV hw_nn,
      nuclearNorm_mul_rectDiag_mul_transpose hU hV hd_nn, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ hdecomp k
  have hfrob_lt : frobNorm Y < frobNorm Z + c * frobNorm D := by
    rw [hY_eq]; exact frobNorm_add_lt_of_feasible_ker hb hZ_feas hD_ker hD_ne hc
  have hD_lStarF : 0 ≤ c * lStarF D := mul_nonneg hc.le (lStarF_nonneg D)
  rw [lStarF_def, lStarF_def, ← frobNorm_def, ← frobNorm_def]
  rw [lStarF_def, ← frobNorm_def] at hD_lStarF
  linarith

/-- If `b ≠ 0` and a feasible matrix `X ∈ feasibleSet A b` is not locally sparse, then there
exists a feasible matrix `Z ∈ feasibleSet A b` of strictly smaller rank and strictly smaller
$L_{*-F}$ objective value: `Z.rank < X.rank` and `lStarF Z < lStarF X`. -/
theorem exists_rank_lt_and_lStarF_lt_of_not_mem_locallySparseSet {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} {X : Matrix (Fin m) (Fin n) ℝ}
    (hb : b ≠ 0) (hX_feas : X ∈ feasibleSet A b) (hX_not : X ∉ locallySparseSet A b) :
    ∃ Z ∈ feasibleSet A b, Z.rank < X.rank ∧ lStarF Z < lStarF X := by
  rw [mem_locallySparseSet_iff, not_and, not_not] at hX_not
  obtain ⟨Y, ⟨hY_feas, hYX⟩, U, V, π, hSVD, hsupp⟩ := hX_not hX_feas
  rw [Set.mem_singleton_iff] at hYX
  let u := singularValuesVec X
  let v := singularValuesVec Y ∘ π
  have hu_nn : ∀ k, 0 ≤ u k := singularValuesVec_nonneg X
  have huv_ne : u ≠ v := fun heq ↦ hYX <| by
    rw [hSVD.2.2.1, hSVD.2.2.2]; change U * rectDiag m n v * Vᵀ = U * rectDiag m n u * Vᵀ; rw [heq]
  have hD_pos : U * rectDiag m n (u - v) * Vᵀ = X - Y := by
    rw [hSVD.2.2.1, hSVD.2.2.2, ← Matrix.sub_mul, ← Matrix.mul_sub, ← map_sub]
  have hD_neg : U * rectDiag m n (v - u) * Vᵀ = Y - X := by
    rw [hSVD.2.2.1, hSVD.2.2.2, ← Matrix.sub_mul, ← Matrix.mul_sub, ← map_sub]
  by_cases hex_gt : ∃ k, 0 < (u - v) k
  · obtain ⟨t, w₁, ht_pos, hw₁_nn, hw₁_eq, hZ₁_feas, hZ₁_rank⟩ :=
      exists_feasible_rank_lt_of_ray hX_feas hY_feas hSVD hsupp (Or.inl rfl) hex_gt
    by_cases hex_lt : ∃ k, 0 < (v - u) k
    · obtain ⟨s, w₂, hs_pos, hw₂_nn, hw₂_eq, hZ₂_feas, hZ₂_rank⟩ :=
        exists_feasible_rank_lt_of_ray hX_feas hY_feas hSVD hsupp (Or.inr rfl) hex_lt
      let Z₁ := U * rectDiag m n w₁ * Vᵀ
      let Z₂ := U * rectDiag m n w₂ * Vᵀ
      let θ : ℝ := s / (t + s)
      have hts_pos : 0 < t + s := add_pos ht_pos hs_pos
      have hθ₀ : 0 < θ := div_pos hs_pos hts_pos
      have hθ₁ : θ < 1 := (div_lt_one hts_pos).mpr (lt_add_of_pos_left s ht_pos)
      have hu_comb : ∀ k, u k = θ * w₁ k + (1 - θ) * w₂ k := fun k ↦ by
        rw [hw₁_eq k, hw₂_eq k]; change u k = θ * (u k - t * (u k - v k)) +
          (1 - θ) * (u k - s * (v k - u k)); dsimp only [θ]; field_simp; ring
      have hX_comb : X = θ • Z₁ + (1 - θ) • Z₂ := by
        have hu_vec : u = θ • w₁ + (1 - θ) • w₂ := by ext k; exact hu_comb k
        conv_lhs => rw [hSVD.2.2.1]
        change U * rectDiag m n u * Vᵀ = θ • Z₁ + (1 - θ) • Z₂
        rw [hu_vec, map_add, map_smul, map_smul]
        simp only [Z₁, Z₂, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      have hZ_ne : Z₁ ≠ Z₂ := fun hEq ↦ by
        have hw_eq := mul_rectDiag_mul_transpose_injective hSVD.1 hSVD.2.1 hEq
        apply huv_ne; ext k
        have hk := congrFun hw_eq k
        rw [hw₁_eq k, hw₂_eq k] at hk; simp only [Pi.sub_apply] at hk; nlinarith
      have hnuc_X :
          Matrix.nuclearNorm X = θ * Matrix.nuclearNorm Z₁ + (1 - θ) * Matrix.nuclearNorm Z₂ := by
        conv_lhs => rw [hSVD.2.2.1]
        rw [nuclearNorm_mul_rectDiag_mul_transpose hSVD.1 hSVD.2.1 hu_nn,
          nuclearNorm_mul_rectDiag_mul_transpose hSVD.1 hSVD.2.1 hw₁_nn,
          nuclearNorm_mul_rectDiag_mul_transpose hSVD.1 hSVD.2.1 hw₂_nn,
          Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ hu_comb k
      have hfrob_X : frobNorm X < θ * frobNorm Z₁ + (1 - θ) * frobNorm Z₂ := by
        rw [hX_comb]
        exact frobNorm_convex_lt_of_feasible_ne hb
          (mem_feasibleSet_iff.mp hZ₁_feas) (mem_feasibleSet_iff.mp hZ₂_feas) hZ_ne hθ₀ hθ₁
      have hlstar_strict : θ * lStarF Z₁ + (1 - θ) * lStarF Z₂ < lStarF X := by
        rw [lStarF_def, lStarF_def, lStarF_def, ← frobNorm_def, ← frobNorm_def, ← frobNorm_def]
        linarith
      by_cases hcmp : lStarF Z₁ ≤ lStarF Z₂
      · exact ⟨Z₁, hZ₁_feas, hZ₁_rank, by have := sub_pos.mpr hθ₁; nlinarith⟩
      · exact ⟨Z₂, hZ₂_feas, hZ₂_rank, by nlinarith⟩
    · refine ⟨U * rectDiag m n w₁ * Vᵀ, hZ₁_feas, hZ₁_rank, ?_⟩
      have hd_nn : ∀ k, 0 ≤ (u - v) k := fun k ↦ by
        have hk : (v - u) k ≤ 0 := le_of_not_gt fun hlt ↦ hex_lt ⟨k, hlt⟩
        simp only [Pi.sub_apply] at hk ⊢; linarith
      have hD_ker : A (U * rectDiag m n (u - v) * Vᵀ) = 0 := by
        rw [hD_pos, map_sub, mem_feasibleSet_iff.mp hX_feas, mem_feasibleSet_iff.mp hY_feas,
          sub_self]
      have hlt_obj := lStarF_lt_of_nonneg_ray hb hSVD.1 hSVD.2.1 hu_nn hw₁_nn hd_nn
        (fun k ↦ by have hk := hw₁_eq k; linarith) ht_pos (mem_feasibleSet_iff.mp hZ₁_feas)
        hD_ker (by rw [hD_pos]; exact sub_ne_zero.mpr (Ne.symm hYX))
      rwa [← hSVD.2.2.1] at hlt_obj
  · have hex_lt : ∃ k, 0 < (v - u) k := by
      by_contra hno_lt; apply huv_ne; ext k
      have h1 : (u - v) k ≤ 0 := le_of_not_gt fun hgt ↦ hex_gt ⟨k, hgt⟩
      have h2 : (v - u) k ≤ 0 := le_of_not_gt fun hlt ↦ hno_lt ⟨k, hlt⟩
      simp only [Pi.sub_apply] at h1 h2; linarith
    obtain ⟨s, w₂, hs_pos, hw₂_nn, hw₂_eq, hZ₂_feas, hZ₂_rank⟩ :=
      exists_feasible_rank_lt_of_ray hX_feas hY_feas hSVD hsupp (Or.inr rfl) hex_lt
    refine ⟨U * rectDiag m n w₂ * Vᵀ, hZ₂_feas, hZ₂_rank, ?_⟩
    have hd_nn : ∀ k, 0 ≤ (v - u) k := fun k ↦ by
      have hk : (u - v) k ≤ 0 := le_of_not_gt fun hgt ↦ hex_gt ⟨k, hgt⟩
      simp only [Pi.sub_apply] at hk ⊢; linarith
    have hD_ker : A (U * rectDiag m n (v - u) * Vᵀ) = 0 := by
      rw [hD_neg, map_sub, mem_feasibleSet_iff.mp hY_feas, mem_feasibleSet_iff.mp hX_feas, sub_self]
    have hlt_obj := lStarF_lt_of_nonneg_ray hb hSVD.1 hSVD.2.1 hu_nn hw₂_nn hd_nn
      (fun k ↦ by have hk := hw₂_eq k; linarith) hs_pos (mem_feasibleSet_iff.mp hZ₂_feas)
      hD_ker (by rw [hD_neg]; exact sub_ne_zero.mpr hYX)
    rwa [← hSVD.2.2.1] at hlt_obj

/-- Finite-step descent into `locallySparseSet A b`: when `b ≠ 0`, every feasible matrix
`Y ∈ feasibleSet A b` either already belongs to `locallySparseSet A b` or admits a locally sparse
feasible matrix `Z ∈ locallySparseSet A b` with `Z.rank < Y.rank` and `lStarF Z < lStarF Y`. -/
theorem mem_locallySparseSet_or_exists_mem_locallySparseSet_lStarF_lt {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} {Y : Matrix (Fin m) (Fin n) ℝ}
    (hb : b ≠ 0) (hY : Y ∈ feasibleSet A b) :
    Y ∈ locallySparseSet A b ∨
      ∃ Z ∈ locallySparseSet A b, Z.rank < Y.rank ∧ lStarF Z < lStarF Y := by
  suffices hrec : ∀ r : ℕ, ∀ M : Matrix (Fin m) (Fin n) ℝ,
      M.rank = r → M ∈ feasibleSet A b →
        M ∈ locallySparseSet A b ∨
          ∃ Z ∈ locallySparseSet A b, Z.rank < M.rank ∧ lStarF Z < lStarF M from
    hrec Y.rank Y rfl hY
  intro r
  induction r using Nat.strong_induction_on with
  | ind r ih =>
    intro M hMr hM_feas
    by_cases hM_loc : M ∈ locallySparseSet A b
    · exact Or.inl hM_loc
    · obtain ⟨M₁, hM₁_feas, hM₁_rank, hM₁_obj⟩ :=
        exists_rank_lt_and_lStarF_lt_of_not_mem_locallySparseSet hb hM_feas hM_loc
      rcases ih M₁.rank (hMr ▸ hM₁_rank) M₁ rfl hM₁_feas with hM₁_loc | ⟨Z, hZ_loc, hZ_rk, hZ_lt⟩
      · exact Or.inr ⟨M₁, hM₁_loc, hM₁_rank, hM₁_obj⟩
      · exact Or.inr ⟨Z, hZ_loc, hZ_rk.trans hM₁_rank, hZ_lt.trans hM₁_obj⟩

/-- Every global minimizer of the exact constrained $L_{*-F}$ problem over $A(X) = b$ with
$b \ne 0$ is locally sparse (`X ∈ locallySparseSet A b`). -/
theorem mem_locallySparseSet_of_isExactLStarFSol {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} {X : Matrix (Fin m) (Fin n) ℝ}
    (hb : b ≠ 0) (hX : IsExactLStarFSol A b X) : X ∈ locallySparseSet A b := by
  rw [isExactLStarFSol_def] at hX
  by_contra hnot
  obtain ⟨Z, hZ_feas, _, hZ_lt⟩ :=
    exists_rank_lt_and_lStarF_lt_of_not_mem_locallySparseSet hb hX.1 hnot
  exact not_lt_of_ge (hX.2 Z hZ_feas) hZ_lt

/-- Every global minimizer of the constrained rank-minimization problem over $A(X) = b$ is locally
sparse (`X ∈ locallySparseSet A b`). -/
theorem mem_locallySparseSet_of_isMinRankSol {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} {X : Matrix (Fin m) (Fin n) ℝ}
    (hX : IsMinRankSol A b X) : X ∈ locallySparseSet A b := by
  rw [isMinRankSol_def] at hX
  refine ⟨hX.1, ?_⟩
  rintro ⟨Y, ⟨hY_feas, hYX⟩, U, V, π, hSVD, hsupp⟩
  rw [Set.mem_singleton_iff] at hYX
  let u := singularValuesVec X
  let v := singularValuesVec Y ∘ π
  have huv_ne : u ≠ v := fun heq ↦ hYX <| by
    rw [hSVD.2.2.1, hSVD.2.2.2]; change U * rectDiag m n v * Vᵀ = U * rectDiag m n u * Vᵀ; rw [heq]
  by_cases hex_gt : ∃ k, 0 < (u - v) k
  · obtain ⟨_, w, _, _, _, hZ_feas, hZ_rk⟩ :=
      exists_feasible_rank_lt_of_ray hX.1 hY_feas hSVD hsupp (Or.inl rfl) hex_gt
    exact not_lt_of_ge (hX.2 _ hZ_feas) hZ_rk
  · have hex_lt : ∃ k, 0 < (v - u) k := by
      by_contra hno_lt; apply huv_ne; ext k
      have h1 : (u - v) k ≤ 0 := le_of_not_gt fun hgt ↦ hex_gt ⟨k, hgt⟩
      have h2 : (v - u) k ≤ 0 := le_of_not_gt fun hlt ↦ hno_lt ⟨k, hlt⟩
      simp only [Pi.sub_apply] at h1 h2; linarith
    obtain ⟨_, w, _, _, _, hZ_feas, hZ_rk⟩ :=
      exists_feasible_rank_lt_of_ray hX.1 hY_feas hSVD hsupp (Or.inr rfl) hex_lt
    exact not_lt_of_ge (hX.2 _ hZ_feas) hZ_rk

end OptimalityAndDescent

/-! ### 4. Lower Bound on $L_{*-F}$ and Exact Recovery Equivalence -/

section ExactRecoveryTheorem

private lemma rank_pos_of_ne_zero {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℝ} (hX : X ≠ 0) :
    1 ≤ X.rank := by
  by_contra hlt
  have hr0 : X.rank = 0 := by omega
  have hs0 : ∀ i, singularValuesVec X i = 0 := fun i ↦ by
    by_contra hne; have hi := (support_singularValuesVec_iff_lt_rank X i).mp hne; omega
  obtain ⟨U, V, _, _, hXeq⟩ := exists_fullSVD_singularValuesVec X
  have hD0 : rectDiag m n (singularValuesVec X) = 0 := by
    ext i j; rw [rectDiag_apply, Matrix.zero_apply]
    split_ifs
    · exact hs0 _
    · rfl
  exact hX (by rw [hXeq, hD0, Matrix.mul_zero, Matrix.zero_mul])

/-- Universal lower bound $\frac{\mathrm{rank}(X) - 1}{2} \min_{i \in \mathrm{supp}(\sigma(X))}
\sigma_i(X) \le L_{*-F}(X)$ for every `m × n` real matrix `X`. -/
theorem lStarF_ge_half_rank_sub_one_mul_minPosSingularValueVec {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) :
    ((X.rank : ℝ) - 1) / 2 * minPosSingularValueVec X ≤ lStarF X := by
  classical
  by_cases hX0 : X = 0
  · subst hX0
    have hm0 : minPosSingularValueVec (0 : Matrix (Fin m) (Fin n) ℝ) = 0 := by
      rw [minPosSingularValueVec_def]; simp
    rw [hm0, mul_zero, lStarF_zero]
  · let σ := singularValuesVec X
    let S := Finset.univ.filter fun i : Fin (min m n) ↦ σ i ≠ 0
    have hcard : S.card = X.rank := (rank_eq_card_support_singularValuesVec X).symm
    have hr_ge_one : 1 ≤ X.rank := rank_pos_of_ne_zero hX0
    have hnuc : Matrix.nuclearNorm X = ∑ i ∈ S, σ i := by
      rw [nuclearNorm_eq_sum_singularValuesVec]
      refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_).symm
      simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hi
    have hfrob_sq : frobNorm X ^ 2 = ∑ i ∈ S, σ i ^ 2 := by
      rw [frobNorm_sq_eq_sum_sq_singularValuesVec]
      refine (Finset.sum_subset (Finset.subset_univ S) fun i _ hi ↦ ?_).symm
      have h0 : σ i = 0 := by
        simpa only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_not] using hi
      change σ i ^ 2 = 0; rw [h0, sq, mul_zero]
    have hdiff_eq :
        Matrix.nuclearNorm X ^ 2 - frobNorm X ^ 2 = ∑ i ∈ S, σ i * (∑ j ∈ S.erase i, σ j) := by
      rw [hnuc, hfrob_sq, sq (∑ i ∈ S, σ i), Finset.sum_mul, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [sq, ← mul_sub, ← Finset.add_sum_erase S σ hi, add_sub_cancel_left]
    have hinner_ge : ∀ i ∈ S,
        ((X.rank : ℝ) - 1) * minPosSingularValueVec X ≤ ∑ j ∈ S.erase i, σ j := fun i hi ↦ by
      have herase_card : ((S.erase i).card : ℝ) = (X.rank : ℝ) - 1 := by
        rw [Finset.card_erase_of_mem hi, hcard, Nat.cast_sub hr_ge_one, Nat.cast_one]
      rw [← herase_card, ← nsmul_eq_mul, ← Finset.sum_const]
      exact Finset.sum_le_sum fun j hj ↦
        minPosSingularValueVec_le_of_mem_support
          (Finset.mem_filter.mp (Finset.mem_of_mem_erase hj)).2
    have hprod_ge :
        Matrix.nuclearNorm X * (((X.rank : ℝ) - 1) * minPosSingularValueVec X) ≤
          Matrix.nuclearNorm X ^ 2 - frobNorm X ^ 2 := by
      rw [hdiff_eq, hnuc, Finset.sum_mul]
      exact Finset.sum_le_sum fun i hi ↦
        mul_le_mul_of_nonneg_left (hinner_ge i hi) (singularValuesVec_nonneg X i)
    have hfrob_pos : 0 < frobNorm X :=
      lt_of_le_of_ne (frobNorm_nonneg X) (Ne.symm (frobNorm_eq_zero_iff.not.mpr hX0))
    have hlstar_nn : 0 ≤ lStarF X := lStarF_nonneg X
    have hfrob_le_nuc : frobNorm X ≤ Matrix.nuclearNorm X := by
      rw [lStarF_def, ← frobNorm_def] at hlstar_nn; linarith
    have hnuc_pos : 0 < Matrix.nuclearNorm X := lt_of_lt_of_le hfrob_pos hfrob_le_nuc
    have hfac :
        Matrix.nuclearNorm X ^ 2 - frobNorm X ^ 2 ≤ lStarF X * (2 * Matrix.nuclearNorm X) := by
      have hid : Matrix.nuclearNorm X ^ 2 - frobNorm X ^ 2 =
          lStarF X * (Matrix.nuclearNorm X + frobNorm X) := by
        rw [lStarF_def, ← frobNorm_def]; ring
      rw [hid]; exact mul_le_mul_of_nonneg_left (by linarith) hlstar_nn
    have hmul_le :
        Matrix.nuclearNorm X * (((X.rank : ℝ) - 1) * minPosSingularValueVec X) ≤
          Matrix.nuclearNorm X * (2 * lStarF X) := by linarith
    linarith [le_of_mul_le_mul_left hmul_le hnuc_pos]

/-- If `b ≠ 0`, `Xstar` uniquely solves the constrained rank-minimization problem over
`feasibleSet A b`, and every locally sparse competitor `X ∈ locallySparseSet A b \ {Xstar}`
satisfies the singular-value gap
`2 * (√(Xstar.rank) - 1) / (X.rank - 1) * frobNorm Xstar < minPosSingularValueVec X`,
then `Xstar` also uniquely solves the exact constrained $L_{*-F}$ minimization problem. -/
theorem isUniqueExactLStarFSol_of_isUniqueMinRankSol {m n l : ℕ}
    {A : Matrix (Fin m) (Fin n) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin l)}
    {b : EuclideanSpace ℝ (Fin l)} {Xstar : Matrix (Fin m) (Fin n) ℝ}
    (hb : b ≠ 0) (hXstar : IsUniqueMinRankSol A b Xstar)
    (hgap : ∀ X ∈ locallySparseSet A b \ {Xstar},
      2 * (Real.sqrt (Xstar.rank : ℝ) - 1) / ((X.rank : ℝ) - 1) * frobNorm Xstar <
        minPosSingularValueVec X) :
    IsUniqueExactLStarFSol A b Xstar := by
  rw [isUniqueMinRankSol_def] at hXstar
  rw [isUniqueExactLStarFSol_def]
  have hXstar_ne : Xstar ≠ 0 := fun h0 ↦ by
    have hA0 : A Xstar = b := mem_feasibleSet_iff.mp hXstar.1
    rw [h0, map_zero] at hA0; exact hb hA0.symm
  have hXstar_rank_pos : 1 ≤ Xstar.rank := rank_pos_of_ne_zero hXstar_ne
  have hloc_strict : ∀ X ∈ locallySparseSet A b \ {Xstar}, lStarF Xstar < lStarF X := by
    rintro X ⟨hX_loc, hX_ne⟩
    have hrank_lt : Xstar.rank < X.rank :=
      hXstar.2 X (locallySparseSet_subset_feasibleSet A b hX_loc) hX_ne
    have hrank_ge_two : 2 ≤ X.rank := by omega
    have hdenom_pos : (0 : ℝ) < (X.rank : ℝ) - 1 := by
      have hcast : (2 : ℝ) ≤ (X.rank : ℝ) := by exact_mod_cast hrank_ge_two
      linarith
    have hgapX := hgap X ⟨hX_loc, hX_ne⟩
    have hmid :
        (Real.sqrt (Xstar.rank : ℝ) - 1) * frobNorm Xstar <
          ((X.rank : ℝ) - 1) / 2 * minPosSingularValueVec X := by
      have hrew :
          2 * (Real.sqrt (Xstar.rank : ℝ) - 1) / ((X.rank : ℝ) - 1) * frobNorm Xstar =
            2 * ((Real.sqrt (Xstar.rank : ℝ) - 1) * frobNorm Xstar) / ((X.rank : ℝ) - 1) := by
        ring
      rw [hrew, div_lt_iff₀ hdenom_pos] at hgapX; linarith
    exact (lStarF_le_of_rank_le Xstar le_rfl).trans_lt
      (hmid.trans_le (lStarF_ge_half_rank_sub_one_mul_minPosSingularValueVec X))
  refine ⟨hXstar.1, fun Y hY_feas hY_ne ↦ ?_⟩
  rcases mem_locallySparseSet_or_exists_mem_locallySparseSet_lStarF_lt hb hY_feas with
    hY_loc | ⟨Z, hZ_loc, _, hZ_lt⟩
  · exact hloc_strict Y ⟨hY_loc, hY_ne⟩
  · by_cases hZX : Z = Xstar
    · rwa [← hZX]
    · exact (hloc_strict Z ⟨hZ_loc, hZX⟩).trans hZ_lt

end ExactRecoveryTheorem

/-! ### 5. Concrete $2 \times 2$ Benchmarks -/

section ConcreteWitnesses

private def offDiagSymmMap : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun M := WithLp.toLp 2 ![M 0 0, M 0 1 - M 1 0, M 1 1]
  map_add' M N := by ext i; fin_cases i <;> simp [sub_add_sub_comm]
  map_smul' c M := by ext i; fin_cases i <;> simp [mul_sub]

private def diagTraceMap : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun M := WithLp.toLp 2 ![M 0 0 + M 1 1, M 0 1, M 1 0]
  map_add' M N := by ext i; fin_cases i <;> simp [add_add_add_comm]
  map_smul' c M := by ext i; fin_cases i <;> simp [mul_add]

/-- Intended-domain non-vacuity benchmark on `2 × 2` real matrices: there exist a measurement
operator `A`, nonzero vector `b ≠ 0`, unique minimum-rank solution `Xstar` of rank `1`, and a
distinct competitor `Y₁ ∈ locallySparseSet A b \ {Xstar}` of rank `2` satisfying all hypotheses of
`isUniqueExactLStarFSol_of_isUniqueMinRankSol`, certifying `IsUniqueExactLStarFSol A b Xstar` on a
feasible set with nontrivial kernel and nonempty `locallySparseSet A b \ {Xstar}`. -/
theorem exists_fin_two_locallySparseSet_uniqueExactLStarFSol_witness :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (b : EuclideanSpace ℝ (Fin 3)) (Xstar Y₁ : Matrix (Fin 2) (Fin 2) ℝ),
      b ≠ 0 ∧ IsUniqueMinRankSol A b Xstar ∧ Y₁ ∈ locallySparseSet A b \ {Xstar} ∧
        (∀ X ∈ locallySparseSet A b \ {Xstar},
          2 * (Real.sqrt (Xstar.rank : ℝ) - 1) / ((X.rank : ℝ) - 1) * frobNorm Xstar <
            minPosSingularValueVec X) ∧
        IsUniqueExactLStarFSol A b Xstar := by
  let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 0]
  let Xstar : Matrix (Fin 2) (Fin 2) ℝ := rectDiag 2 2 ![1, 0]
  let Y₁ : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i ≠ j then 1 else 0
  have hb_ne : b ≠ 0 := fun h0 ↦ by
    have hval := congrFun (congrArg WithLp.ofLp h0) 0; norm_num [b] at hval
  have hXstar_feas : Xstar ∈ feasibleSet offDiagSymmMap b := by
    rw [mem_feasibleSet_iff]; ext k; fin_cases k <;> simp [offDiagSymmMap, b, Xstar, rectDiag_apply]
  have hXstar_rank : Xstar.rank = 1 := by
    have h1 : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ := one_mem _
    have hrew : Xstar = 1 * rectDiag 2 2 ![1, 0] * (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ := by
      simp [Xstar]
    rw [hrew, rank_mul_rectDiag_mul_transpose h1 h1]
    have hflt : (Finset.univ.filter fun k : Fin (min 2 2) ↦ (![1, 0] : Fin 2 → ℝ) k ≠ 0) =
        {⟨0, by decide⟩} := by ext k; fin_cases k <;> simp
    rw [hflt, Finset.card_singleton]
  have hfeas : ∀ M ∈ feasibleSet offDiagSymmMap b, M 0 0 = 1 ∧ M 1 0 = M 0 1 ∧ M 1 1 = 0 :=
    fun M hM ↦ by
      rw [mem_feasibleSet_iff] at hM
      have h0 := congrFun (congrArg WithLp.ofLp hM) 0
      have h1 := congrFun (congrArg WithLp.ofLp hM) 1
      have h2 := congrFun (congrArg WithLp.ofLp hM) 2
      simp only [offDiagSymmMap, b, LinearMap.coe_mk, AddHom.coe_mk, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] at h0 h1 h2
      exact ⟨h0, by linarith, h2⟩
  have hXstar_uniq : IsUniqueMinRankSol offDiagSymmMap b Xstar := by
    rw [isUniqueMinRankSol_def]
    refine ⟨hXstar_feas, fun M hM hM_ne ↦ ?_⟩
    obtain ⟨h00, h10, h11⟩ := hfeas M hM
    have ht_ne : M 0 1 ≠ 0 := fun ht0 ↦ hM_ne (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [Xstar, rectDiag_apply, h00, h10, h11, ht0])
    have hsurj : Function.Surjective M.mulVecLin := fun v ↦ by
      refine ⟨![(M 0 1)⁻¹ * v 1, (M 0 1)⁻¹ * (v 0 - (M 0 1)⁻¹ * v 1)], ?_⟩
      ext i; fin_cases i
      · simp only [Matrix.mulVecBilin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Fin.isValue, Fin.zero_eta, Matrix.cons_val_zero, Matrix.cons_val_one, h00, one_mul]
        field_simp [ht_ne]; ring
      · simp only [Matrix.mulVecBilin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
          Fin.isValue, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one, h10, h11, zero_mul,
          add_zero]
        exact mul_inv_cancel_left₀ ht_ne (v 1)
    have hrM : M.rank = 2 := by
      rw [Matrix.rank, LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun]
    omega
  have hY₁_feas : Y₁ ∈ feasibleSet offDiagSymmMap b := by
    rw [mem_feasibleSet_iff]; ext k; fin_cases k <;> simp [offDiagSymmMap, b, Y₁]
  have hY₁_ne : Y₁ ≠ Xstar := fun hEq ↦ by
    have h01 := congrFun (congrFun hEq 0) 1; norm_num [Y₁, Xstar, rectDiag_apply] at h01
  have hY₁_loc : Y₁ ∈ locallySparseSet offDiagSymmMap b := by
    refine ⟨hY₁_feas, ?_⟩
    rintro ⟨Z, ⟨hZ_feas, hZY₁⟩, U, V, π, hSVD, _⟩
    obtain ⟨hZ00, hZ10, hZ11⟩ := hfeas Z hZ_feas
    have hentry := congrFun (congrFun hSVD.mul_transpose_isSymm 1) 0
    simp only [Matrix.transpose_apply, Matrix.mul_apply, Fin.sum_univ_two, Y₁,
      Matrix.of_apply] at hentry
    have hs1 : Z 0 1 = 1 := by norm_num [hZ00, hZ10, hZ11] at hentry; linarith
    exact hZY₁ (by ext i j; fin_cases i <;> fin_cases j <;> simp [Y₁, hZ00, hZ10, hZ11, hs1])
  have hgap : ∀ X ∈ locallySparseSet offDiagSymmMap b \ {Xstar},
      2 * (Real.sqrt (Xstar.rank : ℝ) - 1) / ((X.rank : ℝ) - 1) * frobNorm Xstar <
        minPosSingularValueVec X := by
    rintro X ⟨hX_loc, _⟩
    have hX_ne0 : X ≠ 0 := fun h0 ↦ by
      have hAX : offDiagSymmMap X = b := mem_feasibleSet_iff.mp hX_loc.1
      rw [h0, map_zero] at hAX; exact hb_ne hAX.symm
    rw [hXstar_rank, Nat.cast_one, Real.sqrt_one, sub_self, mul_zero, zero_div, zero_mul]
    exact minPosSingularValueVec_pos hX_ne0
  exact ⟨offDiagSymmMap, b, Xstar, Y₁, hb_ne, hXstar_uniq, ⟨hY₁_loc, hY₁_ne⟩, hgap,
    isUniqueExactLStarFSol_of_isUniqueMinRankSol hb_ne hXstar_uniq hgap⟩

/-- Negative benchmark for `locallySparseSet`: under the `2 × 2` diagonal trace-constraint system
`M 0 0 + M 1 1 = 2`, `M 0 1 = M 1 0 = 0`, the full-rank feasible matrix `1` is not locally sparse
because `rectDiag 2 2 ![2, 0]` is feasible, distinct, shares the identity orthogonal frame, and has
strictly smaller singular-value support. -/
theorem exists_fin_two_feasible_not_mem_locallySparseSet :
    ∃ (A : Matrix (Fin 2) (Fin 2) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3))
      (b : EuclideanSpace ℝ (Fin 3)) (X : Matrix (Fin 2) (Fin 2) ℝ),
      b ≠ 0 ∧ X ∈ feasibleSet A b ∧ X ∉ locallySparseSet A b := by
  let b : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![2, 0, 0]
  let X : Matrix (Fin 2) (Fin 2) ℝ := 1
  let Y : Matrix (Fin 2) (Fin 2) ℝ := rectDiag 2 2 ![2, 0]
  have hb_ne : b ≠ 0 := fun h0 ↦ by
    have hval := congrFun (congrArg WithLp.ofLp h0) 0; norm_num [b] at hval
  have hX_feas : X ∈ feasibleSet diagTraceMap b := by
    rw [mem_feasibleSet_iff]; ext k; fin_cases k <;> simp [diagTraceMap, b, X]; norm_num
  have hY_feas : Y ∈ feasibleSet diagTraceMap b := by
    rw [mem_feasibleSet_iff]; ext k; fin_cases k <;> simp [diagTraceMap, b, Y]
  have hYX : Y ≠ X := fun hEq ↦ by
    have h00 := congrFun (congrFun hEq 0) 0; norm_num [Y, X, rectDiag_apply] at h00
  have h1_orth : (1 : Matrix (Fin 2) (Fin 2) ℝ) ∈ Matrix.orthogonalGroup (Fin 2) ℝ := one_mem _
  have hX_full : (⟨1, ![1, 1], 1⟩ : Matrix.FullSVD 2 2).IsFullSVD X :=
    ⟨h1_orth, h1_orth, fun i ↦ by fin_cases i <;> norm_num,
      fun i j _ ↦ by fin_cases i <;> fin_cases j <;> norm_num,
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.FullSVD.eval_def, X]⟩
  have hY_full : (⟨1, ![2, 0], 1⟩ : Matrix.FullSVD 2 2).IsFullSVD Y :=
    ⟨h1_orth, h1_orth, fun i ↦ by fin_cases i <;> norm_num,
      fun i j hij ↦ by fin_cases i <;> fin_cases j <;> simp at hij ⊢,
      by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.FullSVD.eval_def, Y]⟩
  have hsX : singularValuesVec X = ![1, 1] := (fullSVD_s_eq_singularValuesVec hX_full).symm
  have hsY : singularValuesVec Y = ![2, 0] := (fullSVD_s_eq_singularValuesVec hY_full).symm
  have hX_not : X ∉ locallySparseSet diagTraceMap b := by
    rw [mem_locallySparseSet_iff, not_and, not_not]; intro _
    refine ⟨Y, ⟨hY_feas, hYX⟩, 1, 1, Equiv.refl _, ⟨h1_orth, h1_orth, ?_, ?_⟩, ?_⟩
    · rw [hsX]; ext i j; fin_cases i <;> fin_cases j <;> simp [X, rectDiag_apply]
    · change Y = 1 * rectDiag 2 2 (singularValuesVec Y) * 1ᵀ; rw [hsY]; simp [Y]
    · intro i _; rw [Function.mem_support, hsX]; fin_cases i <;> norm_num
  exact ⟨diagTraceMap, b, X, hb_ne, hX_feas, hX_not⟩

end ConcreteWitnesses

end LowRankLStarF
