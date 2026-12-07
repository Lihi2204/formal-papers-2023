module

/- Source paper attribution (adapted work):
   Adapted from: Arpan Kanrar and Saikat Panja, "Cycle matrices: A combinatorial
   approach to the solutions of Quantum Yang-Baxter Equations",
   arXiv:2303.09398 (v2), https://arxiv.org/abs/2303.09398v2.
   Copyright (c) 2023 Arpan Kanrar, Saikat Panja. Licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Papers.arxiv_2303_09398.Basic

/-!
# Product Cycle Matrices, Kronecker Disproof, and Transpose Cycle Matrix Towers

This module formalizes the second half of Section 2 (*Results in generalities*) of Arpan Kanrar
and Saikat Panja, *Cycle matrices: A combinatorial approach to the solutions of Quantum
Yang-Baxter Equations* (`arXiv:2303.09398v2`), building on `YangBaxter.CycleMatrix` from
`Papers.arxiv_2303_09398.Basic`:

- **Row-major product cycle matrices vs. Kronecker products**: recall of direct product
  non-degenerate cycle sets (`prod_nondegenerateCycleSet`), the row-major bijection
  `rowMajorProdEquiv`, the transported product `CycleMatrix.product` with $1$-indexed entry formula
  $(a_{i,k} - 1)n + b_{j,l}$ (`CycleMatrix.intMatrix_product_apply`) and cycle set isomorphism
  `CycleMatrix.productCycleSetEquiv`, and disproofs showing that the literal multiplicative
  Kronecker product `kroneckerIntMatrix` is never a $1$-indexed cycle matrix for $2 \le m, n$
  (`not_isIntCycleMatrix_kroneckerIntMatrix`, `not_isIntCycleMatrix_kronecker_trivial_two`).
- **Column reachability and product indecomposability**: the column-traversal criterion for
  indecomposability (`CycleMatrix.isIndecomposable_iff_column_reachable`), factor indecomposability
  of an indecomposable product (`CycleMatrix.IsIndecomposable.of_product`), and the $3 \times 3$
  cyclic-shift counterexample (`exampleThreeShift₁`, `exampleThreeShift₁_def`, `exampleThreeShift₂`,
  `exampleThreeShift₂_def`, `orbit_product_exampleThreeShift_zero`,
  `isDecomposable_product_exampleThreeShift`, `exampleThreeShift_counterexample`).
- **Transpose cycle matrices and infinite product towers**: the entrywise characterization
  `CycleMatrix.isTranspose_iff_bijective_col_and_right_cycle`, non-isomorphic non-square-free
  $4 \times 4$ witnesses (`exampleFourTranspose₁`, `exampleFourTranspose₁_def`,
  `exampleFourTranspose₂`, `exampleFourTranspose₂_def`), product closure
  (`CycleMatrix.IsTranspose.product`, `CycleMatrix.IsSquareFree.product`), column permutations
  and irretractability (`CycleMatrix.colPerm`,
  `CycleMatrix.IsTranspose.isIrretractable_and_bijective_col`), and the infinite
  $4^{k+1} \times 4^{k+1}$ tower `transposeTower`.
-/

public section

namespace Papers.arxiv_2303_09398

open YangBaxter PaperLib.YangBaxter

/-! ### Row-Major Product Cycle Matrices vs. Multiplicative Kronecker Products -/

section ProductAndKronecker

/-- Recall of Lemma 2.8: the direct product `X × Y` of two non-degenerate cycle sets is a
non-degenerate cycle set under componentwise operation
$(x_1, y_1) \circ (x_2, y_2) = (x_1 \cdot x_2, y_1 \star y_2)$. -/
theorem prod_nondegenerateCycleSet {X Y : Type*} [CycleSet X] [CycleSet Y]
    [CycleSet.IsNondegenerate X] [CycleSet.IsNondegenerate Y] :
    CycleSet.IsNondegenerate (X × Y) :=
  CycleSet.instIsNondegenerateProd

/-- Row-major equivalence $\mathrm{Fin}\,m \times \mathrm{Fin}\,n \simeq \mathrm{Fin}\,(m \cdot n)$
mapping $(i, j) \mapsto i \cdot n + j$ (corresponding in $1$-indexed coordinates on
$U_m \times U_n \to U_{mn}$ to $\varphi(i, j) = (i - 1)n + j$). -/
@[expose, nolint defsWithUnderscore]
def rowMajorProdEquiv (m n : ℕ) : Fin m × Fin n ≃ Fin (m * n) where
  toFun p :=
    ⟨p.1.val * n + p.2.val,
      calc
        p.1.val * n + p.2.val < p.1.val * n + n := Nat.add_lt_add_left p.2.isLt _
        _ = (p.1.val + 1) * n := (Nat.succ_mul p.1.val n).symm
        _ ≤ m * n := Nat.mul_le_mul_right n p.1.isLt⟩
  invFun k := (k.divNat, k.modNat)
  left_inv := fun ⟨i, j⟩ ↦
    have hn : 0 < n := Nat.zero_lt_of_lt j.isLt
    Prod.ext
      (Fin.ext <| by
        dsimp only [Fin.divNat]
        rw [Nat.add_comm, Nat.add_mul_div_right _ _ hn, Nat.div_eq_of_lt j.isLt, Nat.zero_add])
      (Fin.ext <| by
        dsimp only [Fin.modNat]
        rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt j.isLt])
  right_inv k := Fin.ext <| by
    dsimp only [Fin.divNat, Fin.modNat]
    exact Nat.div_add_mod' k.val n

lemma rowMajorProdEquiv_def (m n : ℕ) (p : Fin m × Fin n) :
    (rowMajorProdEquiv m n p).val = p.1.val * n + p.2.val := rfl

@[simp, grind =] lemma val_rowMajorProdEquiv_apply (m n : ℕ) (p : Fin m × Fin n) :
    (rowMajorProdEquiv m n p).val = p.1.val * n + p.2.val := rfl

@[simp, grind =] lemma fst_rowMajorProdEquiv_symm_apply (m n : ℕ) (k : Fin (m * n)) :
    ((rowMajorProdEquiv m n).symm k).1 = k.divNat := rfl

@[simp, grind =] lemma snd_rowMajorProdEquiv_symm_apply (m n : ℕ) (k : Fin (m * n)) :
    ((rowMajorProdEquiv m n).symm k).2 = k.modNat := rfl

namespace CycleMatrix

/-- Product cycle matrix `A.product B : CycleMatrix (m * n)` of `A : CycleMatrix m` and
`B : CycleMatrix n`, transporting the direct product cycle set `A.toCycleSet × B.toCycleSet` along
the row-major bijection `rowMajorProdEquiv m n`. -/
@[expose, nolint defsWithUnderscore]
def product {m n : ℕ} (A : CycleMatrix m) (B : CycleMatrix n) : CycleMatrix (m * n) where
  toMatrix := Matrix.of fun x y ↦
    rowMajorProdEquiv m n
      (A ((rowMajorProdEquiv m n).symm x).1 ((rowMajorProdEquiv m n).symm y).1,
       B ((rowMajorProdEquiv m n).symm x).2 ((rowMajorProdEquiv m n).symm y).2)
  isCycleMatrix' := by
    let csProd : CycleSet (Fin m × Fin n) :=
      @CycleSet.instCycleSetProd (Fin m) (Fin n) A.toCycleSet B.toCycleSet
    have hndProd : @CycleSet.IsNondegenerate (Fin m × Fin n) csProd :=
      @CycleSet.instIsNondegenerateProd (Fin m) (Fin n) A.toCycleSet B.toCycleSet
        A.isNondegenerate_toCycleSet B.isNondegenerate_toCycleSet
    let csTrans : CycleSet (Fin (m * n)) :=
      @CycleSet.mapEquiv (Fin m × Fin n) (Fin (m * n)) csProd (rowMajorProdEquiv m n)
    have hndTrans : @CycleSet.IsNondegenerate (Fin (m * n)) csTrans :=
      @CycleSet.isNondegenerate_mapEquiv (Fin m × Fin n) (Fin (m * n)) csProd hndProd
        (rowMajorProdEquiv m n)
    exact (isCycleMatrix_iff_explicit _).mpr
      ⟨fun x ↦ (@CycleSet.sigma (Fin (m * n)) csTrans x).bijective,
        @CycleSet.cycle_eq (Fin (m * n)) csTrans, hndTrans.bijective_sqMap⟩

lemma product_def {m n : ℕ} (A : CycleMatrix m) (B : CycleMatrix n) :
    (A.product B).toMatrix = Matrix.of fun x y ↦
      rowMajorProdEquiv m n
        (A ((rowMajorProdEquiv m n).symm x).1 ((rowMajorProdEquiv m n).symm y).1,
         B ((rowMajorProdEquiv m n).symm x).2 ((rowMajorProdEquiv m n).symm y).2) := rfl

@[simp, grind =] lemma product_rowMajorProdEquiv_apply {m n : ℕ} (A : CycleMatrix m)
    (B : CycleMatrix n) (i k : Fin m) (j l : Fin n) :
    (A.product B) (rowMajorProdEquiv m n (i, j)) (rowMajorProdEquiv m n (k, l)) =
      rowMajorProdEquiv m n (A i k, B j l) := by
  change rowMajorProdEquiv m n
    (A ((rowMajorProdEquiv m n).symm (rowMajorProdEquiv m n (i, j))).1
       ((rowMajorProdEquiv m n).symm (rowMajorProdEquiv m n (k, l))).1,
     B ((rowMajorProdEquiv m n).symm (rowMajorProdEquiv m n (i, j))).2
       ((rowMajorProdEquiv m n).symm (rowMajorProdEquiv m n (k, l))).2) =
    rowMajorProdEquiv m n (A i k, B j l)
  rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]

/-- Block-entry formula for the $1$-indexed integer matrix of `A.product B`: at row
$\varphi(i, j)$ and column $\varphi(k, l)$, the entry is $(a_{i,k} - 1)n + b_{j,l}$. -/
@[grind =] theorem intMatrix_product_apply {m n : ℕ} (A : CycleMatrix m)
    (B : CycleMatrix n) (i k : Fin m) (j l : Fin n) :
    (A.product B).intMatrix (rowMajorProdEquiv m n (i, j)) (rowMajorProdEquiv m n (k, l)) =
      (A.intMatrix i k - 1) * n + B.intMatrix j l := by
  rw [intMatrix_apply, product_rowMajorProdEquiv_apply, val_rowMajorProdEquiv_apply,
    intMatrix_apply, intMatrix_apply]
  push_cast
  ring

/-- The cycle set of `A.product B` coincides with `CycleSet.mapEquiv (rowMajorProdEquiv m n)` of the
direct product cycle set `A.toCycleSet × B.toCycleSet`. -/
theorem toCycleSet_product {m n : ℕ} (A : CycleMatrix m) (B : CycleMatrix n) :
    (A.product B).toCycleSet =
      @CycleSet.mapEquiv (Fin m × Fin n) (Fin (m * n))
        (@CycleSet.instCycleSetProd (Fin m) (Fin n) A.toCycleSet B.toCycleSet)
        (rowMajorProdEquiv m n) :=
  CycleSet.ext fun x y ↦ by
    change (A.product B) x y =
      rowMajorProdEquiv m n
        (A ((rowMajorProdEquiv m n).symm x).1 ((rowMajorProdEquiv m n).symm y).1,
         B ((rowMajorProdEquiv m n).symm x).2 ((rowMajorProdEquiv m n).symm y).2)
    rfl

/-- Canonical cycle set isomorphism between `(A.product B).toCycleSet` on `Fin (m * n)` and the
direct product cycle set `A.toCycleSet × B.toCycleSet` on `Fin m × Fin n`. -/
@[nolint defsWithUnderscore]
noncomputable def productCycleSetEquiv {m n : ℕ} (A : CycleMatrix m) (B : CycleMatrix n) :
    @CycleSetEquiv (Fin (m * n)) (Fin m × Fin n)
      (A.product B).toCycleSet
      (@CycleSet.instCycleSetProd (Fin m) (Fin n) A.toCycleSet B.toCycleSet) :=
  let _ : CycleSet (Fin (m * n)) := (A.product B).toCycleSet
  let _ : CycleSet (Fin m × Fin n) :=
    @CycleSet.instCycleSetProd (Fin m) (Fin n) A.toCycleSet B.toCycleSet
  { toEquiv := (rowMajorProdEquiv m n).symm
    map_sigma' x y := by
      change (rowMajorProdEquiv m n).symm ((A.product B) x y) =
        (A ((rowMajorProdEquiv m n).symm x).1 ((rowMajorProdEquiv m n).symm y).1,
         B ((rowMajorProdEquiv m n).symm x).2 ((rowMajorProdEquiv m n).symm y).2)
      exact (rowMajorProdEquiv m n).symm_apply_apply _ }

lemma productCycleSetEquiv_def {m n : ℕ} (A : CycleMatrix m) (B : CycleMatrix n) :
    (@CycleSetEquiv.toEquiv (Fin (m * n)) (Fin m × Fin n)
      (A.product B).toCycleSet
      (@CycleSet.instCycleSetProd (Fin m) (Fin n) A.toCycleSet B.toCycleSet)
      (A.productCycleSetEquiv B)) = (rowMajorProdEquiv m n).symm := by rfl

@[simp, grind =] lemma productCycleSetEquiv_apply {m n : ℕ} (A : CycleMatrix m)
    (B : CycleMatrix n) (x : Fin (m * n)) :
    A.productCycleSetEquiv B x = (rowMajorProdEquiv m n).symm x := by rfl

@[simp, grind =] lemma productCycleSetEquiv_symm_apply {m n : ℕ} (A : CycleMatrix m)
    (B : CycleMatrix n) (p : Fin m × Fin n) :
    (@CycleSetEquiv.symm (Fin (m * n)) (Fin m × Fin n)
      (A.product B).toCycleSet
      (@CycleSet.instCycleSetProd (Fin m) (Fin n) A.toCycleSet B.toCycleSet)
      (A.productCycleSetEquiv B)) p = rowMajorProdEquiv m n p := by rfl

end CycleMatrix

/-- Standard multiplicative Kronecker product $A^{\mathbb{Z}} \otimes B^{\mathbb{Z}}$ of the
$1$-indexed integer matrices of `A : CycleMatrix m` and `B : CycleMatrix n`, reindexed along
`rowMajorProdEquiv m n`. -/
@[expose, nolint defsWithUnderscore]
def kroneckerIntMatrix {m n : ℕ} (A : CycleMatrix m) (B : CycleMatrix n) :
    Matrix (Fin (m * n)) (Fin (m * n)) ℤ :=
  Matrix.reindex (rowMajorProdEquiv m n) (rowMajorProdEquiv m n)
    (Matrix.kroneckerMap (· * ·) A.intMatrix B.intMatrix)

lemma kroneckerIntMatrix_def {m n : ℕ} (A : CycleMatrix m) (B : CycleMatrix n) :
    kroneckerIntMatrix A B =
      Matrix.reindex (rowMajorProdEquiv m n) (rowMajorProdEquiv m n)
        (Matrix.kroneckerMap (· * ·) A.intMatrix B.intMatrix) := rfl

@[simp, grind =] lemma kroneckerIntMatrix_apply {m n : ℕ} (A : CycleMatrix m) (B : CycleMatrix n)
    (i k : Fin m) (j l : Fin n) :
    kroneckerIntMatrix A B (rowMajorProdEquiv m n (i, j)) (rowMajorProdEquiv m n (k, l)) =
      A.intMatrix i k * B.intMatrix j l := by
  simp only [kroneckerIntMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply,
    Equiv.symm_apply_apply, Matrix.kroneckerMap_apply]

/-- Disproof of the literal multiplicative Kronecker product statement: for all $2 \le m$,
$2 \le n$, and any cycle matrices `A : CycleMatrix m` and `B : CycleMatrix n`, the multiplicative
Kronecker matrix `kroneckerIntMatrix A B` is never a $1$-indexed cycle matrix because every row
repeats the entry $1 \cdot 2 = 2 = 2 \cdot 1$. -/
theorem not_isIntCycleMatrix_kroneckerIntMatrix {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (A : CycleMatrix m) (B : CycleMatrix n) :
    ¬ IsIntCycleMatrix (m * n) (kroneckerIntMatrix A B) := by
  rintro ⟨M, hM⟩
  let i₀ : Fin m := ⟨0, by omega⟩
  let j₀ : Fin n := ⟨0, by omega⟩
  obtain ⟨k₁, hk₁⟩ := (A.bijective_row i₀).2 ⟨0, by omega⟩
  obtain ⟨k₂, hk₂⟩ := (A.bijective_row i₀).2 ⟨1, by omega⟩
  obtain ⟨l₁, hl₁⟩ := (B.bijective_row j₀).2 ⟨1, by omega⟩
  obtain ⟨l₂, hl₂⟩ := (B.bijective_row j₀).2 ⟨0, by omega⟩
  have hk12 : k₁ ≠ k₂ := by
    intro h
    rw [h] at hk₁
    exact Nat.zero_ne_one (congr_arg Fin.val (hk₁.symm.trans hk₂))
  let r : Fin (m * n) := rowMajorProdEquiv m n (i₀, j₀)
  let c₁ : Fin (m * n) := rowMajorProdEquiv m n (k₁, l₁)
  let c₂ : Fin (m * n) := rowMajorProdEquiv m n (k₂, l₂)
  have hc12 : c₁ ≠ c₂ := fun h ↦ hk12 (Prod.ext_iff.mp ((rowMajorProdEquiv m n).injective h)).1
  have hentry : kroneckerIntMatrix A B r c₁ = kroneckerIntMatrix A B r c₂ := by
    simp only [r, c₁, c₂, kroneckerIntMatrix_apply, CycleMatrix.intMatrix_apply, hk₁, hk₂, hl₁,
      hl₂]
    norm_num
  have hMint : M.intMatrix r c₁ = M.intMatrix r c₂ := by rw [hM, hentry]
  rw [CycleMatrix.intMatrix_apply, CycleMatrix.intMatrix_apply] at hMint
  exact hc12 ((M.bijective_row r).1 (Fin.ext (Int.ofNat.inj (add_right_cancel hMint))))

/-- Concrete $2 \times 2$ witness refuting `IsIntCycleMatrix` for the multiplicative Kronecker
product of `CycleMatrix.trivial 2` with itself. -/
theorem not_isIntCycleMatrix_kronecker_trivial_two :
    ¬ IsIntCycleMatrix 4 (kroneckerIntMatrix (CycleMatrix.trivial 2) (CycleMatrix.trivial 2)) :=
  not_isIntCycleMatrix_kroneckerIntMatrix (by decide) (by decide)
    (CycleMatrix.trivial 2) (CycleMatrix.trivial 2)

end ProductAndKronecker

/-! ### Column Traversal Criterion and Product Indecomposability -/

section ColumnReachabilityAndProduct

namespace CycleMatrix

private lemma symm_mem_reachable {n : ℕ} {g : Equiv.Perm (Fin n)} {U : Set (Fin n)}
    (hU : ∀ a ∈ U, g a ∈ U) {b : Fin n} (hb : b ∈ U) : g⁻¹ b ∈ U := by
  let f : U → U := fun a ↦ ⟨g a.1, hU a.1 a.2⟩
  have hsurj : Function.Surjective f :=
    Finite.injective_iff_surjective.mp fun a₁ a₂ h ↦
      Subtype.ext (g.injective (congr_arg Subtype.val h))
  obtain ⟨⟨a, ha⟩, hab⟩ := hsurj ⟨b, hb⟩
  have hga : g a = b := congr_arg Subtype.val hab
  change g.symm b ∈ U
  rw [← hga, g.symm_apply_apply]
  exact ha

/-- Column-traversal characterization of indecomposability: for $0 < n$, a cycle matrix
`M : CycleMatrix n` is indecomposable if and only if every column $j$ can be reached from every
initial column $j_0$ by iteratively stepping from a column $a$ to $M_{r,a}$ for rows
$r \in \mathrm{Fin}\,n$. -/
theorem isIndecomposable_iff_column_reachable {n : ℕ} (hn : 0 < n) (M : CycleMatrix n) :
    M.IsIndecomposable ↔
      ∀ j₀ j : Fin n, Relation.ReflTransGen (fun a b : Fin n ↦ ∃ r : Fin n, M r a = b) j₀ j := by
  rw [isIndecomposable_iff, @CycleSet.isIndecomposable_iff (Fin n) M.toCycleSet,
    and_iff_right ⟨⟨0, hn⟩⟩, ← permGroup_def]
  refine ⟨fun hpre j₀ j ↦ ?_, fun hreach ↦ ⟨fun j₀ j ↦ ?_⟩⟩
  · obtain ⟨⟨g, hg⟩, rfl⟩ := hpre.exists_smul_eq j₀ j
    let U : Set (Fin n) :=
      {b : Fin n | Relation.ReflTransGen (fun u v : Fin n ↦ ∃ r : Fin n, M r u = v) j₀ b}
    have hg' : g ∈ Subgroup.closure (Set.range M.rowPerm) := hg
    have hall : ∀ b ∈ U, g b ∈ U :=
      Subgroup.closure_induction
        (fun _ ⟨r, hr⟩ b hb ↦ hr ▸ Relation.ReflTransGen.tail hb ⟨r, rfl⟩)
        (fun _ hb ↦ hb)
        (fun _ _ _ _ ih₁ ih₂ b hb ↦ ih₁ _ (ih₂ b hb))
        (fun _ _ ih b hb ↦ symm_mem_reachable ih hb)
        hg'
    exact hall j₀ Relation.ReflTransGen.refl
  · induction hreach j₀ j with
    | refl => exact ⟨1, one_smul _ _⟩
    | tail _ hstep ih =>
      obtain ⟨r, hr⟩ := hstep
      obtain ⟨g, rfl⟩ := ih
      exact ⟨⟨M.rowPerm r, M.rowPerm_mem_permGroup r⟩ * g, by rw [mul_smul]; exact hr⟩

/-- If the product cycle matrix `A.product B` is indecomposable, then both factor cycle matrices
`A` and `B` are indecomposable. -/
theorem IsIndecomposable.of_product {m n : ℕ} {A : CycleMatrix m} {B : CycleMatrix n}
    (h : (A.product B).IsIndecomposable) :
    A.IsIndecomposable ∧ B.IsIndecomposable := by
  let csProd := @CycleSet.instCycleSetProd (Fin m) (Fin n) A.toCycleSet B.toCycleSet
  have hprod : @CycleSet.IsIndecomposable (Fin m × Fin n) csProd :=
    (@CycleSet.isIndecomposable_congr (Fin (m * n)) (A.product B).toCycleSet
      (Fin m × Fin n) csProd (A.productCycleSetEquiv B)).mp ((isIndecomposable_iff _).mp h)
  exact ⟨(isIndecomposable_iff A).mpr
      (@CycleSet.IsIndecomposable.of_prod_left (Fin m) (Fin n) A.toCycleSet B.toCycleSet hprod),
    (isIndecomposable_iff B).mpr
      (@CycleSet.IsIndecomposable.of_prod_right (Fin m) (Fin n) A.toCycleSet B.toCycleSet hprod)⟩

end CycleMatrix

/-- First $3 \times 3$ cyclic-shift cycle matrix with constant rows $[2, 3, 1]$ ($0$-indexed
`![1, 2, 0]`). -/
@[expose, nolint defsWithUnderscore]
def exampleThreeShift₁ : CycleMatrix 3 where
  toMatrix := Matrix.of ![![1, 2, 0], ![1, 2, 0], ![1, 2, 0]]
  isCycleMatrix' := by decide

lemma exampleThreeShift₁_def :
    exampleThreeShift₁.toMatrix = Matrix.of ![![1, 2, 0], ![1, 2, 0], ![1, 2, 0]] := rfl

/-- Second $3 \times 3$ cyclic-shift cycle matrix with constant rows $[3, 1, 2]$ ($0$-indexed
`![2, 0, 1]`). -/
@[expose, nolint defsWithUnderscore]
def exampleThreeShift₂ : CycleMatrix 3 where
  toMatrix := Matrix.of ![![2, 0, 1], ![2, 0, 1], ![2, 0, 1]]
  isCycleMatrix' := by decide

lemma exampleThreeShift₂_def :
    exampleThreeShift₂.toMatrix = Matrix.of ![![2, 0, 1], ![2, 0, 1], ![2, 0, 1]] := rfl

/-- The $3 \times 3$ cycle matrix `exampleThreeShift₁` is indecomposable. -/
theorem isIndecomposable_exampleThreeShift₁ : exampleThreeShift₁.IsIndecomposable := by
  rw [CycleMatrix.isIndecomposable_iff_column_reachable (by decide)]
  intro j₀ j
  fin_cases j₀ <;> fin_cases j <;>
    first | exact .refl | exact .single ⟨0, rfl⟩ | exact .tail (.single ⟨0, rfl⟩) ⟨0, rfl⟩

/-- The $3 \times 3$ cycle matrix `exampleThreeShift₂` is indecomposable. -/
theorem isIndecomposable_exampleThreeShift₂ : exampleThreeShift₂.IsIndecomposable := by
  rw [CycleMatrix.isIndecomposable_iff_column_reachable (by decide)]
  intro j₀ j
  fin_cases j₀ <;> fin_cases j <;>
    first | exact .refl | exact .single ⟨0, rfl⟩ | exact .tail (.single ⟨0, rfl⟩) ⟨0, rfl⟩

/-- In `exampleThreeShift₁.product exampleThreeShift₂`, the orbit of $\varphi(0, 0)$ ($1$-indexed
$(1, 1)$) under `permGroup` is the $3$-element set $\{\varphi(0, 0), \varphi(1, 2), \varphi(2, 1)\}$
($1$-indexed $\{(1, 1), (2, 3), (3, 2)\}$). -/
theorem orbit_product_exampleThreeShift_zero :
    MulAction.orbit (exampleThreeShift₁.product exampleThreeShift₂).permGroup
        (rowMajorProdEquiv 3 3 (0, 0)) =
      {rowMajorProdEquiv 3 3 (0, 0),
       rowMajorProdEquiv 3 3 (1, 2),
       rowMajorProdEquiv 3 3 (2, 1)} := by
  let P := exampleThreeShift₁.product exampleThreeShift₂
  let S : Set (Fin 9) :=
    {rowMajorProdEquiv 3 3 (0, 0), rowMajorProdEquiv 3 3 (1, 2), rowMajorProdEquiv 3 3 (2, 1)}
  have hclosed : ∀ r : Fin 9, ∀ a ∈ S, P r a ∈ S := by
    rintro r _ (rfl | rfl | rfl)
    · exact Or.inr (Or.inl ((by decide : ∀ r : Fin 9, P r (rowMajorProdEquiv 3 3 (0, 0)) =
        rowMajorProdEquiv 3 3 (1, 2)) r))
    · exact Or.inr (Or.inr ((by decide : ∀ r : Fin 9, P r (rowMajorProdEquiv 3 3 (1, 2)) =
        rowMajorProdEquiv 3 3 (2, 1)) r))
    · exact Or.inl ((by decide : ∀ r : Fin 9, P r (rowMajorProdEquiv 3 3 (2, 1)) =
        rowMajorProdEquiv 3 3 (0, 0)) r)
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨⟨g, hg⟩, rfl⟩
    have hg' : g ∈ Subgroup.closure (Set.range P.rowPerm) := hg
    have hall : ∀ a ∈ S, g a ∈ S :=
      Subgroup.closure_induction
        (fun _ ⟨r, hr⟩ a ha ↦ hr ▸ hclosed r a ha)
        (fun _ ha ↦ ha)
        (fun _ _ _ _ ih₁ ih₂ a ha ↦ ih₁ _ (ih₂ a ha))
        (fun _ _ ih a ha ↦ CycleMatrix.symm_mem_reachable ih ha)
        hg'
    exact hall _ (Or.inl rfl)
  · rintro (rfl | rfl | rfl)
    · exact MulAction.mem_orbit_self _
    · exact ⟨⟨P.rowPerm 0, P.rowPerm_mem_permGroup 0⟩, by decide⟩
    · exact ⟨⟨P.rowPerm 0, P.rowPerm_mem_permGroup 0⟩ *
        ⟨P.rowPerm 0, P.rowPerm_mem_permGroup 0⟩, by dsimp only; rw [mul_smul]; decide⟩

/-- The product cycle matrix `exampleThreeShift₁.product exampleThreeShift₂` is not
indecomposable. -/
theorem not_isIndecomposable_product_exampleThreeShift :
    ¬ (exampleThreeShift₁.product exampleThreeShift₂).IsIndecomposable := by
  intro hind
  rw [CycleMatrix.isIndecomposable_iff, @CycleSet.isIndecomposable_iff (Fin 9)
    (exampleThreeShift₁.product exampleThreeShift₂).toCycleSet] at hind
  have hmem : rowMajorProdEquiv 3 3 (0, 1) ∈
      MulAction.orbit (exampleThreeShift₁.product exampleThreeShift₂).permGroup
        (rowMajorProdEquiv 3 3 (0, 0)) :=
    hind.2.exists_smul_eq _ _
  rw [orbit_product_exampleThreeShift_zero] at hmem
  rcases hmem with h | h | h <;> exact absurd h (by decide)

/-- The product cycle matrix `exampleThreeShift₁.product exampleThreeShift₂` is decomposable. -/
theorem isDecomposable_product_exampleThreeShift :
    (exampleThreeShift₁.product exampleThreeShift₂).IsDecomposable :=
  ((exampleThreeShift₁.product exampleThreeShift₂).isDecomposable_iff_not_isIndecomposable
    (by decide)).mpr not_isIndecomposable_product_exampleThreeShift

/-- Counterexample to the converse of `CycleMatrix.IsIndecomposable.of_product`: both
`exampleThreeShift₁` and `exampleThreeShift₂` are indecomposable, whereas their product
`exampleThreeShift₁.product exampleThreeShift₂` is not indecomposable. -/
theorem exampleThreeShift_counterexample :
    exampleThreeShift₁.IsIndecomposable ∧
      exampleThreeShift₂.IsIndecomposable ∧
      ¬ (exampleThreeShift₁.product exampleThreeShift₂).IsIndecomposable :=
  ⟨isIndecomposable_exampleThreeShift₁,
    isIndecomposable_exampleThreeShift₂,
    not_isIndecomposable_product_exampleThreeShift⟩

end ColumnReachabilityAndProduct

/-! ### Transpose Cycle Matrices and Infinite Product Towers -/

section TransposeCycleMatrices

/-- First $4 \times 4$ transpose cycle matrix with $1$-indexed rows
`[[1, 4, 3, 2], [2, 3, 4, 1], [4, 1, 2, 3], [3, 2, 1, 4]]`. -/
@[expose, nolint defsWithUnderscore]
def exampleFourTranspose₁ : CycleMatrix 4 where
  toMatrix := Matrix.of ![![0, 3, 2, 1], ![1, 2, 3, 0], ![3, 0, 1, 2], ![2, 1, 0, 3]]
  isCycleMatrix' := by decide

lemma exampleFourTranspose₁_def :
    exampleFourTranspose₁.toMatrix =
      Matrix.of ![![0, 3, 2, 1], ![1, 2, 3, 0], ![3, 0, 1, 2], ![2, 1, 0, 3]] := rfl

/-- Explicit $1$-indexed integer matrix verification for `exampleFourTranspose₁`. -/
theorem exampleFourTranspose₁_intMatrix_eq :
    exampleFourTranspose₁.intMatrix =
      Matrix.of ![![1, 4, 3, 2], ![2, 3, 4, 1], ![4, 1, 2, 3], ![3, 2, 1, 4]] := by decide

/-- Second $4 \times 4$ transpose cycle matrix with $1$-indexed rows
`[[4, 2, 3, 1], [3, 1, 4, 2], [1, 3, 2, 4], [2, 4, 1, 3]]`. -/
@[expose, nolint defsWithUnderscore]
def exampleFourTranspose₂ : CycleMatrix 4 where
  toMatrix := Matrix.of ![![3, 1, 2, 0], ![2, 0, 3, 1], ![0, 2, 1, 3], ![1, 3, 0, 2]]
  isCycleMatrix' := by decide

lemma exampleFourTranspose₂_def :
    exampleFourTranspose₂.toMatrix =
      Matrix.of ![![3, 1, 2, 0], ![2, 0, 3, 1], ![0, 2, 1, 3], ![1, 3, 0, 2]] := rfl

/-- Explicit $1$-indexed integer matrix verification for `exampleFourTranspose₂`. -/
theorem exampleFourTranspose₂_intMatrix_eq :
    exampleFourTranspose₂.intMatrix =
      Matrix.of ![![4, 2, 3, 1], ![3, 1, 4, 2], ![1, 3, 2, 4], ![2, 4, 1, 3]] := by decide

/-- The $4 \times 4$ cycle matrix `exampleFourTranspose₁` is a transpose cycle matrix. -/
theorem isTranspose_exampleFourTranspose₁ : exampleFourTranspose₁.IsTranspose := by
  rw [CycleMatrix.isTranspose_iff_toMatrix_transpose]; decide

/-- The $4 \times 4$ cycle matrix `exampleFourTranspose₂` is a transpose cycle matrix. -/
theorem isTranspose_exampleFourTranspose₂ : exampleFourTranspose₂.IsTranspose := by
  rw [CycleMatrix.isTranspose_iff_toMatrix_transpose]; decide

/-- The $4 \times 4$ transpose cycle matrices `exampleFourTranspose₁` and `exampleFourTranspose₂`
are non-isomorphic (`exampleFourTranspose₁` fixes $0$ on the diagonal whereas
`exampleFourTranspose₂` has a derangement diagonal). -/
theorem not_isIsomorphic_exampleFourTranspose₁_exampleFourTranspose₂ :
    ¬ exampleFourTranspose₁.IsIsomorphic exampleFourTranspose₂ := by
  rw [CycleMatrix.isIsomorphic_iff_exists_perm]
  rintro ⟨α, hα⟩
  have h00 := hα 0 0
  have heq : exampleFourTranspose₁ 0 0 = 0 := rfl
  rw [heq] at h00
  exact (by decide : ∀ i : Fin 4, exampleFourTranspose₂ i i ≠ i) (α 0) h00.symm

/-- Disproof of square-freeness for `exampleFourTranspose₁`: entry $(1, 1)$ ($1$-indexed $(2, 2)$)
equals $2 \neq 1$ ($1$-indexed $3 \neq 2$). -/
theorem not_isSquareFree_exampleFourTranspose₁ : ¬ exampleFourTranspose₁.IsSquareFree := by
  rw [CycleMatrix.isSquareFree_iff_diag_eq]
  exact fun h ↦ absurd (h 1) (by decide)

/-- Disproof of square-freeness for `exampleFourTranspose₂`: entry $(0, 0)$ ($1$-indexed $(1, 1)$)
equals $3 \neq 0$ ($1$-indexed $4 \neq 1$). -/
theorem not_isSquareFree_exampleFourTranspose₂ : ¬ exampleFourTranspose₂.IsSquareFree := by
  rw [CycleMatrix.isSquareFree_iff_diag_eq]
  exact fun h ↦ absurd (h 0) (by decide)

namespace CycleMatrix

/-- Characterization of a transpose cycle matrix `M : CycleMatrix n`: `M` is a transpose cycle
matrix if and only if every column $i \mapsto M_{i,j}$ is bijective and the right cycle identity
$M_{M_{k,i}, M_{j,i}} = M_{M_{k,j}, M_{i,j}}$ holds for all $i, j, k \in \mathrm{Fin}\,n$. -/
theorem isTranspose_iff_bijective_col_and_right_cycle {n : ℕ} (M : CycleMatrix n) :
    M.IsTranspose ↔
      (∀ j : Fin n, Function.Bijective (fun i : Fin n ↦ M i j)) ∧
        ∀ i j k : Fin n, M (M k i) (M j i) = M (M k j) (M i j) := by
  rw [isTranspose_iff, @CycleSet.isTranspose_iff (Fin n) M.toCycleSet]; rfl

/-- The product `A.product B` of two transpose cycle matrices `A` and `B` is a transpose cycle
matrix. -/
theorem IsTranspose.product {m n : ℕ} {A : CycleMatrix m} {B : CycleMatrix n}
    (hA : A.IsTranspose) (hB : B.IsTranspose) :
    (A.product B).IsTranspose := by
  let csProd := @CycleSet.instCycleSetProd (Fin m) (Fin n) A.toCycleSet B.toCycleSet
  have hprod : @CycleSet.IsTranspose (Fin m × Fin n) csProd :=
    @CycleSet.instIsTransposeProd (Fin m) (Fin n) A.toCycleSet B.toCycleSet
      ((isTranspose_iff A).mp hA) ((isTranspose_iff B).mp hB)
  exact (isTranspose_iff _).mpr
    ((@CycleSetEquiv.isTranspose_iff (Fin (m * n)) (Fin m × Fin n)
      (A.product B).toCycleSet csProd (A.productCycleSetEquiv B)).mpr hprod)

/-- The product `A.product B` of two square-free cycle matrices `A` and `B` is square-free. -/
theorem IsSquareFree.product {m n : ℕ} {A : CycleMatrix m} {B : CycleMatrix n}
    (hA : A.IsSquareFree) (hB : B.IsSquareFree) :
    (A.product B).IsSquareFree := by
  let csProd := @CycleSet.instCycleSetProd (Fin m) (Fin n) A.toCycleSet B.toCycleSet
  have hprod : @CycleSet.IsSquareFree (Fin m × Fin n) csProd :=
    @CycleSet.instIsSquareFreeProd (Fin m) (Fin n) A.toCycleSet B.toCycleSet
      ((isSquareFree_iff A).mp hA) ((isSquareFree_iff B).mp hB)
  exact (isSquareFree_iff _).mpr
    ((@CycleSetEquiv.isSquareFree_iff (Fin (m * n)) (Fin m × Fin n)
      (A.product B).toCycleSet csProd (A.productCycleSetEquiv B)).mpr hprod)

/-- In any transpose cycle matrix `M : CycleMatrix n`, every column $i \mapsto M_{i,j}$ is a
bijection of `Fin n`. -/
theorem IsTranspose.bijective_col {n : ℕ} {M : CycleMatrix n} (hM : M.IsTranspose)
    (j : Fin n) : Function.Bijective (fun i : Fin n ↦ M i j) :=
  ((M.isTranspose_iff_bijective_col_and_right_cycle).mp hM).1 j

/-- The $j$-th column of a transpose cycle matrix `M : CycleMatrix n` packaged as a permutation of
`Fin n`. -/
@[nolint defsWithUnderscore]
noncomputable def colPerm {n : ℕ} (M : CycleMatrix n) (hM : M.IsTranspose) (j : Fin n) :
    Equiv.Perm (Fin n) :=
  Equiv.ofBijective (fun i ↦ M i j) (hM.bijective_col j)

lemma colPerm_def {n : ℕ} (M : CycleMatrix n) (hM : M.IsTranspose) (j : Fin n) :
    M.colPerm hM j = Equiv.ofBijective (fun i ↦ M i j) (hM.bijective_col j) := by rfl

@[simp, grind =] lemma colPerm_apply {n : ℕ} (M : CycleMatrix n) (hM : M.IsTranspose)
    (j i : Fin n) : M.colPerm hM j i = M i j := by rfl

/-- Every transpose cycle matrix `M : CycleMatrix n` is irretractable and has bijective columns
$i \mapsto M_{i,j}$ for all $j \in \mathrm{Fin}\,n$. -/
theorem IsTranspose.isIrretractable_and_bijective_col {n : ℕ} {M : CycleMatrix n}
    (hM : M.IsTranspose) :
    M.IsIrretractable ∧ ∀ j : Fin n, Function.Bijective (fun i : Fin n ↦ M i j) :=
  ⟨hM.isIrretractable, hM.bijective_col⟩

end CycleMatrix

/-- Explicit infinite tower of $4^{k+1} \times 4^{k+1}$ transpose cycle matrices defined inductively
by iterated `CycleMatrix.product` powers of `exampleFourTranspose₁`. -/
@[expose, nolint defsWithUnderscore]
def transposeTower : (k : ℕ) → CycleMatrix (4 ^ (k + 1))
  | 0 => exampleFourTranspose₁
  | k + 1 => (transposeTower k).product exampleFourTranspose₁

@[simp, grind =] lemma transposeTower_zero :
    transposeTower 0 = exampleFourTranspose₁ := rfl

@[simp, grind =] lemma transposeTower_succ (k : ℕ) :
    transposeTower (k + 1) = (transposeTower k).product exampleFourTranspose₁ := rfl

/-- Every cycle matrix `transposeTower k` ($k \in \mathbb{N}$) in the infinite $4^{k+1} \times
4^{k+1}$ tower is a transpose cycle matrix. -/
theorem isTranspose_transposeTower (k : ℕ) : (transposeTower k).IsTranspose := by
  induction k with
  | zero => exact isTranspose_exampleFourTranspose₁
  | succ _ ih => exact ih.product isTranspose_exampleFourTranspose₁

/-- Every cycle matrix `transposeTower k` ($k \in \mathbb{N}$) in the infinite $4^{k+1} \times
4^{k+1}$ tower is irretractable. -/
theorem isIrretractable_transposeTower (k : ℕ) : (transposeTower k).IsIrretractable :=
  (isTranspose_transposeTower k).isIrretractable

/-- No member `transposeTower k` ($k \in \mathbb{N}$) of the iterated `exampleFourTranspose₁`
tower is square-free. -/
theorem not_isSquareFree_transposeTower (k : ℕ) : ¬ (transposeTower k).IsSquareFree := by
  induction k with
  | zero => exact not_isSquareFree_exampleFourTranspose₁
  | succ m _ =>
    rw [CycleMatrix.isSquareFree_iff_diag_eq]
    intro h
    let x₀ : Fin (4 ^ (m + 1)) := ⟨0, Nat.pos_of_ne_zero (by positivity)⟩
    let idx := rowMajorProdEquiv (4 ^ (m + 1)) 4 (x₀, 1)
    have hdiag : ((transposeTower m).product exampleFourTranspose₁) idx idx = idx := h idx
    rw [CycleMatrix.product_rowMajorProdEquiv_apply] at hdiag
    have hpair := (rowMajorProdEquiv (4 ^ (m + 1)) 4).injective hdiag
    have h1 : exampleFourTranspose₁ 1 1 = 1 := (Prod.ext_iff.mp hpair).2
    exact absurd h1 (by decide)

end TransposeCycleMatrices

end Papers.arxiv_2303_09398
