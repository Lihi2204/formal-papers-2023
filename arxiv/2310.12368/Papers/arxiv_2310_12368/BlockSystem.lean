module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yangjiang Wei, Yi Ming Zou, "Isomorphism
   classes of idempotent evolution algebras", arXiv:2310.12368,
   https://arxiv.org/abs/2310.12368, DOI: https://doi.org/10.1016/j.laa.2023.06.006. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Papers.arxiv_2310_12368.Defs
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import TauCeti.LinearAlgebra.Matrix.Block

/-!
# Block Linear Systems for Fixed-Point Counts `b(μ, t)`

Block-diagonal decomposition, row-reduced cycle blocks, and determinant criteria for the linear
system characterizing invertible matrices fixed by `μ t` in Yangjiang Wei and Yi Ming Zou,
*Isomorphism classes of idempotent evolution algebras* (`arXiv:2310.12368v1`, Linear Algebra
Appl., 2023), formalized under standard Lean axioms.

## Main declarations

- **Shifted torus and full block linear system**: `shiftedTorusMatrix`, `row_fixed_eq_iff_mulVec`,
  `coeffBlock`, `systemMatrix`, `systemMatrix_mulVec_eq_zero_iff`,
  `fixedMatrixCount_eq_natCard_det_ne_zero`, `fixedMatrixCount_eq_card_det_ne_zero`
- **Contiguous cycle coordinates and block decomposition**: `cycleStartVertex`, `cycleVertex`,
  `cycleDecompositionEquiv`, `permOfPartition_cycleVertex`, `cycleBlock`,
  `systemMatrix_det_eq_prod_cycleBlock_det`
- **Sub-blocks and reduced cycle matrices**: `fixedSubBlock`, `scalarCycleTerm`,
  `fixedSubBlock_det`, `det_sub_shiftedTorusMatrix`, `reducedCycleMatrix`
- **Row-solvability criterion and vanishing corollary**:
  `exists_nonzero_rows_mulVec_eq_zero_iff`, `fixedMatrixCount_eq_zero_of_not_exists_nonzero_rows`,
  `fixedMatrixCount_eq_zero_of_not_conditions`
- **Concrete evaluations (`n = 3` and `n = 4`)**: `shiftedTorusMatrix_part111`,
  `coeffBlock_part111_diag`, `permMatrix_part13`, `permMatrix_part13_inv`,
  `shiftedTorusMatrix_part13`, `coeffBlock_part13_zero_zero`, `cycleBlock_part13_one`,
  `exists_nonzero_rows_part111_iff`, `part13_raw_conditions_iff`,
  `exists_nonzero_rows_part13_iff`

## Source correspondence

- `main.tex` (`arXiv:2310.12368v1`), Section 3:
  - Equations (`\label{e31}`–`\label{e36}`): `shiftedTorusMatrix`, `row_fixed_eq_iff_mulVec`,
    `coeffBlock`, `systemMatrix`, `systemMatrix_mulVec_eq_zero_iff`,
    `fixedMatrixCount_eq_card_det_ne_zero`.
  - Equations (`\label{e37}`–`\label{e314}`): `cycleBlock`,
    `systemMatrix_det_eq_prod_cycleBlock_det`, `fixedSubBlock`, `scalarCycleTerm`,
    `fixedSubBlock_det`, `det_sub_shiftedTorusMatrix`, `reducedCycleMatrix`.
  - Example 3.1 (lines 240–291): `shiftedTorusMatrix_part111`, `coeffBlock_part111_diag`,
    `permMatrix_part13`, `permMatrix_part13_inv`, `shiftedTorusMatrix_part13`,
    `coeffBlock_part13_zero_zero`, `cycleBlock_part13_one`.
  - Theorem 3.1 (`\label{e315}`, lines 326–354) and line 375 vanishing step:
    `exists_nonzero_rows_mulVec_eq_zero_iff`,
    `fixedMatrixCount_eq_zero_of_not_exists_nonzero_rows`,
    `fixedMatrixCount_eq_zero_of_not_conditions`.
  - Example 3.2 (lines 356–373): `exists_nonzero_rows_part111_iff`,
    `part13_raw_conditions_iff`, `exists_nonzero_rows_part13_iff`.

## Formalization Notes

None in Section 3.
-/

public section

universe u

namespace Papers.arxiv_2310_12368

open scoped BigOperators Matrix

/-! ### 1. Shifted torus matrix and full block linear system -/

/-- The shifted torus matrix `diag(t^2) * P_{μ⁻¹}` governing the row-coupled linear system for
matrices fixed under `monomialElem (permOfPartition μ) t`. -/
noncomputable def shiftedTorusMatrix {n : ℕ} {F : Type u} [CommRing F]
    (μ : n.Partition) (t : Fin n → Fˣ) : Matrix (Fin n) (Fin n) F :=
  diagMatrixOfUnits (t ^ 2) * permMatrix n F (permOfPartition μ)⁻¹

theorem shiftedTorusMatrix_def {n : ℕ} {F : Type u} [CommRing F]
    (μ : n.Partition) (t : Fin n → Fˣ) :
    shiftedTorusMatrix μ t =
      diagMatrixOfUnits (t ^ 2) * permMatrix n F (permOfPartition μ)⁻¹ := by rfl

@[simp, grind =]
theorem shiftedTorusMatrix_apply {n : ℕ} {F : Type u} [CommRing F]
    (μ : n.Partition) (t : Fin n → Fˣ) (j k : Fin n) :
    shiftedTorusMatrix μ t j k = if k = permOfPartition μ j then (t j : F) ^ 2 else 0 := by
  rw [shiftedTorusMatrix_def, Matrix.mul_apply, Finset.sum_eq_single j]
  · simp only [diagMatrixOfUnits_apply, ↓reduceIte, Pi.pow_apply, Units.val_pow_eq_pow_val,
      permMatrix_apply, Equiv.Perm.inv_def]
    by_cases h : k = permOfPartition μ j
    · subst h; simp
    · have h' : j ≠ (permOfPartition μ).symm k := fun hj ↦
        h (by rw [hj, Equiv.apply_symm_apply])
      simp [h, h']
  · intro l _ hl; simp [Ne.symm hl]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

@[simp, grind =]
theorem shiftedTorusMatrix_mulVec {n : ℕ} {F : Type u} [CommRing F]
    (μ : n.Partition) (t : Fin n → Fˣ) (v : Fin n → F) (j : Fin n) :
    (shiftedTorusMatrix μ t).mulVec v j = (t j : F) ^ 2 * v (permOfPartition μ j) := by
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single (permOfPartition μ j)]
  · simp [shiftedTorusMatrix_apply]
  · intro k _ hk; simp [shiftedTorusMatrix_apply, hk]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

/-- The shifted torus matrix is invertible over any commutative ring. -/
theorem isUnit_shiftedTorusMatrix {n : ℕ} {F : Type u} [CommRing F]
    (μ : n.Partition) (t : Fin n → Fˣ) : IsUnit (shiftedTorusMatrix μ t) :=
  ⟨diagGL n F (t ^ 2) * permGL n F (permOfPartition μ)⁻¹,
    by rw [Units.val_mul, diagGL_val, permGL_val, shiftedTorusMatrix_def]⟩

/-- Equivalence between the scalar fixed-point equations and the row-vector system involving
`shiftedTorusMatrix μ t`. -/
theorem row_fixed_eq_iff_mulVec {n : ℕ} {F : Type u} [CommRing F]
    (μ : n.Partition) (t : Fin n → Fˣ) (X : Matrix (Fin n) (Fin n) F) :
    (∀ i j : Fin n,
        (t i : F) * X i j - (t j : F) ^ 2 * X (permOfPartition μ i) (permOfPartition μ j) = 0) ↔
      ∀ i : Fin n,
        (t i : F) • (fun j ↦ X i j) -
          (shiftedTorusMatrix μ t).mulVec (fun j ↦ X (permOfPartition μ i) j) = 0 := by
  refine forall_congr' fun i ↦ ?_
  rw [funext_iff]
  exact forall_congr' fun j ↦ by simp [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]

/-- The `(i, j)` block `C_{ij}` of size `n × n` in the block linear system for `μ` and `t`. -/
noncomputable def coeffBlock {n : ℕ} {F : Type u} [CommRing F]
    (μ : n.Partition) (t : Fin n → Fˣ) (i j : Fin n) : Matrix (Fin n) (Fin n) F :=
  (if i = j then (t i : F) • (1 : Matrix (Fin n) (Fin n) F) else 0) -
    (if j = permOfPartition μ i then shiftedTorusMatrix μ t else 0)

theorem coeffBlock_def {n : ℕ} {F : Type u} [CommRing F]
    (μ : n.Partition) (t : Fin n → Fˣ) (i j : Fin n) :
    coeffBlock μ t i j =
      (if i = j then (t i : F) • (1 : Matrix (Fin n) (Fin n) F) else 0) -
        (if j = permOfPartition μ i then shiftedTorusMatrix μ t else 0) := by rfl

theorem coeffBlock_diag_of_ne {n : ℕ} {F : Type u} [CommRing F]
    (μ : n.Partition) (t : Fin n → Fˣ) {i : Fin n} (hi : permOfPartition μ i ≠ i) :
    coeffBlock μ t i i = (t i : F) • (1 : Matrix (Fin n) (Fin n) F) := by
  rw [coeffBlock_def, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
    ite_eq_right_iff.mpr fun h ↦ (hi h.symm).elim, sub_zero]

theorem coeffBlock_diag_of_eq {n : ℕ} {F : Type u} [CommRing F]
    (μ : n.Partition) (t : Fin n → Fˣ) {i : Fin n} (hi : permOfPartition μ i = i) :
    coeffBlock μ t i i =
      (t i : F) • (1 : Matrix (Fin n) (Fin n) F) - shiftedTorusMatrix μ t := by
  rw [coeffBlock_def, ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hi.symm).elim]

theorem coeffBlock_offDiag_of_ne {n : ℕ} {F : Type u} [CommRing F]
    (μ : n.Partition) (t : Fin n → Fˣ) {i j : Fin n}
    (hij : i ≠ j) (hj : j ≠ permOfPartition μ i) :
    coeffBlock μ t i j = 0 := by
  rw [coeffBlock_def, ite_eq_right_iff.mpr fun h ↦ (hij h).elim,
    ite_eq_right_iff.mpr fun h ↦ (hj h).elim, sub_zero]

theorem coeffBlock_offDiag_of_eq {n : ℕ} {F : Type u} [CommRing F]
    (μ : n.Partition) (t : Fin n → Fˣ) {i j : Fin n}
    (hij : i ≠ j) (hj : j = permOfPartition μ i) :
    coeffBlock μ t i j = -shiftedTorusMatrix μ t := by
  rw [coeffBlock_def, ite_eq_right_iff.mpr fun h ↦ (hij h).elim,
    ite_eq_left_iff.mpr fun h ↦ (h hj).elim, zero_sub]

/-- The full `n² × n²` block coefficient matrix `C` assembling all blocks `coeffBlock μ t i j`. -/
noncomputable def systemMatrix {n : ℕ} {F : Type u} [CommRing F]
    (μ : n.Partition) (t : Fin n → Fˣ) : Matrix (Fin n × Fin n) (Fin n × Fin n) F :=
  Matrix.of fun p q ↦ coeffBlock μ t p.1 q.1 p.2 q.2

theorem systemMatrix_def {n : ℕ} {F : Type u} [CommRing F]
    (μ : n.Partition) (t : Fin n → Fˣ) :
    systemMatrix μ t = Matrix.of fun p q ↦ coeffBlock μ t p.1 q.1 p.2 q.2 := by rfl

@[simp, grind =]
theorem systemMatrix_apply {n : ℕ} {F : Type u} [CommRing F]
    (μ : n.Partition) (t : Fin n → Fˣ) (p q : Fin n × Fin n) :
    systemMatrix μ t p q = coeffBlock μ t p.1 q.1 p.2 q.2 := by rfl

/-- Solving `(systemMatrix μ t) *ᵥ vec(X) = 0` is equivalent to solving the entrywise fixed-point
linear equations for `X`. -/
theorem systemMatrix_mulVec_eq_zero_iff {n : ℕ} {F : Type u} [CommRing F]
    (μ : n.Partition) (t : Fin n → Fˣ) (X : Matrix (Fin n) (Fin n) F) :
    (systemMatrix μ t).mulVec (fun p ↦ X p.1 p.2) = 0 ↔
      ∀ i j : Fin n,
        (t i : F) * X i j -
          (t j : F) ^ 2 * X (permOfPartition μ i) (permOfPartition μ j) = 0 := by
  rw [funext_iff, Prod.forall]
  refine forall₂_congr fun i k ↦ ?_
  rw [Pi.zero_apply, Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hsum : (∑ a : Fin n, ∑ b : Fin n, systemMatrix μ t (i, k) (a, b) * X a b) =
      (t i : F) * X i k - (t k : F) ^ 2 * X (permOfPartition μ i) (permOfPartition μ k) := by
    simp only [systemMatrix_apply, coeffBlock_def, Matrix.sub_apply, sub_mul,
      Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_eq_single i]
      · rw [Finset.sum_eq_single k]
        · simp
        · intro b _ hb; simp [Ne.symm hb]
        · intro hm; exact (hm (Finset.mem_univ _)).elim
      · intro a _ ha; simp [Ne.symm ha]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
    · rw [Finset.sum_eq_single (permOfPartition μ i)]
      · simp only [↓reduceIte]
        exact shiftedTorusMatrix_mulVec μ t (fun b ↦ X (permOfPartition μ i) b) k
      · intro a _ ha; simp [ha]
      · intro hm; exact (hm (Finset.mem_univ _)).elim
  rw [hsum]

/-- Over any field `F`, `fixedMatrixCount F μ t` equals `Nat.card` of the subtype of `n × n`
matrices with nonzero determinant satisfying the linear fixed-point system. -/
theorem fixedMatrixCount_eq_natCard_det_ne_zero (F : Type u) [Field F] {n : ℕ}
    (μ : n.Partition) (t : Fin n → Fˣ) :
    fixedMatrixCount F μ t =
      Nat.card {X : Matrix (Fin n) (Fin n) F //
        (∀ i j : Fin n,
          (t i : F) * X i j -
            (t j : F) ^ 2 * X (permOfPartition μ i) (permOfPartition μ j) = 0) ∧
          X.det ≠ 0} := by
  rw [fixedMatrixCount_def]
  refine Nat.card_congr
    { toFun := fun A ↦ ⟨A.1.val, ?_, ?_⟩
      invFun := fun X ↦ ⟨Matrix.nonsingInvUnit X.1 (isUnit_iff_ne_zero.mpr X.2.2), ?_⟩
      left_inv := fun A ↦ Subtype.ext (Units.ext rfl)
      right_inv := fun X ↦ Subtype.ext rfl }
  · intro i j
    rw [((mem_fixedBy_monomialElem_iff (permOfPartition μ) t A.1).mp A.2) i j, mul_comm, sub_self]
  · exact isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det A.1.val).mp A.1.isUnit)
  · rw [mem_fixedBy_monomialElem_iff]
    intro i j
    change (t i : F) * X.1 i j = X.1 (permOfPartition μ i) (permOfPartition μ j) * (t j : F) ^ 2
    rw [sub_eq_zero.mp (X.2.1 i j), mul_comm]

/-- Over a finite field `F`, `fixedMatrixCount F μ t` counts matrices `X` with `X.det ≠ 0`
solving the entrywise linear system. -/
theorem fixedMatrixCount_eq_card_det_ne_zero (F : Type u) [Field F] [Fintype F] [DecidableEq F]
    {n : ℕ} (μ : n.Partition) (t : Fin n → Fˣ) :
    fixedMatrixCount F μ t =
      (Finset.univ.filter fun X : Matrix (Fin n) (Fin n) F ↦
        (∀ i j : Fin n,
          (t i : F) * X i j -
            (t j : F) ^ 2 * X (permOfPartition μ i) (permOfPartition μ j) = 0) ∧
          X.det ≠ 0).card := by
  rw [fixedMatrixCount_eq_natCard_det_ne_zero, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-! ### 2. Contiguous cycle coordinates, cycle blocks `D_i`, and sub-blocks `D_{ij}` -/

private def sigmaListConsEquiv (m : ℕ) (ms : List ℕ) :
    (Σ idx : Fin (m :: ms).length, Fin ((m :: ms).get idx)) ≃
      Fin m ⊕ (Σ idx' : Fin ms.length, Fin (ms.get idx')) where
  toFun p := Fin.cases (fun s₀ ↦ Sum.inl s₀) (fun idx' s' ↦ Sum.inr ⟨idx', s'⟩) p.1 p.2
  invFun
    | Sum.inl s₀ => ⟨0, s₀⟩
    | Sum.inr q => ⟨q.1.succ, q.2⟩
  left_inv := fun ⟨idx, _⟩ ↦ by cases idx using Fin.cases <;> rfl
  right_inv := fun x ↦ by rcases x with _ | ⟨_, _⟩ <;> rfl

private def listCycleEquiv :
    (l : List ℕ) → (Σ idx : Fin l.length, Fin (l.get idx)) ≃ Fin l.sum
  | [] => { toFun := fun p ↦ p.1.elim0, invFun := fun i ↦ i.elim0,
            left_inv := fun p ↦ p.1.elim0, right_inv := fun i ↦ i.elim0 }
  | m :: ms =>
    (sigmaListConsEquiv m ms).trans
      (((Equiv.refl (Fin m)).sumCongr (listCycleEquiv ms)).trans finSumFinEquiv)

private lemma listCycleEquiv_val :
    ∀ (l : List ℕ) (idx : Fin l.length) (s : Fin (l.get idx)),
      (listCycleEquiv l ⟨idx, s⟩).1 = (l.take idx.1).sum + s.1
  | [], idx, _ => idx.elim0
  | m :: ms, idx, s => by
    cases idx using Fin.cases with
    | zero =>
      change (finSumFinEquiv (Sum.inl s)).1 = 0 + s.1
      rw [finSumFinEquiv_apply_left, Fin.val_castAdd, Nat.zero_add]
    | succ idx' =>
      change (finSumFinEquiv (Sum.inr (listCycleEquiv ms ⟨idx', s⟩))).1 =
        ((m :: ms).take (idx'.1 + 1)).sum + s.1
      rw [finSumFinEquiv_apply_right, Fin.val_natAdd, listCycleEquiv_val ms idx' s,
        List.take_succ_cons, List.sum_cons, Nat.add_assoc]

private lemma permOfLengths_listCycleEquiv :
    ∀ (l : List ℕ) (idx : Fin l.length) (s : Fin (l.get idx)),
      permOfLengths l (listCycleEquiv l ⟨idx, s⟩) =
        listCycleEquiv l ⟨idx, finRotate (l.get idx) s⟩
  | [], idx, _ => idx.elim0
  | m :: ms, idx, s => by
    rw [permOfLengths_cons]
    cases idx using Fin.cases with
    | zero =>
      let s₀ : Fin m := s
      change (finSumFinEquiv.permCongr ((finRotate m).sumCongr (permOfLengths ms)))
        (finSumFinEquiv (Sum.inl s₀)) = finSumFinEquiv (Sum.inl (finRotate m s₀))
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inl]
    | succ idx' =>
      change (finSumFinEquiv.permCongr ((finRotate m).sumCongr (permOfLengths ms)))
        (finSumFinEquiv (Sum.inr (listCycleEquiv ms ⟨idx', s⟩))) =
        finSumFinEquiv (Sum.inr (listCycleEquiv ms ⟨idx', finRotate (ms.get idx') s⟩))
      rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sumCongr_apply, Sum.map_inr,
        permOfLengths_listCycleEquiv ms idx' s]

private lemma take_sum_add_get_le_sum :
    ∀ (l : List ℕ) (idx : Fin l.length), (l.take idx.1).sum + l.get idx ≤ l.sum
  | [], idx => idx.elim0
  | _ :: _, ⟨0, _⟩ => by simp
  | m :: ms, ⟨k + 1, hk⟩ => by
    have ih := take_sum_add_get_le_sum ms ⟨k, Nat.lt_of_succ_lt_succ hk⟩
    simp only [List.take_succ_cons, List.sum_cons, List.get_eq_getElem, List.getElem_cons_succ]
    simp only [List.get_eq_getElem] at ih
    omega

/-- Bound showing `cycleOffset μ idx.1 + (sortedParts μ).get idx ≤ n`. -/
theorem cycleOffset_add_get_le {n : ℕ} (μ : n.Partition) (idx : Fin (sortedParts μ).length) :
    cycleOffset μ idx.1 + (sortedParts μ).get idx ≤ n := by
  rw [cycleOffset_def]
  exact (take_sum_add_get_le_sum (sortedParts μ) idx).trans (sum_sortedParts μ).le

/-- Bound showing `cycleOffset μ idx.1 + s.1 < n` for every position `s` in cycle `idx`. -/
theorem cycleVertex_lt {n : ℕ} (μ : n.Partition) (idx : Fin (sortedParts μ).length)
    (s : Fin ((sortedParts μ).get idx)) :
    cycleOffset μ idx.1 + s.1 < n := by
  have hle := cycleOffset_add_get_le μ idx; omega

/-- Bound showing `cycleOffset μ idx.1 < n` for every cycle index `idx`. -/
theorem cycleStart_lt {n : ℕ} (μ : n.Partition) (idx : Fin (sortedParts μ).length) :
    cycleOffset μ idx.1 < n := by
  have hpos : 0 < (sortedParts μ).get idx := pos_of_mem_sortedParts μ (List.get_mem _ _)
  have hle := cycleOffset_add_get_le μ idx; omega

/-- The `s`-th vertex `⟨cycleOffset μ idx.1 + s.1, _⟩` in `Fin n` of the `idx`-th cycle of `μ`. -/
noncomputable def cycleVertex {n : ℕ} (μ : n.Partition) (idx : Fin (sortedParts μ).length)
    (s : Fin ((sortedParts μ).get idx)) : Fin n :=
  ⟨cycleOffset μ idx.1 + s.1, cycleVertex_lt μ idx s⟩

theorem cycleVertex_def {n : ℕ} (μ : n.Partition) (idx : Fin (sortedParts μ).length)
    (s : Fin ((sortedParts μ).get idx)) :
    cycleVertex μ idx s = ⟨cycleOffset μ idx.1 + s.1, cycleVertex_lt μ idx s⟩ := by rfl

@[simp, grind =]
theorem cycleVertex_val {n : ℕ} (μ : n.Partition) (idx : Fin (sortedParts μ).length)
    (s : Fin ((sortedParts μ).get idx)) :
    (cycleVertex μ idx s).1 = cycleOffset μ idx.1 + s.1 := by rfl

/-- Initial vertex `⟨cycleOffset μ idx.1, _⟩` of the `idx`-th cycle of `μ`. -/
noncomputable def cycleStartVertex {n : ℕ} (μ : n.Partition)
    (idx : Fin (sortedParts μ).length) : Fin n :=
  ⟨cycleOffset μ idx.1, cycleStart_lt μ idx⟩

theorem cycleStartVertex_def {n : ℕ} (μ : n.Partition) (idx : Fin (sortedParts μ).length) :
    cycleStartVertex μ idx = ⟨cycleOffset μ idx.1, cycleStart_lt μ idx⟩ := by rfl

@[simp, grind =]
theorem cycleStartVertex_val {n : ℕ} (μ : n.Partition) (idx : Fin (sortedParts μ).length) :
    (cycleStartVertex μ idx).1 = cycleOffset μ idx.1 := by rfl

/-- Equivalence decomposing `Fin n` into the disjoint contiguous cycles of `sortedParts μ`. -/
noncomputable def cycleDecompositionEquiv {n : ℕ} (μ : n.Partition) :
    (Σ idx : Fin (sortedParts μ).length, Fin ((sortedParts μ).get idx)) ≃ Fin n :=
  (listCycleEquiv (sortedParts μ)).trans (finCongr (sum_sortedParts μ))

@[simp, grind =]
theorem cycleDecompositionEquiv_apply {n : ℕ} (μ : n.Partition)
    (idx : Fin (sortedParts μ).length) (s : Fin ((sortedParts μ).get idx)) :
    cycleDecompositionEquiv μ ⟨idx, s⟩ = cycleVertex μ idx s := by
  ext; simp [cycleDecompositionEquiv, listCycleEquiv_val, cycleOffset_def]

/-- Action of `permOfPartition μ` on `cycleVertex μ idx s`: it rotates `s` within cycle `idx`. -/
@[simp, grind =]
theorem permOfPartition_cycleVertex {n : ℕ} (μ : n.Partition)
    (idx : Fin (sortedParts μ).length) (s : Fin ((sortedParts μ).get idx)) :
    permOfPartition μ (cycleVertex μ idx s) =
      cycleVertex μ idx (finRotate ((sortedParts μ).get idx) s) := by
  rw [← cycleDecompositionEquiv_apply, ← cycleDecompositionEquiv_apply]
  simp [cycleDecompositionEquiv, permOfPartition_def, permOfLengths_listCycleEquiv]

private lemma cycleVertex_injective {n : ℕ} (μ : n.Partition) (idx : Fin (sortedParts μ).length) :
    Function.Injective (cycleVertex μ idx) := fun s₁ s₂ h ↦ by
  have h' : cycleDecompositionEquiv μ ⟨idx, s₁⟩ = cycleDecompositionEquiv μ ⟨idx, s₂⟩ := by
    simpa using h
  exact eq_of_heq (Sigma.mk.inj ((cycleDecompositionEquiv μ).injective h')).2

private lemma cycleVertex_ne_of_idx_ne {n : ℕ} (μ : n.Partition)
    {idx₁ idx₂ : Fin (sortedParts μ).length} (h : idx₁ ≠ idx₂)
    (s₁ : Fin ((sortedParts μ).get idx₁)) (s₂ : Fin ((sortedParts μ).get idx₂)) :
    cycleVertex μ idx₁ s₁ ≠ cycleVertex μ idx₂ s₂ := fun heq ↦ by
  have h' : cycleDecompositionEquiv μ ⟨idx₁, s₁⟩ = cycleDecompositionEquiv μ ⟨idx₂, s₂⟩ := by
    simpa using heq
  exact h (Sigma.mk.inj ((cycleDecompositionEquiv μ).injective h')).1

private lemma take_sum_eq_of_get_eq_one :
    ∀ (l : List ℕ), (∀ x ∈ l, 0 < x) → l.Pairwise (· ≤ ·) →
      ∀ (idx : Fin l.length), l.get idx = 1 → (l.take idx.1).sum = idx.1
  | [], _, _, idx, _ => idx.elim0
  | _ :: _, _, _, ⟨0, _⟩, _ => rfl
  | m :: ms, hpos, hpw, ⟨k + 1, hk⟩, h1 => by
    rw [List.pairwise_cons] at hpw
    have hm_pos : 0 < m := hpos m List.mem_cons_self
    have hm_le := hpw.1 _ (List.get_mem ms ⟨k, Nat.lt_of_succ_lt_succ hk⟩)
    have h1' : ms.get ⟨k, Nat.lt_of_succ_lt_succ hk⟩ = 1 := h1
    have ih := take_sum_eq_of_get_eq_one ms (fun x hx ↦ hpos x (List.mem_cons_of_mem m hx))
      hpw.2 ⟨k, Nat.lt_of_succ_lt_succ hk⟩ h1'
    simp [List.take_succ_cons, show m = 1 by omega, ih, Nat.add_comm]

/-- Any cycle of length `1` in `sortedParts μ` satisfies `cycleOffset μ idx.1 = idx.1`. -/
theorem cycleOffset_eq_of_get_eq_one {n : ℕ} (μ : n.Partition)
    (idx : Fin (sortedParts μ).length) (h1 : (sortedParts μ).get idx = 1) :
    cycleOffset μ idx.1 = idx.1 := by
  rw [cycleOffset_def]
  exact take_sum_eq_of_get_eq_one (sortedParts μ) (fun _ hx ↦ pos_of_mem_sortedParts μ hx)
    (pairwise_le_sortedParts μ) idx h1

/-- The `idx`-th diagonal block `D_i` of `systemMatrix μ t` corresponding to cycle `idx`. -/
noncomputable def cycleBlock {n : ℕ} {F : Type u} [CommRing F]
    (μ : n.Partition) (t : Fin n → Fˣ) (idx : Fin (sortedParts μ).length) :
    Matrix (Fin ((sortedParts μ).get idx) × Fin n)
      (Fin ((sortedParts μ).get idx) × Fin n) F :=
  Matrix.of fun p q ↦ coeffBlock μ t (cycleVertex μ idx p.1) (cycleVertex μ idx q.1) p.2 q.2

theorem cycleBlock_def {n : ℕ} {F : Type u} [CommRing F]
    (μ : n.Partition) (t : Fin n → Fˣ) (idx : Fin (sortedParts μ).length) :
    cycleBlock μ t idx =
      Matrix.of fun p q ↦
        coeffBlock μ t (cycleVertex μ idx p.1) (cycleVertex μ idx q.1) p.2 q.2 := by rfl

@[simp, grind =]
theorem cycleBlock_apply {n : ℕ} {F : Type u} [CommRing F]
    (μ : n.Partition) (t : Fin n → Fˣ) (idx : Fin (sortedParts μ).length)
    (p q : Fin ((sortedParts μ).get idx) × Fin n) :
    cycleBlock μ t idx p q =
      coeffBlock μ t (cycleVertex μ idx p.1) (cycleVertex μ idx q.1) p.2 q.2 := by rfl

/-- Determinant factorization `det(C) = ∏_i det(D_i)` of `systemMatrix μ t` into cycle blocks. -/
theorem systemMatrix_det_eq_prod_cycleBlock_det {n : ℕ} {F : Type u} [CommRing F]
    (μ : n.Partition) (t : Fin n → Fˣ) :
    (systemMatrix μ t).det = ∏ idx : Fin (sortedParts μ).length, (cycleBlock μ t idx).det := by
  let e : (Σ idx : Fin (sortedParts μ).length, Fin ((sortedParts μ).get idx) × Fin n) ≃
      Fin n × Fin n :=
    (Equiv.sigmaProdDistrib (fun idx ↦ Fin ((sortedParts μ).get idx)) (Fin n)).symm.trans
      ((cycleDecompositionEquiv μ).prodCongr (Equiv.refl (Fin n)))
  rw [← Matrix.det_reindex_self e.symm (systemMatrix μ t)]
  have hbd : (systemMatrix μ t).reindex e.symm e.symm =
      Matrix.blockDiagonal' (fun idx ↦ cycleBlock μ t idx) := by
    ext ⟨idx₁, s₁, a⟩ ⟨idx₂, s₂, b⟩
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply, e,
      Equiv.trans_apply, Equiv.sigmaProdDistrib_symm_apply, Equiv.prodCongr_apply,
      Matrix.blockDiagonal'_apply]
    change coeffBlock μ t (cycleDecompositionEquiv μ ⟨idx₁, s₁⟩)
      (cycleDecompositionEquiv μ ⟨idx₂, s₂⟩) a b = _
    rw [cycleDecompositionEquiv_apply, cycleDecompositionEquiv_apply]
    by_cases hidx : idx₁ = idx₂
    · subst hidx; simp [cycleBlock_apply]
    · simp only [hidx, ↓reduceDIte]
      have hne₁ := cycleVertex_ne_of_idx_ne μ hidx s₁ s₂
      have hne₂ : cycleVertex μ idx₂ s₂ ≠ permOfPartition μ (cycleVertex μ idx₁ s₁) := by
        rw [permOfPartition_cycleVertex]
        exact cycleVertex_ne_of_idx_ne μ (Ne.symm hidx) s₂ _
      rw [coeffBlock_offDiag_of_ne μ t hne₁ hne₂, Matrix.zero_apply]
  rw [hbd, Matrix.det_blockDiagonal']

/-- Sub-block `D_{ij}` obtained by restricting `(t i) • I_n - shiftedTorusMatrix μ t` to the
`j`-th contiguous cycle of `μ`. -/
noncomputable def fixedSubBlock {n : ℕ} {F : Type u} [CommRing F]
    (μ : n.Partition) (t : Fin n → Fˣ) (i : Fin n) (j : Fin (sortedParts μ).length) :
    Matrix (Fin ((sortedParts μ).get j)) (Fin ((sortedParts μ).get j)) F :=
  Matrix.of fun s s' ↦
    ((t i : F) • (1 : Matrix (Fin n) (Fin n) F) - shiftedTorusMatrix μ t)
      (cycleVertex μ j s) (cycleVertex μ j s')

theorem fixedSubBlock_def {n : ℕ} {F : Type u} [CommRing F]
    (μ : n.Partition) (t : Fin n → Fˣ) (i : Fin n) (j : Fin (sortedParts μ).length) :
    fixedSubBlock μ t i j =
      Matrix.of fun s s' ↦
        ((t i : F) • (1 : Matrix (Fin n) (Fin n) F) - shiftedTorusMatrix μ t)
          (cycleVertex μ j s) (cycleVertex μ j s') := by rfl

@[simp, grind =]
theorem fixedSubBlock_apply {n : ℕ} {F : Type u} [CommRing F]
    (μ : n.Partition) (t : Fin n → Fˣ) (i : Fin n) (j : Fin (sortedParts μ).length)
    (s s' : Fin ((sortedParts μ).get j)) :
    fixedSubBlock μ t i j s s' =
      (if s = s' then (t i : F) else 0) -
        (if s' = finRotate ((sortedParts μ).get j) s then
          (t (cycleVertex μ j s) : F) ^ 2 else 0) := by
  rw [fixedSubBlock_def, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
    shiftedTorusMatrix_apply, permOfPartition_cycleVertex]
  congr 1
  · by_cases h : s = s'
    · subst h; simp
    · simp [h, show cycleVertex μ j s ≠ cycleVertex μ j s' from
        fun hc ↦ h (cycleVertex_injective μ j hc)]
  · by_cases h : s' = finRotate ((sortedParts μ).get j) s
    · rw [h]; simp
    · have hne : cycleVertex μ j s' ≠ cycleVertex μ j (finRotate ((sortedParts μ).get j) s) :=
        fun hc ↦ h (cycleVertex_injective μ j hc)
      rw [ite_eq_right_iff.mpr fun hc ↦ (hne hc).elim,
        ite_eq_right_iff.mpr fun hc ↦ (h hc).elim]

/-- Scalar cycle factor `m_{ij} = t_i^{μ_j} - ∏_s t_{k_j + s}^2`. -/
noncomputable def scalarCycleTerm {n : ℕ} {F : Type u} [CommRing F]
    (μ : n.Partition) (t : Fin n → Fˣ) (i : Fin n) (j : Fin (sortedParts μ).length) : F :=
  (t i : F) ^ (sortedParts μ).get j -
    ∏ s : Fin ((sortedParts μ).get j), (t (cycleVertex μ j s) : F) ^ 2

theorem scalarCycleTerm_def {n : ℕ} {F : Type u} [CommRing F]
    (μ : n.Partition) (t : Fin n → Fˣ) (i : Fin n) (j : Fin (sortedParts μ).length) :
    scalarCycleTerm μ t i j =
      (t i : F) ^ (sortedParts μ).get j -
        ∏ s : Fin ((sortedParts μ).get j), (t (cycleVertex μ j s) : F) ^ 2 := by rfl

/-- Reduced `n × n` matrix `R_i = (∏_s t_{k_i + s}) • I_n - (shiftedTorusMatrix μ t)^{μ_i}`. -/
noncomputable def reducedCycleMatrix {n : ℕ} {F : Type u} [CommRing F]
    (μ : n.Partition) (t : Fin n → Fˣ) (idx : Fin (sortedParts μ).length) :
    Matrix (Fin n) (Fin n) F :=
  (∏ s : Fin ((sortedParts μ).get idx), (t (cycleVertex μ idx s) : F)) •
      (1 : Matrix (Fin n) (Fin n) F) -
    shiftedTorusMatrix μ t ^ (sortedParts μ).get idx

theorem reducedCycleMatrix_def {n : ℕ} {F : Type u} [CommRing F]
    (μ : n.Partition) (t : Fin n → Fˣ) (idx : Fin (sortedParts μ).length) :
    reducedCycleMatrix μ t idx =
      (∏ s : Fin ((sortedParts μ).get idx), (t (cycleVertex μ idx s) : F)) •
          (1 : Matrix (Fin n) (Fin n) F) -
        shiftedTorusMatrix μ t ^ (sortedParts μ).get idx := by rfl

/-! ### 3. Determinant evaluation of `fixedSubBlock` and row-reduction equivalence -/

private lemma finRotate_symm_apply_succ (m' : ℕ) (i : Fin (m' + 1)) :
    (finRotate (m' + 1)).symm i = i - 1 :=
  (finRotate (m' + 1)).injective (by simp)

private lemma fin_sub_one_ne_self {m' : ℕ} (hm' : 0 < m') (x : Fin (m' + 1)) :
    x - 1 ≠ x := by
  intro h
  have hval := congrArg Fin.val (show (1 : Fin (m' + 1)) = 0 by simpa using sub_eq_zero.mpr h)
  rw [Fin.val_one', Fin.val_zero, Nat.mod_eq_of_lt (by omega)] at hval
  omega

private lemma fin_nsmul_one {m' : ℕ} :
    ∀ (k : ℕ) (hk : k < m' + 1), k • (1 : Fin (m' + 1)) = ⟨k, hk⟩
  | 0, _ => by rw [zero_smul]; rfl
  | k + 1, hk => by
    rw [succ_nsmul, fin_nsmul_one k (by omega)]
    ext
    simp only [Fin.val_add, Fin.val_one']
    rw [Nat.mod_eq_of_lt (show 1 < m' + 1 by omega), Nat.mod_eq_of_lt hk]

private lemma perm_eq_one_or_symm_finRotate {m' : ℕ} (hm' : 0 < m')
    {σ : Equiv.Perm (Fin (m' + 1))}
    (hσ : ∀ i : Fin (m' + 1), σ i = i ∨ σ i = (finRotate (m' + 1)).symm i) :
    σ = 1 ∨ σ = (finRotate (m' + 1)).symm := by
  have hσ' : ∀ i : Fin (m' + 1), σ i = i ∨ σ i = i - 1 := fun i ↦ by
    simpa [finRotate_symm_apply_succ] using hσ i
  have hstep : ∀ x : Fin (m' + 1), σ x = x - 1 → σ (x - 1) = (x - 1) - 1 := fun x hx ↦ by
    rcases hσ' (x - 1) with h1 | h2
    · exact (fin_sub_one_ne_self hm' x (σ.injective (h1.trans hx.symm))).elim
    · exact h2
  have hiter : ∀ (k : ℕ) (x : Fin (m' + 1)), σ x = x - 1 →
      σ (x - k • (1 : Fin (m' + 1))) = (x - k • (1 : Fin (m' + 1))) - 1 := by
    intro k
    induction k with
    | zero => intro x hx; rw [zero_smul, sub_zero]; exact hx
    | succ k ih =>
      intro x hx
      rw [succ_nsmul, sub_add_eq_sub_sub]
      exact hstep _ (ih x hx)
  by_cases hex : ∃ x : Fin (m' + 1), σ x = x - 1
  · right
    rcases hex with ⟨x, hx⟩
    refine Equiv.Perm.ext fun y ↦ ?_
    have hy : y = x - (x - y).1 • (1 : Fin (m' + 1)) := by
      rw [fin_nsmul_one (x - y).1 (x - y).2, sub_sub_cancel]
    have hres := hiter (x - y).1 x hx
    rw [← hy] at hres
    rw [hres, finRotate_symm_apply_succ]
  · left
    push Not at hex
    exact Equiv.Perm.ext fun y ↦ (hσ' y).resolve_right (hex y)

private lemma cyclicBidiag_det {F : Type u} [CommRing F] {m : ℕ} (hm : 0 < m)
    (α : F) (c : Fin m → F) :
    (Matrix.of fun s s' : Fin m ↦
      (if s = s' then α else 0) - (if s' = finRotate m s then c s else 0)).det =
        α ^ m - ∏ s : Fin m, c s := by
  rcases m with _ | m'
  · omega
  set M : Matrix (Fin (m' + 1)) (Fin (m' + 1)) F :=
    Matrix.of fun s s' : Fin (m' + 1) ↦
      (if s = s' then α else 0) - (if s' = finRotate (m' + 1) s then c s else 0)
  by_cases hm0 : m' = 0
  · subst hm0
    rw [Matrix.det_fin_one, Fin.prod_univ_one]
    simp [M, finRotate_one]
  · have hm' : 0 < m' := Nat.pos_of_ne_zero hm0
    rw [Matrix.det_apply]
    let ρ : Equiv.Perm (Fin (m' + 1)) := (finRotate (m' + 1)).symm
    rw [← Finset.sum_subset (Finset.subset_univ ({1, ρ} : Finset (Equiv.Perm (Fin (m' + 1)))))]
    · have hne : (1 : Equiv.Perm (Fin (m' + 1))) ≠ ρ := fun h ↦ by
        have h0 := congrFun (congrArg DFunLike.coe h.symm) 0
        rw [Equiv.Perm.one_apply, finRotate_symm_apply_succ] at h0
        exact fin_sub_one_ne_self hm' 0 h0
      rw [Finset.sum_pair hne]
      have hterm1 : Equiv.Perm.sign (1 : Equiv.Perm (Fin (m' + 1))) •
          ∏ i : Fin (m' + 1), M ((1 : Equiv.Perm (Fin (m' + 1))) i) i = α ^ (m' + 1) := by
        have hEach : ∀ i : Fin (m' + 1), M i i = α := fun i ↦ by
          change (if i = i then α else 0) - (if i = finRotate (m' + 1) i then c i else 0) = α
          have hrot : i ≠ finRotate (m' + 1) i := fun h ↦ by
            have h' := congrArg (finRotate (m' + 1)).symm h
            rw [Equiv.symm_apply_apply, finRotate_symm_apply_succ] at h'
            exact fin_sub_one_ne_self hm' i h'
          rw [ite_eq_left_iff.mpr fun h ↦ (h rfl).elim,
            ite_eq_right_iff.mpr fun h ↦ (hrot h).elim, sub_zero]
        simp [hEach]
      have hterm2 : Equiv.Perm.sign ρ • ∏ i : Fin (m' + 1), M (ρ i) i =
          -(∏ s : Fin (m' + 1), c s) := by
        have hEach : ∀ i : Fin (m' + 1), M (ρ i) i = -c (ρ i) := fun i ↦ by
          change (if ρ i = i then α else 0) -
            (if i = finRotate (m' + 1) (ρ i) then c (ρ i) else 0) = -c (ρ i)
          have hne_i : ρ i ≠ i := by
            rw [show ρ i = i - 1 from finRotate_symm_apply_succ m' i]
            exact fin_sub_one_ne_self hm' i
          have heq_i : i = finRotate (m' + 1) (ρ i) := (Equiv.apply_symm_apply _ i).symm
          rw [ite_eq_right_iff.mpr fun h ↦ (hne_i h).elim,
            ite_eq_left_iff.mpr fun h ↦ (h heq_i).elim, zero_sub]
        have hprod : (∏ i : Fin (m' + 1), M (ρ i) i) = (-1 : F) ^ (m' + 1) * ∏ s, c s := by
          simp only [hEach]
          rw [Finset.prod_neg, Finset.card_univ, Fintype.card_fin]
          exact congrArg _ (Equiv.prod_comp ρ c)
        have hsign : Equiv.Perm.sign ρ = (-1 : ℤˣ) ^ m' := by
          rw [show ρ = (finRotate (m' + 1))⁻¹ from rfl, Equiv.Perm.sign_inv, sign_finRotate,
            Nat.add_sub_cancel]
        rw [hprod, hsign, Units.smul_def, zsmul_eq_mul, Units.val_pow_eq_pow_val, Units.val_neg,
          Units.val_one, Int.cast_pow, Int.cast_neg, Int.cast_one, ← mul_assoc, ← pow_add,
          (show Odd (m' + (m' + 1)) from ⟨m', by omega⟩).neg_one_pow, neg_one_mul]
      rw [hterm1, hterm2, sub_eq_add_neg]
    · intro σ _ hnotmem
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnotmem
      have hex : ∃ i : Fin (m' + 1), σ i ≠ i ∧ σ i ≠ ρ i := by
        by_contra hall; push Not at hall
        rcases perm_eq_one_or_symm_finRotate hm'
          (fun i ↦ if hs : σ i = i then Or.inl hs else Or.inr (hall i hs)) with rfl | rfl
        · exact hnotmem.1 rfl
        · exact hnotmem.2 rfl
      rcases hex with ⟨i₀, hi₁, hi₂⟩
      have hzero : M (σ i₀) i₀ = 0 := by
        change (if σ i₀ = i₀ then α else 0) -
          (if i₀ = finRotate (m' + 1) (σ i₀) then c (σ i₀) else 0) = 0
        have hi₂' : i₀ ≠ finRotate (m' + 1) (σ i₀) := fun h ↦ by
          have h' := congrArg (finRotate (m' + 1)).symm h
          rw [Equiv.symm_apply_apply] at h'
          exact hi₂ h'.symm
        rw [ite_eq_right_iff.mpr fun h ↦ (hi₁ h).elim,
          ite_eq_right_iff.mpr fun h ↦ (hi₂' h).elim, sub_zero]
      have hp0 : (∏ i : Fin (m' + 1), M (σ i) i) = 0 :=
        Finset.prod_eq_zero (f := fun i ↦ M (σ i) i) (Finset.mem_univ i₀) hzero
      rw [hp0, smul_zero]

/-- Determinant of `fixedSubBlock μ t i j` equals `scalarCycleTerm μ t i j`. -/
theorem fixedSubBlock_det {n : ℕ} {F : Type u} [CommRing F]
    (μ : n.Partition) (t : Fin n → Fˣ) (i : Fin n) (j : Fin (sortedParts μ).length) :
    (fixedSubBlock μ t i j).det = scalarCycleTerm μ t i j := by
  have hm : 0 < (sortedParts μ).get j := pos_of_mem_sortedParts μ (List.get_mem _ _)
  have heq : fixedSubBlock μ t i j =
      Matrix.of fun s s' : Fin ((sortedParts μ).get j) ↦
        (if s = s' then (t i : F) else 0) -
          (if s' = finRotate ((sortedParts μ).get j) s then
            (t (cycleVertex μ j s) : F) ^ 2 else 0) :=
    Matrix.ext fun s s' ↦ fixedSubBlock_apply μ t i j s s'
  rw [heq, scalarCycleTerm_def]
  exact cyclicBidiag_det hm (t i : F) (fun s ↦ (t (cycleVertex μ j s) : F) ^ 2)

/-- Determinant of `(t i) • I_n - shiftedTorusMatrix μ t` factors across all cycles of `μ` as
the product of `scalarCycleTerm μ t i j`. -/
theorem det_sub_shiftedTorusMatrix {n : ℕ} {F : Type u} [CommRing F]
    (μ : n.Partition) (t : Fin n → Fˣ) (i : Fin n) :
    ((t i : F) • (1 : Matrix (Fin n) (Fin n) F) - shiftedTorusMatrix μ t).det =
      ∏ j : Fin (sortedParts μ).length, scalarCycleTerm μ t i j := by
  rw [← Matrix.det_reindex_self (cycleDecompositionEquiv μ).symm]
  have hbd :
      ((t i : F) • (1 : Matrix (Fin n) (Fin n) F) - shiftedTorusMatrix μ t).reindex
        (cycleDecompositionEquiv μ).symm (cycleDecompositionEquiv μ).symm =
        Matrix.blockDiagonal' (fun j ↦ fixedSubBlock μ t i j) := by
    ext ⟨j₁, s₁⟩ ⟨j₂, s₂⟩
    simp only [Matrix.reindex_apply, Equiv.symm_symm, Matrix.submatrix_apply,
      cycleDecompositionEquiv_apply, Matrix.blockDiagonal'_apply]
    by_cases hj : j₁ = j₂
    · subst hj
      simp only [↓reduceDIte, cast_eq]
      rw [fixedSubBlock_def, Matrix.of_apply]
    · simp only [hj, ↓reduceDIte, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply, shiftedTorusMatrix_apply, permOfPartition_cycleVertex]
      have hne₁ := cycleVertex_ne_of_idx_ne μ hj s₁ s₂
      have hne₂ := cycleVertex_ne_of_idx_ne μ (Ne.symm hj) s₂
        (finRotate ((sortedParts μ).get j₁) s₁)
      rw [ite_eq_right_iff.mpr fun h ↦ (hne₁ h).elim, smul_zero,
        ite_eq_right_iff.mpr fun h ↦ (hne₂ h).elim, sub_zero]
  rw [hbd, Matrix.det_blockDiagonal']
  exact Finset.prod_congr rfl fun j _ ↦ fixedSubBlock_det μ t i j

/-! ### 4. Cycle-coupled linear system reduction and row-solvability criterion -/

private lemma mulVec_pow_succ {n : ℕ} {F : Type u} [CommRing F]
    (B : Matrix (Fin n) (Fin n) F) (k : ℕ) (v : Fin n → F) :
    (B ^ (k + 1)).mulVec v = B.mulVec ((B ^ k).mulVec v) := by
  rw [_root_.pow_succ', Matrix.mulVec_mulVec]

private lemma isUnit_mulVec_ne_zero {n : ℕ} {F : Type u} [CommRing F]
    {B : Matrix (Fin n) (Fin n) F} (hB : IsUnit B) {v : Fin n → F} (hv : v ≠ 0) :
    B.mulVec v ≠ 0 := by
  rcases hB with ⟨u, rfl⟩
  intro h0
  have h1 := congrArg (u⁻¹.val.mulVec) h0
  rw [Matrix.mulVec_zero, Matrix.mulVec_mulVec, Units.inv_mul, Matrix.one_mulVec] at h1
  exact hv h1

private lemma cycle_backward_step {n m' : ℕ} {F : Type u} [CommRing F]
    (a : Fin (m' + 1) → Fˣ) (B : Matrix (Fin n) (Fin n) F)
    (y : Fin (m' + 1) → Fin n → F)
    (hy : ∀ s : Fin (m' + 1), (a s : F) • y s - B.mulVec (y (finRotate (m' + 1) s)) = 0) :
    ∀ (k : ℕ) (hk : k ≤ m'),
      (∏ r : Fin (m' + 1), if m' - k ≤ r.1 ∧ r.1 < m' then (a r : F) else 1) •
        y ⟨m' - k, by omega⟩ = (B ^ k).mulVec (y (Fin.last m'))
  | 0, _ => by
    rw [Finset.prod_eq_one fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ by omega,
      one_smul, pow_zero, Matrix.one_mulVec]
    rfl
  | k + 1, hk => by
    have ih := cycle_backward_step a B y hy k (by omega)
    let s₀ : Fin (m' + 1) := ⟨m' - (k + 1), by omega⟩
    have hstep := sub_eq_zero.mp (hy s₀)
    have hrot : finRotate (m' + 1) s₀ = ⟨m' - k, by omega⟩ := by
      rw [finRotate_of_lt (show m' - (k + 1) < m' by omega)]; ext; simp only; omega
    rw [hrot] at hstep
    have hsplit :
        (∏ r : Fin (m' + 1), if m' - (k + 1) ≤ r.1 ∧ r.1 < m' then (a r : F) else 1) =
          (∏ r : Fin (m' + 1), if m' - k ≤ r.1 ∧ r.1 < m' then (a r : F) else 1) *
            (a s₀ : F) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀),
        ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s₀)]
      have hs1 : (if m' - (k + 1) ≤ s₀.1 ∧ s₀.1 < m' then (a s₀ : F) else 1) = (a s₀ : F) :=
        ite_eq_left_iff.mpr fun h ↦ (h ⟨le_rfl, by simp [s₀]; omega⟩).elim
      have hs2 : (if m' - k ≤ s₀.1 ∧ s₀.1 < m' then (a s₀ : F) else 1) = 1 :=
        ite_eq_right_iff.mpr fun h ↦ by simp [s₀] at h; omega
      rw [hs1, hs2, one_mul, mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hne : r.1 ≠ m' - (k + 1) := fun heq ↦ (Finset.mem_erase.mp hr).1 (Fin.ext heq)
      by_cases h1 : m' - k ≤ r.1 ∧ r.1 < m'
      · rw [ite_eq_left_iff.mpr fun h ↦ (h ⟨by omega, h1.2⟩).elim,
          ite_eq_left_iff.mpr fun h ↦ (h h1).elim]
      · rw [ite_eq_right_iff.mpr fun h ↦ (h1 ⟨by omega, h.2⟩).elim,
          ite_eq_right_iff.mpr fun h ↦ (h1 h).elim]
    rw [hsplit, mul_smul, hstep, ← Matrix.mulVec_smul, ih, ← mulVec_pow_succ]

private lemma cycle_block_sol_iff {n m : ℕ} {F : Type u} [Field F] (hm : 0 < m)
    (a : Fin m → Fˣ) (B : Matrix (Fin n) (Fin n) F) (hB : IsUnit B) :
    (∃ y : Fin m → Fin n → F,
        (∀ s, y s ≠ 0) ∧
        ∀ s, (a s : F) • y s - B.mulVec (y (finRotate m s)) = 0) ↔
      ((∏ s : Fin m, (a s : F)) • (1 : Matrix (Fin n) (Fin n) F) - B ^ m).det = 0 := by
  rcases m with _ | m'
  · omega
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  constructor
  · rintro ⟨y, hy_ne, hy_eq⟩
    refine ⟨y (Fin.last m'), hy_ne _, ?_⟩
    have hy0 : (∏ r : Fin (m' + 1), if 0 ≤ r.1 ∧ r.1 < m' then (a r : F) else 1) • y 0 =
        (B ^ m').mulVec (y (Fin.last m')) := by
      simpa [Nat.sub_self] using cycle_backward_step a B y hy_eq m' le_rfl
    have hlast := sub_eq_zero.mp (hy_eq (Fin.last m'))
    rw [finRotate_last] at hlast
    have hBm : (B ^ (m' + 1)).mulVec (y (Fin.last m')) =
        (∏ s : Fin (m' + 1), (a s : F)) • y (Fin.last m') := by
      rw [mulVec_pow_succ, ← hy0, Matrix.mulVec_smul, ← hlast, smul_smul]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ (fun s ↦ (a s : F)) (Finset.mem_univ (Fin.last m')),
        mul_comm]
      congr 1
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (Fin.last m')),
        show (if 0 ≤ (Fin.last m').1 ∧ (Fin.last m').1 < m' then (a (Fin.last m') : F) else 1) = 1
          by simp, one_mul]
      refine Finset.prod_congr rfl fun r hr ↦ ?_
      have hr_lt : r.1 < m' := by
        have hne : r.1 ≠ m' := fun hv ↦ (Finset.mem_erase.mp hr).1 (Fin.ext hv)
        omega
      exact ite_eq_left_iff.mpr fun h ↦ (h ⟨Nat.zero_le _, hr_lt⟩).elim
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hBm, sub_self]
  · rintro ⟨v, hv_ne, hv_eq⟩
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, sub_eq_zero] at hv_eq
    let c : Fin (m' + 1) → Fˣ := fun s ↦
      ∏ r : Fin (m' + 1), if s.1 ≤ r.1 ∧ r.1 < m' then (a r)⁻¹ else 1
    let y : Fin (m' + 1) → Fin n → F := fun s ↦ (c s : F) • (B ^ (m' - s.1)).mulVec v
    refine ⟨y, fun s h0 ↦ ?_, fun s ↦ ?_⟩
    · have h1 := congrArg (((c s)⁻¹ : Fˣ) • ·) h0
      dsimp only [y] at h1
      rw [Units.smul_def, smul_zero, smul_smul, Units.inv_mul, one_smul] at h1
      exact isUnit_mulVec_ne_zero (hB.pow (m' - s.1)) hv_ne h1
    · dsimp only [y]
      by_cases hs : s.1 < m'
      · have hs_ne : s ≠ Fin.last m' := fun heq ↦ by rw [heq, Fin.val_last] at hs; omega
        have hrot : (finRotate (m' + 1) s).1 = s.1 + 1 := coe_finRotate_of_ne_last hs_ne
        have hc : a s * c s = c (finRotate (m' + 1) s) := by
          dsimp only [c]
          have hs1 : (if s.1 ≤ s.1 ∧ s.1 < m' then (a s)⁻¹ else 1) = (a s)⁻¹ :=
            ite_eq_left_iff.mpr fun h ↦ (h ⟨le_rfl, hs⟩).elim
          have hs2 : (if (finRotate (m' + 1) s).1 ≤ s.1 ∧ s.1 < m' then (a s)⁻¹ else 1) = 1 :=
            ite_eq_right_iff.mpr fun h ↦ by omega
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
            ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ s),
            hs1, hs2, ← mul_assoc, mul_inv_cancel, one_mul, one_mul]
          refine Finset.prod_congr rfl fun r hr ↦ ?_
          have hne : r.1 ≠ s.1 := fun hv ↦ (Finset.mem_erase.mp hr).1 (Fin.ext hv)
          by_cases h1 : s.1 ≤ r.1 ∧ r.1 < m'
          · rw [ite_eq_left_iff.mpr fun h ↦ (h h1).elim,
              ite_eq_left_iff.mpr fun h ↦ (h ⟨by omega, h1.2⟩).elim]
          · rw [ite_eq_right_iff.mpr fun h ↦ (h1 h).elim,
              ite_eq_right_iff.mpr fun h ↦ (h1 ⟨by omega, h.2⟩).elim]
        rw [smul_smul, ← Units.val_mul, hc,
          show m' - s.1 = (m' - (finRotate (m' + 1) s).1) + 1 by omega,
          mulVec_pow_succ, ← Matrix.mulVec_smul, sub_self]
      · have hs_last : s = Fin.last m' := Fin.ext (by simp; omega)
        subst hs_last
        have hc_last : c (Fin.last m') = 1 :=
          Finset.prod_eq_one fun r _ ↦ ite_eq_right_iff.mpr fun h ↦ by simp at h; omega
        rw [hc_last, Fin.val_last, Nat.sub_self, pow_zero, Matrix.one_mulVec, Units.val_one,
          one_smul, finRotate_last, Fin.val_zero, Nat.sub_zero, Matrix.mulVec_smul,
          ← mulVec_pow_succ, ← hv_eq, smul_smul]
        have hcancel : (c 0 : F) * (∏ r : Fin (m' + 1), (a r : F)) = (a (Fin.last m') : F) := by
          dsimp only [c]
          rw [← Units.coeHom_apply, map_prod, ← Finset.prod_mul_distrib,
            Finset.prod_eq_single (Fin.last m')]
          · simp
          · intro r _ hr
            have hr_lt : r.1 < m' := by
              have hv : r.1 ≠ m' := fun h ↦ hr (Fin.ext h); omega
            have hite : (if (0 : Fin (m' + 1)).1 ≤ r.1 ∧ r.1 < m' then (a r)⁻¹ else 1) =
                (a r)⁻¹ :=
              ite_eq_left_iff.mpr fun h ↦ (h ⟨Nat.zero_le _, hr_lt⟩).elim
            simp only [Units.coeHom_apply, hite, Units.inv_mul]
          · intro hm; exact (hm (Finset.mem_univ _)).elim
        rw [hcancel, sub_self]

/-- Necessary and sufficient determinant criterion over any field `F` for the row-coupled linear
system `(t i) • x_i - (shiftedTorusMatrix μ t) *ᵥ x_{μ(i)} = 0` to admit a family of nonzero row
vectors `x_i ≠ 0` for all `i`. -/
theorem exists_nonzero_rows_mulVec_eq_zero_iff {n : ℕ} {F : Type u} [Field F]
    (μ : n.Partition) (t : Fin n → Fˣ) :
    (∃ x : Fin n → Fin n → F,
        (∀ i : Fin n, x i ≠ 0) ∧
        ∀ i : Fin n,
          (t i : F) • x i - (shiftedTorusMatrix μ t).mulVec (x (permOfPartition μ i)) = 0) ↔
      (∀ idx : Fin (sortedParts μ).length, (sortedParts μ).get idx = 1 →
        (∏ j ∈ Finset.univ.filter (fun j : Fin (sortedParts μ).length ↦
            (sortedParts μ).get j = 1),
          ((t (cycleStartVertex μ idx) : F) - (t (cycleStartVertex μ j) : F) ^ 2)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin (sortedParts μ).length ↦
            1 < (sortedParts μ).get j),
          ((t (cycleStartVertex μ idx) : F) ^ (sortedParts μ).get j -
            ∏ s : Fin ((sortedParts μ).get j), (t (cycleVertex μ j s) : F) ^ 2)) = 0) ∧
      (∀ idx : Fin (sortedParts μ).length, 1 < (sortedParts μ).get idx →
        ((∏ s : Fin ((sortedParts μ).get idx), (t (cycleVertex μ idx s) : F)) •
            (1 : Matrix (Fin n) (Fin n) F) -
          shiftedTorusMatrix μ t ^ (sortedParts μ).get idx).det = 0) := by
  have hsplit :
      (∃ x : Fin n → Fin n → F, (∀ i : Fin n, x i ≠ 0) ∧ ∀ i : Fin n,
          (t i : F) • x i - (shiftedTorusMatrix μ t).mulVec (x (permOfPartition μ i)) = 0) ↔
        ∀ idx : Fin (sortedParts μ).length,
          ∃ y : Fin ((sortedParts μ).get idx) → Fin n → F, (∀ s, y s ≠ 0) ∧
            ∀ s, (t (cycleVertex μ idx s) : F) • y s -
              (shiftedTorusMatrix μ t).mulVec
                (y (finRotate ((sortedParts μ).get idx) s)) = 0 := by
    constructor
    · rintro ⟨x, hx_ne, hx_eq⟩ idx
      refine ⟨fun s ↦ x (cycleVertex μ idx s), fun s ↦ hx_ne _, fun s ↦ ?_⟩
      simpa [permOfPartition_cycleVertex] using hx_eq (cycleVertex μ idx s)
    · intro hall
      choose y hy_ne hy_eq using hall
      let x : Fin n → Fin n → F := fun i ↦
        y ((cycleDecompositionEquiv μ).symm i).1 ((cycleDecompositionEquiv μ).symm i).2
      have hx_v : ∀ idx s, x (cycleVertex μ idx s) = y idx s := fun idx s ↦ by
        dsimp only [x]; rw [← cycleDecompositionEquiv_apply, Equiv.symm_apply_apply]
      refine ⟨x, fun i ↦ ?_, fun i ↦ ?_⟩
      · obtain ⟨⟨idx, s⟩, rfl⟩ := (cycleDecompositionEquiv μ).surjective i
        rw [cycleDecompositionEquiv_apply, hx_v]; exact hy_ne idx s
      · obtain ⟨⟨idx, s⟩, rfl⟩ := (cycleDecompositionEquiv μ).surjective i
        rw [cycleDecompositionEquiv_apply, permOfPartition_cycleVertex, hx_v, hx_v]
        exact hy_eq idx s
  rw [hsplit, forall_congr' fun idx ↦
    (cycle_block_sol_iff (pos_of_mem_sortedParts μ (List.get_mem _ _))
      (fun s ↦ t (cycleVertex μ idx s)) (shiftedTorusMatrix μ t)
      (isUnit_shiftedTorusMatrix μ t)).trans (by rw [← reducedCycleMatrix_def μ t idx])]
  have hprod_one : ∀ (j : Fin (sortedParts μ).length), (sortedParts μ).get j = 1 →
      ∀ (f : Fin n → F),
        (∏ s : Fin ((sortedParts μ).get j), f (cycleVertex μ j s)) =
          f (cycleStartVertex μ j) := by
    intro j hj1 f
    rw [← (finCongr hj1).symm.prod_comp, Fin.prod_univ_one]
    exact congrArg f (Fin.ext (by simp))
  have h1_det : ∀ (idx : Fin (sortedParts μ).length), (sortedParts μ).get idx = 1 →
      (reducedCycleMatrix μ t idx).det =
        (∏ j ∈ Finset.univ.filter (fun j : Fin (sortedParts μ).length ↦
            (sortedParts μ).get j = 1),
          ((t (cycleStartVertex μ idx) : F) - (t (cycleStartVertex μ j) : F) ^ 2)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin (sortedParts μ).length ↦
            1 < (sortedParts μ).get j),
          ((t (cycleStartVertex μ idx) : F) ^ (sortedParts μ).get j -
            ∏ s : Fin ((sortedParts μ).get j), (t (cycleVertex μ j s) : F) ^ 2)) := by
    intro idx hidx1
    have hR : reducedCycleMatrix μ t idx =
        (t (cycleStartVertex μ idx) : F) • (1 : Matrix (Fin n) (Fin n) F) -
          shiftedTorusMatrix μ t := by
      rw [reducedCycleMatrix_def, hprod_one idx hidx1 (fun v ↦ (t v : F)), hidx1, pow_one]
    rw [hR, det_sub_shiftedTorusMatrix,
      ← Finset.prod_filter_mul_prod_filter_not Finset.univ
        (fun j : Fin (sortedParts μ).length ↦ (sortedParts μ).get j = 1)]
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hj1 : (sortedParts μ).get j = 1 := (Finset.mem_filter.mp hj).2
      rw [scalarCycleTerm_def, hprod_one j hj1 (fun v ↦ (t v : F) ^ 2), hj1, pow_one]
    · refine Finset.prod_congr ?_ fun j _ ↦ scalarCycleTerm_def μ t _ j
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hpos : 0 < (sortedParts μ).get j := pos_of_mem_sortedParts μ (List.get_mem _ _)
      omega
  refine ⟨fun hall ↦ ⟨fun idx h1 ↦ h1_det idx h1 ▸ hall idx,
    fun idx _ ↦ reducedCycleMatrix_def μ t idx ▸ hall idx⟩, fun ⟨hc1, hcgt⟩ idx ↦ ?_⟩
  have hpos : 0 < (sortedParts μ).get idx := pos_of_mem_sortedParts μ (List.get_mem _ _)
  by_cases h1 : (sortedParts μ).get idx = 1
  · rw [h1_det idx h1]; exact hc1 idx h1
  · rw [reducedCycleMatrix_def]; exact hcgt idx (by omega)

/-- Whenever no family of nonzero row vectors solves the row-coupled linear system, no invertible
matrix is fixed by `monomialElem (permOfPartition μ) t`, so `fixedMatrixCount F μ t = 0`. -/
theorem fixedMatrixCount_eq_zero_of_not_exists_nonzero_rows {n : ℕ} {F : Type u} [Field F]
    (μ : n.Partition) (t : Fin n → Fˣ)
    (h : ¬ ∃ x : Fin n → Fin n → F,
        (∀ i : Fin n, x i ≠ 0) ∧
        ∀ i : Fin n,
          (t i : F) • x i - (shiftedTorusMatrix μ t).mulVec (x (permOfPartition μ i)) = 0) :
    fixedMatrixCount F μ t = 0 := by
  rw [fixedMatrixCount_eq_natCard_det_ne_zero]
  have hempty : IsEmpty {X : Matrix (Fin n) (Fin n) F //
      (∀ i j : Fin n,
        (t i : F) * X i j -
          (t j : F) ^ 2 * X (permOfPartition μ i) (permOfPartition μ j) = 0) ∧
        X.det ≠ 0} :=
    ⟨fun ⟨X, hlin, hdet⟩ ↦ h ⟨fun i j ↦ X i j,
      fun i hrow ↦ hdet (Matrix.det_eq_zero_of_row_eq_zero i fun j ↦ congrFun hrow j),
      (row_fixed_eq_iff_mulVec μ t X).mp hlin⟩⟩
  exact @Nat.card_of_isEmpty _ hempty

/-- Vanishing corollary of the determinant criterion: if the cycle conditions fail for `(μ, t)`,
then `fixedMatrixCount F μ t = 0`. -/
theorem fixedMatrixCount_eq_zero_of_not_conditions {n : ℕ} {F : Type u} [Field F]
    (μ : n.Partition) (t : Fin n → Fˣ)
    (h : ¬ ((∀ idx : Fin (sortedParts μ).length, (sortedParts μ).get idx = 1 →
        (∏ j ∈ Finset.univ.filter (fun j : Fin (sortedParts μ).length ↦
            (sortedParts μ).get j = 1),
          ((t (cycleStartVertex μ idx) : F) - (t (cycleStartVertex μ j) : F) ^ 2)) *
        (∏ j ∈ Finset.univ.filter (fun j : Fin (sortedParts μ).length ↦
            1 < (sortedParts μ).get j),
          ((t (cycleStartVertex μ idx) : F) ^ (sortedParts μ).get j -
            ∏ s : Fin ((sortedParts μ).get j), (t (cycleVertex μ j s) : F) ^ 2)) = 0) ∧
      (∀ idx : Fin (sortedParts μ).length, 1 < (sortedParts μ).get idx →
        ((∏ s : Fin ((sortedParts μ).get idx), (t (cycleVertex μ idx s) : F)) •
            (1 : Matrix (Fin n) (Fin n) F) -
          shiftedTorusMatrix μ t ^ (sortedParts μ).get idx).det = 0))) :
    fixedMatrixCount F μ t = 0 :=
  fixedMatrixCount_eq_zero_of_not_exists_nonzero_rows μ t
    (mt (exists_nonzero_rows_mulVec_eq_zero_iff μ t).mp h)

/-! ### 5. Concrete evaluations for `n = 3, μ = {1, 1, 1}` and `n = 4, μ = {1, 3}` -/

/-- For `μ = {1, 1, 1}`, the shifted torus matrix is `diag(t_0^2, t_1^2, t_2^2)`. -/
theorem shiftedTorusMatrix_part111 {F : Type u} [CommRing F] (t : Fin 3 → Fˣ) :
    shiftedTorusMatrix part111 t = Matrix.diagonal fun j : Fin 3 ↦ (t j : F) ^ 2 := by
  ext j k
  simp only [shiftedTorusMatrix_apply, permOfPartition_part111, Equiv.Perm.one_apply,
    Matrix.diagonal_apply]
  by_cases h : j = k
  · subst h; simp
  · simp [Ne.symm h, h]

/-- For `μ = {1, 1, 1}`, each diagonal block `C_{ii} = D_i` is
`diag(t_i - t_0^2, t_i - t_1^2, t_i - t_2^2)`. -/
theorem coeffBlock_part111_diag {F : Type u} [CommRing F] (t : Fin 3 → Fˣ) (i : Fin 3) :
    coeffBlock part111 t i i = Matrix.diagonal fun j : Fin 3 ↦ (t i : F) - (t j : F) ^ 2 := by
  rw [coeffBlock_diag_of_eq part111 t (by simp), shiftedTorusMatrix_part111]
  ext j k
  by_cases h : j = k
  · subst h; simp
  · simp [h]

/-- Explicit `4 × 4` permutation matrix of `permOfPartition part13 = (1)(2 3 4)`. -/
theorem permMatrix_part13 {F : Type u} [CommRing F] (i j : Fin 4) :
    permMatrix 4 F (permOfPartition part13) i j =
      if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 1) ∨ (i = 3 ∧ j = 2) then 1 else 0 := by
  have hp := permOfPartition_part13_apply
  fin_cases i <;> fin_cases j <;> simp [permMatrix_apply, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1]

/-- Explicit `4 × 4` inverse permutation matrix of `(permOfPartition part13)⁻¹`, equal to the
transpose of `permMatrix 4 F (permOfPartition part13)`. -/
theorem permMatrix_part13_inv {F : Type u} [CommRing F] :
    permMatrix 4 F (permOfPartition part13)⁻¹ =
      (permMatrix 4 F (permOfPartition part13))ᵀ ∧
    ∀ i j : Fin 4,
      permMatrix 4 F (permOfPartition part13)⁻¹ i j =
        if (i = 0 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 3) ∨ (i = 3 ∧ j = 1) then
          1 else 0 := by
  have hp := permOfPartition_part13_apply
  refine ⟨Matrix.ext fun i j ↦ ?_, fun i j ↦ ?_⟩
  · fin_cases i <;> fin_cases j <;>
      simp [permMatrix_apply, Matrix.transpose_apply, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1,
        hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2]
  · fin_cases i <;> fin_cases j <;>
      simp [permMatrix_apply, hp.2.2.2.2.1, hp.2.2.2.2.2.1, hp.2.2.2.2.2.2.1, hp.2.2.2.2.2.2.2]

/-- Explicit entries of `shiftedTorusMatrix part13 t` for `n = 4, μ = {1, 3}`. -/
theorem shiftedTorusMatrix_part13 {F : Type u} [CommRing F] (t : Fin 4 → Fˣ) (i j : Fin 4) :
    shiftedTorusMatrix part13 t i j =
      if i = 0 ∧ j = 0 then (t 0 : F) ^ 2
      else if i = 1 ∧ j = 2 then (t 1 : F) ^ 2
      else if i = 2 ∧ j = 3 then (t 2 : F) ^ 2
      else if i = 3 ∧ j = 1 then (t 3 : F) ^ 2
      else 0 := by
  have hp := permOfPartition_part13_apply
  fin_cases i <;> fin_cases j <;>
    simp [shiftedTorusMatrix_apply, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2.1]

/-- Explicit `4 × 4` block `D_1 = coeffBlock part13 t 0 0` for `n = 4, μ = {1, 3}`. -/
theorem coeffBlock_part13_zero_zero {F : Type u} [CommRing F] (t : Fin 4 → Fˣ) (i j : Fin 4) :
    coeffBlock part13 t 0 0 i j =
      if i = 0 ∧ j = 0 then (t 0 : F) - (t 0 : F) ^ 2
      else if i = 1 ∧ j = 1 then (t 0 : F)
      else if i = 1 ∧ j = 2 then -(t 1 : F) ^ 2
      else if i = 2 ∧ j = 2 then (t 0 : F)
      else if i = 2 ∧ j = 3 then -(t 2 : F) ^ 2
      else if i = 3 ∧ j = 1 then -(t 3 : F) ^ 2
      else if i = 3 ∧ j = 3 then (t 0 : F)
      else 0 := by
  rw [coeffBlock_diag_of_eq part13 t permOfPartition_part13_apply.1, Matrix.sub_apply,
    shiftedTorusMatrix_part13]
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit `12 × 12` block structure of `D_2 = cycleBlock part13 t ⟨1, _⟩` for `μ = {1, 3}`. -/
theorem cycleBlock_part13_one {F : Type u} [CommRing F] (t : Fin 4 → Fˣ)
    (s s' : Fin ((sortedParts part13).get ⟨1, by simp⟩)) (a b : Fin 4) :
    cycleBlock part13 t ⟨1, by simp⟩ (s, a) (s', b) =
      if s.1 = 0 ∧ s'.1 = 0 then ((t 1 : F) • (1 : Matrix (Fin 4) (Fin 4) F)) a b
      else if s.1 = 0 ∧ s'.1 = 1 then (-shiftedTorusMatrix part13 t) a b
      else if s.1 = 1 ∧ s'.1 = 1 then ((t 2 : F) • (1 : Matrix (Fin 4) (Fin 4) F)) a b
      else if s.1 = 1 ∧ s'.1 = 2 then (-shiftedTorusMatrix part13 t) a b
      else if s.1 = 2 ∧ s'.1 = 0 then (-shiftedTorusMatrix part13 t) a b
      else if s.1 = 2 ∧ s'.1 = 2 then ((t 3 : F) • (1 : Matrix (Fin 4) (Fin 4) F)) a b
      else 0 := by
  have hp := permOfPartition_part13_apply
  have hs : s.1 < 3 := by simpa [sortedParts_part13] using s.2
  have hs' : s'.1 < 3 := by simpa [sortedParts_part13] using s'.2
  rw [cycleBlock_apply]
  have hv0 : cycleVertex part13 ⟨1, by simp⟩ s = ⟨1 + s.1, by omega⟩ :=
    Fin.ext (by simp [cycleOffset_def, sortedParts_part13])
  have hv1 : cycleVertex part13 ⟨1, by simp⟩ s' = ⟨1 + s'.1, by omega⟩ :=
    Fin.ext (by simp [cycleOffset_def, sortedParts_part13])
  rw [hv0, hv1]
  change coeffBlock part13 t ⟨1 + s.1, _⟩ ⟨1 + s'.1, _⟩ a b = _
  rcases (show s.1 = 0 ∨ s.1 = 1 ∨ s.1 = 2 by omega) with h₁ | h₁ | h₁ <;>
    rcases (show s'.1 = 0 ∨ s'.1 = 1 ∨ s'.1 = 2 by omega) with h₂ | h₂ | h₂ <;>
    simp [h₁, h₂, coeffBlock_def, hp.2.1, hp.2.2.1, hp.2.2.2.1]

/-- Specialization of the row-solvability criterion to `n = 3, μ = {1, 1, 1}`. -/
theorem exists_nonzero_rows_part111_iff {F : Type u} [Field F] (t : Fin 3 → Fˣ) :
    (∃ x : Fin 3 → Fin 3 → F,
        (∀ i : Fin 3, x i ≠ 0) ∧
        ∀ i : Fin 3,
          (t i : F) • x i -
            (shiftedTorusMatrix part111 t).mulVec (x (permOfPartition part111 i)) = 0) ↔
      ∀ i : Fin 3,
        ((t i : F) - (t 0 : F) ^ 2) * ((t i : F) - (t 1 : F) ^ 2) *
          ((t i : F) - (t 2 : F) ^ 2) = 0 := by
  rw [exists_nonzero_rows_mulVec_eq_zero_iff]
  have heq_len : (sortedParts part111).length = 3 := by simp
  have hget_one : ∀ j : Fin (sortedParts part111).length, (sortedParts part111).get j = 1 := by
    intro j
    have hj : j.1 < 3 := lt_of_lt_of_eq j.2 heq_len
    rcases (show j.1 = 0 ∨ j.1 = 1 ∨ j.1 = 2 by omega) with h | h | h <;>
      simp [List.get_eq_getElem, h, sortedParts_part111]
  have hfilter1 : Finset.univ.filter (fun j : Fin (sortedParts part111).length ↦
      (sortedParts part111).get j = 1) = Finset.univ :=
    Finset.filter_eq_self.mpr fun j _ ↦ hget_one j
  have hfilter2 : Finset.univ.filter (fun j : Fin (sortedParts part111).length ↦
      1 < (sortedParts part111).get j) = ∅ :=
    Finset.filter_eq_empty_iff.mpr fun j _ ↦ by rw [hget_one j]; omega
  have hstart : ∀ j : Fin (sortedParts part111).length,
      cycleStartVertex part111 j = finCongr heq_len j :=
    fun j ↦ Fin.ext (cycleOffset_eq_of_get_eq_one part111 j (hget_one j))
  constructor
  · rintro ⟨hc1, _⟩ i
    have hval := hc1 ((finCongr heq_len).symm i) (hget_one _)
    rw [hfilter1, hfilter2, Finset.prod_empty, mul_one,
      ← (finCongr heq_len).symm.prod_comp] at hval
    simpa [Fin.prod_univ_three, hstart, mul_assoc] using hval
  · intro hall
    refine ⟨fun idx _ ↦ ?_, fun idx hgt ↦ by rw [hget_one idx] at hgt; omega⟩
    rw [hfilter1, hfilter2, Finset.prod_empty, mul_one, ← (finCongr heq_len).symm.prod_comp]
    simpa [Fin.prod_univ_three, hstart, mul_assoc] using hall (finCongr heq_len idx)

private lemma shiftedTorusMatrix_part13_cube {F : Type u} [CommRing F] (t : Fin 4 → Fˣ) :
    shiftedTorusMatrix part13 t ^ 3 =
      Matrix.diagonal (fun i : Fin 4 ↦
        if i = 0 then (t 0 : F) ^ 6 else (t 1 : F) ^ 2 * (t 2 : F) ^ 2 * (t 3 : F) ^ 2) := by
  have hp3 : shiftedTorusMatrix part13 t ^ 3 =
      shiftedTorusMatrix part13 t *
        (shiftedTorusMatrix part13 t * shiftedTorusMatrix part13 t) := by
    rw [pow_three', Matrix.mul_assoc]
  rw [hp3]
  ext i j
  simp only [Matrix.mul_apply, shiftedTorusMatrix_part13, Fin.sum_univ_four, Fin.isValue,
    Matrix.diagonal_apply]
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Raw determinant equations for `n = 4, μ = {1, 3}` before cancelling nonzero torus units. -/
theorem part13_raw_conditions_iff {F : Type u} [Field F] (t : Fin 4 → Fˣ) :
    (∃ x : Fin 4 → Fin 4 → F,
        (∀ i : Fin 4, x i ≠ 0) ∧
        ∀ i : Fin 4,
          (t i : F) • x i -
            (shiftedTorusMatrix part13 t).mulVec (x (permOfPartition part13 i)) = 0) ↔
      ((t 0 : F) - (t 0 : F) ^ 2) *
          ((t 0 : F) ^ 3 - (t 1 : F) ^ 2 * (t 2 : F) ^ 2 * (t 3 : F) ^ 2) = 0 ∧
        ((t 1 : F) * (t 2 : F) * (t 3 : F) - (t 0 : F) ^ 6) *
          ((t 1 : F) * (t 2 : F) * (t 3 : F) -
            (t 1 : F) ^ 2 * (t 2 : F) ^ 2 * (t 3 : F) ^ 2) ^ 3 = 0 := by
  rw [exists_nonzero_rows_mulVec_eq_zero_iff]
  have heq_len : (sortedParts part13).length = 2 := by simp
  let idx0 : Fin (sortedParts part13).length := ⟨0, by simp⟩
  let idx1 : Fin (sortedParts part13).length := ⟨1, by simp⟩
  have hget0 : (sortedParts part13).get idx0 = 1 := by simp [idx0, sortedParts_part13]
  have hget1 : (sortedParts part13).get idx1 = 3 := by simp [idx1, sortedParts_part13]
  have hcases : ∀ j : Fin (sortedParts part13).length, j = idx0 ∨ j = idx1 := fun j ↦ by
    have hj : j.1 < 2 := lt_of_lt_of_eq j.2 heq_len
    rcases (show j.1 = 0 ∨ j.1 = 1 by omega) with h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
  have hfilter1 : Finset.univ.filter (fun j : Fin (sortedParts part13).length ↦
      (sortedParts part13).get j = 1) = {idx0} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases hcases j with rfl | rfl
    · exact iff_of_true hget0 rfl
    · exact iff_of_false (by rw [hget1]; omega) (by simp [idx0, idx1])
  have hfilter2 : Finset.univ.filter (fun j : Fin (sortedParts part13).length ↦
      1 < (sortedParts part13).get j) = {idx1} := by
    ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    rcases hcases j with rfl | rfl
    · exact iff_of_false (by rw [hget0]; omega) (by simp [idx0, idx1])
    · exact iff_of_true (by rw [hget1]; omega) rfl
  have hstart0 : cycleStartVertex part13 idx0 = 0 := Fin.ext (by simp [idx0])
  have hv_idx1 : ∀ k : Fin 3,
      cycleVertex part13 idx1 ((finCongr hget1).symm k) = ⟨1 + k.1, by omega⟩ :=
    fun k ↦ Fin.ext (by simp [idx1, cycleOffset_def, sortedParts_part13])
  have hprod_sq :
      (∏ s : Fin ((sortedParts part13).get idx1), (t (cycleVertex part13 idx1 s) : F) ^ 2) =
        (t 1 : F) ^ 2 * (t 2 : F) ^ 2 * (t 3 : F) ^ 2 := by
    rw [← (finCongr hget1).symm.prod_comp, Fin.prod_univ_three, hv_idx1 0, hv_idx1 1, hv_idx1 2]
    simp [mul_assoc]
  have hprod_lin :
      (∏ s : Fin ((sortedParts part13).get idx1), (t (cycleVertex part13 idx1 s) : F)) =
        (t 1 : F) * (t 2 : F) * (t 3 : F) := by
    rw [← (finCongr hget1).symm.prod_comp, Fin.prod_univ_three, hv_idx1 0, hv_idx1 1, hv_idx1 2]
    simp [mul_assoc]
  have hdet1 :
      (((t 1 : F) * (t 2 : F) * (t 3 : F)) • (1 : Matrix (Fin 4) (Fin 4) F) -
        shiftedTorusMatrix part13 t ^ 3).det =
        ((t 1 : F) * (t 2 : F) * (t 3 : F) - (t 0 : F) ^ 6) *
          ((t 1 : F) * (t 2 : F) * (t 3 : F) -
            (t 1 : F) ^ 2 * (t 2 : F) ^ 2 * (t 3 : F) ^ 2) ^ 3 := by
    rw [shiftedTorusMatrix_part13_cube]
    have hdiag : ((t 1 : F) * (t 2 : F) * (t 3 : F)) • (1 : Matrix (Fin 4) (Fin 4) F) -
        Matrix.diagonal (fun i : Fin 4 ↦
          if i = 0 then (t 0 : F) ^ 6 else (t 1 : F) ^ 2 * (t 2 : F) ^ 2 * (t 3 : F) ^ 2) =
        Matrix.diagonal (fun i : Fin 4 ↦
          if i = 0 then (t 1 : F) * (t 2 : F) * (t 3 : F) - (t 0 : F) ^ 6
          else (t 1 : F) * (t 2 : F) * (t 3 : F) -
            (t 1 : F) ^ 2 * (t 2 : F) ^ 2 * (t 3 : F) ^ 2) := by
      ext i j; by_cases hij : i = j
      · subst hij; fin_cases i <;> simp
      · simp [hij]
    rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_four]
    simp only [Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq]
    ring
  refine ⟨fun ⟨hc1, hcgt⟩ ↦ ⟨?_, ?_⟩, fun ⟨heq0, heq1⟩ ↦ ⟨fun idx h1 ↦ ?_, fun idx hgt ↦ ?_⟩⟩
  · have h0 := hc1 idx0 hget0
    rw [hfilter1, hfilter2, Finset.prod_singleton, Finset.prod_singleton, hstart0, hprod_sq,
      hget1] at h0
    exact h0
  · have h1 := hcgt idx1 (by rw [hget1]; omega)
    rw [hprod_lin, hget1, hdet1] at h1
    exact h1
  · rcases hcases idx with rfl | rfl
    · rw [hfilter1, hfilter2, Finset.prod_singleton, Finset.prod_singleton, hstart0, hprod_sq,
        hget1]
      exact heq0
    · rw [hget1] at h1; omega
  · rcases hcases idx with rfl | rfl
    · rw [hget0] at hgt; omega
    · rw [hprod_lin, hget1, hdet1]; exact heq1

/-- Simplified unit-cancelled row-solvability conditions for `n = 4, μ = {1, 3}`. -/
theorem exists_nonzero_rows_part13_iff {F : Type u} [Field F] (t : Fin 4 → Fˣ) :
    (∃ x : Fin 4 → Fin 4 → F,
        (∀ i : Fin 4, x i ≠ 0) ∧
        ∀ i : Fin 4,
          (t i : F) • x i -
            (shiftedTorusMatrix part13 t).mulVec (x (permOfPartition part13 i)) = 0) ↔
      (1 - (t 0 : F)) * ((t 0 : F) ^ 3 - (t 1 : F) ^ 2 * (t 2 : F) ^ 2 * (t 3 : F) ^ 2) = 0 ∧
        ((t 1 : F) * (t 2 : F) * (t 3 : F) - (t 0 : F) ^ 6) *
          (1 - (t 1 : F) * (t 2 : F) * (t 3 : F)) = 0 := by
  rw [part13_raw_conditions_iff]
  have ht0 : (t 0 : F) ≠ 0 := Units.ne_zero (t 0)
  have htprod : (t 1 : F) * (t 2 : F) * (t 3 : F) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (Units.ne_zero (t 1)) (Units.ne_zero (t 2))) (Units.ne_zero (t 3))
  apply and_congr
  · rw [show (t 0 : F) - (t 0 : F) ^ 2 = (t 0 : F) * (1 - (t 0 : F)) by ring, mul_assoc,
      mul_eq_zero]
    simp [ht0]
  · rw [mul_eq_zero, mul_eq_zero, pow_eq_zero_iff (by norm_num : 3 ≠ 0),
      show (t 1 : F) * (t 2 : F) * (t 3 : F) -
          (t 1 : F) ^ 2 * (t 2 : F) ^ 2 * (t 3 : F) ^ 2 =
        ((t 1 : F) * (t 2 : F) * (t 3 : F)) *
          (1 - (t 1 : F) * (t 2 : F) * (t 3 : F)) by ring,
      mul_eq_zero]
    simp [htprod]

end Papers.arxiv_2310_12368
