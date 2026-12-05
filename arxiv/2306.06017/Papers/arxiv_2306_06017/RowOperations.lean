module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: T. Elise Dettling, Darren B. Parker, "The
   Lights Out Game on Directed Graphs", arXiv:2306.06017, https://arxiv.org/abs/2306.06017v1, DOI:
   https://doi.org/10.2140/involve.2026.19.33. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06017.Defs

/-!
# Elementary Row Operations and Sequential Greedy Toggling

This module formalizes Proposition 2.2 and Algorithm 1 from
Sections 2 and 3 of T. Elise Dettling and Darren B. Parker, *The Lights Out Game on Directed
Graphs* (`arXiv:2306.06017v1`), verified under standard Lean axioms inside
`namespace Papers.arxiv_2306_06017`:

1. **Elementary row operations and commutative-ring determinant laws**:
   decidability-free row operations `addRowMultiple`, `swapRows`, and `scaleRow` on `Matrix n m α`,
   paired with their determinant identities `det_addRowMultiple`, `det_swapRows`, and
   `det_scaleRow` over any commutative ring `R` (together with `isUnit_matrix_iff_isUnit_det` for
   matrix invertibility).
2. **Sequential greedy vertex-elimination algorithm**:
   `greedyTogglesAux` and `greedyToggles` zeroing vertices in order along a vertex enumeration
   `σ : Fin (Fintype.card V) ≃ V`, with `applyToggles_greedyToggles_eq_zero_of_forall_gt_not_adj`
   proving that every vertex receiving no arc from later vertices ends with label `0`.

## Main declarations

- `Papers.arxiv_2306_06017.isUnit_matrix_iff_isUnit_det`
- `Papers.arxiv_2306_06017.addRowMultiple`, `Papers.arxiv_2306_06017.det_addRowMultiple`
- `Papers.arxiv_2306_06017.swapRows`, `Papers.arxiv_2306_06017.det_swapRows`
- `Papers.arxiv_2306_06017.scaleRow`, `Papers.arxiv_2306_06017.det_scaleRow`
- `Papers.arxiv_2306_06017.greedyTogglesAux`, `Papers.arxiv_2306_06017.greedyToggles`,
  `Papers.arxiv_2306_06017.applyToggles_greedyToggles_eq_zero_of_forall_gt_not_adj`

## Source correspondence

- `Dettling-Parker_arXiv.tex` (`arXiv:2306.06017v1`):
  - Section 2, Proposition 2.2 (`\label{Brownprop}`, `lines 98–106`):
    `isUnit_matrix_iff_isUnit_det`, `addRowMultiple`, `det_addRowMultiple`, `swapRows`,
    `det_swapRows`, `scaleRow`, `det_scaleRow`.
  - Section 3, Algorithm 1 (`\label{duh}`, `lines 112–121`):
    `greedyTogglesAux`, `greedyToggles`,
    `applyToggles_greedyToggles_eq_zero_of_forall_gt_not_adj`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_06017

open Digraph Finset Function

/-! ### 1. Elementary Row Operations and Determinant Laws -/

section ElementaryRowOps
variable {n m R α : Type*}

/-- Add `c` times row `j` to row `i` of a matrix `A`, leaving all other rows unchanged. -/
noncomputable def addRowMultiple [Add α] [SMul R α] (A : Matrix n m α) (i j : n) (c : R) :
    Matrix n m α := by
  classical exact A.updateRow i (A i + c • A j)

/-- Definitional unfolding of `addRowMultiple` under decidable row equality. -/
lemma addRowMultiple_def [DecidableEq n] [Add α] [SMul R α] (A : Matrix n m α) (i j : n)
    (c : R) :
    addRowMultiple A i j c = A.updateRow i (A i + c • A j) := by
  ext r s; simp only [addRowMultiple, Matrix.updateRow_apply]; split_ifs <;> rfl

/-- Pointwise evaluation of `addRowMultiple` under decidable row equality. -/
theorem addRowMultiple_apply [DecidableEq n] [Add α] [SMul R α] (A : Matrix n m α) (i j : n)
    (c : R) (r : n) (s : m) :
    addRowMultiple A i j c r s = if r = i then A i s + c • A j s else A r s := by
  rw [addRowMultiple_def, Matrix.updateRow_apply]; rfl

@[simp] theorem addRowMultiple_apply_same [Add α] [SMul R α] (A : Matrix n m α) (i j : n)
    (c : R) (s : m) :
    addRowMultiple A i j c i s = A i s + c • A j s := by
  classical simp [addRowMultiple_apply]

@[simp] theorem addRowMultiple_apply_of_ne [Add α] [SMul R α] (A : Matrix n m α) {i j r : n}
    (hri : r ≠ i) (c : R) (s : m) :
    addRowMultiple A i j c r s = A r s := by
  classical simp [addRowMultiple_apply, hri]

/-- Exchange rows `i` and `j` of a matrix `A`. -/
noncomputable def swapRows (A : Matrix n m α) (i j : n) : Matrix n m α := by
  classical exact A.submatrix (Equiv.swap i j) id

/-- Definitional unfolding of `swapRows` under decidable row equality. -/
lemma swapRows_def [DecidableEq n] (A : Matrix n m α) (i j : n) :
    swapRows A i j = A.submatrix (Equiv.swap i j) id := by
  ext r s
  simp only [swapRows, Matrix.submatrix_apply, Equiv.swap_apply_def, id_eq]
  split_ifs <;> rfl

@[simp] theorem swapRows_self (A : Matrix n m α) (i : n) :
    swapRows A i i = A := by
  classical simp [swapRows_def]

/-- Swapping rows `i` and `j` equals swapping rows `j` and `i`. -/
theorem swapRows_comm (A : Matrix n m α) (i j : n) :
    swapRows A i j = swapRows A j i := by
  classical simp [swapRows_def, Equiv.swap_comm]

@[simp] theorem swapRows_swapRows (A : Matrix n m α) (i j : n) :
    swapRows (swapRows A i j) i j = A := by
  classical
  ext r s
  simp [swapRows_def]

@[simp] theorem swapRows_apply_left (A : Matrix n m α) (i j : n) (s : m) :
    swapRows A i j i s = A j s := by
  classical simp [swapRows_def]

@[simp] theorem swapRows_apply_right (A : Matrix n m α) (i j : n) (s : m) :
    swapRows A i j j s = A i s := by
  classical simp [swapRows_def]

@[simp] theorem swapRows_apply_of_ne (A : Matrix n m α) {i j r : n} (hri : r ≠ i) (hrj : r ≠ j)
    (s : m) :
    swapRows A i j r s = A r s := by
  classical simp [swapRows_def, Equiv.swap_apply_of_ne_of_ne hri hrj]

/-- Multiply row `i` of a matrix `A` by a scalar `r`, leaving all other rows unchanged. -/
noncomputable def scaleRow [SMul R α] (A : Matrix n m α) (i : n) (r : R) : Matrix n m α := by
  classical exact A.updateRow i (r • A i)

/-- Definitional unfolding of `scaleRow` under decidable row equality. -/
lemma scaleRow_def [DecidableEq n] [SMul R α] (A : Matrix n m α) (i : n) (r : R) :
    scaleRow A i r = A.updateRow i (r • A i) := by
  ext a b; simp only [scaleRow, Matrix.updateRow_apply]; split_ifs <;> rfl

/-- Pointwise evaluation of `scaleRow` under decidable row equality. -/
theorem scaleRow_apply [DecidableEq n] [SMul R α] (A : Matrix n m α) (i : n) (r : R)
    (a : n) (b : m) :
    scaleRow A i r a b = if a = i then r • A i b else A a b := by
  rw [scaleRow_def, Matrix.updateRow_apply]; rfl

@[simp] theorem scaleRow_apply_same [SMul R α] (A : Matrix n m α) (i : n) (r : R) (b : m) :
    scaleRow A i r i b = r • A i b := by
  classical simp [scaleRow_apply]

@[simp] theorem scaleRow_apply_of_ne [SMul R α] (A : Matrix n m α) {i a : n} (hai : a ≠ i)
    (r : R) (b : m) :
    scaleRow A i r a b = A a b := by
  classical simp [scaleRow_apply, hai]

end ElementaryRowOps

section ElementaryRowOpsDet
variable {n R : Type*} [Fintype n] [DecidableEq n] [CommRing R]

/-- A square matrix `A` over a commutative ring `R` is invertible (`IsUnit A`) if and only if its
determinant `A.det` is a unit in `R`. -/
theorem isUnit_matrix_iff_isUnit_det (A : Matrix n n R) :
    IsUnit A ↔ IsUnit A.det :=
  Matrix.isUnit_iff_isUnit_det A

/-- Adding a scalar multiple of row `j` to a distinct row `i` (`i ≠ j`) preserves the determinant.
-/
theorem det_addRowMultiple (A : Matrix n n R) {i j : n} (hij : i ≠ j) (c : R) :
    (addRowMultiple A i j c).det = A.det := by
  rw [addRowMultiple_def, Matrix.det_updateRow_add_smul_self A hij c]

/-- Swapping two distinct rows `i` and `j` (`i ≠ j`) negates the determinant. -/
theorem det_swapRows (A : Matrix n n R) {i j : n} (hij : i ≠ j) :
    (swapRows A i j).det = -A.det := by
  rw [swapRows_def, Matrix.det_permute, Equiv.Perm.sign_swap hij]
  simp

/-- Scaling row `i` by `r : R` multiplies the determinant by `r`. -/
theorem det_scaleRow (A : Matrix n n R) (i : n) (r : R) :
    (scaleRow A i r).det = r * A.det := by
  rw [scaleRow_def, Matrix.det_updateRow_smul, Matrix.updateRow_eq_self]

end ElementaryRowOpsDet

/-! ### 2. Sequential Greedy Toggling Algorithm -/

section GreedyToggles
variable {V : Type*} [Fintype V]

/-- Prefix recursion for the sequential greedy toggling algorithm along a vertex ordering
`σ : Fin (Fintype.card V) ≃ V`: after `m` steps (`m ≤ Fintype.card V`), vertices
`σ 0, ..., σ (m - 1)` have been greedily toggled in order so each has label `0` immediately upon
being toggled. -/
noncomputable def greedyTogglesAux (D : Digraph V) {k : ℕ} (σ : Fin (Fintype.card V) ≃ V)
    (lam : V → ZMod k) : ∀ m : ℕ, m ≤ Fintype.card V → (V → ZMod k)
  | 0, _ => 0
  | m + 1, hm => by
    classical
    let prev := greedyTogglesAux D σ lam m (Nat.le_of_succ_le hm)
    exact prev + Pi.single (σ ⟨m, hm⟩) (-(applyToggles D prev lam (σ ⟨m, hm⟩)))

@[simp] theorem greedyTogglesAux_zero (D : Digraph V) {k : ℕ} (σ : Fin (Fintype.card V) ≃ V)
    (lam : V → ZMod k) (h0 : 0 ≤ Fintype.card V) :
    greedyTogglesAux D σ lam 0 h0 = 0 := by rfl

/-- Step unfolding of `greedyTogglesAux` at `m + 1 ≤ Fintype.card V`. -/
theorem greedyTogglesAux_succ [DecidableEq V] (D : Digraph V) {k : ℕ}
    (σ : Fin (Fintype.card V) ≃ V) (lam : V → ZMod k) (m : ℕ) (hm : m + 1 ≤ Fintype.card V) :
    greedyTogglesAux D σ lam (m + 1) hm =
      greedyTogglesAux D σ lam m (Nat.le_of_succ_le hm) +
        Pi.single (σ ⟨m, hm⟩)
          (-(applyToggles D (greedyTogglesAux D σ lam m (Nat.le_of_succ_le hm)) lam
            (σ ⟨m, hm⟩))) := by
  ext w
  simp only [greedyTogglesAux, Pi.add_apply, Pi.single_apply]
  congr 1
  split_ifs <;> rfl

/-- Before vertex `σ j` is reached (`m ≤ j.1`), its greedy toggle count in
`greedyTogglesAux D σ lam m hm` is `0`. -/
theorem greedyTogglesAux_apply_of_le (D : Digraph V) {k : ℕ} (σ : Fin (Fintype.card V) ≃ V)
    (lam : V → ZMod k) {m : ℕ} (hm : m ≤ Fintype.card V) {j : Fin (Fintype.card V)}
    (hj : m ≤ j.1) :
    greedyTogglesAux D σ lam m hm (σ j) = 0 := by
  classical
  induction m with
  | zero => rfl
  | succ m ih =>
    have hne : σ ⟨m, hm⟩ ≠ σ j := fun heq ↦ (Nat.ne_of_lt hj) (congrArg Fin.val (σ.injective heq))
    rw [greedyTogglesAux_succ, Pi.add_apply, ih (Nat.le_of_succ_le hm) (Nat.le_of_succ_le hj),
      Pi.single_eq_of_ne hne.symm, add_zero]

/-- Immediately after step `m + 1`, vertex `σ ⟨m, hm⟩` has label `0`. -/
theorem applyToggles_greedyTogglesAux_succ_self (D : Digraph V) {k : ℕ}
    (σ : Fin (Fintype.card V) ≃ V) (lam : V → ZMod k) (m : ℕ) (hm : m + 1 ≤ Fintype.card V) :
    applyToggles D (greedyTogglesAux D σ lam (m + 1) hm) lam (σ ⟨m, hm⟩) = 0 := by
  classical
  rw [greedyTogglesAux_succ, applyToggles_add, applyToggles_single_self, add_neg_cancel]

/-- Once vertex `σ i` has been greedily toggled (`i.1 < m`), its toggle count equals the negation
of its intermediate label right before step `i.1 + 1`. -/
theorem greedyTogglesAux_apply_of_lt (D : Digraph V) {k : ℕ} (σ : Fin (Fintype.card V) ≃ V)
    (lam : V → ZMod k) {m : ℕ} (hm : m ≤ Fintype.card V) {i : Fin (Fintype.card V)}
    (hi : i.1 < m) :
    greedyTogglesAux D σ lam m hm (σ i) =
      -(applyToggles D (greedyTogglesAux D σ lam i.1 i.2.le) lam (σ i)) := by
  classical
  induction m with
  | zero => exact (Nat.not_lt_zero i.1 hi).elim
  | succ m ih =>
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · have hne : σ ⟨m, hm⟩ ≠ σ i :=
        fun heq ↦ (Nat.ne_of_gt hlt) (congrArg Fin.val (σ.injective heq))
      rw [greedyTogglesAux_succ, Pi.add_apply, ih (Nat.le_of_succ_le hm) hlt,
        Pi.single_eq_of_ne hne.symm, add_zero]
    · have him : (⟨i.1, hm⟩ : Fin (Fintype.card V)) = i := Fin.ext rfl
      rw [greedyTogglesAux_succ, Pi.add_apply,
        greedyTogglesAux_apply_of_le D σ lam (Nat.le_of_succ_le hm) le_rfl, zero_add, him,
        Pi.single_eq_same]

/-- Total toggle vector produced by running the sequential greedy toggling algorithm through all
`Fintype.card V` vertices along the ordering `σ`. -/
noncomputable def greedyToggles (D : Digraph V) {k : ℕ} (σ : Fin (Fintype.card V) ≃ V)
    (lam : V → ZMod k) : V → ZMod k :=
  greedyTogglesAux D σ lam (Fintype.card V) le_rfl

/-- Definitional unfolding of `greedyToggles`. -/
lemma greedyToggles_def (D : Digraph V) {k : ℕ} (σ : Fin (Fintype.card V) ≃ V)
    (lam : V → ZMod k) :
    greedyToggles D σ lam = greedyTogglesAux D σ lam (Fintype.card V) le_rfl := by rfl

/-- At each vertex `σ i`, `greedyToggles D σ lam (σ i)` equals the negation of the label of `σ i`
after the first `i.1` vertices have been toggled. -/
theorem greedyToggles_apply (D : Digraph V) {k : ℕ} (σ : Fin (Fintype.card V) ≃ V)
    (lam : V → ZMod k) (i : Fin (Fintype.card V)) :
    greedyToggles D σ lam (σ i) =
      -(applyToggles D (greedyTogglesAux D σ lam i.1 i.2.le) lam (σ i)) :=
  greedyTogglesAux_apply_of_lt D σ lam le_rfl i.2

/-- If no vertex `σ j` appearing strictly after `σ i` (`i < j`) dominates `σ i`, then the label of
`σ i` remains `0` at every stage `m` (`i.1 + 1 ≤ m ≤ Fintype.card V`) of `greedyTogglesAux`. -/
theorem applyToggles_greedyTogglesAux_eq_zero_of_forall_gt_not_adj {D : Digraph V} {k : ℕ}
    {σ : Fin (Fintype.card V) ≃ V} (lam : V → ZMod k) {i : Fin (Fintype.card V)}
    (h : ∀ j : Fin (Fintype.card V), i < j → ¬ D.Adj (σ j) (σ i)) {m : ℕ}
    (hm : m ≤ Fintype.card V) (him : i.1 + 1 ≤ m) :
    applyToggles D (greedyTogglesAux D σ lam m hm) lam (σ i) = 0 := by
  classical
  induction m with
  | zero => exact (Nat.not_succ_le_zero i.1 him).elim
  | succ m ih =>
    rcases Nat.eq_or_lt_of_le (Nat.le_of_succ_le_succ him) with rfl | hlt
    · have him' : (⟨i.1, hm⟩ : Fin (Fintype.card V)) = i := Fin.ext rfl
      simpa [him'] using applyToggles_greedyTogglesAux_succ_self D σ lam i.1 hm
    · let j : Fin (Fintype.card V) := ⟨m, hm⟩
      have hij : i < j := hlt
      have hne : σ j ≠ σ i := fun heq ↦ hij.ne' (σ.injective heq)
      rw [greedyTogglesAux_succ, applyToggles_add,
        applyToggles_single_of_not_adj hne (h j hij),
        ih (Nat.le_of_succ_le hm) hlt]

/-- **Greedy vertex-elimination guarantee**: for any vertex `σ i` in the ordering `σ` that is not
dominated by any later vertex `σ j` (`i < j → ¬ D.Adj (σ j) (σ i)`), running `greedyToggles D σ lam`
leaves `σ i` with final label `0`. -/
theorem applyToggles_greedyToggles_eq_zero_of_forall_gt_not_adj {D : Digraph V} {k : ℕ}
    {σ : Fin (Fintype.card V) ≃ V} (lam : V → ZMod k) {i : Fin (Fintype.card V)}
    (h : ∀ j : Fin (Fintype.card V), i < j → ¬ D.Adj (σ j) (σ i)) :
    applyToggles D (greedyToggles D σ lam) lam (σ i) = 0 := by
  rw [greedyToggles_def]
  exact applyToggles_greedyTogglesAux_eq_zero_of_forall_gt_not_adj lam h le_rfl i.2

end GreedyToggles

end Papers.arxiv_2306_06017
