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

public import Papers.arxiv_2306_06017.DirectedStar

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Star System Matrices and Feedback-Interval Decompositions

This module develops the block system matrix determinant and maximal feedback-interval
decomposition theory supporting Section 5 of T. Elise Dettling and Darren B.
Parker, *The Lights Out Game on Directed Graphs* (`arXiv:2306.06017v1`), verified under standard
Lean axioms inside `namespace Papers.arxiv_2306_06017`:

1. **Star system matrix, upward block row reduction, and modular invertibility**:
   `starSystemMatrix` defining the block matrix `A` with diagonal blocks `lowerOnesMatrix (hLen i)`,
   last column `1` (and `s + 1` in the bottom-right corner), and last row `-1` across head blocks;
   upward block row reduction and final-row elimination proving `det_starSystemMatrix`
   (`det(A) = r + s + 1` whenever `∀ i, 1 ≤ hLen i`); and the `ZMod k` invertibility criterion
   `isUnit_starSystemMatrix_zmod_iff`.
2. **Star center extraction and maximal feedback-interval count**:
   `exists_star_center_structure` extracting the star center `σ c` and separated head/tail index
   sets `W` and `U` of a directed-star minimum feedback arc set, `exists_maximal_fin_intervals`
   decomposing any subset of `Fin n` into ordered maximal contiguous intervals with separation at
   least `2`, and `feedbackIntervalCount_eq_of_star_intervals` proving
   `feedbackIntervalCount D σ = r + s + 1`.

## Main declarations

- `Papers.arxiv_2306_06017.starSystemMatrix`,
  `Papers.arxiv_2306_06017.starSystemMatrix_inl_inl`,
  `Papers.arxiv_2306_06017.starSystemMatrix_inl_inr`,
  `Papers.arxiv_2306_06017.starSystemMatrix_inr_inl`,
  `Papers.arxiv_2306_06017.starSystemMatrix_inr_inr`,
  `Papers.arxiv_2306_06017.det_starSystemMatrix`,
  `Papers.arxiv_2306_06017.isUnit_starSystemMatrix_zmod_iff`
- `Papers.arxiv_2306_06017.exists_star_center_structure`,
  `Papers.arxiv_2306_06017.exists_maximal_fin_intervals`,
  `Papers.arxiv_2306_06017.feedbackIntervalCount_eq_of_star_intervals`

## Source correspondence

- `Dettling-Parker_arXiv.tex` (`arXiv:2306.06017v1`):
  - Section 5 (`lines 347–356`): `exists_star_center_structure`, `exists_maximal_fin_intervals`,
    `feedbackIntervalCount_eq_of_star_intervals`.
  - Section 5, Theorem 5.4 matrix reduction (`lines 378–411`): `starSystemMatrix`,
    `det_starSystemMatrix`, `isUnit_starSystemMatrix_zmod_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_06017

open Digraph Finset Function Relation
open scoped Matrix

/-! ### 1. Star System Matrix, Row Reduction, and Modular Invertibility -/

section StarSystemMatrix

/-- Block system matrix `A` associated with a directed-star feedback arc set having `r` head
feedback intervals of lengths `hLen i` (`i : Fin r`) and `s` tail feedback intervals over `R`: on
`(Σ i : Fin r, Fin (hLen i)) ⊕ Unit`, diagonal blocks are `lowerOnesMatrix (hLen i) R`, the final
column has entries `1` (with `s + 1` in the bottom-right corner), and the final row has `-1` across
all head blocks. -/
def starSystemMatrix {r : ℕ} (hLen : Fin r → ℕ) (s : ℕ) (R : Type*) [Ring R] :
    Matrix ((Σ i : Fin r, Fin (hLen i)) ⊕ Unit) ((Σ i : Fin r, Fin (hLen i)) ⊕ Unit) R :=
  Matrix.fromBlocks
    (Matrix.blockDiagonal' fun i ↦ lowerOnesMatrix (hLen i) R)
    (Matrix.of fun _ _ ↦ 1)
    (Matrix.of fun _ _ ↦ -1)
    (Matrix.of fun _ _ ↦ ((s + 1 : ℕ) : R))

/-- Definitional unfolding of `starSystemMatrix`. -/
lemma starSystemMatrix_def {r : ℕ} (hLen : Fin r → ℕ) (s : ℕ) (R : Type*) [Ring R] :
    starSystemMatrix hLen s R =
      Matrix.fromBlocks
        (Matrix.blockDiagonal' fun i ↦ lowerOnesMatrix (hLen i) R)
        (Matrix.of fun _ _ ↦ 1)
        (Matrix.of fun _ _ ↦ -1)
        (Matrix.of fun _ _ ↦ ((s + 1 : ℕ) : R)) := by rfl

@[simp] theorem starSystemMatrix_inl_inl {r : ℕ} (hLen : Fin r → ℕ) (s : ℕ) (R : Type*) [Ring R]
    (a b : Σ i : Fin r, Fin (hLen i)) :
    starSystemMatrix hLen s R (.inl a) (.inl b) =
      (Matrix.blockDiagonal' fun i ↦ lowerOnesMatrix (hLen i) R) a b := by rfl

@[simp] theorem starSystemMatrix_inl_inr {r : ℕ} (hLen : Fin r → ℕ) (s : ℕ) (R : Type*) [Ring R]
    (a : Σ i : Fin r, Fin (hLen i)) (u : Unit) :
    starSystemMatrix hLen s R (.inl a) (.inr u) = 1 := by rfl

@[simp] theorem starSystemMatrix_inr_inl {r : ℕ} (hLen : Fin r → ℕ) (s : ℕ) (R : Type*) [Ring R]
    (u : Unit) (b : Σ i : Fin r, Fin (hLen i)) :
    starSystemMatrix hLen s R (.inr u) (.inl b) = -1 := by rfl

@[simp] theorem starSystemMatrix_inr_inr {r : ℕ} (hLen : Fin r → ℕ) (s : ℕ) (R : Type*) [Ring R]
    (u v : Unit) :
    starSystemMatrix hLen s R (.inr u) (.inr v) = ((s + 1 : ℕ) : R) := by rfl

private abbrev StarMatIdx {r : ℕ} (hLen : Fin r → ℕ) : Type :=
  (Σ j : Fin r, Fin (hLen j)) ⊕ Unit

private noncomputable def starReduceBlockAux {r : ℕ} {hLen : Fin r → ℕ} {R : Type*} [Ring R]
    (i : Fin r) (k : ℕ) (A : Matrix (StarMatIdx hLen) (StarMatIdx hLen) R) :
    Matrix (StarMatIdx hLen) (StarMatIdx hLen) R :=
  match k with
  | 0 => A
  | k' + 1 =>
    if hk : k' + 1 < hLen i then
      starReduceBlockAux i k'
        (addRowMultiple A (.inl ⟨i, ⟨k' + 1, hk⟩⟩) (.inl ⟨i, ⟨k', by omega⟩⟩) (-1 : R))
    else starReduceBlockAux i k' A

private lemma inl_sigma_ne_of_val_ne {r : ℕ} {hLen : Fin r → ℕ} {i : Fin r}
    {t₁ t₂ : Fin (hLen i)} (hne : (t₁ : ℕ) ≠ (t₂ : ℕ)) :
    (Sum.inl ⟨i, t₁⟩ : StarMatIdx hLen) ≠ .inl ⟨i, t₂⟩ := fun h ↦
  hne (congrArg Fin.val (eq_of_heq (Sigma.ext_iff.mp (Sum.inl.inj h)).2))

private lemma det_starReduceBlockAux {r : ℕ} {hLen : Fin r → ℕ} {R : Type*} [CommRing R]
    (i : Fin r) (k : ℕ) (A : Matrix (StarMatIdx hLen) (StarMatIdx hLen) R) :
    (starReduceBlockAux i k A).det = A.det := by
  induction k generalizing A with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k + 1 < hLen i
    · simp only [starReduceBlockAux, hk, ↓reduceDIte]
      rw [ih, det_addRowMultiple _ (inl_sigma_ne_of_val_ne (by simp))]
    · simp only [starReduceBlockAux, hk, ↓reduceDIte]; exact ih A

private lemma starReduceBlockAux_apply {r : ℕ} {hLen : Fin r → ℕ} {R : Type*} [Ring R]
    (i : Fin r) (k : ℕ) (A : Matrix (StarMatIdx hLen) (StarMatIdx hLen) R)
    (x y : StarMatIdx hLen) :
    starReduceBlockAux i k A x y =
      match x with
      | .inl ⟨j, t⟩ =>
        if hj : j = i then
          if (t : ℕ) = 0 ∨ k < (t : ℕ) then A (.inl ⟨j, t⟩) y
          else A (.inl ⟨j, t⟩) y - A (.inl ⟨i, ⟨(t : ℕ) - 1, by subst hj; omega⟩⟩) y
        else A (.inl ⟨j, t⟩) y
      | .inr u => A (.inr u) y := by
  induction k generalizing A with
  | zero =>
    rcases x with ⟨j, t⟩ | u
    · by_cases hj : j = i
      · simp [starReduceBlockAux, hj, Nat.eq_zero_or_pos t.1]
      · simp [starReduceBlockAux, hj]
    · simp [starReduceBlockAux]
  | succ k ih =>
    by_cases hk : k + 1 < hLen i
    · simp only [starReduceBlockAux, hk, ↓reduceDIte]; rw [ih]
      rcases x with ⟨j, t⟩ | u
      · by_cases hj : j = i
        · subst hj
          rcases lt_trichotomy (t : ℕ) (k + 1) with hlt | heq | hgt
          · have hne1 := inl_sigma_ne_of_val_ne (hLen := hLen) (i := j)
              (t₁ := t) (t₂ := ⟨k + 1, hk⟩) (by dsimp only; omega)
            by_cases ht0 : (t : ℕ) = 0
            · simp [ht0, addRowMultiple_apply_of_ne _ hne1]
            · have hne2 := inl_sigma_ne_of_val_ne (hLen := hLen) (i := j)
                (t₁ := ⟨(t : ℕ) - 1, by omega⟩) (t₂ := ⟨k + 1, hk⟩) (by dsimp only; omega)
              simp [ht0, show ¬ k < (t : ℕ) by omega, show ¬ k + 1 < (t : ℕ) by omega, hne1, hne2]
          · have ht_eq : t = ⟨k + 1, hk⟩ := Fin.ext heq; subst ht_eq
            have hpred : (⟨(⟨k + 1, hk⟩ : Fin (hLen j)).1 - 1, by simp; omega⟩ :
                Fin (hLen j)) = ⟨k, by omega⟩ := Fin.ext (by simp)
            have hL : (⟨k + 1, hk⟩ : Fin (hLen j)).1 = 0 ∨
                k < (⟨k + 1, hk⟩ : Fin (hLen j)).1 := .inr (by simp)
            have hR : ¬ ((⟨k + 1, hk⟩ : Fin (hLen j)).1 = 0 ∨
                k + 1 < (⟨k + 1, hk⟩ : Fin (hLen j)).1) := by simp
            simp only [dite_true]
            rw [ite_eq_left_iff.mpr (fun h ↦ (h hL).elim),
              ite_eq_right_iff.mpr (fun h ↦ (hR h).elim),
              hpred, addRowMultiple_apply_same, neg_one_smul, sub_eq_add_neg, add_comm]
          · have hL : (t : ℕ) = 0 ∨ k < (t : ℕ) := .inr (by omega)
            have hR : (t : ℕ) = 0 ∨ k + 1 < (t : ℕ) := .inr hgt
            have hne := inl_sigma_ne_of_val_ne (hLen := hLen) (i := j)
              (t₁ := t) (t₂ := ⟨k + 1, hk⟩) (by dsimp only; omega)
            simp only [dite_true]
            rw [ite_eq_left_iff.mpr (fun h ↦ (h hL).elim),
              ite_eq_left_iff.mpr (fun h ↦ (h hR).elim), addRowMultiple_apply_of_ne _ hne]
        · simp [hj, show (Sum.inl ⟨j, t⟩ : StarMatIdx hLen) ≠ .inl ⟨i, ⟨k + 1, hk⟩⟩ from
            fun h ↦ hj (Sigma.ext_iff.mp (Sum.inl.inj h)).1]
      · simp [show (Sum.inr u : StarMatIdx hLen) ≠ .inl ⟨i, ⟨k + 1, hk⟩⟩ from Sum.inr_ne_inl]
    · simp only [starReduceBlockAux, hk, ↓reduceDIte]; rw [ih]
      rcases x with ⟨j, t⟩ | u
      · by_cases hj : j = i
        · subst hj; have := t.isLt
          simp [show ((t : ℕ) = 0 ∨ k < (t : ℕ)) ↔ ((t : ℕ) = 0 ∨ k + 1 < (t : ℕ)) by omega]
        · simp [hj]
      · simp

private noncomputable def starReduceAllAux {r : ℕ} {hLen : Fin r → ℕ} {R : Type*} [Ring R]
    (m : ℕ) (A : Matrix (StarMatIdx hLen) (StarMatIdx hLen) R) :
    Matrix (StarMatIdx hLen) (StarMatIdx hLen) R :=
  match m with
  | 0 => A
  | m' + 1 =>
    if hm : m' < r then
      let i : Fin r := ⟨m', hm⟩
      starReduceAllAux m' (starReduceBlockAux i (hLen i - 1) A)
    else starReduceAllAux m' A

private lemma det_starReduceAllAux {r : ℕ} {hLen : Fin r → ℕ} {R : Type*} [CommRing R]
    (m : ℕ) (A : Matrix (StarMatIdx hLen) (StarMatIdx hLen) R) :
    (starReduceAllAux m A).det = A.det := by
  induction m generalizing A with
  | zero => rfl
  | succ m ih =>
    by_cases hm : m < r <;> simp only [starReduceAllAux, hm, ↓reduceDIte]
    · rw [ih, det_starReduceBlockAux]
    · exact ih A

private lemma starReduceAllAux_apply {r : ℕ} {hLen : Fin r → ℕ} {R : Type*} [Ring R]
    (m : ℕ) (hm : m ≤ r) (A : Matrix (StarMatIdx hLen) (StarMatIdx hLen) R)
    (x y : StarMatIdx hLen) :
    starReduceAllAux m A x y =
      match x with
      | .inl ⟨j, t⟩ =>
        if (j : ℕ) < m then
          if (t : ℕ) = 0 then A (.inl ⟨j, t⟩) y
          else A (.inl ⟨j, t⟩) y - A (.inl ⟨j, ⟨(t : ℕ) - 1, by omega⟩⟩) y
        else A (.inl ⟨j, t⟩) y
      | .inr u => A (.inr u) y := by
  induction m generalizing A with
  | zero => rcases x with ⟨j, t⟩ | u <;> simp [starReduceAllAux]
  | succ m ih =>
    have hm_lt : m < r := by omega
    simp only [starReduceAllAux, hm_lt, ↓reduceDIte]; rw [ih (by omega)]
    rcases x with ⟨j, t⟩ | u
    · have htlt := t.isLt
      rcases lt_trichotomy (j : ℕ) m with hj_lt | hj_eq | hj_gt
      · have hj_ne : j ≠ ⟨m, hm_lt⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; simp only at hv; omega
        by_cases ht0 : (t : ℕ) = 0 <;>
          simp only [hj_lt, show (j : ℕ) < m + 1 by omega, ht0, ↓reduceIte,
            starReduceBlockAux_apply, hj_ne, dite_false]
      · have hj_eq' : j = ⟨m, hm_lt⟩ := Fin.ext hj_eq; subst hj_eq'
        simp only [Nat.lt_irrefl, ↓reduceIte, Nat.lt_add_one, starReduceBlockAux_apply, dite_true,
          show ¬ (hLen ⟨m, hm_lt⟩ - 1 < (t : ℕ)) by omega, or_false]
      · have hj_ne : j ≠ ⟨m, hm_lt⟩ := fun h ↦ by
          have hv := congrArg Fin.val h; simp only at hv; omega
        simp only [show ¬ (j : ℕ) < m by omega, show ¬ (j : ℕ) < m + 1 by omega, ↓reduceIte,
          starReduceBlockAux_apply, hj_ne, dite_false]
    · simp only [starReduceBlockAux_apply]

private noncomputable def starClearLastRowAux {r : ℕ} {hLen : Fin r → ℕ} {R : Type*} [Ring R]
    (l : List (Σ i : Fin r, Fin (hLen i)))
    (A : Matrix (StarMatIdx hLen) (StarMatIdx hLen) R) :
    Matrix (StarMatIdx hLen) (StarMatIdx hLen) R :=
  match l with
  | [] => A
  | a :: l' => starClearLastRowAux l' (addRowMultiple A (.inr ()) (.inl a) (1 : R))

private lemma det_starClearLastRowAux {r : ℕ} {hLen : Fin r → ℕ} {R : Type*} [CommRing R]
    (l : List (Σ i : Fin r, Fin (hLen i)))
    (A : Matrix (StarMatIdx hLen) (StarMatIdx hLen) R) :
    (starClearLastRowAux l A).det = A.det := by
  induction l generalizing A with
  | nil => rfl
  | cons a l' ih => rw [starClearLastRowAux, ih, det_addRowMultiple]; exact Sum.inr_ne_inl

private lemma starClearLastRowAux_apply_inl {r : ℕ} {hLen : Fin r → ℕ} {R : Type*} [Ring R]
    (l : List (Σ i : Fin r, Fin (hLen i)))
    (A : Matrix (StarMatIdx hLen) (StarMatIdx hLen) R)
    (x : Σ j : Fin r, Fin (hLen j)) (y : StarMatIdx hLen) :
    starClearLastRowAux l A (.inl x) y = A (.inl x) y := by
  induction l generalizing A with
  | nil => rfl
  | cons a l' ih => rw [starClearLastRowAux, ih, addRowMultiple_apply_of_ne A Sum.inl_ne_inr]

private lemma starClearLastRowAux_apply_inr {r : ℕ} {hLen : Fin r → ℕ} {R : Type*} [Ring R]
    (l : List (Σ i : Fin r, Fin (hLen i)))
    (A : Matrix (StarMatIdx hLen) (StarMatIdx hLen) R)
    (u : Unit) (y : StarMatIdx hLen) :
    starClearLastRowAux l A (.inr u) y =
      A (.inr ()) y + (l.map fun a ↦ A (.inl a) y).sum := by
  rcases u with ⟨⟩
  induction l generalizing A with
  | nil => simp [starClearLastRowAux]
  | cons a l' ih =>
    rw [starClearLastRowAux, ih, addRowMultiple_apply_same, one_smul]
    have hcongr : ∀ z ∈ l',
        addRowMultiple A (.inr ()) (.inl a) (1 : R) (.inl z) y = A (.inl z) y :=
      fun z _ ↦ addRowMultiple_apply_of_ne A Sum.inl_ne_inr _ _
    simp only [List.map_cons, List.sum_cons]
    rw [List.map_congr_left hcongr, add_assoc]

/-- The determinant of `starSystemMatrix hLen s R` equals `((r + s + 1 : ℕ) : R)` whenever every
head feedback interval has length at least `1` (`∀ i, 1 ≤ hLen i`). -/
theorem det_starSystemMatrix {r : ℕ} {hLen : Fin r → ℕ} (hlen_pos : ∀ i : Fin r, 1 ≤ hLen i)
    (s : ℕ) (R : Type*) [CommRing R] :
    (starSystemMatrix hLen s R).det = ((r + s + 1 : ℕ) : R) := by
  let A₀ := starSystemMatrix hLen s R
  let A₁ := starReduceAllAux r A₀
  let l : List (Σ i : Fin r, Fin (hLen i)) :=
    (Finset.univ : Finset (Σ i : Fin r, Fin (hLen i))).toList
  let A₂ := starClearLastRowAux l A₁
  have hdet : A₀.det = A₂.det := by
    rw [← det_starReduceAllAux r A₀, ← det_starClearLastRowAux l A₁]
  have hA₁_inl_inl : ∀ a b : Σ i : Fin r, Fin (hLen i),
      A₁ (.inl a) (.inl b) = if a = b then 1 else 0 := by
    rintro ⟨i, t⟩ ⟨j, u⟩
    change starReduceAllAux r A₀ (.inl ⟨i, t⟩) (.inl ⟨j, u⟩) = _
    rw [starReduceAllAux_apply r le_rfl A₀ (.inl ⟨i, t⟩) (.inl ⟨j, u⟩)]
    simp only [Fin.is_lt, ↓reduceIte]
    by_cases hij : i = j
    · subst hij
      by_cases ht0 : (t : ℕ) = 0
      · simp only [ht0, ↓reduceIte, A₀, starSystemMatrix_inl_inl,
          Matrix.blockDiagonal'_apply_eq, lowerOnesMatrix_apply]
        have hu : u ≤ t ↔ t = u := by rw [Fin.le_def, Fin.ext_iff, ht0]; omega
        by_cases htu : t = u
        · subst htu; simp
        · simp [show ¬ u ≤ t from fun h ↦ htu (hu.mp h),
            show (⟨i, t⟩ : Σ j, Fin (hLen j)) ≠ ⟨i, u⟩ from
              fun h ↦ htu (eq_of_heq (Sigma.ext_iff.mp h).2)]
      · simp only [ht0, ↓reduceIte, A₀, starSystemMatrix_inl_inl,
          Matrix.blockDiagonal'_apply_eq, lowerOnesMatrix_apply]
        by_cases htu : t = u
        · subst htu
          simp [show ¬ t ≤ (⟨(t : ℕ) - 1, by omega⟩ : Fin (hLen i)) by
            rw [Fin.le_def]; dsimp only; omega]
        · have hne : (⟨i, t⟩ : Σ j, Fin (hLen j)) ≠ ⟨i, u⟩ :=
            fun h ↦ htu (eq_of_heq (Sigma.ext_iff.mp h).2)
          by_cases hut : u ≤ t
          · have hpred : u ≤ (⟨(t : ℕ) - 1, by omega⟩ : Fin (hLen i)) := by
              rw [Fin.le_def] at hut ⊢; dsimp only; have := Fin.val_ne_iff.mpr htu; omega
            simp [hut, hpred, hne]
          · have hpred : ¬ u ≤ (⟨(t : ℕ) - 1, by omega⟩ : Fin (hLen i)) := by
              rw [Fin.le_def] at hut ⊢; dsimp only; omega
            simp [hut, hpred, hne]
    · have hne : (⟨i, t⟩ : Σ j, Fin (hLen j)) ≠ ⟨j, u⟩ := fun h ↦ hij (Sigma.ext_iff.mp h).1
      by_cases ht0 : (t : ℕ) = 0 <;>
        simp [ht0, A₀, Matrix.blockDiagonal'_apply_ne _ _ _ hij, hne]
  have hA₁_inl_inr : ∀ a : Σ i : Fin r, Fin (hLen i), ∀ u : Unit,
      A₁ (.inl a) (.inr u) = if (a.2 : ℕ) = 0 then 1 else 0 := by
    rintro ⟨i, t⟩ u
    change starReduceAllAux r A₀ (.inl ⟨i, t⟩) (.inr u) = _
    rw [starReduceAllAux_apply r le_rfl A₀ (.inl ⟨i, t⟩) (.inr u)]
    simp only [Fin.is_lt, ↓reduceIte]
    by_cases ht0 : (t : ℕ) = 0 <;> simp [ht0, A₀]
  have hA₁_inr_inl : ∀ u : Unit, ∀ b : Σ i : Fin r, Fin (hLen i),
      A₁ (.inr u) (.inl b) = -1 := fun u b ↦ by
    change starReduceAllAux r A₀ (.inr u) (.inl b) = -1
    rw [starReduceAllAux_apply r le_rfl A₀ (.inr u) (.inl b)]; simp [A₀]
  have hA₁_inr_inr : ∀ u v : Unit,
      A₁ (.inr u) (.inr v) = ((s + 1 : ℕ) : R) := fun u v ↦ by
    change starReduceAllAux r A₀ (.inr u) (.inr v) = _
    rw [starReduceAllAux_apply r le_rfl A₀ (.inr u) (.inr v)]; simp [A₀]
  have hlist_sum : ∀ f : (Σ i : Fin r, Fin (hLen i)) → R,
      (l.map f).sum = ∑ a : Σ i : Fin r, Fin (hLen i), f a := fun f ↦ by
    rw [← List.sum_toFinset f (Finset.nodup_toList _)]
    congr 1; ext x; simp
  have hA₂_sub₁₁ : A₂.toBlocks₁₁ = 1 := by
    ext a b
    simp only [Matrix.toBlocks₁₁, Matrix.of_apply]
    change starClearLastRowAux l A₁ (.inl a) (.inl b) = (1 : Matrix _ _ R) a b
    rw [starClearLastRowAux_apply_inl, hA₁_inl_inl, Matrix.one_apply]
  have hA₂_sub₂₁ : A₂.toBlocks₂₁ = 0 := by
    ext u b
    simp only [Matrix.toBlocks₂₁, Matrix.of_apply, Matrix.zero_apply]
    change starClearLastRowAux l A₁ (.inr u) (.inl b) = 0
    rw [starClearLastRowAux_apply_inr, hA₁_inr_inl, hlist_sum]
    simp [hA₁_inl_inl]
  have hA₂_sub₂₂ : A₂.toBlocks₂₂ = Matrix.of fun _ _ ↦ ((r + s + 1 : ℕ) : R) := by
    ext u v
    simp only [Matrix.toBlocks₂₂, Matrix.of_apply]
    change starClearLastRowAux l A₁ (.inr u) (.inr v) = ((r + s + 1 : ℕ) : R)
    rw [starClearLastRowAux_apply_inr, hA₁_inr_inr, hlist_sum]
    have hsum_r : (∑ a : Σ i : Fin r, Fin (hLen i), A₁ (.inl a) (.inr v)) = (r : R) := by
      simp_rw [hA₁_inl_inr]
      rw [Fintype.sum_sigma]
      have hinner : ∀ i : Fin r,
          (∑ t : Fin (hLen i), if (t : ℕ) = 0 then (1 : R) else 0) = 1 := fun i ↦ by
        let t0 : Fin (hLen i) := ⟨0, hlen_pos i⟩
        rw [Finset.sum_eq_single t0]
        · simp [t0]
        · intro t _ ht; simp [show (t : ℕ) ≠ 0 from fun h ↦ ht (Fin.ext h)]
        · exact fun ht0 ↦ (ht0 (Finset.mem_univ t0)).elim
      simp [hinner]
    rw [hsum_r]; push_cast; ring
  have hA₂_eq : A₂ = Matrix.fromBlocks A₂.toBlocks₁₁ A₂.toBlocks₁₂ A₂.toBlocks₂₁ A₂.toBlocks₂₂ :=
    (Matrix.fromBlocks_toBlocks A₂).symm
  rw [hdet, hA₂_eq, hA₂_sub₂₁, Matrix.det_fromBlocks_zero₂₁, hA₂_sub₁₁, Matrix.det_one, one_mul,
    hA₂_sub₂₂, Matrix.det_unique]
  rfl

/-- Over `ZMod k` (for any modulus `k : ℕ`), `starSystemMatrix hLen s (ZMod k)` is invertible if
and only if `Nat.gcd k (r + s + 1) = 1`, provided every head interval has length at least `1`. -/
theorem isUnit_starSystemMatrix_zmod_iff {r : ℕ} {hLen : Fin r → ℕ}
    (hlen_pos : ∀ i : Fin r, 1 ≤ hLen i) (s k : ℕ) :
    IsUnit (starSystemMatrix hLen s (ZMod k)) ↔ Nat.gcd k (r + s + 1) = 1 := by
  rw [isUnit_matrix_iff_isUnit_det, det_starSystemMatrix hlen_pos s (ZMod k),
    isUnit_natCast_zmod_iff_gcd_eq_one]

end StarSystemMatrix

/-! ### 2. Star Center Structure and Feedback-Interval Decomposition -/

section StarIntervals

/-- Extract the central vertex `σ c` of a directed-star minimum feedback arc set `S` in a finite
tournament `D`, together with the head-leaf and tail-leaf index sets `W` and `U`, index separation
bounds `(w : ℕ) + 2 ≤ (c : ℕ)` and `(c : ℕ) + 2 ≤ (u : ℕ)`, and characterizations of `S`, head
feedback vertices, and tail feedback vertices. -/
theorem exists_star_center_structure {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsTournament) {σ : Fin (Fintype.card V) ≃ V} {S : Set (V × V)}
    (hS : feedbackArcSetOf D σ = S) (hmin : IsMinFeedbackArcSet D S)
    (hstar : IsDirectedStar (arcInduced D S)) (hSne : S.Nonempty) :
    ∃ (c : Fin (Fintype.card V)) (W U : Set (Fin (Fintype.card V))),
      (W.Nonempty ∨ U.Nonempty) ∧
      (∀ w ∈ W, (w : ℕ) + 2 ≤ (c : ℕ)) ∧
      (∀ u ∈ U, (c : ℕ) + 2 ≤ (u : ℕ)) ∧
      (∀ x y : V, (x, y) ∈ S ↔
        (σ.symm x ∈ U ∧ y = σ c) ∨ (x = σ c ∧ σ.symm y ∈ W)) ∧
      (∀ x : V, IsHeadFeedbackVertex S x ↔ σ.symm x ∈ W ∨ (U.Nonempty ∧ x = σ c)) ∧
      (∀ x : V, IsTailFeedbackVertex S x ↔ (W.Nonempty ∧ x = σ c) ∨ σ.symm x ∈ U) := by
  have hsub : S ⊆ D.arcSet := hS ▸ feedbackArcSetOf_subset_arcSet D σ
  obtain ⟨s, t, hst⟩ := isDirectedStar_iff.mp hstar
  obtain ⟨e, he⟩ := isDirectedStarOf_iff.mp hst
  have heS : ∀ a b : Unit ⊕ Fin s ⊕ Fin t, ((e a).1, (e b).1) ∈ S ↔
      ((∃ i : Fin s, a = .inr (.inl i)) ∧ b = .inl ()) ∨
        (a = .inl () ∧ ∃ j : Fin t, b = .inr (.inr j)) :=
    fun a b ↦ (arcInduced_adj_of_subset hsub (e a) (e b)).symm.trans (he a b)
  let v : V := (e (.inl ())).1
  let c : Fin (Fintype.card V) := σ.symm v
  have hvc : σ c = v := σ.apply_symm_apply v
  let W : Set (Fin (Fintype.card V)) := {w | (v, σ w) ∈ S}
  let U : Set (Fin (Fintype.card V)) := {u | (σ u, v) ∈ S}
  have hS_iff : ∀ x y : V, (x, y) ∈ S ↔
      (σ.symm x ∈ U ∧ y = σ c) ∨ (x = σ c ∧ σ.symm y ∈ W) := by
    intro x y
    refine ⟨fun hxy ↦ ?_, ?_⟩
    · let a := e.symm ⟨x, mem_arcIncidentVerts_left hxy⟩
      let b := e.symm ⟨y, mem_arcIncidentVerts_right hxy⟩
      have hab : ((e a).1, (e b).1) ∈ S := by simpa [a, b] using hxy
      rcases (heS a b).mp hab with ⟨⟨i, _⟩, hb⟩ | ⟨ha, ⟨j, _⟩⟩
      · have hy : y = v := by
          have : (e b).1 = (e (.inl ())).1 := congrArg (fun z ↦ (e z).1) hb
          simpa [b] using this
        left; refine ⟨?_, hy.trans hvc.symm⟩
        change (σ (σ.symm x), v) ∈ S; simpa [hy] using hxy
      · have hx : x = v := by
          have : (e a).1 = (e (.inl ())).1 := congrArg (fun z ↦ (e z).1) ha
          simpa [a] using this
        right; refine ⟨hx.trans hvc.symm, ?_⟩
        change (v, σ (σ.symm y)) ∈ S; simpa [hx] using hxy
    · rintro (⟨hxU, rfl⟩ | ⟨rfl, hyW⟩)
      · simpa [U, hvc] using hxU
      · simpa [W, hvc] using hyW
  have hWU : W.Nonempty ∨ U.Nonempty := by
    obtain ⟨⟨x, y⟩, hxy⟩ := hSne
    rcases (hS_iff x y).mp hxy with ⟨hxU, _⟩ | ⟨_, hyW⟩
    · exact .inr ⟨σ.symm x, hxU⟩
    · exact .inl ⟨σ.symm y, hyW⟩
  have hW_gap : ∀ w ∈ W, (w : ℕ) + 2 ≤ (c : ℕ) := fun w hw ↦
    index_add_two_le_of_mem_minFeedbackArcSet hD hmin hS (by simpa [W, hvc] using hw)
  have hU_gap : ∀ u ∈ U, (c : ℕ) + 2 ≤ (u : ℕ) := fun u hu ↦
    index_add_two_le_of_mem_minFeedbackArcSet hD hmin hS (by simpa [U, hvc] using hu)
  have hhead : ∀ x : V, IsHeadFeedbackVertex S x ↔ σ.symm x ∈ W ∨ (U.Nonempty ∧ x = σ c) := by
    intro x; rw [isHeadFeedbackVertex_iff]
    constructor
    · rintro ⟨y, hyx⟩
      rcases (hS_iff y x).mp hyx with ⟨_, rfl⟩ | ⟨_, hxW⟩
      · exact .inr ⟨⟨σ.symm y, by simpa [U, hvc] using hyx⟩, rfl⟩
      · exact .inl hxW
    · rintro (hxW | ⟨⟨u, hu⟩, rfl⟩)
      · exact ⟨σ c, (hS_iff (σ c) x).mpr (.inr ⟨rfl, hxW⟩)⟩
      · exact ⟨σ u, (hS_iff (σ u) (σ c)).mpr (.inl ⟨by simpa using hu, rfl⟩)⟩
  have htail : ∀ x : V, IsTailFeedbackVertex S x ↔ (W.Nonempty ∧ x = σ c) ∨ σ.symm x ∈ U := by
    intro x; rw [isTailFeedbackVertex_iff]
    constructor
    · rintro ⟨y, hxy⟩
      rcases (hS_iff x y).mp hxy with ⟨hxU, _⟩ | ⟨rfl, _⟩
      · exact .inr hxU
      · exact .inl ⟨⟨σ.symm y, by simpa [W, hvc] using hxy⟩, rfl⟩
    · rintro (⟨⟨w, hw⟩, rfl⟩ | hxU)
      · exact ⟨σ w, (hS_iff (σ c) (σ w)).mpr (.inr ⟨rfl, by simpa using hw⟩)⟩
      · exact ⟨σ c, (hS_iff x (σ c)).mpr (.inl ⟨hxU, rfl⟩)⟩
  exact ⟨c, W, U, hWU, hW_gap, hU_gap, hS_iff, hhead, htail⟩

/-- Partition a predicate `P : Fin n → Prop` into `r` maximal contiguous intervals `[a i, b i]`
(`i : Fin r`) ordered strictly left-to-right with gaps `(b i : ℕ) + 2 ≤ (a j : ℕ)` for `i < j`. -/
theorem exists_maximal_fin_intervals {n : ℕ} (P : Fin n → Prop) :
    ∃ (r : ℕ) (a b : Fin r → Fin n),
      (∀ i : Fin r, a i ≤ b i) ∧
      (∀ i : Fin r, ∀ t : Fin n, a i ≤ t → t ≤ b i → P t) ∧
      (∀ i : Fin r, ∀ k : Fin n, (k : ℕ) + 1 = (a i : ℕ) → ¬ P k) ∧
      (∀ i : Fin r, ∀ k : Fin n, (b i : ℕ) + 1 = (k : ℕ) → ¬ P k) ∧
      (∀ i j : Fin r, i < j → (b i : ℕ) + 2 ≤ (a j : ℕ)) ∧
      (∀ t : Fin n, P t ↔ ∃ i : Fin r, a i ≤ t ∧ t ≤ b i) := by
  classical
  let isStart : Fin n → Prop := fun t ↦ P t ∧ ∀ k : Fin n, (k : ℕ) + 1 = (t : ℕ) → ¬ P k
  let starts : Finset (Fin n) := Finset.univ.filter isStart
  let r := starts.card
  let e : Fin r ≃o starts := starts.orderIsoOfFin rfl
  let a : Fin r → Fin n := fun i ↦ (e i).1
  have ha_start : ∀ i : Fin r, isStart (a i) := fun i ↦ (Finset.mem_filter.mp (e i).2).2
  have ha_strict : StrictMono a := fun _ _ hij ↦ e.strictMono hij
  have hex_end : ∀ i : Fin r, ∃ j : Fin n, a i ≤ j ∧
      (∀ t : Fin n, a i ≤ t → t ≤ j → P t) ∧
      (∀ k : Fin n, (j : ℕ) + 1 = (k : ℕ) → ¬ P k) := by
    intro i
    let S_i : Finset (Fin n) := Finset.univ.filter fun j ↦
      a i ≤ j ∧ ∀ t : Fin n, a i ≤ t → t ≤ j → P t
    have ha_in : a i ∈ S_i := Finset.mem_filter.mpr ⟨Finset.mem_univ _, le_rfl,
      fun t h1 h2 ↦ by rw [le_antisymm h2 h1]; exact (ha_start i).1⟩
    let b_i := S_i.max' ⟨a i, ha_in⟩
    have hb_spec := Finset.mem_filter.mp (S_i.max'_mem ⟨a i, ha_in⟩)
    refine ⟨b_i, hb_spec.2.1, hb_spec.2.2, fun k hk hPk ↦ ?_⟩
    have hk_in : k ∈ S_i := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, fun t ht1 htk ↦ ?_⟩
      · rw [Fin.le_def]; have : (a i : ℕ) ≤ (b_i : ℕ) := hb_spec.2.1; omega
      · rcases lt_or_eq_of_le (show (t : ℕ) ≤ (k : ℕ) from htk) with hlt | heq
        · exact hb_spec.2.2 t ht1 (by rw [Fin.le_def]; omega)
        · rw [show t = k from Fin.ext heq]; exact hPk
    have hk_le : k ≤ b_i := S_i.le_max' k hk_in
    rw [Fin.le_def] at hk_le; omega
  let b : Fin r → Fin n := fun i ↦ Classical.choose (hex_end i)
  have hb_spec : ∀ i : Fin r, a i ≤ b i ∧ (∀ t : Fin n, a i ≤ t → t ≤ b i → P t) ∧
      (∀ k : Fin n, (b i : ℕ) + 1 = (k : ℕ) → ¬ P k) :=
    fun i ↦ Classical.choose_spec (hex_end i)
  have hgap : ∀ i j : Fin r, i < j → (b i : ℕ) + 2 ≤ (a j : ℕ) := by
    intro i j hij
    have hai_lt_aj : (a i : ℕ) < (a j : ℕ) := ha_strict hij
    by_contra hnot
    rcases lt_or_ge (b i : ℕ) (a j : ℕ) with hlt | hge
    · exact (hb_spec i).2.2 (a j) (by omega) (ha_start j).1
    · have ha_lt := (a j).isLt
      let k : Fin n := ⟨(a j : ℕ) - 1, by omega⟩
      exact (ha_start j).2 k (by simp [k]; omega)
        ((hb_spec i).2.1 k (by rw [Fin.le_def]; simp [k]; omega)
          (by rw [Fin.le_def]; simp [k]; omega))
  have hP_iff : ∀ t : Fin n, P t ↔ ∃ i : Fin r, a i ≤ t ∧ t ≤ b i := by
    intro t
    refine ⟨fun hPt ↦ ?_, fun ⟨i, h1, h2⟩ ↦ (hb_spec i).2.1 t h1 h2⟩
    have hex_start : ∃ s : Fin n, s ≤ t ∧ (∀ u : Fin n, s ≤ u → u ≤ t → P u) ∧ isStart s := by
      suffices h : ∀ (d : ℕ) (s : Fin n), (s : ℕ) = d → s ≤ t →
          (∀ u : Fin n, s ≤ u → u ≤ t → P u) →
          ∃ s₀ : Fin n, s₀ ≤ t ∧ (∀ u : Fin n, s₀ ≤ u → u ≤ t → P u) ∧ isStart s₀ from
        h t.1 t rfl le_rfl fun u h1 h2 ↦ by rw [le_antisymm h2 h1]; exact hPt
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro s hs hst hPu
        by_cases hstart : isStart s
        · exact ⟨s, hst, hPu, hstart⟩
        · simp only [isStart, hPu s le_rfl hst, true_and, not_forall, not_not] at hstart
          obtain ⟨k, hk_eq, hPk⟩ := hstart
          have hkt : (k : ℕ) ≤ (t : ℕ) := by have : (s : ℕ) ≤ (t : ℕ) := hst; omega
          refine ih k.1 (hs ▸ hk_eq ▸ Nat.lt_succ_self _) k rfl hkt fun u hku hut ↦ ?_
          rcases eq_or_lt_of_le (show (k : ℕ) ≤ (u : ℕ) from hku) with hku' | hlt
          · rw [show u = k from Fin.ext hku'.symm]; exact hPk
          · exact hPu u (Fin.le_def.mpr (by omega)) hut
    obtain ⟨s₀, hs₀t, hPu, hstart⟩ := hex_start
    let i : Fin r := e.symm ⟨s₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstart⟩⟩
    have hai_eq : a i = s₀ := by simp [a, i]
    refine ⟨i, hai_eq ▸ hs₀t, ?_⟩
    by_contra hnot_le
    have hbi_lt_t : (b i : ℕ) < (t : ℕ) := by rw [Fin.le_def] at hnot_le; omega
    let k : Fin n := ⟨(b i : ℕ) + 1, by have := t.isLt; omega⟩
    have hai_le_bi : (a i : ℕ) ≤ (b i : ℕ) := (hb_spec i).1
    exact (hb_spec i).2.2 k rfl
      (hPu k (by rw [← hai_eq, Fin.le_def]; simp [k]; omega) (by rw [Fin.le_def]; simp [k]; omega))
  exact ⟨r, a, b, fun i ↦ (hb_spec i).1, fun i ↦ (hb_spec i).2.1,
    fun i ↦ (ha_start i).2, fun i ↦ (hb_spec i).2.2, hgap, hP_iff⟩

private lemma eq_endpoints_of_maximal_run {n r : ℕ} {P Q : Fin n → Prop} {c : Fin n}
    (hPQ : ∀ t, P t → Q t) (hQ_or : ∀ t, Q t → P t ∨ t = c)
    (hc_sep : ∀ x, P x → (x : ℕ) + 1 ≠ (c : ℕ)) {a b : Fin r → Fin n}
    (hab_le : ∀ i, a i ≤ b i) (hab_mem : ∀ i t, a i ≤ t → t ≤ b i → P t)
    (hb_right : ∀ i (k : Fin n), (b i : ℕ) + 1 = (k : ℕ) → ¬ P k)
    (hP_iff : ∀ t, P t ↔ ∃ i, a i ≤ t ∧ t ≤ b i) {i₀ j₀ : Fin n} (hij₀ : i₀ ≤ j₀)
    (hiP : P i₀) (hmem : ∀ t, i₀ ≤ t → t ≤ j₀ → Q t)
    (hleft : ∀ k : Fin n, (k : ℕ) + 1 = (i₀ : ℕ) → ¬ Q k)
    (hright : ∀ k : Fin n, (j₀ : ℕ) + 1 = (k : ℕ) → ¬ Q k) :
    ∃ i : Fin r, i₀ = a i ∧ j₀ = b i := by
  obtain ⟨i, hai, hbi⟩ := (hP_iff i₀).mp hiP
  have hi₀_eq : i₀ = a i := by
    by_contra hne
    have hai_val : (a i : ℕ) ≤ (i₀ : ℕ) := hai
    have hbi_val : (i₀ : ℕ) ≤ (b i : ℕ) := hbi
    have hne_val : (i₀ : ℕ) ≠ (a i : ℕ) := Fin.val_ne_iff.mpr hne
    let k : Fin n := ⟨(i₀ : ℕ) - 1, by have := i₀.isLt; omega⟩
    have hkP : P k := hab_mem i k (by rw [Fin.le_def]; simp [k]; omega)
      (by rw [Fin.le_def]; simp [k]; omega)
    exact hleft k (by simp [k]; omega) (hPQ k hkP)
  have hj₀_eq : j₀ = b i := by
    have hj_le_bi : j₀ ≤ b i := by
      by_contra hnot
      have hbi_lt : (b i : ℕ) < (j₀ : ℕ) := by rw [Fin.le_def] at hnot; omega
      let k : Fin n := ⟨(b i : ℕ) + 1, by have := j₀.isLt; omega⟩
      have hai_val : (a i : ℕ) ≤ (i₀ : ℕ) := hai
      have hbi_val : (i₀ : ℕ) ≤ (b i : ℕ) := hbi
      have hkQ := hmem k (by rw [Fin.le_def]; simp [k]; omega)
        (by rw [Fin.le_def]; simp [k]; omega)
      rcases hQ_or k hkQ with hkP | hkc
      · exact hb_right i k rfl hkP
      · exact hc_sep (b i) (hab_mem i (b i) (hab_le i) le_rfl) (congrArg Fin.val hkc)
    rcases lt_or_eq_of_le (show (j₀ : ℕ) ≤ (b i : ℕ) from hj_le_bi) with hj_lt | hj_eq
    · exfalso
      let k : Fin n := ⟨(j₀ : ℕ) + 1, by have := (b i).isLt; omega⟩
      have hai_val : (a i : ℕ) ≤ (i₀ : ℕ) := hai
      have hij_val : (i₀ : ℕ) ≤ (j₀ : ℕ) := hij₀
      have hkP : P k := hab_mem i k (by rw [Fin.le_def]; simp [k]; omega)
        (by rw [Fin.le_def]; simp [k]; omega)
      exact hright k rfl (hPQ k hkP)
    · exact Fin.ext hj_eq
  exact ⟨i, hi₀_eq, hj₀_eq⟩

private lemma eq_center_of_start_eq_center {n : ℕ} {Q : Fin n → Prop} {c i₀ j₀ : Fin n}
    (hij₀ : i₀ ≤ j₀) (hi₀ : i₀ = c) (hmem : ∀ t, i₀ ≤ t → t ≤ j₀ → Q t)
    (hno_succ : ∀ k : Fin n, (c : ℕ) + 1 = (k : ℕ) → ¬ Q k) : j₀ = c := by
  by_contra hne
  have hle_val : (c : ℕ) ≤ (j₀ : ℕ) := hi₀ ▸ hij₀
  have hne_val : (j₀ : ℕ) ≠ (c : ℕ) := Fin.val_ne_iff.mpr hne
  let k : Fin n := ⟨(c : ℕ) + 1, by have := j₀.isLt; omega⟩
  exact hno_succ k rfl (hmem k (by rw [hi₀, Fin.le_def]; simp [k])
    (by rw [Fin.le_def]; simp [k]; omega))

/-- Exact feedback interval count for directed-star minimum feedback arc sets decomposed into `r`
head intervals and `s` tail intervals around the center `c`:
`feedbackIntervalCount D σ = r + s + 1`. -/
theorem feedbackIntervalCount_eq_of_star_intervals {V : Type*} [Fintype V] {D : Digraph V}
    {σ : Fin (Fintype.card V) ≃ V} {S : Set (V × V)} (hS : feedbackArcSetOf D σ = S)
    {c : Fin (Fintype.card V)} {W U : Set (Fin (Fintype.card V))}
    (hWU : W.Nonempty ∨ U.Nonempty)
    (hW_gap : ∀ w ∈ W, (w : ℕ) + 2 ≤ (c : ℕ))
    (hU_gap : ∀ u ∈ U, (c : ℕ) + 2 ≤ (u : ℕ))
    (hhead : ∀ x : V, IsHeadFeedbackVertex S x ↔ σ.symm x ∈ W ∨ (U.Nonempty ∧ x = σ c))
    (htail : ∀ x : V, IsTailFeedbackVertex S x ↔ (W.Nonempty ∧ x = σ c) ∨ σ.symm x ∈ U)
    {r : ℕ} {a b : Fin r → Fin (Fintype.card V)}
    (hab_le : ∀ i : Fin r, a i ≤ b i)
    (hab_mem : ∀ i : Fin r, ∀ t, a i ≤ t → t ≤ b i → t ∈ W)
    (ha_left : ∀ i : Fin r, ∀ k : Fin (Fintype.card V), (k : ℕ) + 1 = (a i : ℕ) → k ∉ W)
    (hb_right : ∀ i : Fin r, ∀ k : Fin (Fintype.card V), (b i : ℕ) + 1 = (k : ℕ) → k ∉ W)
    (hW_gap_int : ∀ i j : Fin r, i < j → (b i : ℕ) + 2 ≤ (a j : ℕ))
    (hW_iff : ∀ t, t ∈ W ↔ ∃ i : Fin r, a i ≤ t ∧ t ≤ b i)
    {s : ℕ} {p d : Fin s → Fin (Fintype.card V)}
    (hpd_le : ∀ j : Fin s, p j ≤ d j)
    (hpd_mem : ∀ j : Fin s, ∀ t, p j ≤ t → t ≤ d j → t ∈ U)
    (hp_left : ∀ j : Fin s, ∀ k : Fin (Fintype.card V), (k : ℕ) + 1 = (p j : ℕ) → k ∉ U)
    (hd_right : ∀ j : Fin s, ∀ k : Fin (Fintype.card V), (d j : ℕ) + 1 = (k : ℕ) → k ∉ U)
    (hU_gap_int : ∀ i j : Fin s, i < j → (d i : ℕ) + 2 ≤ (p j : ℕ))
    (hU_iff : ∀ t, t ∈ U ↔ ∃ j : Fin s, p j ≤ t ∧ t ≤ d j) :
    feedbackIntervalCount D σ = r + s + 1 := by
  let H : Fin r → Set V := fun i ↦ {w | ∃ t, a i ≤ t ∧ t ≤ b i ∧ σ t = w}
  let T : Fin s → Set V := fun j ↦ {w | ∃ t, p j ≤ t ∧ t ≤ d j ∧ σ t = w}
  have hsing : ({σ c} : Set V) = {w | ∃ t, c ≤ t ∧ t ≤ c ∧ σ t = w} := by
    ext w; simp only [Set.mem_singleton_iff, Set.mem_ofPred_eq]
    exact ⟨fun hw ↦ ⟨c, le_rfl, le_rfl, hw.symm⟩,
      fun ⟨t, hct, htc, htw⟩ ↦ htw ▸ by rw [le_antisymm htc hct]⟩
  have hH_int : ∀ i : Fin r, IsHeadFeedbackInterval D σ (H i) := fun i ↦ by
    rw [isHeadFeedbackInterval_iff]
    refine ⟨a i, b i, hab_le i, rfl, fun t ht1 ht2 ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rw [hS, hhead]; left; simpa using hab_mem i t ht1 ht2
    · rw [hS, hhead]; simp only [Equiv.symm_apply_apply, not_or, not_and]
      refine ⟨ha_left i k hk, fun _ hkc ↦ ?_⟩
      have := hW_gap (b i) (hab_mem i (b i) (hab_le i) le_rfl)
      have := congrArg Fin.val (σ.injective hkc)
      have : (a i : ℕ) ≤ (b i : ℕ) := hab_le i; omega
    · rw [hS, hhead]; simp only [Equiv.symm_apply_apply, not_or, not_and]
      refine ⟨hb_right i k hk, fun _ hkc ↦ ?_⟩
      have := hW_gap (b i) (hab_mem i (b i) (hab_le i) le_rfl)
      have := congrArg Fin.val (σ.injective hkc); omega
  have hT_int : ∀ j : Fin s, IsTailFeedbackInterval D σ (T j) := fun j ↦ by
    rw [isTailFeedbackInterval_iff]
    refine ⟨p j, d j, hpd_le j, rfl, fun t ht1 ht2 ↦ ?_, fun k hk ↦ ?_, fun k hk ↦ ?_⟩
    · rw [hS, htail]; right; simpa using hpd_mem j t ht1 ht2
    · rw [hS, htail]; simp only [Equiv.symm_apply_apply, not_or, not_and]
      refine ⟨fun _ hkc ↦ ?_, hp_left j k hk⟩
      have := hU_gap (p j) (hpd_mem j (p j) le_rfl (hpd_le j))
      have := congrArg Fin.val (σ.injective hkc); omega
    · rw [hS, htail]; simp only [Equiv.symm_apply_apply, not_or, not_and]
      refine ⟨fun _ hkc ↦ ?_, hd_right j k hk⟩
      have := hU_gap (p j) (hpd_mem j (p j) le_rfl (hpd_le j))
      have := congrArg Fin.val (σ.injective hkc)
      have : (p j : ℕ) ≤ (d j : ℕ) := hpd_le j; omega
  have hc_no_head_adj : ∀ k : Fin (Fintype.card V), (k : ℕ) ≠ (c : ℕ) →
      (k : ℕ) + 1 = (c : ℕ) ∨ (c : ℕ) + 1 = (k : ℕ) →
      ¬ IsHeadFeedbackVertex (feedbackArcSetOf D σ) (σ k) := by
    intro k hkne hadj
    rw [hS, hhead]; simp only [Equiv.symm_apply_apply, not_or, not_and]
    exact ⟨fun hkW ↦ by have := hW_gap k hkW; omega,
      fun _ hkc ↦ hkne (congrArg Fin.val (σ.injective hkc))⟩
  have hc_no_tail_adj : ∀ k : Fin (Fintype.card V), (k : ℕ) ≠ (c : ℕ) →
      (k : ℕ) + 1 = (c : ℕ) ∨ (c : ℕ) + 1 = (k : ℕ) →
      ¬ IsTailFeedbackVertex (feedbackArcSetOf D σ) (σ k) := by
    intro k hkne hadj
    rw [hS, htail]; simp only [Equiv.symm_apply_apply, not_or, not_and]
    exact ⟨fun _ hkc ↦ hkne (congrArg Fin.val (σ.injective hkc)),
      fun hkU ↦ by have := hU_gap k hkU; omega⟩
  have hc_int : IsFeedbackInterval D σ {σ c} := by
    rw [isFeedbackInterval_iff]
    rcases hWU with hWne | hUne
    · right; rw [isTailFeedbackInterval_iff]
      refine ⟨c, c, le_rfl, hsing, fun t hct htc ↦ ?_,
        fun k hk ↦ hc_no_tail_adj k (by omega) (.inl hk),
        fun k hk ↦ hc_no_tail_adj k (by omega) (.inr hk)⟩
      rw [le_antisymm htc hct, hS, htail]; exact .inl ⟨hWne, rfl⟩
    · left; rw [isHeadFeedbackInterval_iff]
      refine ⟨c, c, le_rfl, hsing, fun t hct htc ↦ ?_,
        fun k hk ↦ hc_no_head_adj k (by omega) (.inl hk),
        fun k hk ↦ hc_no_head_adj k (by omega) (.inr hk)⟩
      rw [le_antisymm htc hct, hS, hhead]; exact .inr ⟨hUne, rfl⟩
  have hinterval_eq : {I : Set V | IsFeedbackInterval D σ I} =
      Set.range (Sum.elim H (Sum.elim T fun _ : Unit ↦ {σ c})) := by
    ext I
    simp only [Set.mem_ofPred_eq, isFeedbackInterval_iff, isHeadFeedbackInterval_iff,
      isTailFeedbackInterval_iff, Set.mem_range]
    constructor
    · rintro (⟨i₀, j₀, hij₀, rfl, hmem, hleft, hright⟩ | ⟨i₀, j₀, hij₀, rfl, hmem, hleft, hright⟩)
      · have hmem_i₀ := (hhead (σ i₀)).mp (hS ▸ hmem i₀ le_rfl hij₀)
        simp only [Equiv.symm_apply_apply] at hmem_i₀
        rcases hmem_i₀ with hiW | ⟨_, hic⟩
        · obtain ⟨i, rfl, rfl⟩ := eq_endpoints_of_maximal_run (P := (· ∈ W))
            (Q := fun t ↦ IsHeadFeedbackVertex (feedbackArcSetOf D σ) (σ t))
            (fun t ht ↦ hS ▸ (hhead (σ t)).mpr (.inl (by simpa using ht)))
            (fun t ht ↦ ((hhead (σ t)).mp (hS ▸ ht)).imp (by simp) fun h ↦ σ.injective h.2)
            (fun x hx ↦ by have := hW_gap x hx; omega)
            hab_le hab_mem hb_right hW_iff hij₀ hiW hmem hleft hright
          exact ⟨.inl i, rfl⟩
        · have hi₀_c : i₀ = c := σ.injective hic
          have hj₀_c : j₀ = c := eq_center_of_start_eq_center hij₀ hi₀_c hmem
            fun k hk ↦ hc_no_head_adj k (by omega) (.inr hk)
          exact ⟨.inr (.inr ()), by simp [hi₀_c, hj₀_c, hsing.symm]⟩
      · have hmem_i₀ := (htail (σ i₀)).mp (hS ▸ hmem i₀ le_rfl hij₀)
        simp only [Equiv.symm_apply_apply] at hmem_i₀
        rcases hmem_i₀ with ⟨_, hic⟩ | hiU
        · have hi₀_c : i₀ = c := σ.injective hic
          have hj₀_c : j₀ = c := eq_center_of_start_eq_center hij₀ hi₀_c hmem
            fun k hk ↦ hc_no_tail_adj k (by omega) (.inr hk)
          exact ⟨.inr (.inr ()), by simp [hi₀_c, hj₀_c, hsing.symm]⟩
        · obtain ⟨j, rfl, rfl⟩ := eq_endpoints_of_maximal_run (P := (· ∈ U))
            (Q := fun t ↦ IsTailFeedbackVertex (feedbackArcSetOf D σ) (σ t))
            (fun t ht ↦ hS ▸ (htail (σ t)).mpr (.inr (by simpa using ht)))
            (fun t ht ↦ ((htail (σ t)).mp (hS ▸ ht)).symm.imp (by simp) fun h ↦ σ.injective h.2)
            (fun x hx ↦ by have := hU_gap x hx; omega)
            hpd_le hpd_mem hd_right hU_iff hij₀ hiU hmem hleft hright
          exact ⟨.inr (.inl j), rfl⟩
    · rintro ⟨i | j | ⟨⟩, rfl⟩
      · exact .inl (isHeadFeedbackInterval_iff.mp (hH_int i))
      · exact .inr (isTailFeedbackInterval_iff.mp (hT_int j))
      · exact (isFeedbackInterval_iff.mp hc_int).imp
          isHeadFeedbackInterval_iff.mp isTailFeedbackInterval_iff.mp
  have hH_lt : ∀ {i₁ i₂}, i₁ < i₂ → H i₁ ≠ H i₂ := fun {i₁ i₂} hlt heq ↦ by
    obtain ⟨t, ht1, -, heqt⟩ : σ (a i₁) ∈ H i₂ := heq ▸ ⟨a i₁, le_rfl, hab_le i₁, rfl⟩
    have : (a i₂ : ℕ) ≤ (a i₁ : ℕ) := (σ.injective heqt) ▸ ht1
    have := hW_gap_int i₁ i₂ hlt; have : (a i₁ : ℕ) ≤ (b i₁ : ℕ) := hab_le i₁; omega
  have hT_lt : ∀ {j₁ j₂}, j₁ < j₂ → T j₁ ≠ T j₂ := fun {j₁ j₂} hlt heq ↦ by
    obtain ⟨t, ht1, -, heqt⟩ : σ (p j₁) ∈ T j₂ := heq ▸ ⟨p j₁, le_rfl, hpd_le j₁, rfl⟩
    have : (p j₂ : ℕ) ≤ (p j₁ : ℕ) := (σ.injective heqt) ▸ ht1
    have := hU_gap_int j₁ j₂ hlt; have : (p j₁ : ℕ) ≤ (d j₁ : ℕ) := hpd_le j₁; omega
  have hH_inj : Injective H := fun i₁ i₂ heq ↦
    by_contra fun hne ↦ (lt_or_gt_of_ne hne).elim (fun h ↦ hH_lt h heq) (fun h ↦ hH_lt h heq.symm)
  have hT_inj : Injective T := fun j₁ j₂ heq ↦
    by_contra fun hne ↦ (lt_or_gt_of_ne hne).elim (fun h ↦ hT_lt h heq) (fun h ↦ hT_lt h heq.symm)
  have hH_ne_T : ∀ i j, H i ≠ T j := fun i j heq ↦ by
    obtain ⟨t', ht1, ht2, heqt⟩ : σ (a i) ∈ T j := heq ▸ ⟨a i, le_rfl, hab_le i, rfl⟩
    have := hW_gap (a i) (hab_mem i (a i) le_rfl (hab_le i))
    have := hU_gap (a i) (by rw [← σ.injective heqt]; exact hpd_mem j t' ht1 ht2); omega
  have hH_ne_c : ∀ i, H i ≠ {σ c} := fun i heq ↦ by
    have hac := σ.injective (Set.mem_singleton_iff.mp
      (show σ (a i) ∈ ({σ c} : Set V) from heq ▸ ⟨a i, le_rfl, hab_le i, rfl⟩))
    have h1 := hW_gap (a i) (hab_mem i (a i) le_rfl (hab_le i)); rw [hac] at h1; omega
  have hT_ne_c : ∀ j, T j ≠ {σ c} := fun j heq ↦ by
    have hpc := σ.injective (Set.mem_singleton_iff.mp
      (show σ (p j) ∈ ({σ c} : Set V) from heq ▸ ⟨p j, le_rfl, hpd_le j, rfl⟩))
    have h2 := hU_gap (p j) (hpd_mem j (p j) le_rfl (hpd_le j)); rw [hpc] at h2; omega
  have hinj : Injective (Sum.elim H (Sum.elim T fun _ : Unit ↦ {σ c})) := by
    rintro (i₁ | j₁ | ⟨⟩) (i₂ | j₂ | ⟨⟩) heq
    exacts [congrArg Sum.inl (hH_inj heq), (hH_ne_T i₁ j₂ heq).elim, (hH_ne_c i₁ heq).elim,
      (hH_ne_T i₂ j₁ heq.symm).elim, congrArg (Sum.inr ∘ Sum.inl) (hT_inj heq),
      (hT_ne_c j₁ heq).elim, (hH_ne_c i₂ heq.symm).elim, (hT_ne_c j₂ heq.symm).elim, rfl]
  rw [feedbackIntervalCount_def, hinterval_eq, Set.ncard_range_of_injective hinj,
    Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_fin]
  simp only [Nat.card_eq_fintype_card, Fintype.card_unit, add_assoc]

end StarIntervals

end Papers.arxiv_2306_06017
