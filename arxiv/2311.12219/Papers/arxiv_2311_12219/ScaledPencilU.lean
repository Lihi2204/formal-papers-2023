/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

public import Papers.arxiv_2311_12219.ScaledPencil

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Elimination Multiplication Helpers and Exact Affine Decomposition of `\wh U(z)`

This module provides right-multiplication formulas for the block elimination matrix `hatG` on
`HatIdx` slices and establishes the exact affine decomposition `\wh U(z) = \wh U(0) + z \wh E_U`
across all nine block projections, together with exact `z = 0` evaluations and derivatives for
Hongguo Xu's *Invariant subspace perturbation of a matrix with Jordan blocks*
(`main.tex`, `arXiv:2311.12219`, Section 3).

## Main declarations

* `Papers.arxiv_2311_12219.submatrix_mul_hatG_inl`,
  `Papers.arxiv_2311_12219.submatrix_mul_hatG_inr_inl`,
  `Papers.arxiv_2311_12219.submatrix_mul_hatG_inr_inr`:
  exact entrywise formulas for `M.submatrix hatPermL hatPermR * hatG` on each block-column slice.
* `Papers.arxiv_2311_12219.hatU33`, `Papers.arxiv_2311_12219.hatEU31`,
  `Papers.arxiv_2311_12219.hatEU32`, `Papers.arxiv_2311_12219.hatEU33`:
  zero-order and first-order coefficient blocks of `\wh U(z)`.
* `Papers.arxiv_2311_12219.hatBlock11_hatPencilU`–
  `Papers.arxiv_2311_12219.hatBlock33_hatPencilU`,
  `Papers.arxiv_2311_12219.hasDerivAt_matrix_of_entrywise`,
  `Papers.arxiv_2311_12219.matrix_deriv_of_hasDerivAt`,
  `Papers.arxiv_2311_12219.deriv_hatBlock31_hatPencilU_zero`–
  `Papers.arxiv_2311_12219.deriv_hatBlock33_hatPencilU_zero`:
  exact affine block formulas, entrywise matrix derivative lift, and `z = 0` derivatives of
  `\wh U(z)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2311.12219`):
* `(\ref{uvuv})` (`lines 756-805`, `930-989`): `hatU33`, `hatEU31`–`hatEU33`,
  `hatBlock11_hatPencilU`–`hatBlock33_hatPencilU`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_12219

open Matrix Polynomial
open scoped Matrix Matrix.Norms.Elementwise Topology

/-! ### 1. Right multiplication by `hatG` -/

section HatGMul

variable {n mc : Type*} [Fintype n] [DecidableEq n] [Fintype mc] [DecidableEq mc]
  {k : ℕ} {s : Fin k → ℕ}

/-- Entrywise expansion of `M.submatrix (hatPermL s ρ) (hatPermR s ρ) * hatG Ξ Ξc D ρ` on block
column `.inl q` (`HatIdx1 s ρ`). -/
theorem submatrix_mul_hatG_inl (M : Matrix (JordanIdx s) (JordanIdx s) ℂ)
    (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ) (ρ : Fin k)
    (p : HatIdx s ρ) (q : HatIdx1 s ρ) :
    (M.submatrix (hatPermL s ρ) (hatPermR s ρ) * hatG Ξ Ξc D ρ) p (.inl q) =
      M (hatPermL s ρ p) ⟨q.blk.1, q.sub, q.rep⟩ +
        if q.sub.1 = 0 then
          ∑ i : { i : Fin k // ρ < i }, ∑ u : Fin (s i.1),
            M (hatPermL s ρ p) ⟨i.1, 0, u⟩ * jordanG Ξ Ξc D ρ q.blk.1 ⟨i, u⟩ q.rep
        else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp_rw [Matrix.submatrix_apply]
  have hs1 : ∑ x : HatIdx1 s ρ, M (hatPermL s ρ p) (hatPermR s ρ (.inl x)) *
      hatG Ξ Ξc D ρ (.inl x) (.inl q) = M (hatPermL s ρ p) ⟨q.blk.1, q.sub, q.rep⟩ := by
    rw [Finset.sum_eq_single q]
    · simp [hatG_apply]
    · intro x _ hxq
      simp [hatG_apply, hxq]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hs2 : ∑ x : HatIdx2 s ρ, M (hatPermL s ρ p) (hatPermR s ρ (.inr (.inl x))) *
      hatG Ξ Ξc D ρ (.inr (.inl x)) (.inl q) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by simp [hatG_apply]
  have hs3 : ∑ x : HatIdx3Bot s ρ,
      M (hatPermL s ρ p) (hatPermR s ρ (.inr (.inr (.inr x)))) *
        hatG Ξ Ξc D ρ (.inr (.inr (.inr x))) (.inl q) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by simp [hatG_apply]
  have hs3t : ∑ x : TailSuccTopIdx s ρ,
      M (hatPermL s ρ p) (hatPermR s ρ (.inr (.inr (.inl x)))) *
        hatG Ξ Ξc D ρ (.inr (.inr (.inl x))) (.inl q) =
      if q.sub.1 = 0 then
        ∑ i : { i : Fin k // ρ < i }, ∑ u : Fin (s i.1),
          M (hatPermL s ρ p) ⟨i.1, 0, u⟩ * jordanG Ξ Ξc D ρ q.blk.1 ⟨i, u⟩ q.rep
      else 0 := by
    by_cases hq0 : q.sub.1 = 0
    · simp only [hq0, ↓reduceIte, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      simp [hatG_apply, hq0]
    · simp only [hq0, ↓reduceIte]
      exact Finset.sum_eq_zero fun x _ ↦ by simp [hatG_apply, hq0]
  simp only [hs1, hs2, hs3, hs3t, zero_add, add_zero]

/-- Entrywise expansion of `M.submatrix (hatPermL s ρ) (hatPermR s ρ) * hatG Ξ Ξc D ρ` on block
column `.inr (.inl q)` (`HatIdx2 s ρ`). -/
theorem submatrix_mul_hatG_inr_inl (M : Matrix (JordanIdx s) (JordanIdx s) ℂ)
    (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ) (ρ : Fin k)
    (p : HatIdx s ρ) (q : HatIdx2 s ρ) :
    (M.submatrix (hatPermL s ρ) (hatPermR s ρ) * hatG Ξ Ξc D ρ) p (.inr (.inl q)) =
      M (hatPermL s ρ p) ⟨ρ, q.sub, q.rep⟩ +
        if q.sub.1 = 0 then
          ∑ i : { i : Fin k // ρ < i }, ∑ u : Fin (s i.1),
            M (hatPermL s ρ p) ⟨i.1, 0, u⟩ * jordanG Ξ Ξc D ρ ρ ⟨i, u⟩ q.rep
        else 0 := by
  rw [Matrix.mul_apply, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_sum_type]
  simp_rw [Matrix.submatrix_apply]
  have hs1 : ∑ x : HatIdx1 s ρ, M (hatPermL s ρ p) (hatPermR s ρ (.inl x)) *
      hatG Ξ Ξc D ρ (.inl x) (.inr (.inl q)) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by simp [hatG_apply]
  have hs2 : ∑ x : HatIdx2 s ρ, M (hatPermL s ρ p) (hatPermR s ρ (.inr (.inl x))) *
      hatG Ξ Ξc D ρ (.inr (.inl x)) (.inr (.inl q)) = M (hatPermL s ρ p) ⟨ρ, q.sub, q.rep⟩ := by
    rw [Finset.sum_eq_single q]
    · simp [hatG_apply]
    · intro x _ hxq
      simp [hatG_apply, hxq]
    · intro hm; exact absurd (Finset.mem_univ _) hm
  have hs3 : ∑ x : HatIdx3Bot s ρ,
      M (hatPermL s ρ p) (hatPermR s ρ (.inr (.inr (.inr x)))) *
        hatG Ξ Ξc D ρ (.inr (.inr (.inr x))) (.inr (.inl q)) = 0 :=
    Finset.sum_eq_zero fun x _ ↦ by simp [hatG_apply]
  have hs3t : ∑ x : TailSuccTopIdx s ρ,
      M (hatPermL s ρ p) (hatPermR s ρ (.inr (.inr (.inl x)))) *
        hatG Ξ Ξc D ρ (.inr (.inr (.inl x))) (.inr (.inl q)) =
      if q.sub.1 = 0 then
        ∑ i : { i : Fin k // ρ < i }, ∑ u : Fin (s i.1),
          M (hatPermL s ρ p) ⟨i.1, 0, u⟩ * jordanG Ξ Ξc D ρ ρ ⟨i, u⟩ q.rep
      else 0 := by
    by_cases hq0 : q.sub.1 = 0
    · simp only [hq0, ↓reduceIte, Fintype.sum_sigma]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_
      simp [hatG_apply, hq0]
    · simp only [hq0, ↓reduceIte]
      exact Finset.sum_eq_zero fun x _ ↦ by simp [hatG_apply, hq0]
  rw [hs1, hs2, hs3, hs3t, zero_add, add_zero]

/-- Entrywise expansion of `M.submatrix (hatPermL s ρ) (hatPermR s ρ) * hatG Ξ Ξc D ρ` on block
column `.inr (.inr q)` (`HatIdx3 s ρ`). -/
theorem submatrix_mul_hatG_inr_inr (M : Matrix (JordanIdx s) (JordanIdx s) ℂ)
    (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ) (D : Matrix n n ℂ) (ρ : Fin k)
    (p : HatIdx s ρ) (q : HatIdx3 s ρ) :
    (M.submatrix (hatPermL s ρ) (hatPermR s ρ) * hatG Ξ Ξc D ρ) p (.inr (.inr q)) =
      M (hatPermL s ρ p) (hatPermR s ρ (.inr (.inr q))) := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (.inr (.inr q))]
  · simp [hatG_apply]
  · intro x _ hxq
    have hG0 : hatG Ξ Ξc D ρ x (.inr (.inr q)) = 0 := by
      rcases x with x | x | x | x <;> rcases q with q | q <;> simp [hatG_apply, hxq]
    rw [hG0, mul_zero]
  · intro hm; exact absurd (Finset.mem_univ _) hm

end HatGMul

/-! ### 2. Exact affine decomposition of `\wh U(z)` -/

section HatUPencil

variable {n mc : Type*} [Fintype n] [DecidableEq n] [Fintype mc] [DecidableEq mc]
  {k : ℕ} {s : Fin k → ℕ}

/-- Constant `(3,3)` block `U_{33}` of `\wh U(0)`. -/
def hatU33 {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) : Matrix (HatIdx3 s ρ) (HatIdx3 s ρ) ℂ :=
  Matrix.of fun p q ↦ match p, q with
  | .inl ⟨i, u⟩, .inr ⟨j, m, v⟩ =>
      if i.1 = j.1 ∧ m.1 + 1 = i.1.1 ∧ (u : ℕ) = (v : ℕ) then 1 else 0
  | .inr ⟨i, l, u⟩, .inr ⟨j, m, v⟩ =>
      if i.1 = j.1 ∧ i.1.1 - ρ.1 ≤ l.1 ∧ l.1 = m.1 + 1 ∧ (u : ℕ) = (v : ℕ) then 1 else 0
  | _, _ => 0

/-- Definitional unfolding of `hatU33`. -/
theorem hatU33_def {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) :
    hatU33 s ρ = Matrix.of fun p q ↦ match p, q with
    | .inl ⟨i, u⟩, .inr ⟨j, m, v⟩ =>
        if i.1 = j.1 ∧ m.1 + 1 = i.1.1 ∧ (u : ℕ) = (v : ℕ) then 1 else 0
    | .inr ⟨i, l, u⟩, .inr ⟨j, m, v⟩ =>
        if i.1 = j.1 ∧ i.1.1 - ρ.1 ≤ l.1 ∧ l.1 = m.1 + 1 ∧ (u : ℕ) = (v : ℕ) then 1 else 0
    | _, _ => 0 := by rfl

/-- Entrywise formula for `hatU33`. -/
@[simp, grind =]
theorem hatU33_apply {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) (p q : HatIdx3 s ρ) :
    hatU33 s ρ p q = match p, q with
    | .inl ⟨i, u⟩, .inr ⟨j, m, v⟩ =>
        if i.1 = j.1 ∧ m.1 + 1 = i.1.1 ∧ (u : ℕ) = (v : ℕ) then 1 else 0
    | .inr ⟨i, l, u⟩, .inr ⟨j, m, v⟩ =>
        if i.1 = j.1 ∧ i.1.1 - ρ.1 ≤ l.1 ∧ l.1 = m.1 + 1 ∧ (u : ℕ) = (v : ℕ) then 1 else 0
    | _, _ => 0 := by rfl

/-- First-order `\wh U` coefficient block `\wh E^U_{31}` (`lines 955-966`). -/
noncomputable def hatEU31 (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) : Matrix (HatIdx3 s ρ) (HatIdx1 s ρ) ℂ :=
  Matrix.of fun p q ↦ match p with
  | .inl _ => 0
  | .inr ⟨i, l, u⟩ =>
      if l.1 = 0 ∧ q.sub.1 = 0 then jordanG Ξ Ξc D ρ q.blk.1 ⟨i, u⟩ q.rep else 0

/-- Definitional unfolding of `hatEU31`. -/
theorem hatEU31_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) :
    hatEU31 Ξ Ξc D ρ = Matrix.of fun p q ↦ match p with
    | .inl _ => 0
    | .inr ⟨i, l, u⟩ =>
        if l.1 = 0 ∧ q.sub.1 = 0 then jordanG Ξ Ξc D ρ q.blk.1 ⟨i, u⟩ q.rep else 0 := by rfl

/-- Entrywise formula for `hatEU31`. -/
@[simp, grind =]
theorem hatEU31_apply (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (p : HatIdx3 s ρ) (q : HatIdx1 s ρ) :
    hatEU31 Ξ Ξc D ρ p q = match p with
    | .inl _ => 0
    | .inr ⟨i, l, u⟩ =>
        if l.1 = 0 ∧ q.sub.1 = 0 then jordanG Ξ Ξc D ρ q.blk.1 ⟨i, u⟩ q.rep else 0 := by rfl

/-- First-order `\wh U` coefficient block `\wh E^U_{32}` (`lines 968-976`). -/
noncomputable def hatEU32 (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) : Matrix (HatIdx3 s ρ) (HatIdx2 s ρ) ℂ :=
  Matrix.of fun p q ↦ match p with
  | .inl _ => 0
  | .inr ⟨i, l, u⟩ =>
      if l.1 = 0 ∧ q.sub.1 = 0 then jordanG Ξ Ξc D ρ ρ ⟨i, u⟩ q.rep else 0

/-- Definitional unfolding of `hatEU32`. -/
theorem hatEU32_def (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) :
    hatEU32 Ξ Ξc D ρ = Matrix.of fun p q ↦ match p with
    | .inl _ => 0
    | .inr ⟨i, l, u⟩ =>
        if l.1 = 0 ∧ q.sub.1 = 0 then jordanG Ξ Ξc D ρ ρ ⟨i, u⟩ q.rep else 0 := by rfl

/-- Entrywise formula for `hatEU32`. -/
@[simp, grind =]
theorem hatEU32_apply (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (p : HatIdx3 s ρ) (q : HatIdx2 s ρ) :
    hatEU32 Ξ Ξc D ρ p q = match p with
    | .inl _ => 0
    | .inr ⟨i, l, u⟩ =>
        if l.1 = 0 ∧ q.sub.1 = 0 then jordanG Ξ Ξc D ρ ρ ⟨i, u⟩ q.rep else 0 := by rfl

/-- First-order `\wh U` coefficient block `\wh E^U_{33}` (`lines 977-989`). -/
def hatEU33 {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) : Matrix (HatIdx3 s ρ) (HatIdx3 s ρ) ℂ :=
  Matrix.of fun p q ↦ match p, q with
  | .inr ⟨i, l, u⟩, .inl ⟨j, v⟩ =>
      if i.1 = j.1 ∧ l.1 = 0 ∧ (u : ℕ) = (v : ℕ) then 1 else 0
  | .inr ⟨i, l, u⟩, .inr ⟨j, m, v⟩ =>
      if i.1 = j.1 ∧ l.1 < i.1.1 - ρ.1 ∧ l.1 = m.1 + 1 ∧ (u : ℕ) = (v : ℕ) then 1 else 0
  | _, _ => 0

/-- Definitional unfolding of `hatEU33`. -/
theorem hatEU33_def {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) :
    hatEU33 s ρ = Matrix.of fun p q ↦ match p, q with
    | .inr ⟨i, l, u⟩, .inl ⟨j, v⟩ =>
        if i.1 = j.1 ∧ l.1 = 0 ∧ (u : ℕ) = (v : ℕ) then 1 else 0
    | .inr ⟨i, l, u⟩, .inr ⟨j, m, v⟩ =>
        if i.1 = j.1 ∧ l.1 < i.1.1 - ρ.1 ∧ l.1 = m.1 + 1 ∧ (u : ℕ) = (v : ℕ) then 1 else 0
    | _, _ => 0 := by rfl

/-- Entrywise formula for `hatEU33`. -/
@[simp, grind =]
theorem hatEU33_apply {k : ℕ} (s : Fin k → ℕ) (ρ : Fin k) (p q : HatIdx3 s ρ) :
    hatEU33 s ρ p q = match p, q with
    | .inr ⟨i, l, u⟩, .inl ⟨j, v⟩ =>
        if i.1 = j.1 ∧ l.1 = 0 ∧ (u : ℕ) = (v : ℕ) then 1 else 0
    | .inr ⟨i, l, u⟩, .inr ⟨j, m, v⟩ =>
        if i.1 = j.1 ∧ l.1 < i.1.1 - ρ.1 ∧ l.1 = m.1 + 1 ∧ (u : ℕ) = (v : ℕ) then 1 else 0
    | _, _ => 0 := by rfl

/-- Block `(1,1)` of `hatPencilU` equals `1` for every `z : ℂ`. -/
theorem hatBlock11_hatPencilU (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (z : ℂ) :
    hatBlock11 (hatPencilU Ξ Ξc D ρ z) = 1 := by
  ext p q
  rw [hatBlock11_apply, hatPencilU_def, submatrix_mul_hatG_inl, hatPermL_apply_inl]
  have hsum0 : (if q.sub.1 = 0 then ∑ i : { i : Fin k // ρ < i }, ∑ u : Fin (s i.1),
      scaledU s ρ z ⟨p.blk.1, p.sub, p.rep⟩ ⟨i.1, 0, u⟩ *
        jordanG Ξ Ξc D ρ q.blk.1 ⟨i, u⟩ q.rep else 0) = 0 := by
    split_ifs
    · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
      have hne : (⟨p.blk.1, p.sub, p.rep⟩ : JordanIdx s) ≠ ⟨i.1, 0, u⟩ := fun h ↦
        (p.blk.2.trans i.2).ne (congrArg Sigma.fst h)
      simp [scaledU_apply, hne]
    · rfl
  rw [hsum0, add_zero, scaledU_apply, Matrix.one_apply]
  have hj_lt : ¬ p.sub.1 < p.blk.1.1 - ρ.1 := by
    have : p.blk.1.1 < ρ.1 := p.blk.2
    omega
  by_cases hpq : p = q
  · subst hpq
    simp [hj_lt]
  · have hne : (⟨p.blk.1, p.sub, p.rep⟩ : JordanIdx s) ≠ ⟨q.blk.1, q.sub, q.rep⟩ := fun h ↦
      hpq (by
        rcases p with ⟨⟨jp, hjp⟩, lp, up⟩; rcases q with ⟨⟨jq, hjq⟩, lq, uq⟩
        have h1 : jp = jq := congrArg Sigma.fst h
        subst h1
        have h2 := eq_of_heq (Sigma.ext_iff.mp h).2
        have h3 := congrArg Prod.fst h2
        have h4 := congrArg Prod.snd h2
        cases h3; cases h4; rfl)
    simp [hpq, hne]

/-- Block `(1,2)` of `hatPencilU` equals `0` for every `z : ℂ`. -/
theorem hatBlock12_hatPencilU (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (z : ℂ) :
    hatBlock12 (hatPencilU Ξ Ξc D ρ z) = 0 := by
  ext p q
  rw [hatBlock12_apply, hatPencilU_def, submatrix_mul_hatG_inr_inl, hatPermL_apply_inl,
    Matrix.zero_apply]
  have h1 : scaledU s ρ z ⟨p.blk.1, p.sub, p.rep⟩ ⟨ρ, q.sub, q.rep⟩ = 0 := by
    rw [scaledU_apply]
    have hne : (⟨p.blk.1, p.sub, p.rep⟩ : JordanIdx s) ≠ ⟨ρ, q.sub, q.rep⟩ := fun h ↦
      p.blk.2.ne (congrArg Sigma.fst h)
    simp [hne]
  have h2 : (if q.sub.1 = 0 then ∑ i : { i : Fin k // ρ < i }, ∑ u : Fin (s i.1),
      scaledU s ρ z ⟨p.blk.1, p.sub, p.rep⟩ ⟨i.1, 0, u⟩ *
        jordanG Ξ Ξc D ρ ρ ⟨i, u⟩ q.rep else 0) = 0 := by
    split_ifs
    · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
      have hne : (⟨p.blk.1, p.sub, p.rep⟩ : JordanIdx s) ≠ ⟨i.1, 0, u⟩ := fun h ↦
        (p.blk.2.trans i.2).ne (congrArg Sigma.fst h)
      simp [scaledU_apply, hne]
    · rfl
  rw [h1, h2, add_zero]

/-- Block `(1,3)` of `hatPencilU` equals `0` for every `z : ℂ`. -/
theorem hatBlock13_hatPencilU (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (z : ℂ) :
    hatBlock13 (hatPencilU Ξ Ξc D ρ z) = 0 := by
  ext p q
  rw [hatBlock13_apply, hatPencilU_def, submatrix_mul_hatG_inr_inr, Matrix.zero_apply,
    hatPermL_apply_inl]
  rcases q with ⟨⟨jq, hjq⟩, uq⟩ | ⟨⟨jq, hjq⟩, mq, uq⟩
  · simp only [hatPermR_apply_inr_inr_inl, scaledU_apply]
    have hne : (⟨p.blk.1, p.sub, p.rep⟩ : JordanIdx s) ≠ ⟨jq, 0, uq⟩ := fun h ↦
      (p.blk.2.trans hjq).ne (congrArg Sigma.fst h)
    simp [hne]
  · simp only [hatPermR_apply_inr_inr_inr, scaledU_apply]
    have hne : (⟨p.blk.1, p.sub, p.rep⟩ : JordanIdx s) ≠ ⟨jq, mq.succ, uq⟩ := fun h ↦
      (p.blk.2.trans hjq).ne (congrArg Sigma.fst h)
    simp [hne]

/-- Block `(2,1)` of `hatPencilU` equals `0` for every `z : ℂ`. -/
theorem hatBlock21_hatPencilU (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (z : ℂ) :
    hatBlock21 (hatPencilU Ξ Ξc D ρ z) = 0 := by
  ext p q
  rw [hatBlock21_apply, hatPencilU_def, submatrix_mul_hatG_inl, hatPermL_apply_inr_inl,
    Matrix.zero_apply]
  have h1 : scaledU s ρ z ⟨ρ, p.sub, p.rep⟩ ⟨q.blk.1, q.sub, q.rep⟩ = 0 := by
    rw [scaledU_apply]
    have hne : (⟨ρ, p.sub, p.rep⟩ : JordanIdx s) ≠ ⟨q.blk.1, q.sub, q.rep⟩ := fun h ↦
      q.blk.2.ne' (congrArg Sigma.fst h)
    simp [hne]
  have h2 : (if q.sub.1 = 0 then ∑ i : { i : Fin k // ρ < i }, ∑ u : Fin (s i.1),
      scaledU s ρ z ⟨ρ, p.sub, p.rep⟩ ⟨i.1, 0, u⟩ *
        jordanG Ξ Ξc D ρ q.blk.1 ⟨i, u⟩ q.rep else 0) = 0 := by
    split_ifs
    · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
      have hne : (⟨ρ, p.sub, p.rep⟩ : JordanIdx s) ≠ ⟨i.1, 0, u⟩ := fun h ↦
        i.2.ne (congrArg Sigma.fst h)
      simp [scaledU_apply, hne]
    · rfl
  rw [h1, h2, add_zero]

/-- Block `(2,2)` of `hatPencilU` equals `1` for every `z : ℂ`. -/
theorem hatBlock22_hatPencilU (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (z : ℂ) :
    hatBlock22 (hatPencilU Ξ Ξc D ρ z) = 1 := by
  ext p q
  rw [hatBlock22_apply, hatPencilU_def, submatrix_mul_hatG_inr_inl, hatPermL_apply_inr_inl,
    Matrix.one_apply]
  have hsum0 : (if q.sub.1 = 0 then ∑ i : { i : Fin k // ρ < i }, ∑ u : Fin (s i.1),
      scaledU s ρ z ⟨ρ, p.sub, p.rep⟩ ⟨i.1, 0, u⟩ *
        jordanG Ξ Ξc D ρ ρ ⟨i, u⟩ q.rep else 0) = 0 := by
    split_ifs
    · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
      have hne : (⟨ρ, p.sub, p.rep⟩ : JordanIdx s) ≠ ⟨i.1, 0, u⟩ := fun h ↦
        i.2.ne (congrArg Sigma.fst h)
      simp [scaledU_apply, hne]
    · rfl
  rw [hsum0, add_zero, scaledU_apply]
  by_cases hpq : p = q
  · subst hpq; simp
  · have hne : (⟨ρ, p.sub, p.rep⟩ : JordanIdx s) ≠ ⟨ρ, q.sub, q.rep⟩ := fun h ↦ hpq (by
      have h2 := eq_of_heq (Sigma.ext_iff.mp h).2
      exact HatIdx2.ext (congrArg Prod.fst h2) (congrArg Prod.snd h2))
    simp [hpq, hne]

/-- Block `(2,3)` of `hatPencilU` equals `0` for every `z : ℂ`. -/
theorem hatBlock23_hatPencilU (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (z : ℂ) :
    hatBlock23 (hatPencilU Ξ Ξc D ρ z) = 0 := by
  ext ⟨lp, up⟩ q
  rw [hatBlock23_apply, hatPencilU_def, submatrix_mul_hatG_inr_inr, Matrix.zero_apply,
    hatPermL_apply_inr_inl]
  rcases q with ⟨⟨jq, hjq⟩, uq⟩ | ⟨⟨jq, hjq⟩, mq, uq⟩
  · simp only [hatPermR_apply_inr_inr_inl, scaledU_apply]
    have hne : (⟨ρ, lp, up⟩ : JordanIdx s) ≠ ⟨jq, 0, uq⟩ := fun h ↦
      hjq.ne (congrArg Sigma.fst h)
    simp [hne]
  · simp only [hatPermR_apply_inr_inr_inr, scaledU_apply]
    have hne : (⟨ρ, lp, up⟩ : JordanIdx s) ≠ ⟨jq, mq.succ, uq⟩ := fun h ↦
      hjq.ne (congrArg Sigma.fst h)
    simp [hne]

private lemma scaledU_hatPermL_inr_inr_eq_zero_of_le (ρ : Fin k) (z : ℂ) (p : HatIdx3 s ρ)
    {j : Fin k} (hj : j ≤ ρ) (m : Fin (j.1 + 1)) (v : Fin (s j)) :
    scaledU s ρ z (hatPermL s ρ (.inr (.inr p))) ⟨j, m, v⟩ = 0 := by
  rw [scaledU_apply]
  have hne : hatPermL s ρ (.inr (.inr p)) ≠ ⟨j, m, v⟩ := by
    rcases p with ⟨⟨ip, hip⟩, up⟩ | ⟨⟨ip, hip⟩, lp, up⟩ <;> intro h
    · exact absurd (congrArg Sigma.fst h) (ne_of_gt (lt_of_le_of_lt hj hip))
    · exact absurd (congrArg Sigma.fst h) (ne_of_gt (lt_of_le_of_lt hj hip))
  simp [hne]

private lemma scaledU_hatPermL_sum_tail (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (z : ℂ) (p : HatIdx3 s ρ) (j : Fin k) (v : Fin (s j)) :
    ∑ i : { i : Fin k // ρ < i }, ∑ u : Fin (s i.1),
      scaledU s ρ z (hatPermL s ρ (.inr (.inr p))) ⟨i.1, 0, u⟩ *
        jordanG Ξ Ξc D ρ j ⟨i, u⟩ v =
      match p with
      | .inl _ => 0
      | .inr ⟨ip, lp, up⟩ =>
          if lp.1 = 0 then z * jordanG Ξ Ξc D ρ j ⟨ip, up⟩ v else 0 := by
  rcases p with ⟨⟨ip, hip⟩, up⟩ | ⟨⟨ip, hip⟩, lp, up⟩
  · refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
    simp only [hatPermL_apply_inr_inr_inl, scaledU_apply]
    have hne : (⟨ip, Fin.last ip.1, up⟩ : JordanIdx s) ≠ ⟨i.1, 0, u⟩ := by
      intro h
      have h1 : ip = i.1 := congrArg Sigma.fst h
      subst h1
      have h2 := congrArg Fin.val (congrArg Prod.fst (eq_of_heq (Sigma.ext_iff.mp h).2))
      simp only [Fin.val_last, Fin.val_zero] at h2
      have : ρ.1 < i.1.1 := hip
      omega
    simp [hne]
  · by_cases hl0 : lp.1 = 0
    · simp only [hl0, ↓reduceIte]
      rw [Finset.sum_eq_single ⟨ip, hip⟩]
      · rw [Finset.sum_eq_single up]
        · have hlz : (⟨ip, Fin.castSucc lp, up⟩ : JordanIdx s) = ⟨ip, 0, up⟩ :=
            Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext (by simp [hl0])) rfl))
          have h0lt : (0 : ℕ) < ip.1 - ρ.1 := by have : ρ.1 < ip.1 := hip; omega
          simp only [hatPermL_apply_inr_inr_inr, scaledU_apply, hlz, ↓reduceIte, Fin.val_zero]
          simp [h0lt]
        · intro u _ hne
          have hneq : (⟨ip, Fin.castSucc lp, up⟩ : JordanIdx s) ≠ ⟨ip, 0, u⟩ := fun h ↦ by
            apply hne
            exact (congrArg Prod.snd (eq_of_heq (Sigma.ext_iff.mp h).2)).symm
          simp [scaledU_apply, hneq]
        · intro hm; exact absurd (Finset.mem_univ _) hm
      · intro i _ hne
        refine Finset.sum_eq_zero fun u _ ↦ ?_
        have hneq : (⟨ip, Fin.castSucc lp, up⟩ : JordanIdx s) ≠ ⟨i.1, 0, u⟩ := fun h ↦
          hne (Subtype.ext (congrArg Sigma.fst h)).symm
        simp [scaledU_apply, hneq]
      · intro hm; exact absurd (Finset.mem_univ _) hm
    · simp only [hl0, ↓reduceIte]
      refine Finset.sum_eq_zero fun i _ ↦ Finset.sum_eq_zero fun u _ ↦ ?_
      have hneq : (⟨ip, Fin.castSucc lp, up⟩ : JordanIdx s) ≠ ⟨i.1, 0, u⟩ := fun h ↦ by
        have h1 : ip = i.1 := congrArg Sigma.fst h
        subst h1
        have h2 := congrArg Fin.val (congrArg Prod.fst (eq_of_heq (Sigma.ext_iff.mp h).2))
        simp only [Fin.val_castSucc, Fin.val_zero] at h2
        exact hl0 h2
      simp [scaledU_apply, hneq]

/-- Block `(3,1)` of `hatPencilU` equals `z • hatEU31 Ξ Ξc D ρ` for every `z : ℂ`. -/
theorem hatBlock31_hatPencilU (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (z : ℂ) :
    hatBlock31 (hatPencilU Ξ Ξc D ρ z) = z • hatEU31 Ξ Ξc D ρ := by
  ext p q
  rw [hatBlock31_apply, hatPencilU_def, submatrix_mul_hatG_inl,
    scaledU_hatPermL_inr_inr_eq_zero_of_le ρ z p q.blk.2.le, zero_add,
    Matrix.smul_apply, hatEU31_apply, smul_eq_mul]
  split_ifs with hq0
  · rw [scaledU_hatPermL_sum_tail]
    rcases p with p | ⟨ip, lp, up⟩
    · simp
    · simp [hq0, mul_ite, mul_zero]
  · rcases p with p | ⟨ip, lp, up⟩ <;> simp [hq0]

/-- Block `(3,2)` of `hatPencilU` equals `z • hatEU32 Ξ Ξc D ρ` for every `z : ℂ`. -/
theorem hatBlock32_hatPencilU (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (z : ℂ) :
    hatBlock32 (hatPencilU Ξ Ξc D ρ z) = z • hatEU32 Ξ Ξc D ρ := by
  ext p q
  rw [hatBlock32_apply, hatPencilU_def, submatrix_mul_hatG_inr_inl,
    scaledU_hatPermL_inr_inr_eq_zero_of_le ρ z p le_rfl, zero_add,
    Matrix.smul_apply, hatEU32_apply, smul_eq_mul]
  split_ifs with hq0
  · rw [scaledU_hatPermL_sum_tail]
    rcases p with p | ⟨ip, lp, up⟩
    · simp
    · simp [hq0, mul_ite, mul_zero]
  · rcases p with p | ⟨ip, lp, up⟩ <;> simp [hq0]

/-- Block `(3,3)` of `hatPencilU` equals `hatU33 s ρ + z • hatEU33 s ρ` for every `z : ℂ`. -/
theorem hatBlock33_hatPencilU (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) (z : ℂ) :
    hatBlock33 (hatPencilU Ξ Ξc D ρ z) = hatU33 s ρ + z • hatEU33 s ρ := by
  ext p q
  rw [hatBlock33_apply, hatPencilU_def, submatrix_mul_hatG_inr_inr, Matrix.add_apply,
    Matrix.smul_apply, hatU33_apply, hatEU33_apply, smul_eq_mul]
  rcases p with ⟨⟨ip, hip⟩, up⟩ | ⟨⟨ip, hip⟩, lp, up⟩ <;>
    rcases q with ⟨⟨jq, hjq⟩, uq⟩ | ⟨⟨jq, hjq⟩, mq, uq⟩
  · have hne : (⟨ip, Fin.last ip.1, up⟩ : JordanIdx s) ≠ ⟨jq, 0, uq⟩ := fun h ↦ by
      have h1 : ip = jq := congrArg Sigma.fst h
      subst h1
      have h2 := congrArg Fin.val (congrArg Prod.fst (eq_of_heq (Sigma.ext_iff.mp h).2))
      simp only [Fin.val_last, Fin.val_zero] at h2
      have : ρ.1 < ip.1 := hip
      omega
    simp [scaledU_apply, hne]
  · simp only [hatPermL_apply_inr_inr_inl, hatPermR_apply_inr_inr_inr, scaledU_apply,
      add_zero, mul_zero]
    by_cases hcond : ip = jq ∧ mq.1 + 1 = ip.1 ∧ (up : ℕ) = (uq : ℕ)
    · have heq : (⟨ip, Fin.last ip.1, up⟩ : JordanIdx s) = ⟨jq, mq.succ, uq⟩ := by
        obtain ⟨rfl, hm, hu⟩ := hcond
        exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext (by simp [hm])) (Fin.ext hu)))
      obtain ⟨rfl, hm, hu⟩ := hcond
      have hnlt : ¬ (Fin.last ip.1 : Fin (ip.1 + 1)).1 < ip.1 - ρ.1 := by
        simp only [Fin.val_last]; omega
      simp only [heq, ↓reduceIte, hnlt, hm, hu, and_self]
    · have hne : (⟨ip, Fin.last ip.1, up⟩ : JordanIdx s) ≠ ⟨jq, mq.succ, uq⟩ := fun h ↦
        hcond ⟨congrArg Sigma.fst h, by
          have h1 : ip = jq := congrArg Sigma.fst h
          subst h1
          have h2 := eq_of_heq (Sigma.ext_iff.mp h).2
          have hm := congrArg Fin.val (congrArg Prod.fst h2)
          simp only [Fin.val_last, Fin.val_succ] at hm
          exact hm.symm, by
          have h1 : ip = jq := congrArg Sigma.fst h
          subst h1
          exact congrArg Fin.val (congrArg Prod.snd (eq_of_heq (Sigma.ext_iff.mp h).2))⟩
      simp only [hne, ↓reduceIte, hcond]
  · simp only [hatPermL_apply_inr_inr_inr, hatPermR_apply_inr_inr_inl, scaledU_apply, zero_add]
    by_cases hcond : ip = jq ∧ lp.1 = 0 ∧ (up : ℕ) = (uq : ℕ)
    · have heq : (⟨ip, Fin.castSucc lp, up⟩ : JordanIdx s) = ⟨jq, 0, uq⟩ := by
        obtain ⟨rfl, hl, hu⟩ := hcond
        exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext (by simp [hl])) (Fin.ext hu)))
      obtain ⟨rfl, hl, hu⟩ := hcond
      have hlt : (Fin.castSucc lp : Fin (ip.1 + 1)).1 < ip.1 - ρ.1 := by
        simp only [Fin.val_castSucc, hl]; have : ρ.1 < ip.1 := hip; omega
      simp only [heq, ↓reduceIte, hlt, hl, hu, and_self, mul_one]
    · have hne : (⟨ip, Fin.castSucc lp, up⟩ : JordanIdx s) ≠ ⟨jq, 0, uq⟩ := fun h ↦
        hcond ⟨congrArg Sigma.fst h, by
          have h1 : ip = jq := congrArg Sigma.fst h
          subst h1
          exact congrArg Fin.val (congrArg Prod.fst (eq_of_heq (Sigma.ext_iff.mp h).2)), by
          have h1 : ip = jq := congrArg Sigma.fst h
          subst h1
          exact congrArg Fin.val (congrArg Prod.snd (eq_of_heq (Sigma.ext_iff.mp h).2))⟩
      simp only [hne, ↓reduceIte, hcond, mul_zero]
  · simp only [hatPermL_apply_inr_inr_inr, hatPermR_apply_inr_inr_inr, scaledU_apply]
    by_cases hcond : ip = jq ∧ lp.1 = mq.1 + 1 ∧ (up : ℕ) = (uq : ℕ)
    · have heq : (⟨ip, Fin.castSucc lp, up⟩ : JordanIdx s) = ⟨jq, mq.succ, uq⟩ := by
        obtain ⟨rfl, hl, hu⟩ := hcond
        exact Sigma.ext rfl (heq_of_eq (Prod.ext (Fin.ext (by simp [hl])) (Fin.ext hu)))
      obtain ⟨rfl, hl, hu⟩ := hcond
      simp only [heq, ↓reduceIte, Fin.val_castSucc, hl, hu, and_self, and_true, true_and]
      have hle_iff : ip.1 ≤ mq.1 + 1 + ρ.1 ↔ ¬ (mq.1 + 1 < ip.1 - ρ.1) := by omega
      by_cases hlt : mq.1 + 1 < ip.1 - ρ.1
      · simp [hlt, hle_iff]
      · simp [hlt, hle_iff]
    · have hne : (⟨ip, Fin.castSucc lp, up⟩ : JordanIdx s) ≠ ⟨jq, mq.succ, uq⟩ := fun h ↦
        hcond ⟨congrArg Sigma.fst h, by
          have h1 : ip = jq := congrArg Sigma.fst h
          subst h1
          have hm := congrArg Fin.val (congrArg Prod.fst (eq_of_heq (Sigma.ext_iff.mp h).2))
          simpa using hm, by
          have h1 : ip = jq := congrArg Sigma.fst h
          subst h1
          exact congrArg Fin.val (congrArg Prod.snd (eq_of_heq (Sigma.ext_iff.mp h).2))⟩
      have h1 : ¬ (ip = jq ∧ ip.1 - ρ.1 ≤ lp.1 ∧ lp.1 = mq.1 + 1 ∧ (up : ℕ) = (uq : ℕ)) :=
        fun h ↦ hcond ⟨h.1, h.2.2⟩
      have h2 : ¬ (ip = jq ∧ lp.1 < ip.1 - ρ.1 ∧ lp.1 = mq.1 + 1 ∧ (up : ℕ) = (uq : ℕ)) :=
        fun h ↦ hcond ⟨h.1, h.2.2⟩
      simp only [hne, ↓reduceIte, h1, h2, zero_add, mul_zero]

private noncomputable def matrixProdCLE (l m : Type*) : Matrix l m ℂ ≃L[ℂ] (l × m → ℂ) where
  toLinearEquiv :=
    { toFun := fun M p ↦ M p.1 p.2, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
      invFun := fun f ↦ Matrix.of fun i j ↦ f (i, j), left_inv := fun _ ↦ rfl,
      right_inv := fun _ ↦ rfl }
  continuous_toFun := continuous_pi fun p ↦ continuous_id.matrix_elem p.1 p.2
  continuous_invFun := continuous_matrix fun i j ↦ continuous_apply (i, j)

/-- Entrywise `HasDerivAt` lifts to `HasDerivAt` for `Matrix l m ℂ` without `Fintype`. -/
theorem hasDerivAt_matrix_of_entrywise {l m : Type*}
    {A : ℂ → Matrix l m ℂ} {A' : Matrix l m ℂ} {z : ℂ}
    (h : ∀ i j, HasDerivAt (fun t ↦ A t i j) (A' i j) z) : HasDerivAt A A' z := by
  let e := matrixProdCLE l m
  simp only [HasDerivAt, HasDerivAtFilter, hasFDerivAtFilter_iff_isLittleOTVS,
    ContinuousLinearMap.toSpanSingleton_apply] at h ⊢
  have hpi : (fun p : ℂ × ℂ ↦ (e (A p.1 - A p.2 - (p.1 - p.2) • A') : l × m → ℂ))
      =o[ℂ; 𝓝 z ×ˢ pure z] fun p ↦ p.1 - p.2 := by
    rw [show (fun p : ℂ × ℂ ↦ (e (A p.1 - A p.2 - (p.1 - p.2) • A') : l × m → ℂ)) =
      fun p q ↦ A p.1 q.1 q.2 - A p.2 q.1 q.2 - (p.1 - p.2) * A' q.1 q.2 from by ext p q; rfl]
    exact Asymptotics.IsLittleOTVS.pi fun q ↦ h q.1 q.2
  have h2 := e.symm.toContinuousLinearMap.isBigOTVS_fun_comp.trans_isLittleOTVS hpi
  rw [show (fun p : ℂ × ℂ ↦ e.symm.toContinuousLinearMap
      (e (A p.1 - A p.2 - (p.1 - p.2) • A'))) =
      fun p : ℂ × ℂ ↦ A p.1 - A p.2 - (p.1 - p.2) • A' from
    funext fun p ↦ e.symm_apply_apply _] at h2
  exact h2

/-- Extracts `deriv A z = A'` from `HasDerivAt A A' z` on `Matrix l m ℂ`. -/
theorem matrix_deriv_of_hasDerivAt {l m : Type*} {A : ℂ → Matrix l m ℂ}
    {A' : Matrix l m ℂ} {z : ℂ} (h : HasDerivAt A A' z) : deriv A z = A' := by
  rw [deriv, h.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]

private lemma deriv_const_add_smul_zero {l m : Type*} (B A : Matrix l m ℂ) :
    deriv (fun z : ℂ ↦ B + z • A) 0 = A := by
  refine matrix_deriv_of_hasDerivAt (hasDerivAt_matrix_of_entrywise fun i j ↦ ?_)
  simpa using (HasDerivAt.mul_const (hasDerivAt_id (0 : ℂ)) (A i j)).const_add (B i j)

/-- Zero evaluation of `hatBlock31 (hatPencilU ...)`. -/
@[simp]
theorem hatBlock31_hatPencilU_zero (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) :
    hatBlock31 (hatPencilU Ξ Ξc D ρ 0) = 0 := by
  rw [hatBlock31_hatPencilU, zero_smul]

/-- Exact `z = 0` derivative of `hatBlock31 (hatPencilU ...)`. -/
@[simp]
theorem deriv_hatBlock31_hatPencilU_zero (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) :
    deriv (fun z ↦ hatBlock31 (hatPencilU Ξ Ξc D ρ z)) 0 = hatEU31 Ξ Ξc D ρ := by
  simp_rw [hatBlock31_hatPencilU]
  simpa using deriv_const_add_smul_zero 0 (hatEU31 Ξ Ξc D ρ)

/-- Zero evaluation of `hatBlock32 (hatPencilU ...)`. -/
@[simp]
theorem hatBlock32_hatPencilU_zero (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) :
    hatBlock32 (hatPencilU Ξ Ξc D ρ 0) = 0 := by
  rw [hatBlock32_hatPencilU, zero_smul]

/-- Exact `z = 0` derivative of `hatBlock32 (hatPencilU ...)`. -/
@[simp]
theorem deriv_hatBlock32_hatPencilU_zero (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) :
    deriv (fun z ↦ hatBlock32 (hatPencilU Ξ Ξc D ρ z)) 0 = hatEU32 Ξ Ξc D ρ := by
  simp_rw [hatBlock32_hatPencilU]
  simpa using deriv_const_add_smul_zero 0 (hatEU32 Ξ Ξc D ρ)

/-- Zero evaluation of `hatBlock33 (hatPencilU ...)`. -/
@[simp]
theorem hatBlock33_hatPencilU_zero (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) :
    hatBlock33 (hatPencilU Ξ Ξc D ρ 0) = hatU33 s ρ := by
  rw [hatBlock33_hatPencilU, zero_smul, add_zero]

/-- Exact `z = 0` derivative of `hatBlock33 (hatPencilU ...)`. -/
@[simp]
theorem deriv_hatBlock33_hatPencilU_zero (Ξ : Matrix n (JordanIdx s) ℂ) (Ξc : Matrix n mc ℂ)
    (D : Matrix n n ℂ) (ρ : Fin k) :
    deriv (fun z ↦ hatBlock33 (hatPencilU Ξ Ξc D ρ z)) 0 = hatEU33 s ρ := by
  simp_rw [hatBlock33_hatPencilU]
  exact deriv_const_add_smul_zero (hatU33 s ρ) (hatEU33 s ρ)

end HatUPencil

end Papers.arxiv_2311_12219
