module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Danchev, Esther García, Miguel Gómez
   Lozano, "Decompositions of endomorphisms into a sum of roots of the unity and nilpotent
   endomorphisms of fixed nilpotence", arXiv:2301.06106, https://arxiv.org/abs/2301.06106, DOI:
   https://doi.org/10.1016/j.laa.2023.07.005. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_06106.Defs

import Papers.arxiv_2301_06106.SquareZeroAPI

/-!
# Descending Similarity Lemmas for `matT` and `matT'`

This module proves the two descending similarity lemmas that reduce the parameter `s` by `3`
while increasing `r` by `3`, alternating between the families `matT` and `matT'`:
`matT n s r` is similar to `matT' n (s - 3) (r + 3)` and `matT' n s r` is similar to
`matT n (s - 3) (r + 3)` over any ring `R` whenever `3 ≤ s`, `2 * (s + 1) ≤ n`, and
`1 + 2 * s + r < n`. All results rely only on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_06106.conjMatP`, `conjMatPInv`: the explicit four-factor elementary
  conjugator $P = P_{n-s+3,n-s+3-v}(1) P_{n-s+2,n-s+2-v} P_{n-s+1-v,n-s+1}(1) Q_{n-s+2-v,n-s+2}$
  and its explicit inverse.
* `Papers.arxiv_2301_06106.conjMatP_mulVec_single`, `matT_mul_conjMatP`,
  `conjMatP_conj_matT`, `isSimilar_matT_matT'_sub_three`: basis action of `conjMatP`, intertwining
  identity, four-step conjugation identity $T_4 = T'_{s-3,r+3}$, and similarity of `matT n s r` to
  `matT' n (s - 3) (r + 3)`.
* `Papers.arxiv_2301_06106.conjMatP'`, `conjMatP'Inv`: the explicit four-factor elementary
  conjugator
  $P' = P_{n-s+3,n-s+3-v}(-1) P_{n-s+2,n-s+2-v} P_{n-s+1-v,n-s+1}(-1) Q_{n-s+3-v,n-s+1}$
  and its explicit inverse.
* `Papers.arxiv_2301_06106.conjMatP'_mulVec_single`, `matT'_mul_conjMatP'`,
  `conjMatP'_conj_matT'`, `isSimilar_matT'_matT_sub_three`: basis action of `conjMatP'`,
  intertwining identity, four-step conjugation identity $T'_4 = T_{s-3,r+3}$, and similarity of
  `matT' n s r` to `matT n (s - 3) (r + 3)`.

## Source correspondence

* Section 3, Lemma 3.5 (`\label{fromTtoT'}`, `main.tex:373-455`): `conjMatP`, `conjMatPInv`,
  `conjMatP_mulVec_single`, `matT_mul_conjMatP`, `conjMatP_conj_matT`,
  `isSimilar_matT_matT'_sub_three`.
* Section 3, Lemma 3.6 (`\label{fromT'toT}`, `main.tex:459-469`): `conjMatP'`, `conjMatP'Inv`,
  `conjMatP'_mulVec_single`, `matT'_mul_conjMatP'`, `conjMatP'_conj_matT'`,
  `isSimilar_matT'_matT_sub_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_06106

open scoped Matrix

section ConjugatorHelpers

private lemma fourFactor_inv_mul {n : ℕ} {R : Type*} [Ring R]
    {a₃ b₃ a₂ b₂ b₁ a₁ : Fin n} (h3 : a₃ ≠ b₃) (h1 : b₁ ≠ a₁) (t : R) (lo hi : ℕ) :
    (signDiag (n := n) (R := R) lo hi * elemAdd b₁ a₁ (-t) * elemSwap a₂ b₂ *
        elemAdd a₃ b₃ (-t)) *
      (elemAdd a₃ b₃ t * elemSwap a₂ b₂ * elemAdd b₁ a₁ t * signDiag lo hi) = 1 := by
  have h13 : (elemAdd a₃ b₃ (-t) : Matrix (Fin n) (Fin n) R) * elemAdd a₃ b₃ t = 1 := by
    simpa using elemAdd_mul_neg h3 (-t)
  have h11 : (elemAdd b₁ a₁ (-t) : Matrix (Fin n) (Fin n) R) * elemAdd b₁ a₁ t = 1 := by
    simpa using elemAdd_mul_neg h1 (-t)
  calc
    (signDiag lo hi * elemAdd b₁ a₁ (-t) * elemSwap a₂ b₂ * elemAdd a₃ b₃ (-t)) *
        (elemAdd a₃ b₃ t * elemSwap a₂ b₂ * elemAdd b₁ a₁ t * signDiag lo hi)
        = signDiag lo hi * elemAdd b₁ a₁ (-t) * elemSwap a₂ b₂ *
            (elemAdd a₃ b₃ (-t) * elemAdd a₃ b₃ t) *
            elemSwap a₂ b₂ * elemAdd b₁ a₁ t * signDiag lo hi := by simp only [mul_assoc]
    _ = signDiag lo hi * elemAdd b₁ a₁ (-t) * (elemSwap a₂ b₂ * elemSwap a₂ b₂) *
          elemAdd b₁ a₁ t * signDiag lo hi := by rw [h13, mul_one]; simp only [mul_assoc]
    _ = signDiag lo hi * (elemAdd b₁ a₁ (-t) * elemAdd b₁ a₁ t) * signDiag lo hi := by
          rw [elemSwap_mul_self, mul_one]; simp only [mul_assoc]
    _ = signDiag lo hi * signDiag lo hi := by rw [h11, mul_one]
    _ = 1 := signDiag_mul_self lo hi

private lemma fourFactor_mul_inv {n : ℕ} {R : Type*} [Ring R]
    {a₃ b₃ a₂ b₂ b₁ a₁ : Fin n} (h3 : a₃ ≠ b₃) (h1 : b₁ ≠ a₁) (t : R) (lo hi : ℕ) :
    (elemAdd a₃ b₃ t * elemSwap a₂ b₂ * elemAdd b₁ a₁ t * signDiag (n := n) (R := R) lo hi) *
      (signDiag lo hi * elemAdd b₁ a₁ (-t) * elemSwap a₂ b₂ * elemAdd a₃ b₃ (-t)) = 1 := by
  calc
    (elemAdd a₃ b₃ t * elemSwap a₂ b₂ * elemAdd b₁ a₁ t * signDiag lo hi) *
        (signDiag lo hi * elemAdd b₁ a₁ (-t) * elemSwap a₂ b₂ * elemAdd a₃ b₃ (-t))
        = elemAdd a₃ b₃ t * elemSwap a₂ b₂ * elemAdd b₁ a₁ t *
            (signDiag lo hi * signDiag lo hi) *
            elemAdd b₁ a₁ (-t) * elemSwap a₂ b₂ * elemAdd a₃ b₃ (-t) := by simp only [mul_assoc]
    _ = elemAdd a₃ b₃ t * elemSwap a₂ b₂ * (elemAdd b₁ a₁ t * elemAdd b₁ a₁ (-t)) *
          elemSwap a₂ b₂ * elemAdd a₃ b₃ (-t) := by
          rw [signDiag_mul_self, mul_one]; simp only [mul_assoc]
    _ = elemAdd a₃ b₃ t * (elemSwap a₂ b₂ * elemSwap a₂ b₂) * elemAdd a₃ b₃ (-t) := by
          rw [elemAdd_mul_neg h1 t, mul_one]; simp only [mul_assoc]
    _ = elemAdd a₃ b₃ t * elemAdd a₃ b₃ (-t) := by rw [elemSwap_mul_self, mul_one]
    _ = 1 := elemAdd_mul_neg h3 t

private lemma matT_zero_mulVec_single {n r : ℕ} {R : Type*} [Ring R] (hn : 1 ≤ n) (j : Fin n) :
    matT (R := R) n 0 r *ᵥ Pi.single j 1 =
      if h : j.1 + 1 < n then Pi.single ⟨j.1 + 1, h⟩ 1 else Pi.single ⟨0, by omega⟩ 1 := by
  rw [matT_zero, Matrix.add_mulVec, singleJordanAndZeros_mulVec_single, eOne_mulVec_single]
  by_cases hj : j.1 + 1 < n
  · rw [dite_eq_left hj, dite_eq_left (by omega), dite_eq_right (by omega), add_zero]
  · rw [dite_eq_right hj, dite_eq_right (by omega), dite_eq_left (by omega), zero_add]

private lemma matT'_sub_three_shift {n s r : ℕ} {R : Type*} [Ring R] (hs : 3 ≤ s)
    (hns : 2 * (s + 1) ≤ n) (hnr : 1 + 2 * s + r < n) {j : Fin n}
    (hj : j.1 + 1 ≤ n - 2 * s - r + 2 ∨ (n - s - r ≤ j.1 + 1 ∧ j.1 + 1 ≤ n - s + 2)) :
    matT' (R := R) n (s - 3) (r + 3) *ᵥ Pi.single j 1 = Pi.single ⟨j.1 + 1, by omega⟩ 1 := by
  by_cases hs3 : s = 3
  · subst hs3
    rw [show (3 - 3 : ℕ) = 0 by rfl, matT'_zero, ← matT_zero n (r + 3),
      matT_zero_mulVec_single (by omega), dite_eq_left (by omega)]
  · rcases hj with hj | hj
    · exact matT'_mulVec_single_of_le_first (by omega) (by omega) (by omega) (by omega)
    · exact matT'_mulVec_single_of_mem_gap (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma matT'_sub_three_last {n s r : ℕ} {R : Type*} [Ring R] (hs : 3 ≤ s)
    (hns : 2 * (s + 1) ≤ n) (hnr : 1 + 2 * s + r < n) {j : Fin n} (hj : j.1 + 1 = n) :
    matT' (R := R) n (s - 3) (r + 3) *ᵥ Pi.single j 1 = Pi.single ⟨0, by omega⟩ 1 := by
  by_cases hs3 : s = 3
  · subst hs3
    rw [show (3 - 3 : ℕ) = 0 by rfl, matT'_zero, ← matT_zero n (r + 3),
      matT_zero_mulVec_single (by omega), dite_eq_right (by omega)]
  · exact matT'_mulVec_single_last (by omega) (by omega) (by omega) hj

private lemma matT_sub_three_shift {n s r : ℕ} {R : Type*} [Ring R] (hs : 3 ≤ s)
    (hns : 2 * (s + 1) ≤ n) (hnr : 1 + 2 * s + r < n) {j : Fin n}
    (hj : j.1 + 1 ≤ n - 2 * s - r + 2 ∨ (n - s - r ≤ j.1 + 1 ∧ j.1 + 1 ≤ n - s + 2)) :
    matT (R := R) n (s - 3) (r + 3) *ᵥ Pi.single j 1 = Pi.single ⟨j.1 + 1, by omega⟩ 1 := by
  by_cases hs3 : s = 3
  · subst hs3
    rw [show (3 - 3 : ℕ) = 0 by rfl, matT_zero_mulVec_single (by omega), dite_eq_left (by omega)]
  · rcases hj with hj | hj
    · exact matT_mulVec_single_of_le_first (by omega) (by omega) (by omega) (by omega)
    · exact matT_mulVec_single_of_mem_gap (by omega) (by omega) (by omega) (by omega) (by omega)

private lemma matT_sub_three_last {n s r : ℕ} {R : Type*} [Ring R] (hs : 3 ≤ s)
    (hns : 2 * (s + 1) ≤ n) (hnr : 1 + 2 * s + r < n) {j : Fin n} (hj : j.1 + 1 = n) :
    matT (R := R) n (s - 3) (r + 3) *ᵥ Pi.single j 1 = Pi.single ⟨0, by omega⟩ 1 := by
  by_cases hs3 : s = 3
  · subst hs3
    rw [show (3 - 3 : ℕ) = 0 by rfl, matT_zero_mulVec_single (by omega), dite_eq_right (by omega)]
  · exact matT_mulVec_single_last (by omega) (by omega) (by omega) hj

private lemma fin_eq_single_eq {n : ℕ} {R : Type*} [Zero R] {x y : Fin n} (h : x.1 = y.1)
    (a : R) : (Pi.single x a : Fin n → R) = Pi.single y a :=
  congrArg (Pi.single · a) (Fin.ext h)

end ConjugatorHelpers

section FromTToTPrime

variable {R : Type*} [Ring R]

/-- Four-factor elementary conjugator transforming `matT n s r` into `matT' n (s - 3) (r + 3)`. -/
def conjMatP (n s r : ℕ) (hs : 3 ≤ s) (hnr : 1 + 2 * s + r < n) : Matrix (Fin n) (Fin n) R :=
  elemAdd ⟨n - s + 2, by omega⟩ ⟨n - 2 * s - r + 1, by omega⟩ 1 *
    elemSwap ⟨n - s + 1, by omega⟩ ⟨n - 2 * s - r, by omega⟩ *
    elemAdd ⟨n - 2 * s - r - 1, by omega⟩ ⟨n - s, by omega⟩ 1 *
    signDiag (n - 2 * s - r + 1) (n - s + 2)

/-- Explicit inverse of `conjMatP`. -/
def conjMatPInv (n s r : ℕ) (hs : 3 ≤ s) (hnr : 1 + 2 * s + r < n) :
    Matrix (Fin n) (Fin n) R :=
  signDiag (n - 2 * s - r + 1) (n - s + 2) *
    elemAdd ⟨n - 2 * s - r - 1, by omega⟩ ⟨n - s, by omega⟩ (-1) *
    elemSwap ⟨n - s + 1, by omega⟩ ⟨n - 2 * s - r, by omega⟩ *
    elemAdd ⟨n - s + 2, by omega⟩ ⟨n - 2 * s - r + 1, by omega⟩ (-1)

/-- Definitional expansion of `conjMatP`. -/
theorem conjMatP_def (n s r : ℕ) (hs : 3 ≤ s) (hnr : 1 + 2 * s + r < n) :
    conjMatP (R := R) n s r hs hnr =
      elemAdd ⟨n - s + 2, by omega⟩ ⟨n - 2 * s - r + 1, by omega⟩ 1 *
        elemSwap ⟨n - s + 1, by omega⟩ ⟨n - 2 * s - r, by omega⟩ *
        elemAdd ⟨n - 2 * s - r - 1, by omega⟩ ⟨n - s, by omega⟩ 1 *
        signDiag (n - 2 * s - r + 1) (n - s + 2) := by
  rfl

/-- Definitional expansion of `conjMatPInv`. -/
theorem conjMatPInv_def (n s r : ℕ) (hs : 3 ≤ s) (hnr : 1 + 2 * s + r < n) :
    conjMatPInv (R := R) n s r hs hnr =
      signDiag (n - 2 * s - r + 1) (n - s + 2) *
        elemAdd ⟨n - 2 * s - r - 1, by omega⟩ ⟨n - s, by omega⟩ (-1) *
        elemSwap ⟨n - s + 1, by omega⟩ ⟨n - 2 * s - r, by omega⟩ *
        elemAdd ⟨n - s + 2, by omega⟩ ⟨n - 2 * s - r + 1, by omega⟩ (-1) := by
  rfl

/-- `conjMatPInv * conjMatP = 1`. -/
@[simp]
theorem conjMatPInv_mul_conjMatP (n s r : ℕ) (hs : 3 ≤ s) (hnr : 1 + 2 * s + r < n) :
    conjMatPInv (R := R) n s r hs hnr * conjMatP n s r hs hnr = 1 :=
  fourFactor_inv_mul (Fin.ne_of_val_ne (by dsimp; omega))
    (Fin.ne_of_val_ne (by dsimp; omega)) 1 _ _

/-- `conjMatP * conjMatPInv = 1`. -/
@[simp]
theorem conjMatP_mul_conjMatPInv (n s r : ℕ) (hs : 3 ≤ s) (hnr : 1 + 2 * s + r < n) :
    conjMatP (R := R) n s r hs hnr * conjMatPInv n s r hs hnr = 1 :=
  fourFactor_mul_inv (Fin.ne_of_val_ne (by dsimp; omega))
    (Fin.ne_of_val_ne (by dsimp; omega)) 1 _ _

/-- `conjMatP` is invertible over any ring. -/
theorem isUnit_conjMatP (n s r : ℕ) (hs : 3 ≤ s) (hnr : 1 + 2 * s + r < n) :
    IsUnit (conjMatP (R := R) n s r hs hnr) :=
  ⟨⟨conjMatP n s r hs hnr, conjMatPInv n s r hs hnr,
    conjMatP_mul_conjMatPInv n s r hs hnr, conjMatPInv_mul_conjMatP n s r hs hnr⟩, rfl⟩

/-- Explicit action of `conjMatP` on every standard basis vector `Pi.single j 1`. -/
theorem conjMatP_mulVec_single {n s r : ℕ} (hs : 3 ≤ s) (hnr : 1 + 2 * s + r < n) (j : Fin n) :
    conjMatP (R := R) n s r hs hnr *ᵥ Pi.single j 1 =
      if h1 : j.1 + 1 = n - 2 * s - r + 1 then
        -Pi.single ⟨n - s + 1, by omega⟩ 1
      else if h2 : j.1 + 1 = n - 2 * s - r + 2 then
        -Pi.single ⟨n - 2 * s - r + 1, by omega⟩ 1 - Pi.single ⟨n - s + 2, by omega⟩ 1
      else if h3 : j.1 + 1 = n - s + 1 then
        -Pi.single ⟨n - s, by omega⟩ 1 - Pi.single ⟨n - 2 * s - r - 1, by omega⟩ 1
      else if h4 : j.1 + 1 = n - s + 2 then
        -Pi.single ⟨n - 2 * s - r, by omega⟩ 1
      else if h5 : n - 2 * s - r + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ n - s + 2 then
        -Pi.single j 1
      else
        Pi.single j 1 := by
  rw [conjMatP_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    signDiag_mulVec_single]
  by_cases h1 : j.1 + 1 = n - 2 * s - r + 1
  · rw [dite_eq_left h1, ite_eq_left (by omega)]
    have hj : j = ⟨n - 2 * s - r, by omega⟩ := Fin.ext (by dsimp; omega)
    conv_lhs => rw [hj]
    rw [Matrix.mulVec_neg, elemAdd_mulVec_single, ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)),
      add_zero, Matrix.mulVec_neg, elemSwap_mulVec_single, Equiv.swap_apply_right,
      Matrix.mulVec_neg, elemAdd_mulVec_single, ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)),
      add_zero]
  · rw [dite_eq_right h1]
    by_cases h2 : j.1 + 1 = n - 2 * s - r + 2
    · rw [dite_eq_left h2, ite_eq_left (by omega)]
      have hj : j = ⟨n - 2 * s - r + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      conv_lhs => rw [hj]
      rw [Matrix.mulVec_neg, elemAdd_mulVec_single,
        ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)), add_zero,
        Matrix.mulVec_neg, elemSwap_mulVec_single,
        Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
          (Fin.ne_of_val_ne (by dsimp; omega)),
        Matrix.mulVec_neg, elemAdd_mulVec_single, ite_eq_left rfl, neg_add, ← sub_eq_add_neg]
    · rw [dite_eq_right h2]
      by_cases h3 : j.1 + 1 = n - s + 1
      · rw [dite_eq_left h3, ite_eq_left (by omega)]
        have hj : j = ⟨n - s, by omega⟩ := Fin.ext (by dsimp; omega)
        conv_lhs => rw [hj]
        rw [Matrix.mulVec_neg, elemAdd_mulVec_single, ite_eq_left rfl,
          Matrix.mulVec_neg, Matrix.mulVec_add, elemSwap_mulVec_single, elemSwap_mulVec_single,
          Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
            (Fin.ne_of_val_ne (by dsimp; omega)),
          Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
            (Fin.ne_of_val_ne (by dsimp; omega)),
          Matrix.mulVec_neg, Matrix.mulVec_add, elemAdd_mulVec_single, elemAdd_mulVec_single,
          ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)),
          ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)), add_zero, add_zero,
          neg_add, ← sub_eq_add_neg]
      · rw [dite_eq_right h3]
        by_cases h4 : j.1 + 1 = n - s + 2
        · rw [dite_eq_left h4, ite_eq_left (by omega)]
          have hj : j = ⟨n - s + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          conv_lhs => rw [hj]
          rw [Matrix.mulVec_neg, elemAdd_mulVec_single,
            ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)), add_zero,
            Matrix.mulVec_neg, elemSwap_mulVec_single, Equiv.swap_apply_left,
            Matrix.mulVec_neg, elemAdd_mulVec_single,
            ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)), add_zero]
        · rw [dite_eq_right h4]
          have hne_a1 : j ≠ ⟨n - s, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          have hne_a2 : j ≠ ⟨n - s + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          have hne_b2 : j ≠ ⟨n - 2 * s - r, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          have hne_b3 : j ≠ ⟨n - 2 * s - r + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          by_cases h5 : n - 2 * s - r + 1 ≤ j.1 + 1 ∧ j.1 + 1 ≤ n - s + 2
          · rw [dite_eq_left h5, ite_eq_left h5]
            simp only [Matrix.mulVec_neg, elemAdd_mulVec_single, elemSwap_mulVec_single,
              ite_eq_right hne_a1, add_zero, Equiv.swap_apply_of_ne_of_ne hne_a2 hne_b2,
              ite_eq_right hne_b3]
          · rw [dite_eq_right h5, ite_eq_right h5]
            simp only [elemAdd_mulVec_single, elemSwap_mulVec_single, ite_eq_right hne_a1,
              add_zero, Equiv.swap_apply_of_ne_of_ne hne_a2 hne_b2, ite_eq_right hne_b3]

private lemma conjMatP_b2 {n s r : ℕ} (hs : 3 ≤ s) (hnr : 1 + 2 * s + r < n) {j : Fin n}
    (hj : j.1 + 1 = n - 2 * s - r + 1) :
    conjMatP (R := R) n s r hs hnr *ᵥ Pi.single j 1 = -Pi.single ⟨n - s + 1, by omega⟩ 1 := by
  rw [conjMatP_mulVec_single, dite_eq_left hj]

private lemma conjMatP_b3 {n s r : ℕ} (hs : 3 ≤ s) (hnr : 1 + 2 * s + r < n) {j : Fin n}
    (hj : j.1 + 1 = n - 2 * s - r + 2) :
    conjMatP (R := R) n s r hs hnr *ᵥ Pi.single j 1 =
      -Pi.single ⟨n - 2 * s - r + 1, by omega⟩ 1 - Pi.single ⟨n - s + 2, by omega⟩ 1 := by
  rw [conjMatP_mulVec_single, dite_eq_right (by omega), dite_eq_left hj]

private lemma conjMatP_a1 {n s r : ℕ} (hs : 3 ≤ s) (hnr : 1 + 2 * s + r < n) {j : Fin n}
    (hj : j.1 + 1 = n - s + 1) :
    conjMatP (R := R) n s r hs hnr *ᵥ Pi.single j 1 =
      -Pi.single ⟨n - s, by omega⟩ 1 - Pi.single ⟨n - 2 * s - r - 1, by omega⟩ 1 := by
  rw [conjMatP_mulVec_single, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hj]

private lemma conjMatP_a2 {n s r : ℕ} (hs : 3 ≤ s) (hnr : 1 + 2 * s + r < n) {j : Fin n}
    (hj : j.1 + 1 = n - s + 2) :
    conjMatP (R := R) n s r hs hnr *ᵥ Pi.single j 1 =
      -Pi.single ⟨n - 2 * s - r, by omega⟩ 1 := by
  rw [conjMatP_mulVec_single, dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_left hj]

private lemma conjMatP_neg {n s r : ℕ} (hs : 3 ≤ s) (hnr : 1 + 2 * s + r < n) {j : Fin n}
    (hlo : n - 2 * s - r + 3 ≤ j.1 + 1) (hhi : j.1 + 1 ≤ n - s) :
    conjMatP (R := R) n s r hs hnr *ᵥ Pi.single j 1 = -Pi.single j 1 := by
  rw [conjMatP_mulVec_single, dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]

private lemma conjMatP_pos {n s r : ℕ} (hs : 3 ≤ s) (hnr : 1 + 2 * s + r < n) {j : Fin n}
    (hj : j.1 + 1 ≤ n - 2 * s - r ∨ n - s + 3 ≤ j.1 + 1) :
    conjMatP (R := R) n s r hs hnr *ᵥ Pi.single j 1 = Pi.single j 1 := by
  rw [conjMatP_mulVec_single, dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]

/-- Intertwining identity `matT n s r * conjMatP = conjMatP * matT' n (s - 3) (r + 3)`. -/
theorem matT_mul_conjMatP {n s r : ℕ} (hs : 3 ≤ s) (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) :
    matT (R := R) n s r * conjMatP n s r hs hnr =
      conjMatP n s r hs hnr * matT' n (s - 3) (r + 3) := by
  have hs1 : 1 ≤ s := by omega
  rw [matrix_eq_iff_mulVec_single]
  intro j
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  by_cases h1 : j.1 + 1 ≤ n - 2 * s - r - 1
  · rw [matT'_sub_three_shift hs hns hnr (Or.inl (by omega)),
      conjMatP_pos hs hnr (Or.inl (by omega)), conjMatP_pos hs hnr (Or.inl (by dsimp; omega)),
      matT_mulVec_single_of_le_first hs1 hns hnr h1]
  · by_cases h2 : j.1 + 1 = n - 2 * s - r
    · rw [matT'_sub_three_shift hs hns hnr (Or.inl (by omega)),
        conjMatP_pos hs hnr (Or.inl (by omega)), conjMatP_b2 hs hnr (by dsimp; omega),
        matT_mulVec_single_of_mem_first hs1 hns hnr (by omega) (by omega)]
      congr 1; exact fin_eq_single_eq (by dsimp; omega) 1
    · by_cases h3 : j.1 + 1 = n - 2 * s - r + 1
      · rw [matT'_sub_three_shift hs hns hnr (Or.inl (by omega)),
          conjMatP_b2 hs hnr h3, conjMatP_b3 hs hnr (by dsimp; omega), Matrix.mulVec_neg,
          matT_mulVec_single_of_mem_second hs1 hns hnr (by dsimp; omega) (by dsimp; omega)]
        rw [fin_eq_single_eq (x := ⟨n - s + 1 + 1, by omega⟩) (y := ⟨n - s + 2, by omega⟩) rfl,
          fin_eq_single_eq (x := ⟨n - s + 1 - s - r, by omega⟩)
            (y := ⟨n - 2 * s - r + 1, by omega⟩) (by dsimp; omega)]
        abel
      · by_cases h4 : j.1 + 1 = n - 2 * s - r + 2
        · rw [matT'_sub_three_shift hs hns hnr (Or.inl (by omega)),
            conjMatP_b3 hs hnr h4, conjMatP_neg hs hnr (by dsimp; omega) (by dsimp; omega),
            Matrix.mulVec_sub, Matrix.mulVec_neg]
          by_cases hs3 : s = 3
          · rw [matT_mulVec_single_mid hs1 hns hnr (by dsimp; omega),
              matT_mulVec_single_last hs1 hns hnr (by dsimp; omega),
              fin_eq_single_eq (x := ⟨n - 2 * s - r + 1 + 1, by omega⟩)
                (y := ⟨j.1 + 1, by omega⟩) (by dsimp; omega)]
            abel
          · rw [matT_mulVec_single_of_mem_first hs1 hns hnr (by dsimp; omega) (by dsimp; omega),
              matT_mulVec_single_of_mem_second hs1 hns hnr (by dsimp; omega) (by dsimp; omega),
              fin_eq_single_eq (x := ⟨n - 2 * s - r + 1 + 1 + s + r + 1, by omega⟩)
                (y := ⟨n - s + 2 + 1, by omega⟩) (by dsimp; omega),
              fin_eq_single_eq (x := ⟨n - s + 2 - s - r, by omega⟩)
                (y := ⟨j.1 + 1, by omega⟩) (by dsimp; omega)]
            abel
        · by_cases h5 : j.1 + 1 ≤ n - s - r - 2
          · rw [matT'_mulVec_single_of_mem_first (by omega) (by omega) (by omega)
                (by omega) (by omega),
              conjMatP_neg hs hnr (by omega) (by omega),
              conjMatP_pos hs hnr (Or.inr (by dsimp; omega)), Matrix.mulVec_neg,
              matT_mulVec_single_of_mem_first hs1 hns hnr (by omega) h5, neg_neg]
            exact fin_eq_single_eq (by dsimp; omega) 1
          · by_cases h6 : j.1 + 1 = n - s - r - 1
            · rw [matT'_mulVec_single_mid (by omega) (by omega) (by omega) (by omega),
                conjMatP_neg hs hnr (by omega) (by omega), Matrix.mulVec_add,
                conjMatP_neg hs hnr (by dsimp; omega) (by dsimp; omega),
                conjMatP_pos hs hnr (Or.inl (by dsimp; omega)), Matrix.mulVec_neg,
                matT_mulVec_single_mid hs1 hns hnr h6]
              abel
            · by_cases h7 : j.1 + 1 ≤ n - s - 1
              · rw [matT'_sub_three_shift hs hns hnr (Or.inr ⟨by omega, by omega⟩),
                  conjMatP_neg hs hnr (by omega) (by omega),
                  conjMatP_neg hs hnr (by dsimp; omega) (by dsimp; omega), Matrix.mulVec_neg,
                  matT_mulVec_single_of_mem_gap hs1 hns hnr (by omega) h7]
              · by_cases h8 : j.1 + 1 = n - s
                · rw [matT'_sub_three_shift hs hns hnr (Or.inr ⟨by omega, by omega⟩),
                    conjMatP_neg hs hnr (by omega) (by omega),
                    conjMatP_a1 hs hnr (by dsimp; omega), Matrix.mulVec_neg,
                    matT_mulVec_single_of_mem_second hs1 hns hnr (by omega) (by omega),
                    fin_eq_single_eq (x := ⟨j.1 + 1, by omega⟩) (y := ⟨n - s, by omega⟩)
                      (by dsimp; omega),
                    fin_eq_single_eq (x := ⟨j.1 - s - r, by omega⟩)
                      (y := ⟨n - 2 * s - r - 1, by omega⟩) (by dsimp; omega)]
                  abel
                · by_cases h9 : j.1 + 1 = n - s + 1
                  · rw [matT'_sub_three_shift hs hns hnr (Or.inr ⟨by omega, by omega⟩),
                      conjMatP_a1 hs hnr h9, conjMatP_a2 hs hnr (by dsimp; omega),
                      Matrix.mulVec_sub, Matrix.mulVec_neg,
                      matT_mulVec_single_of_mem_second hs1 hns hnr
                        (by dsimp; omega) (by dsimp; omega),
                      matT_mulVec_single_of_mem_first hs1 hns hnr
                        (by dsimp; omega) (by dsimp; omega),
                      fin_eq_single_eq (x := ⟨n - s + 1, by omega⟩)
                        (y := ⟨n - 2 * s - r - 1 + 1 + s + r + 1, by omega⟩) (by dsimp; omega),
                      fin_eq_single_eq (x := ⟨n - s - s - r, by omega⟩)
                        (y := ⟨n - 2 * s - r, by omega⟩) (by dsimp; omega)]
                    abel
                  · by_cases h10 : j.1 + 1 = n - s + 2
                    · rw [matT'_sub_three_shift hs hns hnr (Or.inr ⟨by omega, by omega⟩),
                        conjMatP_a2 hs hnr h10, conjMatP_pos hs hnr (Or.inr (by dsimp; omega)),
                        Matrix.mulVec_neg,
                        matT_mulVec_single_of_mem_first hs1 hns hnr
                          (by dsimp; omega) (by dsimp; omega), neg_neg]
                      exact fin_eq_single_eq (by dsimp; omega) 1
                    · by_cases h11 : j.1 + 1 ≤ n - 1
                      · rw [matT'_mulVec_single_of_mem_second (by omega) (by omega) (by omega)
                            (by omega) h11,
                          conjMatP_pos hs hnr (Or.inr (by omega)), Matrix.mulVec_sub,
                          conjMatP_pos hs hnr (Or.inr (by dsimp; omega)),
                          conjMatP_neg hs hnr (by dsimp; omega) (by dsimp; omega),
                          matT_mulVec_single_of_mem_second hs1 hns hnr (by omega) h11,
                          sub_neg_eq_add,
                          fin_eq_single_eq (x := ⟨j.1 - s - r, by omega⟩)
                            (y := ⟨j.1 - (s - 3) - (r + 3), by omega⟩) (by dsimp; omega)]
                      · rw [matT'_sub_three_last hs hns hnr (by omega),
                          conjMatP_pos hs hnr (Or.inr (by omega)),
                          conjMatP_pos hs hnr (Or.inl (by dsimp; omega)),
                          matT_mulVec_single_last hs1 hns hnr (by omega)]

/-- Four-step conjugation identity
`conjMatPInv * matT n s r * conjMatP = matT' n (s - 3) (r + 3)`. -/
theorem conjMatP_conj_matT {n s r : ℕ} (hs : 3 ≤ s) (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) :
    conjMatPInv (R := R) n s r hs hnr * matT n s r * conjMatP n s r hs hnr =
      matT' n (s - 3) (r + 3) := by
  calc
    conjMatPInv n s r hs hnr * matT n s r * conjMatP n s r hs hnr
        = conjMatPInv n s r hs hnr * (matT n s r * conjMatP n s r hs hnr) := mul_assoc _ _ _
    _ = (conjMatPInv n s r hs hnr * conjMatP n s r hs hnr) * matT' n (s - 3) (r + 3) := by
          rw [matT_mul_conjMatP hs hns hnr, mul_assoc]
    _ = matT' n (s - 3) (r + 3) := by rw [conjMatPInv_mul_conjMatP, one_mul]

/-- Over any ring, `matT n s r` is similar to `matT' n (s - 3) (r + 3)` whenever `3 ≤ s`,
`2 * (s + 1) ≤ n`, and `1 + 2 * s + r < n`. -/
theorem isSimilar_matT_matT'_sub_three {n s r : ℕ} (hs : 3 ≤ s) (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) :
    Matrix.IsSimilar (matT (R := R) n s r) (matT' (R := R) n (s - 3) (r + 3)) :=
  ⟨⟨conjMatPInv n s r hs hnr, conjMatP n s r hs hnr,
      conjMatPInv_mul_conjMatP n s r hs hnr, conjMatP_mul_conjMatPInv n s r hs hnr⟩,
    conjMatP_conj_matT hs hns hnr⟩

end FromTToTPrime

section FromTPrimeToT

variable {R : Type*} [Ring R]

/-- Four-factor elementary conjugator transforming `matT' n s r` into `matT n (s - 3) (r + 3)`. -/
def conjMatP' (n s r : ℕ) (hs : 3 ≤ s) (hnr : 1 + 2 * s + r < n) : Matrix (Fin n) (Fin n) R :=
  elemAdd ⟨n - s + 2, by omega⟩ ⟨n - 2 * s - r + 1, by omega⟩ (-1) *
    elemSwap ⟨n - s + 1, by omega⟩ ⟨n - 2 * s - r, by omega⟩ *
    elemAdd ⟨n - 2 * s - r - 1, by omega⟩ ⟨n - s, by omega⟩ (-1) *
    signDiag (n - 2 * s - r + 2) (n - s + 1)

/-- Explicit inverse of `conjMatP'`. -/
def conjMatP'Inv (n s r : ℕ) (hs : 3 ≤ s) (hnr : 1 + 2 * s + r < n) :
    Matrix (Fin n) (Fin n) R :=
  signDiag (n - 2 * s - r + 2) (n - s + 1) *
    elemAdd ⟨n - 2 * s - r - 1, by omega⟩ ⟨n - s, by omega⟩ 1 *
    elemSwap ⟨n - s + 1, by omega⟩ ⟨n - 2 * s - r, by omega⟩ *
    elemAdd ⟨n - s + 2, by omega⟩ ⟨n - 2 * s - r + 1, by omega⟩ 1

/-- Definitional expansion of `conjMatP'`. -/
theorem conjMatP'_def (n s r : ℕ) (hs : 3 ≤ s) (hnr : 1 + 2 * s + r < n) :
    conjMatP' (R := R) n s r hs hnr =
      elemAdd ⟨n - s + 2, by omega⟩ ⟨n - 2 * s - r + 1, by omega⟩ (-1) *
        elemSwap ⟨n - s + 1, by omega⟩ ⟨n - 2 * s - r, by omega⟩ *
        elemAdd ⟨n - 2 * s - r - 1, by omega⟩ ⟨n - s, by omega⟩ (-1) *
        signDiag (n - 2 * s - r + 2) (n - s + 1) := by
  rfl

/-- Definitional expansion of `conjMatP'Inv`. -/
theorem conjMatP'Inv_def (n s r : ℕ) (hs : 3 ≤ s) (hnr : 1 + 2 * s + r < n) :
    conjMatP'Inv (R := R) n s r hs hnr =
      signDiag (n - 2 * s - r + 2) (n - s + 1) *
        elemAdd ⟨n - 2 * s - r - 1, by omega⟩ ⟨n - s, by omega⟩ 1 *
        elemSwap ⟨n - s + 1, by omega⟩ ⟨n - 2 * s - r, by omega⟩ *
        elemAdd ⟨n - s + 2, by omega⟩ ⟨n - 2 * s - r + 1, by omega⟩ 1 := by
  rfl

/-- `conjMatP'Inv * conjMatP' = 1`. -/
@[simp]
theorem conjMatP'Inv_mul_conjMatP' (n s r : ℕ) (hs : 3 ≤ s) (hnr : 1 + 2 * s + r < n) :
    conjMatP'Inv (R := R) n s r hs hnr * conjMatP' n s r hs hnr = 1 := by
  simpa [conjMatP'_def, conjMatP'Inv_def] using
    fourFactor_inv_mul (R := R) (a₃ := ⟨n - s + 2, by omega⟩) (b₃ := ⟨n - 2 * s - r + 1, by omega⟩)
      (a₂ := ⟨n - s + 1, by omega⟩) (b₂ := ⟨n - 2 * s - r, by omega⟩)
      (b₁ := ⟨n - 2 * s - r - 1, by omega⟩) (a₁ := ⟨n - s, by omega⟩)
      (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
      (-1) (n - 2 * s - r + 2) (n - s + 1)

/-- `conjMatP' * conjMatP'Inv = 1`. -/
@[simp]
theorem conjMatP'_mul_conjMatP'Inv (n s r : ℕ) (hs : 3 ≤ s) (hnr : 1 + 2 * s + r < n) :
    conjMatP' (R := R) n s r hs hnr * conjMatP'Inv n s r hs hnr = 1 := by
  simpa [conjMatP'_def, conjMatP'Inv_def] using
    fourFactor_mul_inv (R := R) (a₃ := ⟨n - s + 2, by omega⟩) (b₃ := ⟨n - 2 * s - r + 1, by omega⟩)
      (a₂ := ⟨n - s + 1, by omega⟩) (b₂ := ⟨n - 2 * s - r, by omega⟩)
      (b₁ := ⟨n - 2 * s - r - 1, by omega⟩) (a₁ := ⟨n - s, by omega⟩)
      (Fin.ne_of_val_ne (by dsimp; omega)) (Fin.ne_of_val_ne (by dsimp; omega))
      (-1) (n - 2 * s - r + 2) (n - s + 1)

/-- `conjMatP'` is invertible over any ring. -/
theorem isUnit_conjMatP' (n s r : ℕ) (hs : 3 ≤ s) (hnr : 1 + 2 * s + r < n) :
    IsUnit (conjMatP' (R := R) n s r hs hnr) :=
  ⟨⟨conjMatP' n s r hs hnr, conjMatP'Inv n s r hs hnr,
    conjMatP'_mul_conjMatP'Inv n s r hs hnr, conjMatP'Inv_mul_conjMatP' n s r hs hnr⟩, rfl⟩

/-- Explicit action of `conjMatP'` on every standard basis vector `Pi.single j 1`. -/
theorem conjMatP'_mulVec_single {n s r : ℕ} (hs : 3 ≤ s) (hnr : 1 + 2 * s + r < n) (j : Fin n) :
    conjMatP' (R := R) n s r hs hnr *ᵥ Pi.single j 1 =
      if h1 : j.1 + 1 = n - 2 * s - r + 1 then
        Pi.single ⟨n - s + 1, by omega⟩ 1
      else if h2 : j.1 + 1 = n - 2 * s - r + 2 then
        -Pi.single ⟨n - 2 * s - r + 1, by omega⟩ 1 + Pi.single ⟨n - s + 2, by omega⟩ 1
      else if h3 : j.1 + 1 = n - s + 1 then
        -Pi.single ⟨n - s, by omega⟩ 1 + Pi.single ⟨n - 2 * s - r - 1, by omega⟩ 1
      else if h4 : j.1 + 1 = n - s + 2 then
        Pi.single ⟨n - 2 * s - r, by omega⟩ 1
      else if h5 : n - 2 * s - r + 2 ≤ j.1 + 1 ∧ j.1 + 1 ≤ n - s + 1 then
        -Pi.single j 1
      else
        Pi.single j 1 := by
  rw [conjMatP'_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
    signDiag_mulVec_single]
  by_cases h1 : j.1 + 1 = n - 2 * s - r + 1
  · rw [dite_eq_left h1, ite_eq_right (by omega)]
    have hj : j = ⟨n - 2 * s - r, by omega⟩ := Fin.ext (by dsimp; omega)
    conv_lhs => rw [hj]
    rw [elemAdd_mulVec_single, ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)), add_zero,
      elemSwap_mulVec_single, Equiv.swap_apply_right, elemAdd_mulVec_single,
      ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)), add_zero]
  · rw [dite_eq_right h1]
    by_cases h2 : j.1 + 1 = n - 2 * s - r + 2
    · rw [dite_eq_left h2, ite_eq_left (by omega)]
      have hj : j = ⟨n - 2 * s - r + 1, by omega⟩ := Fin.ext (by dsimp; omega)
      conv_lhs => rw [hj]
      rw [Matrix.mulVec_neg, elemAdd_mulVec_single,
        ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)), add_zero,
        Matrix.mulVec_neg, elemSwap_mulVec_single,
        Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
          (Fin.ne_of_val_ne (by dsimp; omega)),
        Matrix.mulVec_neg, elemAdd_mulVec_single, ite_eq_left rfl, Pi.single_neg,
        neg_add, neg_neg]
    · rw [dite_eq_right h2]
      by_cases h3 : j.1 + 1 = n - s + 1
      · rw [dite_eq_left h3, ite_eq_left (by omega)]
        have hj : j = ⟨n - s, by omega⟩ := Fin.ext (by dsimp; omega)
        conv_lhs => rw [hj]
        rw [Matrix.mulVec_neg, elemAdd_mulVec_single, ite_eq_left rfl, Pi.single_neg]
        simp only [Matrix.mulVec_neg, Matrix.mulVec_add, elemSwap_mulVec_single]
        rw [Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
            (Fin.ne_of_val_ne (by dsimp; omega)),
          Equiv.swap_apply_of_ne_of_ne (Fin.ne_of_val_ne (by dsimp; omega))
            (Fin.ne_of_val_ne (by dsimp; omega)),
          elemAdd_mulVec_single, elemAdd_mulVec_single,
          ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)),
          ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)), add_zero, add_zero,
          neg_add, neg_neg]
      · rw [dite_eq_right h3]
        by_cases h4 : j.1 + 1 = n - s + 2
        · rw [dite_eq_left h4, ite_eq_right (by omega)]
          have hj : j = ⟨n - s + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          conv_lhs => rw [hj]
          rw [elemAdd_mulVec_single, ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)), add_zero,
            elemSwap_mulVec_single, Equiv.swap_apply_left, elemAdd_mulVec_single,
            ite_eq_right (Fin.ne_of_val_ne (by dsimp; omega)), add_zero]
        · rw [dite_eq_right h4]
          have hne_a1 : j ≠ ⟨n - s, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          have hne_a2 : j ≠ ⟨n - s + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          have hne_b2 : j ≠ ⟨n - 2 * s - r, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          have hne_b3 : j ≠ ⟨n - 2 * s - r + 1, by omega⟩ := Fin.ne_of_val_ne (by dsimp; omega)
          by_cases h5 : n - 2 * s - r + 2 ≤ j.1 + 1 ∧ j.1 + 1 ≤ n - s + 1
          · rw [dite_eq_left h5, ite_eq_left h5]
            simp only [Matrix.mulVec_neg, elemAdd_mulVec_single, elemSwap_mulVec_single,
              ite_eq_right hne_a1, add_zero, Equiv.swap_apply_of_ne_of_ne hne_a2 hne_b2,
              ite_eq_right hne_b3]
          · rw [dite_eq_right h5, ite_eq_right h5]
            simp only [elemAdd_mulVec_single, elemSwap_mulVec_single, ite_eq_right hne_a1,
              add_zero, Equiv.swap_apply_of_ne_of_ne hne_a2 hne_b2, ite_eq_right hne_b3]

private lemma conjMatP'_b2 {n s r : ℕ} (hs : 3 ≤ s) (hnr : 1 + 2 * s + r < n) {j : Fin n}
    (hj : j.1 + 1 = n - 2 * s - r + 1) :
    conjMatP' (R := R) n s r hs hnr *ᵥ Pi.single j 1 = Pi.single ⟨n - s + 1, by omega⟩ 1 := by
  rw [conjMatP'_mulVec_single, dite_eq_left hj]

private lemma conjMatP'_b3 {n s r : ℕ} (hs : 3 ≤ s) (hnr : 1 + 2 * s + r < n) {j : Fin n}
    (hj : j.1 + 1 = n - 2 * s - r + 2) :
    conjMatP' (R := R) n s r hs hnr *ᵥ Pi.single j 1 =
      -Pi.single ⟨n - 2 * s - r + 1, by omega⟩ 1 + Pi.single ⟨n - s + 2, by omega⟩ 1 := by
  rw [conjMatP'_mulVec_single, dite_eq_right (by omega), dite_eq_left hj]

private lemma conjMatP'_a1 {n s r : ℕ} (hs : 3 ≤ s) (hnr : 1 + 2 * s + r < n) {j : Fin n}
    (hj : j.1 + 1 = n - s + 1) :
    conjMatP' (R := R) n s r hs hnr *ᵥ Pi.single j 1 =
      -Pi.single ⟨n - s, by omega⟩ 1 + Pi.single ⟨n - 2 * s - r - 1, by omega⟩ 1 := by
  rw [conjMatP'_mulVec_single, dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hj]

private lemma conjMatP'_a2 {n s r : ℕ} (hs : 3 ≤ s) (hnr : 1 + 2 * s + r < n) {j : Fin n}
    (hj : j.1 + 1 = n - s + 2) :
    conjMatP' (R := R) n s r hs hnr *ᵥ Pi.single j 1 =
      Pi.single ⟨n - 2 * s - r, by omega⟩ 1 := by
  rw [conjMatP'_mulVec_single, dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_left hj]

private lemma conjMatP'_neg {n s r : ℕ} (hs : 3 ≤ s) (hnr : 1 + 2 * s + r < n) {j : Fin n}
    (hlo : n - 2 * s - r + 3 ≤ j.1 + 1) (hhi : j.1 + 1 ≤ n - s) :
    conjMatP' (R := R) n s r hs hnr *ᵥ Pi.single j 1 = -Pi.single j 1 := by
  rw [conjMatP'_mulVec_single, dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left (by omega)]

private lemma conjMatP'_pos {n s r : ℕ} (hs : 3 ≤ s) (hnr : 1 + 2 * s + r < n) {j : Fin n}
    (hj : j.1 + 1 ≤ n - 2 * s - r ∨ n - s + 3 ≤ j.1 + 1) :
    conjMatP' (R := R) n s r hs hnr *ᵥ Pi.single j 1 = Pi.single j 1 := by
  rw [conjMatP'_mulVec_single, dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]

/-- Intertwining identity `matT' n s r * conjMatP' = conjMatP' * matT n (s - 3) (r + 3)`. -/
theorem matT'_mul_conjMatP' {n s r : ℕ} (hs : 3 ≤ s) (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) :
    matT' (R := R) n s r * conjMatP' n s r hs hnr =
      conjMatP' n s r hs hnr * matT n (s - 3) (r + 3) := by
  have hs1 : 1 ≤ s := by omega
  rw [matrix_eq_iff_mulVec_single]
  intro j
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  by_cases h1 : j.1 + 1 ≤ n - 2 * s - r - 1
  · rw [matT_sub_three_shift hs hns hnr (Or.inl (by omega)),
      conjMatP'_pos hs hnr (Or.inl (by omega)), conjMatP'_pos hs hnr (Or.inl (by dsimp; omega)),
      matT'_mulVec_single_of_le_first hs1 hns hnr h1]
  · by_cases h2 : j.1 + 1 = n - 2 * s - r
    · rw [matT_sub_three_shift hs hns hnr (Or.inl (by omega)),
        conjMatP'_pos hs hnr (Or.inl (by omega)), conjMatP'_b2 hs hnr (by dsimp; omega),
        matT'_mulVec_single_of_mem_first hs1 hns hnr (by omega) (by omega)]
      exact fin_eq_single_eq (by dsimp; omega) 1
    · by_cases h3 : j.1 + 1 = n - 2 * s - r + 1
      · rw [matT_sub_three_shift hs hns hnr (Or.inl (by omega)),
          conjMatP'_b2 hs hnr h3, conjMatP'_b3 hs hnr (by dsimp; omega),
          matT'_mulVec_single_of_mem_second hs1 hns hnr (by dsimp; omega) (by dsimp; omega),
          fin_eq_single_eq (x := ⟨n - s + 1 + 1, by omega⟩) (y := ⟨n - s + 2, by omega⟩) rfl,
          fin_eq_single_eq (x := ⟨n - s + 1 - s - r, by omega⟩)
            (y := ⟨n - 2 * s - r + 1, by omega⟩) (by dsimp; omega)]
        abel
      · by_cases h4 : j.1 + 1 = n - 2 * s - r + 2
        · rw [matT_sub_three_shift hs hns hnr (Or.inl (by omega)),
            conjMatP'_b3 hs hnr h4, conjMatP'_neg hs hnr (by dsimp; omega) (by dsimp; omega),
            Matrix.mulVec_add, Matrix.mulVec_neg]
          by_cases hs3 : s = 3
          · rw [matT'_mulVec_single_mid hs1 hns hnr (by dsimp; omega),
              matT'_mulVec_single_last hs1 hns hnr (by dsimp; omega),
              fin_eq_single_eq (x := ⟨n - 2 * s - r + 1 + 1, by omega⟩)
                (y := ⟨j.1 + 1, by omega⟩) (by dsimp; omega)]
            abel
          · rw [matT'_mulVec_single_of_mem_first hs1 hns hnr (by dsimp; omega) (by dsimp; omega),
              matT'_mulVec_single_of_mem_second hs1 hns hnr (by dsimp; omega) (by dsimp; omega),
              fin_eq_single_eq (x := ⟨n - 2 * s - r + 1 + 1 + s + r + 1, by omega⟩)
                (y := ⟨n - s + 2 + 1, by omega⟩) (by dsimp; omega),
              fin_eq_single_eq (x := ⟨n - s + 2 - s - r, by omega⟩)
                (y := ⟨j.1 + 1, by omega⟩) (by dsimp; omega)]
            abel
        · by_cases h5 : j.1 + 1 ≤ n - s - r - 2
          · rw [matT_mulVec_single_of_mem_first (by omega) (by omega) (by omega)
                (by omega) (by omega),
              conjMatP'_neg hs hnr (by omega) (by omega), Matrix.mulVec_neg, Matrix.mulVec_neg,
              conjMatP'_pos hs hnr (Or.inr (by dsimp; omega)),
              matT'_mulVec_single_of_mem_first hs1 hns hnr (by omega) h5]
            congr 1; exact fin_eq_single_eq (by dsimp; omega) 1
          · by_cases h6 : j.1 + 1 = n - s - r - 1
            · rw [matT_mulVec_single_mid (by omega) (by omega) (by omega) (by omega),
                conjMatP'_neg hs hnr (by omega) (by omega), Matrix.mulVec_sub,
                conjMatP'_neg hs hnr (by dsimp; omega) (by dsimp; omega),
                conjMatP'_pos hs hnr (Or.inl (by dsimp; omega)), Matrix.mulVec_neg,
                matT'_mulVec_single_mid hs1 hns hnr h6]
              abel
            · by_cases h7 : j.1 + 1 ≤ n - s - 1
              · rw [matT_sub_three_shift hs hns hnr (Or.inr ⟨by omega, by omega⟩),
                  conjMatP'_neg hs hnr (by omega) (by omega),
                  conjMatP'_neg hs hnr (by dsimp; omega) (by dsimp; omega), Matrix.mulVec_neg,
                  matT'_mulVec_single_of_mem_gap hs1 hns hnr (by omega) h7]
              · by_cases h8 : j.1 + 1 = n - s
                · rw [matT_sub_three_shift hs hns hnr (Or.inr ⟨by omega, by omega⟩),
                    conjMatP'_neg hs hnr (by omega) (by omega),
                    conjMatP'_a1 hs hnr (by dsimp; omega), Matrix.mulVec_neg,
                    matT'_mulVec_single_of_mem_second hs1 hns hnr (by omega) (by omega),
                    fin_eq_single_eq (x := ⟨j.1 + 1, by omega⟩) (y := ⟨n - s, by omega⟩)
                      (by dsimp; omega),
                    fin_eq_single_eq (x := ⟨j.1 - s - r, by omega⟩)
                      (y := ⟨n - 2 * s - r - 1, by omega⟩) (by dsimp; omega)]
                  abel
                · by_cases h9 : j.1 + 1 = n - s + 1
                  · rw [matT_sub_three_shift hs hns hnr (Or.inr ⟨by omega, by omega⟩),
                      conjMatP'_a1 hs hnr h9, conjMatP'_a2 hs hnr (by dsimp; omega),
                      Matrix.mulVec_add, Matrix.mulVec_neg,
                      matT'_mulVec_single_of_mem_second hs1 hns hnr
                        (by dsimp; omega) (by dsimp; omega),
                      matT'_mulVec_single_of_mem_first hs1 hns hnr
                        (by dsimp; omega) (by dsimp; omega),
                      fin_eq_single_eq (x := ⟨n - s + 1, by omega⟩)
                        (y := ⟨n - 2 * s - r - 1 + 1 + s + r + 1, by omega⟩) (by dsimp; omega),
                      fin_eq_single_eq (x := ⟨n - s - s - r, by omega⟩)
                        (y := ⟨n - 2 * s - r, by omega⟩) (by dsimp; omega)]
                    abel
                  · by_cases h10 : j.1 + 1 = n - s + 2
                    · rw [matT_sub_three_shift hs hns hnr (Or.inr ⟨by omega, by omega⟩),
                        conjMatP'_a2 hs hnr h10, conjMatP'_pos hs hnr (Or.inr (by dsimp; omega)),
                        matT'_mulVec_single_of_mem_first hs1 hns hnr
                          (by dsimp; omega) (by dsimp; omega)]
                      exact fin_eq_single_eq (by dsimp; omega) 1
                    · by_cases h11 : j.1 + 1 ≤ n - 1
                      · rw [matT_mulVec_single_of_mem_second (by omega) (by omega) (by omega)
                            (by omega) h11,
                          conjMatP'_pos hs hnr (Or.inr (by omega)), Matrix.mulVec_add,
                          conjMatP'_pos hs hnr (Or.inr (by dsimp; omega)),
                          conjMatP'_neg hs hnr (by dsimp; omega) (by dsimp; omega),
                          matT'_mulVec_single_of_mem_second hs1 hns hnr (by omega) h11,
                          ← sub_eq_add_neg,
                          fin_eq_single_eq (x := ⟨j.1 - s - r, by omega⟩)
                            (y := ⟨j.1 - (s - 3) - (r + 3), by omega⟩) (by dsimp; omega)]
                      · rw [matT_sub_three_last hs hns hnr (by omega),
                          conjMatP'_pos hs hnr (Or.inr (by omega)),
                          conjMatP'_pos hs hnr (Or.inl (by dsimp; omega)),
                          matT'_mulVec_single_last hs1 hns hnr (by omega)]

/-- Four-step conjugation identity
`conjMatP'Inv * matT' n s r * conjMatP' = matT n (s - 3) (r + 3)`. -/
theorem conjMatP'_conj_matT' {n s r : ℕ} (hs : 3 ≤ s) (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) :
    conjMatP'Inv (R := R) n s r hs hnr * matT' n s r * conjMatP' n s r hs hnr =
      matT n (s - 3) (r + 3) := by
  calc
    conjMatP'Inv n s r hs hnr * matT' n s r * conjMatP' n s r hs hnr
        = conjMatP'Inv n s r hs hnr * (matT' n s r * conjMatP' n s r hs hnr) := mul_assoc _ _ _
    _ = (conjMatP'Inv n s r hs hnr * conjMatP' n s r hs hnr) * matT n (s - 3) (r + 3) := by
          rw [matT'_mul_conjMatP' hs hns hnr, mul_assoc]
    _ = matT n (s - 3) (r + 3) := by rw [conjMatP'Inv_mul_conjMatP', one_mul]

/-- Over any ring, `matT' n s r` is similar to `matT n (s - 3) (r + 3)` whenever `3 ≤ s`,
`2 * (s + 1) ≤ n`, and `1 + 2 * s + r < n`. -/
theorem isSimilar_matT'_matT_sub_three {n s r : ℕ} (hs : 3 ≤ s) (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) :
    Matrix.IsSimilar (matT' (R := R) n s r) (matT (R := R) n (s - 3) (r + 3)) :=
  ⟨⟨conjMatP'Inv n s r hs hnr, conjMatP' n s r hs hnr,
      conjMatP'Inv_mul_conjMatP' n s r hs hnr, conjMatP'_mul_conjMatP'Inv n s r hs hnr⟩,
    conjMatP'_conj_matT' hs hns hnr⟩

end FromTPrimeToT

end Papers.arxiv_2301_06106
