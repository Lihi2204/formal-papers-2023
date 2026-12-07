module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Hasan Arslan, Alnour Altoum, and Hilal Karakus
Arslan, "An Inversion Statistic on the Hyperoctahedral Group", arXiv:2307.05198 (v2),
https://arxiv.org/abs/2307.05198. Original paper copyright (c) 2023 the author(s), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section
5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Combinatorics.SignedPermutation.RootSystem
public import Papers.arxiv_2307_05198.RadixSystem

/-!
# Signed Maximum Insertion and Root-Length Generating Functions on Hyperoctahedral Groups

This module formalizes the signed maximum-element insertion bijections, root-inversion length
insertion laws, Mahonian generating-function recurrences, and concrete $B_5$ benchmarks from
Sections 2 and 3 of Hasan Arslan, Alnour Altoum, and Hilal Karakus Arslan,
*"An Inversion Statistic on the Hyperoctahedral Group"* (`arXiv:2307.05198v2`).

Given $\pi \in B_m$ (`SignedPerm m`), inserting $\pm(m + 1)$ into position `i : Fin (m + 1)` yields
the signed permutations $\pi_{m+1, i}$ (`insertPosMax`) and $\pi_{-(m+1), i}$
(`insertNegMax`) in $B_{m+1}$ (`SignedPerm (m + 1)`), assembling into a two-sided
equivalence `SignedPerm m × Bool × Fin (m + 1) ≃ SignedPerm (m + 1)`
(`insertMaxSignedEquiv`). Using the combinatorial characterization of type-$B$
root-inversion length `SignedPerm.rootLength`, we prove the exact insertion formulas
$L(\pi_{m+1, i}) = m - i + L(\pi)$ and $L(\pi_{-(m+1), i}) = (m + 1) + i + L(\pi)$ and deduce the
semiring generating-function identities culminating in
$\sum_{w \in B_n} q^{L(w)} = \prod_{i=1}^n [2i]_q$.

## Main declarations

- `example22Perm`, `signedVal_example22Perm`,
  `flagDescentSet_example22Perm`, `flagPermMajorIndex_example22Perm`,
  `negCount_example22Perm`, `flagMajorIndex_example22Perm`: concrete
  evaluation of Adin–Roichman descents, major index, negativity count, and flag major index on
  $w = [2, -5, -3, -1, 4] \in B_5$.
- `insertMaxSigned`, `insertPosMax`, `insertNegMax`,
  `deleteMaxSigned`, `insertMaxSignedEquiv`: insertion of $\pm(m + 1)$ at
  space `i : Fin (m + 1)` into `π : SignedPerm m`, inverse deletion of the maximum-magnitude entry,
  and two-sided equivalence `SignedPerm m × Bool × Fin (m + 1) ≃ SignedPerm (m + 1)`.
- `rootLength_insertPosMax`, `rootLength_insertPosMax_eq_sub_one`,
  `rootLength_insertNegMax`, `rootLength_insertMaxSigned`: exact change in
  type-$B$ root-inversion length under positive and negative maximum-element insertion.
- `example38Perm`, `rootLength_example38Perm`,
  `rootLength_insertPosMax_example38Perm`,
  `rootLength_insertNegMax_example38Perm`: worked benchmark on
  $\pi = [-3, 1, 2, -4, -5] \in B_5$ and its insertions $\pi_{6, 2}, \pi_{-6, 2} \in B_6$.
- `sum_pow_rootLength_insertPosMax`, `sum_pow_rootLength_insertNegMax`,
  `sum_pow_rootLength_insertPosMax_add_insertNegMax`,
  `sum_pow_rootLength_insert_eq_qNumber_two_mul`,
  `sum_pow_rootLength_succ`, `sum_pow_rootLength_eq_prod_qNumber`:
  $q$-integer insertion sums over `[Semiring R]` and product formula
  $\sum_{w \in B_n} q^{L(w)} = \prod_{i=1}^n [2i]_q$ over `[CommSemiring R]`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2307.05198v2`):
- Example 2.2 (Section 2, lines 155–157): `example22Perm`,
  `signedVal_example22Perm`, `flagDescentSet_example22Perm`,
  `flagPermMajorIndex_example22Perm`, `negCount_example22Perm`,
  `flagMajorIndex_example22Perm`.
- Signed insertion $\pi_{n, i}$ and $\pi_{-n, i}$ (Section 3, lines 483–484):
  `insertMaxSigned`, `insertPosMax`, `insertNegMax`,
  `deleteMaxSigned`, `insertMaxSignedEquiv`.
- Lemma 3.7 (`\label{insertion}`, lines 485–491): `rootLength_insertPosMax`,
  `rootLength_insertPosMax_eq_sub_one`, `rootLength_insertNegMax`,
  `rootLength_insertMaxSigned`.
- Example 3.8 (lines 493–495): `example38Perm`, `signedVal_example38Perm`,
  `signedVal_insertPosMax_example38Perm`,
  `signedVal_insertNegMax_example38Perm`, `rootLength_example38Perm`,
  `rootLength_insertPosMax_example38Perm`,
  `rootLength_insertNegMax_example38Perm`.
- Corollary 3.9 (`\label{suminsertions1}`, lines 498–504) and Equations (`\label{suminsertions2}`,
  lines 506–512): `sum_pow_rootLength_insertPosMax`,
  `sum_pow_rootLength_insertNegMax`,
  `sum_pow_rootLength_insertPosMax_add_insertNegMax`,
  `sum_pow_rootLength_insert_eq_qNumber_two_mul`,
  `sum_pow_rootLength_succ`, `sum_pow_rootLength_eq_prod_qNumber`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2307_05198

open SignedPerm

/-! ### Concrete $B_5$ flag-major-index benchmark -/

section FlagMajorBenchmark

/-- The signed permutation $w = [2, -5, -3, -1, 4] \in B_5$ (`SignedPerm 5`). -/
def example22Perm : SignedPerm 5 where
  perm :=
    { toFun := ![1, 4, 2, 0, 3]
      invFun := ![3, 0, 2, 4, 1]
      left_inv := by decide
      right_inv := by decide }
  sign := ![false, true, true, true, false]

lemma example22Perm_def :
    example22Perm =
      { perm :=
          { toFun := ![1, 4, 2, 0, 3]
            invFun := ![3, 0, 2, 4, 1]
            left_inv := by decide
            right_inv := by decide }
        sign := ![false, true, true, true, false] } := rfl

/-- The signed integer sequence of `example22Perm` is `![2, -5, -3, -1, 4]`. -/
theorem signedVal_example22Perm : example22Perm.signedVal = ![2, -5, -3, -1, 4] := by
  ext k
  fin_cases k <;> simp [example22Perm_def, signedVal_def]

/-- With respect to the Adin–Roichman linear order $-1 \prec -2 \prec -3 \prec -4 \prec -5 \prec
1 \prec 2 \prec 3 \prec 4 \prec 5$, the 0-indexed descent set of `example22Perm` is
`{0, 1, 2} : Finset (Fin 4)` (corresponding to 1-indexed descents $\{1, 2, 3\}$). -/
theorem flagDescentSet_example22Perm :
    example22Perm.flagDescentSet = ({0, 1, 2} : Finset (Fin 4)) := by
  decide

/-- The Adin–Roichman major index $\mathrm{maj}_{\prec}(w)$ of `example22Perm` equals
$1 + 2 + 3 = 6$. -/
theorem flagPermMajorIndex_example22Perm : example22Perm.flagPermMajorIndex = 6 := by
  rw [flagPermMajorIndex_def, flagDescentSet_example22Perm]
  decide

/-- The negative-entry count $\mathrm{neg}(w)$ of `example22Perm` equals `3`. -/
theorem negCount_example22Perm : example22Perm.negCount = 3 := by
  rw [negCount_eq_card_signedVal_lt_zero, signedVal_example22Perm]
  decide

/-- The flag major index $\mathrm{fmaj}(w) = 2\,\mathrm{maj}_{\prec}(w) + \mathrm{neg}(w)$ of
`example22Perm` equals `15`. -/
theorem flagMajorIndex_example22Perm : example22Perm.flagMajorIndex = 15 := by
  rw [flagMajorIndex_eq_two_mul_add_negCount, flagPermMajorIndex_example22Perm,
    negCount_example22Perm]

end FlagMajorBenchmark

/-! ### Insertion and deletion of $\pm(m + 1)$ in `SignedPerm` -/

section SignedMaxInsertion

variable {m : ℕ}

/-- Insert the maximum value `Fin.last m` (representing $m + 1$) with sign bit `neg` at 0-indexed
space `i : Fin (m + 1)` into `π : SignedPerm m`, shifting existing entries via `i.succAbove`. -/
def insertMaxSigned (π : SignedPerm m) (neg : Bool) (i : Fin (m + 1)) : SignedPerm (m + 1) where
  perm :=
    { toFun := i.succAboveCases (Fin.last m) fun j ↦ (π.perm j).castSucc
      invFun := Fin.lastCases i fun v ↦ i.succAbove (π.perm.symm v)
      left_inv := Fin.succAboveCases i (by simp) fun j ↦ by simp
      right_inv := Fin.lastCases (by simp) fun v ↦ by simp }
  sign := i.succAboveCases neg π.sign

lemma insertMaxSigned_def (π : SignedPerm m) (neg : Bool) (i : Fin (m + 1)) :
    insertMaxSigned π neg i =
      { perm :=
          { toFun := i.succAboveCases (Fin.last m) fun j ↦ (π.perm j).castSucc
            invFun := Fin.lastCases i fun v ↦ i.succAbove (π.perm.symm v)
            left_inv := Fin.succAboveCases i (by simp) fun j ↦ by simp
            right_inv := Fin.lastCases (by simp) fun v ↦ by simp }
        sign := i.succAboveCases neg π.sign } := rfl

@[simp, grind =]
lemma insertMaxSigned_perm_self (π : SignedPerm m) (neg : Bool) (i : Fin (m + 1)) :
    (insertMaxSigned π neg i).perm i = Fin.last m := by
  simp [insertMaxSigned_def]

@[simp, grind =]
lemma insertMaxSigned_perm_succAbove (π : SignedPerm m) (neg : Bool) (i : Fin (m + 1))
    (j : Fin m) :
    (insertMaxSigned π neg i).perm (i.succAbove j) = (π.perm j).castSucc := by
  simp [insertMaxSigned_def]

@[simp, grind =]
lemma insertMaxSigned_perm_symm_last (π : SignedPerm m) (neg : Bool) (i : Fin (m + 1)) :
    (insertMaxSigned π neg i).perm.symm (Fin.last m) = i := by
  simp [insertMaxSigned_def]

@[simp, grind =]
lemma insertMaxSigned_perm_symm_castSucc (π : SignedPerm m) (neg : Bool) (i : Fin (m + 1))
    (v : Fin m) :
    (insertMaxSigned π neg i).perm.symm v.castSucc = i.succAbove (π.perm.symm v) := by
  simp [insertMaxSigned_def]

@[simp, grind =]
lemma insertMaxSigned_sign_self (π : SignedPerm m) (neg : Bool) (i : Fin (m + 1)) :
    (insertMaxSigned π neg i).sign i = neg := by
  simp [insertMaxSigned_def]

@[simp, grind =]
lemma insertMaxSigned_sign_succAbove (π : SignedPerm m) (neg : Bool) (i : Fin (m + 1))
    (j : Fin m) :
    (insertMaxSigned π neg i).sign (i.succAbove j) = π.sign j := by
  simp [insertMaxSigned_def]

/-- At the insertion position `i`, `insertMaxSigned π neg i` has signed value `-(m + 1)` when
`neg = true` and `+(m + 1)` when `neg = false`. -/
@[simp, grind =]
theorem signedVal_insertMaxSigned_self (π : SignedPerm m) (neg : Bool) (i : Fin (m + 1)) :
    (insertMaxSigned π neg i).signedVal i = if neg then -((m : ℤ) + 1) else (m : ℤ) + 1 := by
  rw [signedVal_def, insertMaxSigned_sign_self, insertMaxSigned_perm_self, Fin.val_last]
  cases neg <;> simp

/-- Away from the insertion position `i`, `insertMaxSigned π neg i` preserves the signed values of
`π` along `i.succAbove`. -/
@[simp, grind =]
theorem signedVal_insertMaxSigned_succAbove (π : SignedPerm m) (neg : Bool) (i : Fin (m + 1))
    (j : Fin m) :
    (insertMaxSigned π neg i).signedVal (i.succAbove j) = π.signedVal j := by
  simp [signedVal_def]

/-- Positive maximum insertion $\pi_{m+1, i} \in B_{m+1}$, placing $+(m + 1)$ at space
`i : Fin (m + 1)` in `π : SignedPerm m`. -/
def insertPosMax (π : SignedPerm m) (i : Fin (m + 1)) : SignedPerm (m + 1) :=
  insertMaxSigned π false i

lemma insertPosMax_def (π : SignedPerm m) (i : Fin (m + 1)) :
    insertPosMax π i = insertMaxSigned π false i := rfl

@[simp, grind =]
lemma insertPosMax_perm_self (π : SignedPerm m) (i : Fin (m + 1)) :
    (insertPosMax π i).perm i = Fin.last m := by
  simp [insertPosMax_def]

@[simp, grind =]
lemma insertPosMax_perm_succAbove (π : SignedPerm m) (i : Fin (m + 1)) (j : Fin m) :
    (insertPosMax π i).perm (i.succAbove j) = (π.perm j).castSucc := by
  simp [insertPosMax_def]

@[simp, grind =]
lemma insertPosMax_perm_symm_last (π : SignedPerm m) (i : Fin (m + 1)) :
    (insertPosMax π i).perm.symm (Fin.last m) = i := by
  simp [insertPosMax_def]

@[simp, grind =]
lemma insertPosMax_perm_symm_castSucc (π : SignedPerm m) (i : Fin (m + 1)) (v : Fin m) :
    (insertPosMax π i).perm.symm v.castSucc = i.succAbove (π.perm.symm v) := by
  simp [insertPosMax_def]

@[simp, grind =]
lemma insertPosMax_sign_self (π : SignedPerm m) (i : Fin (m + 1)) :
    (insertPosMax π i).sign i = false := by
  simp [insertPosMax_def]

@[simp, grind =]
lemma insertPosMax_sign_succAbove (π : SignedPerm m) (i : Fin (m + 1)) (j : Fin m) :
    (insertPosMax π i).sign (i.succAbove j) = π.sign j := by
  simp [insertPosMax_def]

@[simp, grind =]
theorem signedVal_insertPosMax_self (π : SignedPerm m) (i : Fin (m + 1)) :
    (insertPosMax π i).signedVal i = (m : ℤ) + 1 := by
  simp [insertPosMax_def]

@[simp, grind =]
theorem signedVal_insertPosMax_succAbove (π : SignedPerm m) (i : Fin (m + 1)) (j : Fin m) :
    (insertPosMax π i).signedVal (i.succAbove j) = π.signedVal j := by
  simp [insertPosMax_def]

/-- Inserting $+(m + 1)$ at the rightmost space `Fin.last m` coincides with the canonical subgroup
inclusion `embedCastSucc`. -/
theorem insertPosMax_last (π : SignedPerm m) :
    insertPosMax π (Fin.last m) = embedCastSucc π := by
  refine eq_of_forall_signedVal (Fin.lastCases ?_ fun j ↦ ?_)
  · simp
  · rw [signedVal_embedCastSucc_castSucc, ← congrFun Fin.succAbove_last j,
      signedVal_insertPosMax_succAbove]

/-- Negative maximum insertion $\pi_{-(m+1), i} \in B_{m+1}$, placing $-(m + 1)$ at space
`i : Fin (m + 1)` in `π : SignedPerm m`. -/
def insertNegMax (π : SignedPerm m) (i : Fin (m + 1)) : SignedPerm (m + 1) :=
  insertMaxSigned π true i

lemma insertNegMax_def (π : SignedPerm m) (i : Fin (m + 1)) :
    insertNegMax π i = insertMaxSigned π true i := rfl

@[simp, grind =]
lemma insertNegMax_perm_self (π : SignedPerm m) (i : Fin (m + 1)) :
    (insertNegMax π i).perm i = Fin.last m := by
  simp [insertNegMax_def]

@[simp, grind =]
lemma insertNegMax_perm_succAbove (π : SignedPerm m) (i : Fin (m + 1)) (j : Fin m) :
    (insertNegMax π i).perm (i.succAbove j) = (π.perm j).castSucc := by
  simp [insertNegMax_def]

@[simp, grind =]
lemma insertNegMax_perm_symm_last (π : SignedPerm m) (i : Fin (m + 1)) :
    (insertNegMax π i).perm.symm (Fin.last m) = i := by
  simp [insertNegMax_def]

@[simp, grind =]
lemma insertNegMax_perm_symm_castSucc (π : SignedPerm m) (i : Fin (m + 1)) (v : Fin m) :
    (insertNegMax π i).perm.symm v.castSucc = i.succAbove (π.perm.symm v) := by
  simp [insertNegMax_def]

@[simp, grind =]
lemma insertNegMax_sign_self (π : SignedPerm m) (i : Fin (m + 1)) :
    (insertNegMax π i).sign i = true := by
  simp [insertNegMax_def]

@[simp, grind =]
lemma insertNegMax_sign_succAbove (π : SignedPerm m) (i : Fin (m + 1)) (j : Fin m) :
    (insertNegMax π i).sign (i.succAbove j) = π.sign j := by
  simp [insertNegMax_def]

@[simp, grind =]
theorem signedVal_insertNegMax_self (π : SignedPerm m) (i : Fin (m + 1)) :
    (insertNegMax π i).signedVal i = -((m : ℤ) + 1) := by
  simp [insertNegMax_def]

@[simp, grind =]
theorem signedVal_insertNegMax_succAbove (π : SignedPerm m) (i : Fin (m + 1)) (j : Fin m) :
    (insertNegMax π i).signedVal (i.succAbove j) = π.signedVal j := by
  simp [insertNegMax_def]

/-- Delete the maximum-magnitude value `Fin.last m` from `w : SignedPerm (m + 1)`, returning the
underlying `SignedPerm m` together with the sign bit and position of `Fin.last m`. -/
def deleteMaxSigned (w : SignedPerm (m + 1)) : SignedPerm m × Bool × Fin (m + 1) :=
  let i := w.perm.symm (Fin.last m)
  have hne_last : ∀ j : Fin m, w.perm (i.succAbove j) ≠ Fin.last m := fun j h ↦
    i.succAbove_ne j (w.perm.injective (h.trans (w.perm.apply_symm_apply (Fin.last m)).symm))
  have hne_i : ∀ v : Fin m, w.perm.symm v.castSucc ≠ i := fun v h ↦
    Fin.castSucc_ne_last v (w.perm.symm.injective h)
  ( { perm :=
        { toFun := fun j ↦ (w.perm (i.succAbove j)).castPred (hne_last j)
          invFun := fun v ↦ (finSuccAboveEquiv i).symm ⟨w.perm.symm v.castSucc, hne_i v⟩
          left_inv := fun j ↦ by
            apply (finSuccAboveEquiv i).injective
            ext
            simp only [Equiv.apply_symm_apply, finSuccAboveEquiv_apply, Fin.castSucc_castPred,
              Equiv.symm_apply_apply]
          right_inv := fun v ↦ by
            apply Fin.castSucc_injective m
            have hs :
                i.succAbove
                    ((finSuccAboveEquiv i).symm ⟨w.perm.symm v.castSucc, hne_i v⟩) =
                  w.perm.symm v.castSucc :=
              congrArg Subtype.val
                ((finSuccAboveEquiv i).apply_symm_apply ⟨w.perm.symm v.castSucc, hne_i v⟩)
            simp only [Fin.castSucc_castPred, hs, Equiv.apply_symm_apply] }
      sign := fun j ↦ w.sign (i.succAbove j) },
    w.sign i,
    i )

lemma deleteMaxSigned_def (w : SignedPerm (m + 1)) :
    deleteMaxSigned w =
      ((deleteMaxSigned w).1, w.sign (w.perm.symm (Fin.last m)), w.perm.symm (Fin.last m)) := rfl

@[simp, grind =]
lemma castSucc_deleteMaxSigned_perm (w : SignedPerm (m + 1)) (j : Fin m) :
    ((deleteMaxSigned w).1.perm j).castSucc =
      w.perm ((w.perm.symm (Fin.last m)).succAbove j) := by
  simp [deleteMaxSigned]

@[simp, grind =]
lemma deleteMaxSigned_sign (w : SignedPerm (m + 1)) (j : Fin m) :
    (deleteMaxSigned w).1.sign j = w.sign ((w.perm.symm (Fin.last m)).succAbove j) := rfl

@[simp, grind =]
lemma deleteMaxSigned_snd_fst (w : SignedPerm (m + 1)) :
    (deleteMaxSigned w).2.1 = w.sign (w.perm.symm (Fin.last m)) := rfl

@[simp, grind =]
lemma deleteMaxSigned_snd_snd (w : SignedPerm (m + 1)) :
    (deleteMaxSigned w).2.2 = w.perm.symm (Fin.last m) := rfl

@[simp, grind =]
theorem signedVal_deleteMaxSigned_fst (w : SignedPerm (m + 1)) (j : Fin m) :
    (deleteMaxSigned w).1.signedVal j = w.signedVal ((w.perm.symm (Fin.last m)).succAbove j) := by
  rw [signedVal_def, signedVal_def, deleteMaxSigned_sign, ← Fin.val_castSucc,
    castSucc_deleteMaxSigned_perm]

/-- Deleting the maximum element from `insertMaxSigned π neg i` recovers `(π, neg, i)`. -/
@[simp, grind =]
theorem deleteMaxSigned_insertMaxSigned (π : SignedPerm m) (neg : Bool) (i : Fin (m + 1)) :
    deleteMaxSigned (insertMaxSigned π neg i) = (π, neg, i) := by
  refine Prod.ext (eq_of_forall_signedVal fun j ↦ ?_) (Prod.ext ?_ ?_)
  · simp
  · simp
  · simp

/-- Reinserting the deleted maximum element and sign at its original position recovers `w`. -/
theorem insertMaxSigned_deleteMaxSigned (w : SignedPerm (m + 1)) :
    insertMaxSigned (deleteMaxSigned w).1 (deleteMaxSigned w).2.1 (deleteMaxSigned w).2.2 = w := by
  refine eq_of_forall_signedVal
    (Fin.succAboveCases (w.perm.symm (Fin.last m)) ?_ fun j ↦ ?_)
  · rw [deleteMaxSigned_snd_snd, signedVal_insertMaxSigned_self, deleteMaxSigned_snd_fst,
      signedVal_def, Equiv.apply_symm_apply, Fin.val_last]
    cases w.sign (w.perm.symm (Fin.last m)) <;> simp
  · rw [deleteMaxSigned_snd_snd, signedVal_insertMaxSigned_succAbove,
      signedVal_deleteMaxSigned_fst]

/-- Two-sided equivalence decomposing `SignedPerm (m + 1)` into `SignedPerm m`, the sign of
`m + 1`, and its insertion position in `Fin (m + 1)`. -/
def insertMaxSignedEquiv (m : ℕ) :
    SignedPerm m × Bool × Fin (m + 1) ≃ SignedPerm (m + 1) where
  toFun x := insertMaxSigned x.1 x.2.1 x.2.2
  invFun := deleteMaxSigned
  left_inv x := deleteMaxSigned_insertMaxSigned x.1 x.2.1 x.2.2
  right_inv := insertMaxSigned_deleteMaxSigned

lemma insertMaxSignedEquiv_def (m : ℕ) :
    insertMaxSignedEquiv m =
      { toFun := fun x ↦ insertMaxSigned x.1 x.2.1 x.2.2
        invFun := deleteMaxSigned
        left_inv := fun x ↦ deleteMaxSigned_insertMaxSigned x.1 x.2.1 x.2.2
        right_inv := insertMaxSigned_deleteMaxSigned } := rfl

@[simp, grind =]
lemma insertMaxSignedEquiv_apply (m : ℕ) (x : SignedPerm m × Bool × Fin (m + 1)) :
    insertMaxSignedEquiv m x = insertMaxSigned x.1 x.2.1 x.2.2 := rfl

@[simp, grind =]
lemma insertMaxSignedEquiv_symm_apply (m : ℕ) (w : SignedPerm (m + 1)) :
    (insertMaxSignedEquiv m).symm w = deleteMaxSigned w := rfl

end SignedMaxInsertion

/-! ### Effect of signed maximum insertion on `rootLength` -/

section RootLengthInsertion

variable {m : ℕ}

private lemma signedVal_lt_succ (π : SignedPerm m) (j : Fin m) :
    -((m : ℤ) + 1) < π.signedVal j ∧ π.signedVal j < (m : ℤ) + 1 := by
  have h1 := natAbs_signedVal π j
  have h2 := (π.perm j).isLt
  omega

private lemma succAbove_lt_self_iff (i : Fin (m + 1)) (j : Fin m) :
    i.succAbove j < i ↔ j.val < i.val := by
  rcases lt_or_ge j.castSucc i with hlt | hge
  · rw [Fin.succAbove_of_castSucc_lt i j hlt]
    exact Iff.rfl
  · rw [Fin.succAbove_of_le_castSucc i j hge]
    simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hge ⊢
    omega

private lemma self_lt_succAbove_iff (i : Fin (m + 1)) (j : Fin m) :
    i < i.succAbove j ↔ i.val ≤ j.val := by
  rcases lt_or_ge j.castSucc i with hlt | hge
  · rw [Fin.succAbove_of_castSucc_lt i j hlt]
    simp only [Fin.lt_def, Fin.val_castSucc] at hlt ⊢
    omega
  · rw [Fin.succAbove_of_le_castSucc i j hge]
    simp only [Fin.lt_def, Fin.le_def, Fin.val_castSucc, Fin.val_succ] at hge ⊢
    omega

private lemma sum_ite_val_lt (i : Fin (m + 1)) :
    (∑ j : Fin m, if j.val < i.val then 1 else 0) = i.val := by
  rw [Fin.sum_univ_eq_sum_range (fun k ↦ if k < i.val then 1 else 0) m, ← Finset.card_filter]
  have hfilt : (Finset.range m).filter (· < i.val) = Finset.range i.val := by
    have hi : i.val ≤ m := Nat.le_of_lt_succ i.isLt
    ext k
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [hfilt, Finset.card_range]

private lemma sum_ite_le_val (i : Fin (m + 1)) :
    (∑ j : Fin m, if i.val ≤ j.val then 1 else 0) = m - i.val := by
  have htot :
      (∑ j : Fin m, if j.val < i.val then 1 else 0) +
        (∑ j : Fin m, if i.val ≤ j.val then 1 else 0) = m := by
    rw [← Finset.sum_add_distrib]
    have h1 : ∀ j : Fin m,
        (if j.val < i.val then 1 else 0) + (if i.val ≤ j.val then 1 else 0) = 1 :=
      fun j ↦ by split_ifs <;> omega
    simp [h1]
  have hlt := sum_ite_val_lt i
  have hi : i.val ≤ m := Nat.le_of_lt_succ i.isLt
  omega

private lemma card_neg_insertMaxSigned (π : SignedPerm m) (neg : Bool) (i : Fin (m + 1)) :
    (Finset.univ.filter fun l : Fin (m + 1) ↦
        (insertMaxSigned π neg i).signedVal l < 0).card =
      (if neg then 1 else 0) +
        (Finset.univ.filter fun j : Fin m ↦ π.signedVal j < 0).card := by
  rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_succAbove _ i]
  simp only [signedVal_insertMaxSigned_self, signedVal_insertMaxSigned_succAbove]
  congr 1
  cases neg <;> simp <;> omega

private lemma card_pair_insertMaxSigned (π : SignedPerm m) (neg : Bool) (i : Fin (m + 1))
    (R : ℤ → ℤ → Prop) [DecidableRel R] :
    (Finset.univ.filter fun p : Fin (m + 1) × Fin (m + 1) ↦
        p.1 < p.2 ∧ R ((insertMaxSigned π neg i).signedVal p.1)
          ((insertMaxSigned π neg i).signedVal p.2)).card =
      (∑ j : Fin m,
        if i.val ≤ j.val ∧ R ((insertMaxSigned π neg i).signedVal i) (π.signedVal j)
        then 1 else 0) +
      (∑ j : Fin m,
        if j.val < i.val ∧ R (π.signedVal j) ((insertMaxSigned π neg i).signedVal i)
        then 1 else 0) +
      (Finset.univ.filter fun p : Fin m × Fin m ↦
        p.1 < p.2 ∧ R (π.signedVal p.1) (π.signedVal p.2)).card := by
  set w := insertMaxSigned π neg i
  rw [Finset.card_filter, Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type,
    Fin.sum_univ_succAbove _ i]
  have hrow_self :
      (∑ b : Fin (m + 1), if i < b ∧ R (w.signedVal i) (w.signedVal b) then 1 else 0) =
        ∑ j : Fin m, if i.val ≤ j.val ∧ R (w.signedVal i) (π.signedVal j) then 1 else 0 := by
    rw [Fin.sum_univ_succAbove _ i]
    simp only [lt_irrefl, false_and, ↓reduceIte, zero_add, self_lt_succAbove_iff, w,
      signedVal_insertMaxSigned_succAbove]
  have hrow_succAbove : ∀ j₁ : Fin m,
      (∑ b : Fin (m + 1),
          if i.succAbove j₁ < b ∧ R (w.signedVal (i.succAbove j₁)) (w.signedVal b)
          then 1 else 0) =
        (if j₁.val < i.val ∧ R (π.signedVal j₁) (w.signedVal i) then 1 else 0) +
          ∑ j₂ : Fin m, if j₁ < j₂ ∧ R (π.signedVal j₁) (π.signedVal j₂) then 1 else 0 := by
    intro j₁
    rw [Fin.sum_univ_succAbove _ i]
    simp only [succAbove_lt_self_iff, Fin.succAbove_lt_succAbove_iff, w,
      signedVal_insertMaxSigned_succAbove]
  rw [hrow_self]
  simp_rw [hrow_succAbove]
  rw [Finset.sum_add_distrib, ← add_assoc]

/-- Inserting $+(m + 1)$ into `π : SignedPerm m` at space `i : Fin (m + 1)` increases the
root-inversion length by `m - i.val`:
$$L(\pi_{m+1, i}) = m - i + L(\pi).$$ -/
theorem rootLength_insertPosMax (π : SignedPerm m) (i : Fin (m + 1)) :
    rootLength (insertPosMax π i) = m - i.val + rootLength π := by
  rw [insertPosMax_def, rootLength_eq_combinatorial, rootLength_eq_combinatorial π,
    card_neg_insertMaxSigned,
    card_pair_insertMaxSigned π false i (fun x y ↦ y < x),
    card_pair_insertMaxSigned π false i (fun x y ↦ x + y < 0)]
  simp only [Bool.false_eq_true, ↓reduceIte, zero_add, signedVal_insertMaxSigned_self]
  have hinv_right :
      (∑ j : Fin m, if i.val ≤ j.val ∧ π.signedVal j < (m : ℤ) + 1 then 1 else 0) =
        m - i.val := by
    have h1 : ∀ j : Fin m, (i.val ≤ j.val ∧ π.signedVal j < (m : ℤ) + 1) ↔ i.val ≤ j.val :=
      fun j ↦ and_iff_left (signedVal_lt_succ π j).2
    simp_rw [h1]
    exact sum_ite_le_val i
  have hinv_left :
      (∑ j : Fin m, if j.val < i.val ∧ (m : ℤ) + 1 < π.signedVal j then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hb := (signedVal_lt_succ π j).2
    split_ifs <;> omega
  have hsum_right :
      (∑ j : Fin m, if i.val ≤ j.val ∧ ((m : ℤ) + 1) + π.signedVal j < 0 then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hb := (signedVal_lt_succ π j).1
    split_ifs <;> omega
  have hsum_left :
      (∑ j : Fin m, if j.val < i.val ∧ π.signedVal j + ((m : ℤ) + 1) < 0 then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hb := (signedVal_lt_succ π j).1
    split_ifs <;> omega
  rw [hinv_right, hinv_left, hsum_right, hsum_left]
  omega

/-- Equivalent $(m + 1) - i - 1$ form of `rootLength_insertPosMax`:
$$L(\pi_{m+1, i}) = (m + 1) - i - 1 + L(\pi).$$ -/
theorem rootLength_insertPosMax_eq_sub_one (π : SignedPerm m) (i : Fin (m + 1)) :
    rootLength (insertPosMax π i) = (m + 1) - i.val - 1 + rootLength π := by
  rw [rootLength_insertPosMax]
  omega

/-- Inserting $-(m + 1)$ into `π : SignedPerm m` at space `i : Fin (m + 1)` increases the
root-inversion length by `(m + 1) + i.val`:
$$L(\pi_{-(m+1), i}) = (m + 1) + i + L(\pi).$$ -/
theorem rootLength_insertNegMax (π : SignedPerm m) (i : Fin (m + 1)) :
    rootLength (insertNegMax π i) = (m + 1) + i.val + rootLength π := by
  rw [insertNegMax_def, rootLength_eq_combinatorial, rootLength_eq_combinatorial π,
    card_neg_insertMaxSigned,
    card_pair_insertMaxSigned π true i (fun x y ↦ y < x),
    card_pair_insertMaxSigned π true i (fun x y ↦ x + y < 0)]
  simp only [↓reduceIte, signedVal_insertMaxSigned_self]
  have hinv_right :
      (∑ j : Fin m, if i.val ≤ j.val ∧ π.signedVal j < -((m : ℤ) + 1) then 1 else 0) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    have hb := (signedVal_lt_succ π j).1
    split_ifs <;> omega
  have hinv_left :
      (∑ j : Fin m, if j.val < i.val ∧ -((m : ℤ) + 1) < π.signedVal j then 1 else 0) =
        i.val := by
    have h1 : ∀ j : Fin m, (j.val < i.val ∧ -((m : ℤ) + 1) < π.signedVal j) ↔ j.val < i.val :=
      fun j ↦ and_iff_left (signedVal_lt_succ π j).1
    simp_rw [h1]
    exact sum_ite_val_lt i
  have hsum_right :
      (∑ j : Fin m, if i.val ≤ j.val ∧ -((m : ℤ) + 1) + π.signedVal j < 0 then 1 else 0) =
        m - i.val := by
    have h1 : ∀ j : Fin m,
        (i.val ≤ j.val ∧ -((m : ℤ) + 1) + π.signedVal j < 0) ↔ i.val ≤ j.val :=
      fun j ↦ and_iff_left (by have := (signedVal_lt_succ π j).2; omega)
    simp_rw [h1]
    exact sum_ite_le_val i
  have hsum_left :
      (∑ j : Fin m, if j.val < i.val ∧ π.signedVal j + -((m : ℤ) + 1) < 0 then 1 else 0) =
        i.val := by
    have h1 : ∀ j : Fin m,
        (j.val < i.val ∧ π.signedVal j + -((m : ℤ) + 1) < 0) ↔ j.val < i.val :=
      fun j ↦ and_iff_left (by have := (signedVal_lt_succ π j).2; omega)
    simp_rw [h1]
    exact sum_ite_val_lt i
  have hi : i.val ≤ m := Nat.le_of_lt_succ i.isLt
  rw [hinv_right, hinv_left, hsum_right, hsum_left]
  omega

/-- Unified root-inversion length formula for `insertMaxSigned π neg i`. -/
theorem rootLength_insertMaxSigned (π : SignedPerm m) (neg : Bool) (i : Fin (m + 1)) :
    rootLength (insertMaxSigned π neg i) =
      (if neg then (m + 1) + i.val else m - i.val) + rootLength π := by
  cases neg
  · exact rootLength_insertPosMax π i
  · exact rootLength_insertNegMax π i

end RootLengthInsertion

/-! ### Worked $B_5 \to B_6$ insertion benchmark -/

section InsertionBenchmark

/-- The signed permutation $\pi = [-3, 1, 2, -4, -5] \in B_5$ (`SignedPerm 5`). -/
def example38Perm : SignedPerm 5 where
  perm :=
    { toFun := ![2, 0, 1, 3, 4]
      invFun := ![1, 2, 0, 3, 4]
      left_inv := by decide
      right_inv := by decide }
  sign := ![true, false, false, true, true]

lemma example38Perm_def :
    example38Perm =
      { perm :=
          { toFun := ![2, 0, 1, 3, 4]
            invFun := ![1, 2, 0, 3, 4]
            left_inv := by decide
            right_inv := by decide }
        sign := ![true, false, false, true, true] } := rfl

/-- The signed integer sequence of `example38Perm` is `![-3, 1, 2, -4, -5]`. -/
theorem signedVal_example38Perm : example38Perm.signedVal = ![-3, 1, 2, -4, -5] := by
  ext k
  fin_cases k <;> simp [example38Perm_def, signedVal_def]

/-- Inserting `+6` at space `2` into `example38Perm` yields `[-3, 1, 6, 2, -4, -5]`. -/
theorem signedVal_insertPosMax_example38Perm :
    (insertPosMax example38Perm 2).signedVal = ![-3, 1, 6, 2, -4, -5] := by
  ext k
  fin_cases k <;> decide

/-- Inserting `-6` at space `2` into `example38Perm` yields `[-3, 1, -6, 2, -4, -5]`. -/
theorem signedVal_insertNegMax_example38Perm :
    (insertNegMax example38Perm 2).signedVal = ![-3, 1, -6, 2, -4, -5] := by
  ext k
  fin_cases k <;> decide

/-- The root-inversion length of `example38Perm` (`[-3, 1, 2, -4, -5]`) equals `19`. -/
theorem rootLength_example38Perm : rootLength example38Perm = 19 := by
  rw [rootLength_eq_combinatorial, signedVal_example38Perm]
  decide

/-- Inserting `+6` at space `2` into `example38Perm` yields root-inversion length
$5 - 2 + 19 = 22$. -/
theorem rootLength_insertPosMax_example38Perm :
    rootLength (insertPosMax example38Perm 2) = 22 := by
  rw [rootLength_insertPosMax, rootLength_example38Perm]
  rfl

/-- Inserting `-6` at space `2` into `example38Perm` yields root-inversion length
$6 + 2 + 19 = 27$. -/
theorem rootLength_insertNegMax_example38Perm :
    rootLength (insertNegMax example38Perm 2) = 27 := by
  rw [rootLength_insertNegMax, rootLength_example38Perm]
  rfl

end InsertionBenchmark

/-! ### Generating-function identities for `rootLength` via signed insertion -/

section RootLengthInsertionSumSemiring

variable {R : Type*} [Semiring R]

/-- Summing $q^{L(\pi_{m+1, i})}$ over all insertion spaces `i : Fin (m + 1)` yields
$[m + 1]_q \, q^{L(\pi)}$ in any semiring `R`. -/
theorem sum_pow_rootLength_insertPosMax {m : ℕ} (π : SignedPerm m) (q : R) :
    (∑ i : Fin (m + 1), q ^ rootLength (insertPosMax π i)) =
      qNumber (m + 1) q * q ^ rootLength π := by
  calc
    (∑ i : Fin (m + 1), q ^ rootLength (insertPosMax π i))
      = ∑ i : Fin (m + 1), q ^ (m - i.val) * q ^ rootLength π := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [rootLength_insertPosMax, pow_add]
    _ = (∑ i : Fin (m + 1), q ^ (m - i.val)) * q ^ rootLength π :=
          (Finset.sum_mul _ _ _).symm
    _ = qNumber (m + 1) q * q ^ rootLength π := by
          congr 1
          rw [← Equiv.sum_comp Fin.revPerm (fun i : Fin (m + 1) ↦ q ^ (m - i.val))]
          simp only [Fin.revPerm_apply, Fin.val_rev]
          have hrev : ∀ i : Fin (m + 1), m - (m + 1 - (i.val + 1)) = i.val := fun i ↦ by omega
          simp_rw [hrev]
          rw [Fin.sum_univ_eq_sum_range (fun j ↦ q ^ j) (m + 1), ← qNumber_def]

/-- Summing $q^{L(\pi_{-(m+1), i})}$ over all insertion spaces `i : Fin (m + 1)` yields
$q^{m+1} [m + 1]_q \, q^{L(\pi)}$ in any semiring `R`. -/
theorem sum_pow_rootLength_insertNegMax {m : ℕ} (π : SignedPerm m) (q : R) :
    (∑ i : Fin (m + 1), q ^ rootLength (insertNegMax π i)) =
      q ^ (m + 1) * qNumber (m + 1) q * q ^ rootLength π := by
  calc
    (∑ i : Fin (m + 1), q ^ rootLength (insertNegMax π i))
      = ∑ i : Fin (m + 1), (q ^ (m + 1) * q ^ i.val) * q ^ rootLength π := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [rootLength_insertNegMax, pow_add, pow_add]
    _ = (∑ i : Fin (m + 1), q ^ (m + 1) * q ^ i.val) * q ^ rootLength π :=
          (Finset.sum_mul _ _ _).symm
    _ = q ^ (m + 1) * (∑ i : Fin (m + 1), q ^ i.val) * q ^ rootLength π := by
          rw [← Finset.mul_sum]
    _ = q ^ (m + 1) * qNumber (m + 1) q * q ^ rootLength π := by
          rw [Fin.sum_univ_eq_sum_range (fun j ↦ q ^ j) (m + 1), ← qNumber_def]

/-- Combined positive and negative insertion sum
$\sum_{i=0}^m (q^{L(\pi_{m+1, i})} + q^{L(\pi_{-(m+1), i})}) =
([m + 1]_q + q^{m+1}[m + 1]_q) q^{L(\pi)}$ in any semiring `R`. -/
theorem sum_pow_rootLength_insertPosMax_add_insertNegMax {m : ℕ} (π : SignedPerm m) (q : R) :
    (∑ i : Fin (m + 1),
        (q ^ rootLength (insertPosMax π i) + q ^ rootLength (insertNegMax π i))) =
      (qNumber (m + 1) q + q ^ (m + 1) * qNumber (m + 1) q) * q ^ rootLength π := by
  rw [Finset.sum_add_distrib, sum_pow_rootLength_insertPosMax,
    sum_pow_rootLength_insertNegMax, ← add_mul]

/-- Combined positive and negative insertion sum simplified via $[m + 1]_q + q^{m+1}[m + 1]_q =
[2(m + 1)]_q$ in any semiring `R`. -/
theorem sum_pow_rootLength_insert_eq_qNumber_two_mul {m : ℕ} (π : SignedPerm m) (q : R) :
    (∑ i : Fin (m + 1),
        (q ^ rootLength (insertPosMax π i) + q ^ rootLength (insertNegMax π i))) =
      qNumber (2 * (m + 1)) q * q ^ rootLength π := by
  rw [sum_pow_rootLength_insertPosMax_add_insertNegMax, qNumber_add_pow_mul, ← two_mul]

/-- Recursive generating-function identity
$\sum_{w \in B_{m+1}} q^{L(w)} = [2(m + 1)]_q \sum_{\tau \in B_m} q^{L(\tau)}$ over any semiring
`R`, obtained by partitioning $B_{m+1}$ along `insertMaxSignedEquiv`. -/
theorem sum_pow_rootLength_succ (m : ℕ) (q : R) :
    (∑ w : SignedPerm (m + 1), q ^ rootLength w) =
      qNumber (2 * (m + 1)) q * ∑ τ : SignedPerm m, q ^ rootLength τ := by
  rw [← Equiv.sum_comp (insertMaxSignedEquiv m) (fun w ↦ q ^ rootLength w)]
  simp only [insertMaxSignedEquiv_apply, Fintype.sum_prod_type]
  have hinner : ∀ τ : SignedPerm m,
      (∑ b : Bool, ∑ i : Fin (m + 1), q ^ rootLength (insertMaxSigned τ b i)) =
        qNumber (2 * (m + 1)) q * q ^ rootLength τ := by
    intro τ
    rw [Fintype.sum_bool, add_comm, ← Finset.sum_add_distrib]
    exact sum_pow_rootLength_insert_eq_qNumber_two_mul τ q
  simp_rw [hinner]
  rw [← Finset.mul_sum]

end RootLengthInsertionSumSemiring

section RootLengthInsertionSumCommSemiring

variable {R : Type*} [CommSemiring R]

/-- Poincaré–Mahonian generating-function product formula for `rootLength` on the hyperoctahedral
group `SignedPerm n` over any commutative semiring `R`:
$$\sum_{w \in B_n} q^{L(w)} = \prod_{i=1}^n [2i]_q.$$ -/
theorem sum_pow_rootLength_eq_prod_qNumber (n : ℕ) (q : R) :
    (∑ w : SignedPerm n, q ^ rootLength w) =
      ∏ i ∈ Finset.Icc 1 n, qNumber (2 * i) q := by
  induction n with
  | zero =>
    have huniv : (Finset.univ : Finset (SignedPerm 0)) = {1} := by
      ext w
      simp [eq_one_of_forall_signedVal fun k : Fin 0 ↦ k.elim0]
    rw [huniv, Finset.sum_singleton, rootLength_one, pow_zero]
    simp
  | succ m ih =>
    rw [sum_pow_rootLength_succ, ih, mul_comm, ← Finset.prod_Icc_succ_top (Nat.le_add_left 1 m)]

end RootLengthInsertionSumCommSemiring

end Papers.arxiv_2307_05198
