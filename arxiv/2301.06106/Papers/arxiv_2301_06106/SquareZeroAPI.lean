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

import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Basis Action API, Square-Zero Proofs, and Section 3 Examples

This module establishes the explicit basis-vector action formulas for the perturbation matrices
`matN`, `matN'` and the perturbed matrices `matT`, `matT'`, proves the explicit `eOne`-sum
expansion of `matN'`, proves that `matN` and `matN'` are square-zero over arbitrary rings (and
nonzero over nontrivial rings), and verifies the concrete 4x4 and 6x6 torsion-nilpotent
decompositions. All results rely only on standard Lean axioms.

## Main declarations

* `Papers.arxiv_2301_06106.matN_mulVec_single`: six-regime action of `matN n s r` on standard
  basis vectors `Pi.single j 1`, with per-regime corollaries.
* `Papers.arxiv_2301_06106.matN'_eq_sum`: explicit `eOne`-sum formula for `matN' n s r` derived
  by `signDiag` conjugation.
* `Papers.arxiv_2301_06106.matN'_mulVec_single`, `matT_mulVec_single`, `matT'_mulVec_single`:
  six-regime basis actions for `matN'`, `matT`, and `matT'` with per-regime corollaries.
* `Papers.arxiv_2301_06106.matN_sq_eq_zero`, `matN'_sq_eq_zero`: square-zero property of `matN`
  and `matN'` over any ring, plus `matN_ne_zero` and `matN'_ne_zero` over nontrivial rings.
* `Papers.arxiv_2301_06106.example_3_1_decomp`, `example_3_2_decomp`: concrete 4x4 and 6x6
  decompositions with explicit matrix entries, characteristic polynomials, torsion orders, and
  `IsTorsionNilpotentDecomp` witnesses.

## Source correspondence

* Section 3, Examples 3.1 and 3.2 (`main.tex:241-304`): `example_3_1_decomp`, `example_3_2_decomp`.
* Section 3, Definition `\label{nilp}` (`main.tex:315-317`): `matN'_eq_sum`.
* Section 3, Proposition 3.4 (`\label{nilp2}`, `main.tex:332-362`): `matN_mulVec_single`,
  `matN_sq_eq_zero`, `matN'_sq_eq_zero`, `matN_ne_zero`, `matN'_ne_zero`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_06106

open PaperLib Polynomial
open scoped Matrix

section SumActionHelpers

private lemma sum_eOne_mulVec_single {n : ℕ} {R : Type*} [Ring R]
    (a b : ℕ) (f : ℕ → ℕ) (j : Fin n) :
    (∑ i ∈ Finset.Icc a b, eOne (R := R) n (f i) i) *ᵥ Pi.single j 1 =
      if h : a ≤ j.1 + 1 ∧ j.1 + 1 ≤ b ∧ 1 ≤ f (j.1 + 1) ∧ f (j.1 + 1) ≤ n then
        Pi.single ⟨f (j.1 + 1) - 1, by omega⟩ 1
      else 0 := by
  ext k
  rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
  · rw [Pi.single_eq_same, mul_one, Matrix.sum_apply]
    by_cases hj : a ≤ j.1 + 1 ∧ j.1 + 1 ≤ b
    · rw [Finset.sum_eq_single (j.1 + 1)]
      · rw [eOne_apply]
        by_cases hf : 1 ≤ f (j.1 + 1) ∧ f (j.1 + 1) ≤ n
        · rw [dite_eq_left ⟨hj.1, hj.2, hf.1, hf.2⟩, Pi.single_apply]
          by_cases hk : k.1 + 1 = f (j.1 + 1)
          · rw [ite_eq_left ⟨hk, rfl⟩, ite_eq_left (Fin.ext (by dsimp; omega))]
          · rw [ite_eq_right (fun h ↦ hk h.1), ite_eq_right]
            intro h; have := congrArg Fin.val h; dsimp at this; omega
        · rw [dite_eq_right (fun h ↦ hf ⟨h.2.2.1, h.2.2.2⟩), Pi.zero_apply]
          split_ifs with hk
          · exact absurd ⟨by omega, by omega⟩ hf
          · rfl
      · intro i _ hij
        rw [eOne_apply]; split_ifs with h
        · exact absurd h.2.symm hij
        · rfl
      · intro hmem; exact absurd (Finset.mem_Icc.mpr hj) hmem
    · rw [dite_eq_right (fun h ↦ hj ⟨h.1, h.2.1⟩), Pi.zero_apply]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_Icc] at hi; rw [eOne_apply]; split_ifs with h
      · exact absurd ⟨by omega, by omega⟩ hj
      · rfl
  · intro m _ hmj; rw [Pi.single_eq_of_ne hmj, mul_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

end SumActionHelpers

section MatNAction

variable {R : Type*} [Ring R]

/-- Six-regime action of `matN n s r` on a standard basis vector `Pi.single j 1` for `s ≥ 1`. -/
theorem matN_mulVec_single {n s r : ℕ} (hs : 1 ≤ s) (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) (j : Fin n) :
    matN (R := R) n s r *ᵥ Pi.single j 1 =
      if h1 : j.1 + 1 ≤ n - 2 * s - r - 1 then 0
      else if h2 : j.1 + 1 ≤ n - s - r - 2 then
        Pi.single ⟨j.1 + 1, by omega⟩ 1 + Pi.single ⟨j.1 + 1 + s + r + 1, by omega⟩ 1
      else if h3 : j.1 + 1 = n - s - r - 1 then
        Pi.single ⟨0, by omega⟩ 1
      else if h4 : j.1 + 1 ≤ n - s - 1 then 0
      else if h5 : j.1 + 1 ≤ n - 1 then
        -Pi.single ⟨j.1 + 1, by omega⟩ 1 - Pi.single ⟨j.1 - s - r, by omega⟩ 1
      else
        -Pi.single ⟨0, by omega⟩ 1 := by
  rw [matN_of_ne_zero n (by omega) r]
  simp only [Finset.sum_add_distrib, Matrix.sub_mulVec, Matrix.add_mulVec,
    sum_eOne_mulVec_single, eOne_mulVec_single]
  by_cases h1 : j.1 + 1 ≤ n - 2 * s - r - 1
  · rw [dite_eq_left h1, dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega)]; abel
  · rw [dite_eq_right h1]
    by_cases h2 : j.1 + 1 ≤ n - s - r - 2
    · rw [dite_eq_left h2, dite_eq_left (by omega), dite_eq_left (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega)]
      simp only [add_zero, sub_zero]
      exact congrArg₂ (· + ·) (congrArg (Pi.single · 1) (Fin.ext rfl))
        (congrArg (Pi.single · 1) (Fin.ext (by dsimp; omega)))
    · rw [dite_eq_right h2]
      by_cases h3 : j.1 + 1 = n - s - r - 1
      · rw [dite_eq_left h3, dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega)]
        simp only [add_zero, zero_add, sub_zero]
      · rw [dite_eq_right h3]
        by_cases h4 : j.1 + 1 ≤ n - s - 1
        · rw [dite_eq_left h4, dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by omega)]; abel
        · rw [dite_eq_right h4]
          by_cases h5 : j.1 + 1 ≤ n - 1
          · rw [dite_eq_left h5, dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_left (by omega),
              dite_eq_right (by omega)]
            have ha : (⟨j.1 + 1 + 1 - 1, by omega⟩ : Fin n) = ⟨j.1 + 1, by omega⟩ := rfl
            have hb : (⟨j.1 + 1 + 1 - s - r - 1 - 1, by omega⟩ : Fin n) =
                ⟨j.1 - s - r, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [ha, hb]; abel
          · rw [dite_eq_right h5, dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_left (by omega)]; abel

/-- Action of `matN n s r` in the first zero regime `j.1 + 1 ≤ n - 2 * s - r - 1`. -/
theorem matN_mulVec_single_of_le_first {n s r : ℕ} (hs : 1 ≤ s) (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) {j : Fin n} (hj : j.1 + 1 ≤ n - 2 * s - r - 1) :
    matN (R := R) n s r *ᵥ Pi.single j 1 = 0 := by
  rw [matN_mulVec_single hs hns hnr, dite_eq_left hj]

/-- Action of `matN n s r` for `n - 2 * s - r ≤ j.1 + 1 ≤ n - s - r - 2`. -/
theorem matN_mulVec_single_of_mem_first {n s r : ℕ} (hs : 1 ≤ s) (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) {j : Fin n} (hj1 : n - 2 * s - r ≤ j.1 + 1)
    (hj2 : j.1 + 1 ≤ n - s - r - 2) :
    matN (R := R) n s r *ᵥ Pi.single j 1 =
      Pi.single ⟨j.1 + 1, by omega⟩ 1 + Pi.single ⟨j.1 + 1 + s + r + 1, by omega⟩ 1 := by
  rw [matN_mulVec_single hs hns hnr, dite_eq_right (by omega), dite_eq_left hj2]

/-- Action of `matN n s r` at `j.1 + 1 = n - s - r - 1`. -/
theorem matN_mulVec_single_mid {n s r : ℕ} (hs : 1 ≤ s) (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) {j : Fin n} (hj : j.1 + 1 = n - s - r - 1) :
    matN (R := R) n s r *ᵥ Pi.single j 1 = Pi.single ⟨0, by omega⟩ 1 := by
  rw [matN_mulVec_single hs hns hnr, dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_left hj]

/-- Action of `matN n s r` in the middle zero regime `n - s - r ≤ j.1 + 1 ≤ n - s - 1`. -/
theorem matN_mulVec_single_of_mem_gap {n s r : ℕ} (hs : 1 ≤ s) (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) {j : Fin n} (hj1 : n - s - r ≤ j.1 + 1)
    (hj2 : j.1 + 1 ≤ n - s - 1) :
    matN (R := R) n s r *ᵥ Pi.single j 1 = 0 := by
  rw [matN_mulVec_single hs hns hnr, dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_left hj2]

/-- Action of `matN n s r` for `n - s ≤ j.1 + 1 ≤ n - 1`. -/
theorem matN_mulVec_single_of_mem_second {n s r : ℕ} (hs : 1 ≤ s) (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) {j : Fin n} (hj1 : n - s ≤ j.1 + 1) (hj2 : j.1 + 1 ≤ n - 1) :
    matN (R := R) n s r *ᵥ Pi.single j 1 =
      -Pi.single ⟨j.1 + 1, by omega⟩ 1 - Pi.single ⟨j.1 - s - r, by omega⟩ 1 := by
  rw [matN_mulVec_single hs hns hnr, dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hj2]

/-- Action of `matN n s r` at `j.1 + 1 = n`. -/
theorem matN_mulVec_single_last {n s r : ℕ} (hs : 1 ≤ s) (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) {j : Fin n} (hj : j.1 + 1 = n) :
    matN (R := R) n s r *ᵥ Pi.single j 1 = -Pi.single ⟨0, by omega⟩ 1 := by
  rw [matN_mulVec_single hs hns hnr, dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]

end MatNAction

section MatNPrimeAction

variable {R : Type*} [Ring R]

/-- Explicit `eOne`-sum formula for `matN' n s r` when `1 ≤ s`, obtained by conjugating `matN`
with `signDiag (n - 2 * s - r) (n - s - r - 1)`. -/
theorem matN'_eq_sum {n s r : ℕ} (hs : 1 ≤ s) (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) :
    matN' (R := R) n s r =
      ∑ i ∈ Finset.Icc (n - 2 * s - r) (n - s - r - 2),
          (eOne n (i + 1) i - eOne n (i + 1 + s + r + 1) i) -
        eOne n 1 (n - s - r - 1) -
      ∑ i ∈ Finset.Icc (n - s) (n - 1),
          (eOne n (i + 1) i - eOne n (i + 1 - s - r - 1) i) -
        eOne n 1 n := by
  rw [matN'_of_ne_zero n (by omega) r, matN_of_ne_zero n (by omega) r]
  set Q : Matrix (Fin n) (Fin n) R := signDiag (n - 2 * s - r) (n - s - r - 1)
  have h1 :
      Q * (∑ i ∈ Finset.Icc (n - 2 * s - r) (n - s - r - 2),
          (eOne n (i + 1) i + eOne n (i + 1 + s + r + 1) i)) * Q =
        ∑ i ∈ Finset.Icc (n - 2 * s - r) (n - s - r - 2),
          (eOne n (i + 1) i - eOne n (i + 1 + s + r + 1) i) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [mul_add, add_mul, signDiag_mul_eOne_mul_signDiag, signDiag_mul_eOne_mul_signDiag]
    split_ifs <;> first | omega | rw [sub_eq_add_neg]
  have h2 : Q * eOne n 1 (n - s - r - 1) * Q = -eOne n 1 (n - s - r - 1) := by
    rw [signDiag_mul_eOne_mul_signDiag]; split_ifs <;> first | omega | rfl
  have h3 :
      Q * (∑ i ∈ Finset.Icc (n - s) (n - 1),
          (eOne n (i + 1) i + eOne n (i + 1 - s - r - 1) i)) * Q =
        ∑ i ∈ Finset.Icc (n - s) (n - 1),
          (eOne n (i + 1) i - eOne n (i + 1 - s - r - 1) i) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [Finset.mem_Icc] at hi
    rw [mul_add, add_mul, signDiag_mul_eOne_mul_signDiag, signDiag_mul_eOne_mul_signDiag]
    split_ifs <;> first | omega | rw [sub_eq_add_neg]
  have h4 : Q * eOne n 1 n * Q = eOne n 1 n := by
    rw [signDiag_mul_eOne_mul_signDiag]; split_ifs <;> first | omega | rfl
  simp only [mul_sub, sub_mul, mul_add, add_mul, h1, h2, h3, h4, ← sub_eq_add_neg]

/-- Six-regime action of `matN' n s r` on a standard basis vector `Pi.single j 1` for `s ≥ 1`. -/
theorem matN'_mulVec_single {n s r : ℕ} (hs : 1 ≤ s) (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) (j : Fin n) :
    matN' (R := R) n s r *ᵥ Pi.single j 1 =
      if h1 : j.1 + 1 ≤ n - 2 * s - r - 1 then 0
      else if h2 : j.1 + 1 ≤ n - s - r - 2 then
        Pi.single ⟨j.1 + 1, by omega⟩ 1 - Pi.single ⟨j.1 + 1 + s + r + 1, by omega⟩ 1
      else if h3 : j.1 + 1 = n - s - r - 1 then
        -Pi.single ⟨0, by omega⟩ 1
      else if h4 : j.1 + 1 ≤ n - s - 1 then 0
      else if h5 : j.1 + 1 ≤ n - 1 then
        -Pi.single ⟨j.1 + 1, by omega⟩ 1 + Pi.single ⟨j.1 - s - r, by omega⟩ 1
      else
        -Pi.single ⟨0, by omega⟩ 1 := by
  rw [matN'_eq_sum hs hns hnr]
  simp only [Finset.sum_sub_distrib, Matrix.sub_mulVec,
    sum_eOne_mulVec_single, eOne_mulVec_single]
  by_cases h1 : j.1 + 1 ≤ n - 2 * s - r - 1
  · rw [dite_eq_left h1, dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
      dite_eq_right (by omega)]; abel
  · rw [dite_eq_right h1]
    by_cases h2 : j.1 + 1 ≤ n - s - r - 2
    · rw [dite_eq_left h2, dite_eq_left (by omega), dite_eq_left (by omega),
        dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
        dite_eq_right (by omega)]
      simp only [sub_zero]
      exact congrArg₂ (· - ·) (congrArg (Pi.single · 1) (Fin.ext rfl))
        (congrArg (Pi.single · 1) (Fin.ext (by dsimp; omega)))
    · rw [dite_eq_right h2]
      by_cases h3 : j.1 + 1 = n - s - r - 1
      · rw [dite_eq_left h3, dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_left (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
          dite_eq_right (by omega)]; abel
      · rw [dite_eq_right h3]
        by_cases h4 : j.1 + 1 ≤ n - s - 1
        · rw [dite_eq_left h4, dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
            dite_eq_right (by omega)]; abel
        · rw [dite_eq_right h4]
          by_cases h5 : j.1 + 1 ≤ n - 1
          · rw [dite_eq_left h5, dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_right (by omega), dite_eq_left (by omega), dite_eq_left (by omega),
              dite_eq_right (by omega)]
            have ha : (⟨j.1 + 1 + 1 - 1, by omega⟩ : Fin n) = ⟨j.1 + 1, by omega⟩ := rfl
            have hb : (⟨j.1 + 1 + 1 - s - r - 1 - 1, by omega⟩ : Fin n) =
                ⟨j.1 - s - r, by omega⟩ := Fin.ext (by dsimp; omega)
            rw [ha, hb]; abel
          · rw [dite_eq_right h5, dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega),
              dite_eq_left (by omega)]; abel

/-- Action of `matN' n s r` at `j.1 + 1 = n`. -/
theorem matN'_mulVec_single_last {n s r : ℕ} (hs : 1 ≤ s) (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) {j : Fin n} (hj : j.1 + 1 = n) :
    matN' (R := R) n s r *ᵥ Pi.single j 1 = -Pi.single ⟨0, by omega⟩ 1 := by
  rw [matN'_mulVec_single hs hns hnr, dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]

end MatNPrimeAction

section MatTAction

variable {R : Type*} [Ring R]

/-- Six-regime action of `matT n s r` on a standard basis vector `Pi.single j 1` for `s ≥ 1`. -/
theorem matT_mulVec_single {n s r : ℕ} (hs : 1 ≤ s) (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) (j : Fin n) :
    matT (R := R) n s r *ᵥ Pi.single j 1 =
      if h1 : j.1 + 1 ≤ n - 2 * s - r - 1 then Pi.single ⟨j.1 + 1, by omega⟩ 1
      else if h2 : j.1 + 1 ≤ n - s - r - 2 then
        -Pi.single ⟨j.1 + 1 + s + r + 1, by omega⟩ 1
      else if h3 : j.1 + 1 = n - s - r - 1 then
        Pi.single ⟨j.1 + 1, by omega⟩ 1 - Pi.single ⟨0, by omega⟩ 1
      else if h4 : j.1 + 1 ≤ n - s - 1 then Pi.single ⟨j.1 + 1, by omega⟩ 1
      else if h5 : j.1 + 1 ≤ n - 1 then
        Pi.single ⟨j.1 + 1, by omega⟩ 1 + Pi.single ⟨j.1 - s - r, by omega⟩ 1
      else Pi.single ⟨0, by omega⟩ 1 := by
  rw [matT_def, Matrix.sub_mulVec, singleJordanAndZeros_mulVec_single,
    matN_mulVec_single hs hns hnr]
  by_cases h1 : j.1 + 1 ≤ n - 2 * s - r - 1
  · rw [dite_eq_left h1, dite_eq_left h1, dite_eq_left (by omega), sub_zero]
  · rw [dite_eq_right h1, dite_eq_right h1]
    by_cases h2 : j.1 + 1 ≤ n - s - r - 2
    · rw [dite_eq_left h2, dite_eq_left h2, dite_eq_left (by omega)]; abel
    · rw [dite_eq_right h2, dite_eq_right h2]
      by_cases h3 : j.1 + 1 = n - s - r - 1
      · rw [dite_eq_left h3, dite_eq_left h3, dite_eq_left (by omega)]
      · rw [dite_eq_right h3, dite_eq_right h3]
        by_cases h4 : j.1 + 1 ≤ n - s - 1
        · rw [dite_eq_left h4, dite_eq_left h4, dite_eq_left (by omega), sub_zero]
        · rw [dite_eq_right h4, dite_eq_right h4]
          by_cases h5 : j.1 + 1 ≤ n - 1
          · rw [dite_eq_left h5, dite_eq_left h5, dite_eq_right (by omega)]; abel
          · rw [dite_eq_right h5, dite_eq_right h5, dite_eq_right (by omega), zero_sub, neg_neg]

/-- Action of `matT n s r` for `j.1 + 1 ≤ n - 2 * s - r - 1`. -/
theorem matT_mulVec_single_of_le_first {n s r : ℕ} (hs : 1 ≤ s) (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) {j : Fin n} (hj : j.1 + 1 ≤ n - 2 * s - r - 1) :
    matT (R := R) n s r *ᵥ Pi.single j 1 = Pi.single ⟨j.1 + 1, by omega⟩ 1 := by
  rw [matT_mulVec_single hs hns hnr, dite_eq_left hj]

/-- Action of `matT n s r` for `n - 2 * s - r ≤ j.1 + 1 ≤ n - s - r - 2`. -/
theorem matT_mulVec_single_of_mem_first {n s r : ℕ} (hs : 1 ≤ s) (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) {j : Fin n} (hj1 : n - 2 * s - r ≤ j.1 + 1)
    (hj2 : j.1 + 1 ≤ n - s - r - 2) :
    matT (R := R) n s r *ᵥ Pi.single j 1 = -Pi.single ⟨j.1 + 1 + s + r + 1, by omega⟩ 1 := by
  rw [matT_mulVec_single hs hns hnr, dite_eq_right (by omega), dite_eq_left hj2]

/-- Action of `matT n s r` at `j.1 + 1 = n - s - r - 1`. -/
theorem matT_mulVec_single_mid {n s r : ℕ} (hs : 1 ≤ s) (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) {j : Fin n} (hj : j.1 + 1 = n - s - r - 1) :
    matT (R := R) n s r *ᵥ Pi.single j 1 =
      Pi.single ⟨j.1 + 1, by omega⟩ 1 - Pi.single ⟨0, by omega⟩ 1 := by
  rw [matT_mulVec_single hs hns hnr, dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_left hj]

/-- Action of `matT n s r` for `n - s - r ≤ j.1 + 1 ≤ n - s - 1`. -/
theorem matT_mulVec_single_of_mem_gap {n s r : ℕ} (hs : 1 ≤ s) (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) {j : Fin n} (hj1 : n - s - r ≤ j.1 + 1)
    (hj2 : j.1 + 1 ≤ n - s - 1) :
    matT (R := R) n s r *ᵥ Pi.single j 1 = Pi.single ⟨j.1 + 1, by omega⟩ 1 := by
  rw [matT_mulVec_single hs hns hnr, dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_left hj2]

/-- Action of `matT n s r` for `n - s ≤ j.1 + 1 ≤ n - 1`. -/
theorem matT_mulVec_single_of_mem_second {n s r : ℕ} (hs : 1 ≤ s) (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) {j : Fin n} (hj1 : n - s ≤ j.1 + 1) (hj2 : j.1 + 1 ≤ n - 1) :
    matT (R := R) n s r *ᵥ Pi.single j 1 =
      Pi.single ⟨j.1 + 1, by omega⟩ 1 + Pi.single ⟨j.1 - s - r, by omega⟩ 1 := by
  rw [matT_mulVec_single hs hns hnr, dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hj2]

/-- Action of `matT n s r` at `j.1 + 1 = n`. -/
theorem matT_mulVec_single_last {n s r : ℕ} (hs : 1 ≤ s) (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) {j : Fin n} (hj : j.1 + 1 = n) :
    matT (R := R) n s r *ᵥ Pi.single j 1 = Pi.single ⟨0, by omega⟩ 1 := by
  rw [matT_mulVec_single hs hns hnr, dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]

/-- Six-regime action of `matT' n s r` on a standard basis vector `Pi.single j 1` for `s ≥ 1`. -/
theorem matT'_mulVec_single {n s r : ℕ} (hs : 1 ≤ s) (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) (j : Fin n) :
    matT' (R := R) n s r *ᵥ Pi.single j 1 =
      if h1 : j.1 + 1 ≤ n - 2 * s - r - 1 then Pi.single ⟨j.1 + 1, by omega⟩ 1
      else if h2 : j.1 + 1 ≤ n - s - r - 2 then
        Pi.single ⟨j.1 + 1 + s + r + 1, by omega⟩ 1
      else if h3 : j.1 + 1 = n - s - r - 1 then
        Pi.single ⟨j.1 + 1, by omega⟩ 1 + Pi.single ⟨0, by omega⟩ 1
      else if h4 : j.1 + 1 ≤ n - s - 1 then Pi.single ⟨j.1 + 1, by omega⟩ 1
      else if h5 : j.1 + 1 ≤ n - 1 then
        Pi.single ⟨j.1 + 1, by omega⟩ 1 - Pi.single ⟨j.1 - s - r, by omega⟩ 1
      else Pi.single ⟨0, by omega⟩ 1 := by
  rw [matT'_def, Matrix.sub_mulVec, singleJordanAndZeros_mulVec_single,
    matN'_mulVec_single hs hns hnr]
  by_cases h1 : j.1 + 1 ≤ n - 2 * s - r - 1
  · rw [dite_eq_left h1, dite_eq_left h1, dite_eq_left (by omega), sub_zero]
  · rw [dite_eq_right h1, dite_eq_right h1]
    by_cases h2 : j.1 + 1 ≤ n - s - r - 2
    · rw [dite_eq_left h2, dite_eq_left h2, dite_eq_left (by omega)]; abel
    · rw [dite_eq_right h2, dite_eq_right h2]
      by_cases h3 : j.1 + 1 = n - s - r - 1
      · rw [dite_eq_left h3, dite_eq_left h3, dite_eq_left (by omega), sub_neg_eq_add]
      · rw [dite_eq_right h3, dite_eq_right h3]
        by_cases h4 : j.1 + 1 ≤ n - s - 1
        · rw [dite_eq_left h4, dite_eq_left h4, dite_eq_left (by omega), sub_zero]
        · rw [dite_eq_right h4, dite_eq_right h4]
          by_cases h5 : j.1 + 1 ≤ n - 1
          · rw [dite_eq_left h5, dite_eq_left h5, dite_eq_right (by omega)]; abel
          · rw [dite_eq_right h5, dite_eq_right h5, dite_eq_right (by omega), zero_sub, neg_neg]

/-- Action of `matT' n s r` for `j.1 + 1 ≤ n - 2 * s - r - 1`. -/
theorem matT'_mulVec_single_of_le_first {n s r : ℕ} (hs : 1 ≤ s) (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) {j : Fin n} (hj : j.1 + 1 ≤ n - 2 * s - r - 1) :
    matT' (R := R) n s r *ᵥ Pi.single j 1 = Pi.single ⟨j.1 + 1, by omega⟩ 1 := by
  rw [matT'_mulVec_single hs hns hnr, dite_eq_left hj]

/-- Action of `matT' n s r` for `n - 2 * s - r ≤ j.1 + 1 ≤ n - s - r - 2`. -/
theorem matT'_mulVec_single_of_mem_first {n s r : ℕ} (hs : 1 ≤ s) (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) {j : Fin n} (hj1 : n - 2 * s - r ≤ j.1 + 1)
    (hj2 : j.1 + 1 ≤ n - s - r - 2) :
    matT' (R := R) n s r *ᵥ Pi.single j 1 = Pi.single ⟨j.1 + 1 + s + r + 1, by omega⟩ 1 := by
  rw [matT'_mulVec_single hs hns hnr, dite_eq_right (by omega), dite_eq_left hj2]

/-- Action of `matT' n s r` at `j.1 + 1 = n - s - r - 1`. -/
theorem matT'_mulVec_single_mid {n s r : ℕ} (hs : 1 ≤ s) (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) {j : Fin n} (hj : j.1 + 1 = n - s - r - 1) :
    matT' (R := R) n s r *ᵥ Pi.single j 1 =
      Pi.single ⟨j.1 + 1, by omega⟩ 1 + Pi.single ⟨0, by omega⟩ 1 := by
  rw [matT'_mulVec_single hs hns hnr, dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_left hj]

/-- Action of `matT' n s r` for `n - s - r ≤ j.1 + 1 ≤ n - s - 1`. -/
theorem matT'_mulVec_single_of_mem_gap {n s r : ℕ} (hs : 1 ≤ s) (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) {j : Fin n} (hj1 : n - s - r ≤ j.1 + 1)
    (hj2 : j.1 + 1 ≤ n - s - 1) :
    matT' (R := R) n s r *ᵥ Pi.single j 1 = Pi.single ⟨j.1 + 1, by omega⟩ 1 := by
  rw [matT'_mulVec_single hs hns hnr, dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_left hj2]

/-- Action of `matT' n s r` for `n - s ≤ j.1 + 1 ≤ n - 1`. -/
theorem matT'_mulVec_single_of_mem_second {n s r : ℕ} (hs : 1 ≤ s) (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) {j : Fin n} (hj1 : n - s ≤ j.1 + 1) (hj2 : j.1 + 1 ≤ n - 1) :
    matT' (R := R) n s r *ᵥ Pi.single j 1 =
      Pi.single ⟨j.1 + 1, by omega⟩ 1 - Pi.single ⟨j.1 - s - r, by omega⟩ 1 := by
  rw [matT'_mulVec_single hs hns hnr, dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_left hj2]

/-- Action of `matT' n s r` at `j.1 + 1 = n`. -/
theorem matT'_mulVec_single_last {n s r : ℕ} (hs : 1 ≤ s) (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) {j : Fin n} (hj : j.1 + 1 = n) :
    matT' (R := R) n s r *ᵥ Pi.single j 1 = Pi.single ⟨0, by omega⟩ 1 := by
  rw [matT'_mulVec_single hs hns hnr, dite_eq_right (by omega), dite_eq_right (by omega),
    dite_eq_right (by omega), dite_eq_right (by omega), dite_eq_right (by omega)]

end MatTAction

section SquareZeroProp

variable {R : Type*} [Ring R]

/-- The perturbation matrix `matN n s r` is square-zero over any ring whenever
`2 * (s + 1) ≤ n` and `1 + 2 * s + r < n`. -/
theorem matN_sq_eq_zero {n s r : ℕ} (hns : 2 * (s + 1) ≤ n) (hnr : 1 + 2 * s + r < n) :
    (matN (R := R) n s r) ^ 2 = 0 := by
  by_cases hs : s = 0
  · subst hs; rw [sq, matN_zero, neg_mul_neg, eOne_mul_eOne]; split_ifs <;> first | omega | rfl
  · have hs1 : 1 ≤ s := by omega
    rw [matrix_eq_iff_mulVec_single]
    intro j
    rw [sq, ← Matrix.mulVec_mulVec, Matrix.zero_mulVec]
    by_cases h1 : j.1 + 1 ≤ n - 2 * s - r - 1
    · rw [matN_mulVec_single_of_le_first hs1 hns hnr h1, Matrix.mulVec_zero]
    · by_cases h2 : j.1 + 1 ≤ n - s - r - 2
      · rw [matN_mulVec_single_of_mem_first hs1 hns hnr (by omega) h2, Matrix.mulVec_add]
        by_cases h2b : j.1 + 1 < n - s - r - 2
        · rw [matN_mulVec_single_of_mem_first hs1 hns hnr (by dsimp; omega) (by dsimp; omega),
            matN_mulVec_single_of_mem_second hs1 hns hnr (by dsimp; omega) (by dsimp; omega)]
          have hfin1 : (⟨j.1 + 1 + 1, by omega⟩ : Fin n) =
              ⟨j.1 + 1 + s + r + 1 - s - r, by omega⟩ := Fin.ext (by dsimp; omega)
          have hfin2 : (⟨j.1 + 1 + 1 + s + r + 1, by omega⟩ : Fin n) =
              ⟨j.1 + 1 + s + r + 1 + 1, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin1, hfin2]; abel
        · rw [matN_mulVec_single_mid hs1 hns hnr (by dsimp; omega),
            matN_mulVec_single_last hs1 hns hnr (by dsimp; omega)]; abel
      · by_cases h3 : j.1 + 1 = n - s - r - 1
        · rw [matN_mulVec_single_mid hs1 hns hnr h3,
            matN_mulVec_single_of_le_first hs1 hns hnr (by dsimp; omega)]
        · by_cases h4 : j.1 + 1 ≤ n - s - 1
          · rw [matN_mulVec_single_of_mem_gap hs1 hns hnr (by omega) h4, Matrix.mulVec_zero]
          · by_cases h5 : j.1 + 1 ≤ n - 1
            · rw [matN_mulVec_single_of_mem_second hs1 hns hnr (by omega) h5,
                Matrix.mulVec_sub, Matrix.mulVec_neg]
              by_cases h5b : j.1 + 1 < n - 1
              · rw [matN_mulVec_single_of_mem_second hs1 hns hnr
                    (by dsimp; omega) (by dsimp; omega),
                  matN_mulVec_single_of_mem_first hs1 hns hnr
                    (by dsimp; omega) (by dsimp; omega)]
                have hfin1 : (⟨j.1 + 1 + 1, by omega⟩ : Fin n) =
                    ⟨j.1 - s - r + 1 + s + r + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                have hfin2 : (⟨j.1 + 1 - s - r, by omega⟩ : Fin n) =
                    ⟨j.1 - s - r + 1, by omega⟩ := Fin.ext (by dsimp; omega)
                rw [hfin1, hfin2]; abel
              · rw [matN_mulVec_single_last hs1 hns hnr (by dsimp; omega),
                  matN_mulVec_single_mid hs1 hns hnr (by dsimp; omega)]; abel
            · rw [matN_mulVec_single_last hs1 hns hnr (by omega), Matrix.mulVec_neg,
                matN_mulVec_single_of_le_first hs1 hns hnr (by dsimp; omega), neg_zero]

/-- The conjugate perturbation matrix `matN' n s r` is square-zero over any ring whenever
`2 * (s + 1) ≤ n` and `1 + 2 * s + r < n`. -/
theorem matN'_sq_eq_zero {n s r : ℕ} (hns : 2 * (s + 1) ≤ n) (hnr : 1 + 2 * s + r < n) :
    (matN' (R := R) n s r) ^ 2 = 0 := by
  by_cases hs : s = 0
  · subst hs; rw [matN'_zero, ← matN_zero n r]; exact matN_sq_eq_zero hns hnr
  · rw [matN'_of_ne_zero n hs r]
    set Q : Matrix (Fin n) (Fin n) R := signDiag (n - 2 * s - r) (n - s - r - 1)
    have hsq : (matN (R := R) n s r) * matN n s r = 0 := by
      simpa [sq] using matN_sq_eq_zero (R := R) hns hnr
    calc
      (Q * matN n s r * Q) ^ 2 = Q * matN n s r * Q * (Q * matN n s r * Q) := sq _
      _ = Q * matN n s r * (Q * Q) * matN n s r * Q := by simp only [mul_assoc]
      _ = Q * (matN n s r * matN n s r) * Q := by
          rw [signDiag_mul_self, mul_one]; simp only [mul_assoc]
      _ = 0 := by rw [hsq, mul_zero, zero_mul]

/-- Over a nontrivial ring, `matN n s r` is nonzero whenever `2 * (s + 1) ≤ n` and
`1 + 2 * s + r < n`, so its nilpotency index is exactly `2`. -/
theorem matN_ne_zero [Nontrivial R] {n s r : ℕ} (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) : matN (R := R) n s r ≠ 0 := by
  intro hzero
  have hcol : matN (R := R) n s r *ᵥ Pi.single ⟨n - 1, by omega⟩ 1 =
      -Pi.single ⟨0, by omega⟩ 1 := by
    by_cases hs : s = 0
    · subst hs
      rw [matN_zero, Matrix.neg_mulVec, eOne_mulVec_single, dite_eq_left (by dsimp; omega)]
    · exact matN_mulVec_single_last (by omega) hns hnr (by dsimp; omega)
  rw [hzero, Matrix.zero_mulVec] at hcol
  have h0 := congrFun hcol ⟨0, by omega⟩; simp at h0

/-- Over a nontrivial ring, `matN' n s r` is nonzero whenever `2 * (s + 1) ≤ n` and
`1 + 2 * s + r < n`, so its nilpotency index is exactly `2`. -/
theorem matN'_ne_zero [Nontrivial R] {n s r : ℕ} (hns : 2 * (s + 1) ≤ n)
    (hnr : 1 + 2 * s + r < n) : matN' (R := R) n s r ≠ 0 := by
  intro hzero
  have hcol : matN' (R := R) n s r *ᵥ Pi.single ⟨n - 1, by omega⟩ 1 =
      -Pi.single ⟨0, by omega⟩ 1 := by
    by_cases hs : s = 0
    · subst hs
      rw [matN'_zero, Matrix.neg_mulVec, eOne_mulVec_single, dite_eq_left (by dsimp; omega)]
    · exact matN'_mulVec_single_last (by omega) hns hnr (by dsimp; omega)
  rw [hzero, Matrix.zero_mulVec] at hcol
  have h0 := congrFun hcol ⟨0, by omega⟩; simp at h0

end SquareZeroProp

section CompanionHelpers

private lemma companion_X_pow_sub_one_mulVec_single {n : ℕ} {R : Type*} [Ring R] (hn : 1 ≤ n)
    (j : Fin n) :
    Matrix.companion n (Polynomial.X ^ n - 1 : R[X]) *ᵥ Pi.single j 1 =
      Pi.single ⟨(j.1 + 1) % n, Nat.mod_lt _ (by omega)⟩ 1 := by
  rw [companion_X_pow_sub_one hn, Matrix.add_mulVec, singleJordanAndZeros_mulVec_single,
    eOne_mulVec_single]
  by_cases hj : j.1 + 1 < n
  · rw [dite_eq_left (by omega), dite_eq_right (by omega), add_zero]
    exact congrArg (Pi.single · 1) (Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt hj]))
  · rw [dite_eq_right (by omega), dite_eq_left (by omega), zero_add]
    exact congrArg (Pi.single · 1)
      (Fin.ext (by dsimp; rw [show j.1 + 1 = n by omega, Nat.mod_self]))

/-- Over any ring, `Matrix.companion n (X ^ n - 1)` has `n`-th power equal to `1` for `n ≥ 1`. -/
theorem companion_X_pow_sub_one_pow_eq_one {n : ℕ} {R : Type*} [Ring R] (hn : 1 ≤ n) :
    (Matrix.companion n (Polynomial.X ^ n - 1 : R[X])) ^ n = 1 := by
  have hpow : ∀ (k : ℕ) (j : Fin n),
      (Matrix.companion n (Polynomial.X ^ n - 1 : R[X])) ^ k *ᵥ Pi.single j 1 =
        Pi.single ⟨(j.1 + k) % n, Nat.mod_lt _ (by omega)⟩ 1 := by
    intro k
    induction k with
    | zero =>
      intro j; rw [pow_zero, Matrix.one_mulVec]
      exact congrArg (Pi.single · 1) (Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt j.2]))
    | succ k ih =>
      intro j
      rw [pow_succ', ← Matrix.mulVec_mulVec, ih, companion_X_pow_sub_one_mulVec_single hn]
      exact congrArg (Pi.single · 1) (Fin.ext (by dsimp; rw [Nat.mod_add_mod, add_assoc]))
  rw [matrix_eq_iff_mulVec_single]
  intro j
  rw [hpow n j, Matrix.one_mulVec]
  exact congrArg (Pi.single · 1) (Fin.ext (by dsimp; rw [Nat.add_mod_right, Nat.mod_eq_of_lt j.2]))

/-- Over any commutative ring, `Matrix.companion n (X ^ n - 1)` has characteristic polynomial
`X ^ n - 1` whenever `1 ≤ n`. -/
theorem charpoly_companion_X_pow_sub_one {n : ℕ} {R : Type*} [CommRing R] (hn : 1 ≤ n) :
    (Matrix.companion n (Polynomial.X ^ n - 1 : R[X])).charpoly = Polynomial.X ^ n - 1 := by
  refine Matrix.charpoly_companion_of_coeff ?_ ?_
  · rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_one,
      ite_eq_right (by omega), sub_zero]
  · refine (Polynomial.degree_sub_le _ _).trans (max_le (Polynomial.degree_X_pow_le n) ?_)
    exact Polynomial.degree_one_le.trans (WithBot.coe_le_coe.mpr (by omega))

private lemma decomp_summary_of_isSimilar {n s r : ℕ} {R : Type*} [CommRing R]
    (hns : 2 * (s + 1) ≤ n) (hnr : 1 + 2 * s + r < n)
    (hsim : Matrix.IsSimilar (matT (R := R) n s r)
      (Matrix.companion n (Polynomial.X ^ n - 1 : R[X]))) :
    (matN (R := R) n s r) ^ 2 = 0 ∧
      (matT (R := R) n s r).charpoly = Polynomial.X ^ n - 1 ∧
      (matT (R := R) n s r) ^ n = 1 ∧
      IsTorsionNilpotentDecomp (singleJordanAndZeros (R := R) n s) 2 := by
  have hNsq : (matN (R := R) n s r) ^ 2 = 0 := matN_sq_eq_zero hns hnr
  have hchar : (matT (R := R) n s r).charpoly = Polynomial.X ^ n - 1 := by
    rw [hsim.charpoly_eq, charpoly_companion_X_pow_sub_one (by omega)]
  have hTpow : (matT (R := R) n s r) ^ n = 1 := by
    obtain ⟨P, hP⟩ := hsim.pow n
    rw [companion_X_pow_sub_one_pow_eq_one (by omega)] at hP
    calc
      (matT (R := R) n s r) ^ n = P.inv * (P.val * (matT (R := R) n s r) ^ n * P.inv) * P.val := by
        simp [mul_assoc]
      _ = P.inv * 1 * P.val := by rw [hP]
      _ = 1 := by simp
  exact ⟨hNsq, hchar, hTpow,
    ⟨matT n s r, matN n s r, isOfFinOrder_iff_pow_eq_one.mpr ⟨n, by omega, hTpow⟩,
      hNsq, by rw [matT_def, sub_add_cancel]⟩⟩

end CompanionHelpers

section ConcreteExamples

private def example31P {R : Type*} [Ring R] : Matrix (Fin 4) (Fin 4) R :=
  !![0, 1, 0, -1; 0, 0, 1, 0; 0, 0, 0, 1; 1, 0, 0, 0]

private def example31PInv {R : Type*} [Ring R] : Matrix (Fin 4) (Fin 4) R :=
  !![0, 0, 0, 1; 1, 0, 1, 0; 0, 1, 0, 0; 0, 0, 1, 0]

private lemma example31_matT_isSimilar {R : Type*} [Ring R] :
    Matrix.IsSimilar (matT (R := R) 4 1 0)
      (Matrix.companion 4 (Polynomial.X ^ 4 - 1 : R[X])) := by
  have hmul1 : (example31PInv (R := R)) * example31P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [example31P, example31PInv, Matrix.mul_apply, Fin.sum_univ_four]
  have hmul2 : (example31P (R := R)) * example31PInv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [example31P, example31PInv, Matrix.mul_apply, Fin.sum_univ_four]
  refine ⟨⟨example31PInv, example31P, hmul1, hmul2⟩, ?_⟩
  have hTP : matT (R := R) 4 1 0 * example31P =
      example31P * Matrix.companion 4 (Polynomial.X ^ 4 - 1 : R[X]) := by
    have hP0 : example31P (R := R) *ᵥ Pi.single 0 1 = Pi.single 3 1 := by
      ext i; fin_cases i <;> simp [example31P, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hP1 : example31P (R := R) *ᵥ Pi.single 1 1 = Pi.single 0 1 := by
      ext i; fin_cases i <;> simp [example31P, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hP2 : example31P (R := R) *ᵥ Pi.single 2 1 = Pi.single 1 1 := by
      ext i; fin_cases i <;> simp [example31P, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hP3 : example31P (R := R) *ᵥ Pi.single 3 1 = Pi.single 2 1 - Pi.single 0 1 := by
      ext i; fin_cases i <;> simp [example31P, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    have hT0 : matT (R := R) 4 1 0 *ᵥ Pi.single 0 1 = Pi.single 1 1 :=
      matT_mulVec_single_of_le_first (by omega) (by omega) (by omega) (by decide)
    have hT1 : matT (R := R) 4 1 0 *ᵥ Pi.single 1 1 = Pi.single 2 1 - Pi.single 0 1 :=
      matT_mulVec_single_mid (by omega) (by omega) (by omega) (by decide)
    have hT2 : matT (R := R) 4 1 0 *ᵥ Pi.single 2 1 = Pi.single 3 1 + Pi.single 1 1 :=
      matT_mulVec_single_of_mem_second (by omega) (by omega) (by omega) (by decide) (by decide)
    have hT3 : matT (R := R) 4 1 0 *ᵥ Pi.single 3 1 = Pi.single 0 1 :=
      matT_mulVec_single_last (by omega) (by omega) (by omega) (by decide)
    rw [matrix_eq_iff_mulVec_single]; intro j
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      companion_X_pow_sub_one_mulVec_single (by omega)]
    fin_cases j
    · change matT 4 1 0 *ᵥ (example31P *ᵥ Pi.single 0 1) = example31P *ᵥ Pi.single 1 1
      rw [hP0, hT3, hP1]
    · change matT 4 1 0 *ᵥ (example31P *ᵥ Pi.single 1 1) = example31P *ᵥ Pi.single 2 1
      rw [hP1, hT0, hP2]
    · change matT 4 1 0 *ᵥ (example31P *ᵥ Pi.single 2 1) = example31P *ᵥ Pi.single 3 1
      rw [hP2, hT1, hP3]
    · change matT 4 1 0 *ᵥ (example31P *ᵥ Pi.single 3 1) = example31P *ᵥ Pi.single 0 1
      rw [hP3, Matrix.mulVec_sub, hT2, hT0, hP0]; abel
  calc
    example31PInv * matT (R := R) 4 1 0 * example31P
        = example31PInv * (matT (R := R) 4 1 0 * example31P) := mul_assoc _ _ _
    _ = (example31PInv * example31P) * Matrix.companion 4 (Polynomial.X ^ 4 - 1 : R[X]) := by
          rw [hTP, mul_assoc]
    _ = Matrix.companion 4 (Polynomial.X ^ 4 - 1 : R[X]) := by rw [hmul1, one_mul]

/-- Concrete 4x4 torsion-nilpotent decomposition for `n = 4`, `s = 1`, `r = 0` over any
commutative ring: square-zero perturbation with explicit entries, characteristic polynomial
`X ^ 4 - 1`, fourth power equal to `1`, and `IsTorsionNilpotentDecomp` witness. -/
theorem example_3_1_decomp {R : Type*} [CommRing R] :
    (matN (R := R) 4 1 0) ^ 2 = 0 ∧
      (matT (R := R) 4 1 0).charpoly = Polynomial.X ^ 4 - 1 ∧
      (matT (R := R) 4 1 0) ^ 4 = 1 ∧
      IsTorsionNilpotentDecomp (singleJordanAndZeros (R := R) 4 1) 2 ∧
      matN (R := R) 4 1 0 =
        !![0, 1, 0, -1; 0, 0, -1, 0; 0, 0, 0, 0; 0, 0, -1, 0] := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    decomp_summary_of_isSimilar (by omega) (by omega) (example31_matT_isSimilar (R := R))
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [matrix_eq_iff_mulVec_single]; intro j
  rw [matN_mulVec_single (by omega) (by omega) (by omega)]
  ext i; fin_cases j <;> fin_cases i <;> simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private def example32P {R : Type*} [Ring R] : Matrix (Fin 6) (Fin 6) R :=
  !![0, -1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 1; 1, 0, 0, 1, 0, 0;
     0, 1, 0, 0, 1, 0; 0, 0, 1, 0, 0, 1; 0, 0, 0, 1, 0, 0]

private def example32PInv {R : Type*} [Ring R] : Matrix (Fin 6) (Fin 6) R :=
  !![0, 0, 1, 0, 0, -1; -1, 0, 0, 0, 0, 0; 0, -1, 0, 0, 1, 0;
     0, 0, 0, 0, 0, 1; 1, 0, 0, 1, 0, 0; 0, 1, 0, 0, 0, 0]

private lemma example32_matT_isSimilar {R : Type*} [Ring R] :
    Matrix.IsSimilar (matT (R := R) 6 2 0)
      (Matrix.companion 6 (Polynomial.X ^ 6 - 1 : R[X])) := by
  have hmul1 : (example32PInv (R := R)) * example32P = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [example32P, example32PInv, Matrix.mul_apply, Fin.sum_univ_six]
  have hmul2 : (example32P (R := R)) * example32PInv = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [example32P, example32PInv, Matrix.mul_apply, Fin.sum_univ_six]
  refine ⟨⟨example32PInv, example32P, hmul1, hmul2⟩, ?_⟩
  have hTP : matT (R := R) 6 2 0 * example32P =
      example32P * Matrix.companion 6 (Polynomial.X ^ 6 - 1 : R[X]) := by
    have hP0 : example32P (R := R) *ᵥ Pi.single 0 1 = Pi.single 2 1 := by
      ext i; fin_cases i <;> simp [example32P, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    have hP1 : example32P (R := R) *ᵥ Pi.single 1 1 = Pi.single 3 1 - Pi.single 0 1 := by
      ext i; fin_cases i <;> simp [example32P, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    have hP2 : example32P (R := R) *ᵥ Pi.single 2 1 = Pi.single 4 1 := by
      ext i; fin_cases i <;> simp [example32P, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    have hP3 : example32P (R := R) *ᵥ Pi.single 3 1 = Pi.single 5 1 + Pi.single 2 1 := by
      ext i; fin_cases i <;> simp [example32P, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    have hP4 : example32P (R := R) *ᵥ Pi.single 4 1 = Pi.single 3 1 := by
      ext i; fin_cases i <;> simp [example32P, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    have hP5 : example32P (R := R) *ᵥ Pi.single 5 1 = Pi.single 4 1 + Pi.single 1 1 := by
      ext i; fin_cases i <;> simp [example32P, Matrix.mulVec, dotProduct, Fin.sum_univ_six]
    have hT0 : matT (R := R) 6 2 0 *ᵥ Pi.single 0 1 = Pi.single 1 1 :=
      matT_mulVec_single_of_le_first (by omega) (by omega) (by omega) (by decide)
    have hT1 : matT (R := R) 6 2 0 *ᵥ Pi.single 1 1 = -Pi.single 5 1 :=
      matT_mulVec_single_of_mem_first (by omega) (by omega) (by omega) (by decide) (by decide)
    have hT2 : matT (R := R) 6 2 0 *ᵥ Pi.single 2 1 = Pi.single 3 1 - Pi.single 0 1 :=
      matT_mulVec_single_mid (by omega) (by omega) (by omega) (by decide)
    have hT3 : matT (R := R) 6 2 0 *ᵥ Pi.single 3 1 = Pi.single 4 1 + Pi.single 1 1 :=
      matT_mulVec_single_of_mem_second (by omega) (by omega) (by omega) (by decide) (by decide)
    have hT4 : matT (R := R) 6 2 0 *ᵥ Pi.single 4 1 = Pi.single 5 1 + Pi.single 2 1 :=
      matT_mulVec_single_of_mem_second (by omega) (by omega) (by omega) (by decide) (by decide)
    have hT5 : matT (R := R) 6 2 0 *ᵥ Pi.single 5 1 = Pi.single 0 1 :=
      matT_mulVec_single_last (by omega) (by omega) (by omega) (by decide)
    rw [matrix_eq_iff_mulVec_single]; intro j
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      companion_X_pow_sub_one_mulVec_single (by omega)]
    fin_cases j
    · change matT 6 2 0 *ᵥ (example32P *ᵥ Pi.single 0 1) = example32P *ᵥ Pi.single 1 1
      rw [hP0, hT2, hP1]
    · change matT 6 2 0 *ᵥ (example32P *ᵥ Pi.single 1 1) = example32P *ᵥ Pi.single 2 1
      rw [hP1, Matrix.mulVec_sub, hT3, hT0, hP2]; abel
    · change matT 6 2 0 *ᵥ (example32P *ᵥ Pi.single 2 1) = example32P *ᵥ Pi.single 3 1
      rw [hP2, hT4, hP3]
    · change matT 6 2 0 *ᵥ (example32P *ᵥ Pi.single 3 1) = example32P *ᵥ Pi.single 4 1
      rw [hP3, Matrix.mulVec_add, hT5, hT2, hP4]; abel
    · change matT 6 2 0 *ᵥ (example32P *ᵥ Pi.single 4 1) = example32P *ᵥ Pi.single 5 1
      rw [hP4, hT3, hP5]
    · change matT 6 2 0 *ᵥ (example32P *ᵥ Pi.single 5 1) = example32P *ᵥ Pi.single 0 1
      rw [hP5, Matrix.mulVec_add, hT4, hT1, hP0]; abel
  calc
    example32PInv * matT (R := R) 6 2 0 * example32P
        = example32PInv * (matT (R := R) 6 2 0 * example32P) := mul_assoc _ _ _
    _ = (example32PInv * example32P) * Matrix.companion 6 (Polynomial.X ^ 6 - 1 : R[X]) := by
          rw [hTP, mul_assoc]
    _ = Matrix.companion 6 (Polynomial.X ^ 6 - 1 : R[X]) := by rw [hmul1, one_mul]

/-- Concrete 6x6 torsion-nilpotent decomposition for `n = 6`, `s = 2`, `r = 0` over any
commutative ring: square-zero perturbation with explicit entries, characteristic polynomial
`X ^ 6 - 1`, sixth power equal to `1`, and `IsTorsionNilpotentDecomp` witness. -/
theorem example_3_2_decomp {R : Type*} [CommRing R] :
    (matN (R := R) 6 2 0) ^ 2 = 0 ∧
      (matT (R := R) 6 2 0).charpoly = Polynomial.X ^ 6 - 1 ∧
      (matT (R := R) 6 2 0) ^ 6 = 1 ∧
      IsTorsionNilpotentDecomp (singleJordanAndZeros (R := R) 6 2) 2 ∧
      matN (R := R) 6 2 0 =
        !![0, 0, 1, 0, 0, -1; 0, 0, 0, -1, 0, 0; 0, 1, 0, 0, -1, 0;
           0, 0, 0, 0, 0, 0; 0, 0, 0, -1, 0, 0; 0, 1, 0, 0, -1, 0] := by
  obtain ⟨h1, h2, h3, h4⟩ :=
    decomp_summary_of_isSimilar (by omega) (by omega) (example32_matT_isSimilar (R := R))
  refine ⟨h1, h2, h3, h4, ?_⟩
  rw [matrix_eq_iff_mulVec_single]; intro j
  rw [matN_mulVec_single (by omega) (by omega) (by omega)]
  ext i; fin_cases j <;> fin_cases i <;> simp [Matrix.mulVec, dotProduct, Pi.single_apply]

end ConcreteExamples

end Papers.arxiv_2301_06106
