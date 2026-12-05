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

public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2310_12368.Defs
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Card
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Papers.arxiv_2310_12368.BlockSystem
import Papers.arxiv_2310_12368.DimTwo

/-!
# Four-Dimensional Idempotent Evolution Algebras: Partition `{1, 1, 2}`

Fixed-matrix counts `b({1, 1, 2}, t)`, Burnside contribution `B({1, 1, 2})`, normalized summary
terms `b_1` and `b_1'`, and the characteristic-`2` discrepancy witness on `GaloisField 2 2` from
Subsection 6.2 and Equation (6.58) of Yangjiang Wei and Yi Ming Zou, *Isomorphism classes of
idempotent evolution algebras* (`arXiv:2310.12368v1`, Linear Algebra Appl., 2023), formalized under
standard Lean axioms.

## Main declarations

- `fixedMatrixCount_part112_eq_zero_of_not`: `b({1, 1, 2}, t) = 0` outside the two contributing
  torus families.
- `fixedMatrixCount_part112_caseA`: for `t 0 = 1`, `t 1 = 1`, and `t 2 * t 3 = 1`, `b({1, 1, 2}, t)`
  equals `q^6 (q - 1)^3 (q + 1)` when `ringChar F = 2` and `q^3 (q - 1)^4 (q + 1) (q^2 + q + 1)`
  otherwise.
- `fixedMatrixCount_part112_caseC2`: for distinct nontrivial cube roots `t 0, t 1` of `1` and
  `t 2 * t 3 = 1`, `b({1, 1, 2}, t)` equals `q (q - 1)^3` when `ringChar F = 2` and `(q - 1)^4`
  otherwise.
- `fixedMatrixCount_part112_ne_zero_iff`: full support characterization of `b({1, 1, 2}, t) ≠ 0`.
- `partitionContribution_part112` and `partitionContribution_part112_div`: exact `B({1, 1, 2})` and
  normalized `B({1, 1, 2}) / (q - 1)^4`.
- `partitionContribution_part112_div_galoisField_2_2`: evaluation `5122 ≠ 5128` on `𝔽_4`.

## Source correspondence

- `main.tex` (`arXiv:2310.12368v1`):
  - Section 6, Subsection 6.2 (`\label{e620}`–`\label{e625}`):
    `fixedMatrixCount_part112_eq_zero_of_not`, `fixedMatrixCount_part112_caseA`,
    `fixedMatrixCount_part112_caseC2`, `fixedMatrixCount_part112_ne_zero_iff`,
    `partitionContribution_part112`.
  - Section 6, Equation: `partitionContribution_part112_div`,
    `partitionContribution_part112_div_galoisField_2_2`.

## Formalization Notes

In the `p = 2` branch of Equation (6.58), dividing Equation (6.25)
`B({1, 1, 2}) = q (q - 1)^4 (q^6 + q^5 + 2 P_3) / 4` by `(q - 1)^4` yields
`dimFourTermB1 q = q (q^6 + q^5 + 2 P_3) / 4` rather than `q (q^6 + q^5 + 2 q P_3) / 4`
(`partitionContribution_part112_div_galoisField_2_2` verifies `5122 ≠ 5128` over `𝔽_4`); see
`README.md#formalization-notes`.
-/

namespace Papers.arxiv_2310_12368

open scoped BigOperators Matrix

universe u

public section

/-! ### 1. General linear-algebra and finite-field helpers -/

private lemma det_eq_zero_of_row_linComb {F : Type*} [Field F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (w : Fin n → F) (hw : ∃ i, w i ≠ 0)
    (hcomb : ∀ j : Fin n, ∑ i : Fin n, w i * M i j = 0) : M.det = 0 := by
  rw [← Matrix.det_transpose]
  refine Matrix.exists_mulVec_eq_zero_iff.mp ⟨w, ?_, ?_⟩
  · rcases hw with ⟨i, hi⟩; exact fun h0 ↦ hi (congrFun h0 i)
  · ext j; simpa [Matrix.mulVec, dotProduct, Matrix.transpose_apply, mul_comm] using hcomb j

private lemma det_eq_zero_of_row_zero {F : Type*} [Field F] {n : ℕ}
    (M : Matrix (Fin n) (Fin n) F) (i : Fin n) (hrow : ∀ j : Fin n, M i j = 0) : M.det = 0 := by
  classical
  refine det_eq_zero_of_row_linComb M (Pi.single i 1) ⟨i, by simp⟩ fun j ↦ ?_
  rw [Finset.sum_eq_single i]
  · simp [hrow j]
  · intro k _ hk; simp [hk]
  · intro hm; exact (hm (Finset.mem_univ _)).elim

private lemma det_fin4_expand {R : Type*} [CommRing R] (M : Matrix (Fin 4) (Fin 4) R) :
    M.det =
      M 0 0 * (M 1 1 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
        M 1 2 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) + M 1 3 * (M 2 1 * M 3 2 - M 2 2 * M 3 1)) -
      M 0 1 * (M 1 0 * (M 2 2 * M 3 3 - M 2 3 * M 3 2) -
        M 1 2 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 2 - M 2 2 * M 3 0)) +
      M 0 2 * (M 1 0 * (M 2 1 * M 3 3 - M 2 3 * M 3 1) -
        M 1 1 * (M 2 0 * M 3 3 - M 2 3 * M 3 0) + M 1 3 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) -
      M 0 3 * (M 1 0 * (M 2 1 * M 3 2 - M 2 2 * M 3 1) -
        M 1 1 * (M 2 0 * M 3 2 - M 2 2 * M 3 0) + M 1 2 * (M 2 0 * M 3 1 - M 2 1 * M 3 0)) := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp only [Matrix.det_fin_three, Matrix.submatrix_apply]
  dsimp [Fin.succAbove]; ring

@[simp]
private lemma nonsingInvUnit_val {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (h : IsUnit A.det) :
    (A.nonsingInvUnit h).val = A := rfl

@[simp]
private lemma nonsingInvUnit_apply {n : ℕ} {R : Type*} [CommRing R]
    (A : Matrix (Fin n) (Fin n) R) (h : IsUnit A.det) (i j : Fin n) :
    (A.nonsingInvUnit h : GL (Fin n) R) i j = A i j := rfl

private lemma natCard_gl_three (F : Type u) [Field F] [Fintype F] :
    Nat.card (GL (Fin 3) F) =
      let q := Fintype.card F
      q ^ 3 * (q - 1) ^ 3 * (q + 1) * (q ^ 2 + q + 1) := by
  dsimp only; set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have h1q : 1 ≤ q := by omega
  have h1q3 : 1 ≤ q ^ 3 := Nat.one_le_pow 3 q (by omega)
  have hqq3 : q ≤ q ^ 3 := by
    calc q = q * 1 := (mul_one q).symm
      _ ≤ q * q ^ 2 := Nat.mul_le_mul_left q (Nat.one_le_pow 2 q (by omega))
      _ = q ^ 3 := by ring
  have hq2q3 : q ^ 2 ≤ q ^ 3 := by
    calc q ^ 2 = q ^ 2 * 1 := (mul_one _).symm
      _ ≤ q ^ 2 * q := Nat.mul_le_mul_left _ h1q
      _ = q ^ 3 := by ring
  rw [Matrix.card_GL_field, Fin.prod_univ_three]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, Nat.one_mod, pow_one, Nat.reduceMod]
  have h1 : q ^ 3 - 1 = (q - 1) * (q ^ 2 + q + 1) := by zify [h1q3, h1q]; ring
  have h2 : q ^ 3 - q = q * (q - 1) * (q + 1) := by zify [hqq3, h1q]; ring
  have h3 : q ^ 3 - q ^ 2 = q ^ 2 * (q - 1) := by zify [hq2q3, h1q]; ring
  rw [h1, h2, h3]; ring

private lemma natCard_gl_two (F : Type u) [Field F] [Fintype F] :
    Nat.card (GL (Fin 2) F) =
      let q := Fintype.card F
      q * (q - 1) ^ 2 * (q + 1) := by
  dsimp only; set q := Fintype.card F
  have hq : 2 ≤ q := Fintype.one_lt_card
  have h1q : 1 ≤ q := by omega
  have h1q2 : 1 ≤ q ^ 2 := Nat.one_le_pow 2 q (by omega)
  have hqq2 : q ≤ q ^ 2 := by nlinarith
  rw [Matrix.card_GL_field, Fin.prod_univ_two]
  simp only [Fin.coe_ofNat_eq_mod, Nat.zero_mod, pow_zero, Nat.one_mod, pow_one]
  have h1 : q ^ 2 - 1 = (q - 1) * (q + 1) := by zify [h1q2, h1q]; ring
  have h2 : q ^ 2 - q = q * (q - 1) := by zify [hqq2, h1q]; ring
  rw [h1, h2]; ring

private lemma char_eq_two_of_two_eq_zero {F : Type u} [Field F] (h2 : (2 : F) = 0) :
    ringChar F = 2 := by
  have hdvd : ringChar F ∣ 2 := ringChar.dvd (by exact_mod_cast h2)
  rcases CharP.char_is_prime_or_zero F (ringChar F) with hp | h0
  · rcases (Nat.dvd_prime Nat.prime_two).mp hdvd with h1 | h2'
    · exact (hp.ne_one h1).elim
    · exact h2'
  · rw [h0] at hdvd; simp at hdvd

private lemma two_ne_zero_of_char_ne_two {F : Type u} [Field F] (hchar : ringChar F ≠ 2) :
    (2 : F) ≠ 0 := fun h2 ↦ hchar (char_eq_two_of_two_eq_zero h2)


private lemma natCard_unit_eq_sub_one (F : Type u) [Field F] [Fintype F] :
    Nat.card Fˣ = Fintype.card F - 1 := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_units]

private lemma galoisField_two_two_char : ringChar (GaloisField 2 2) = 2 :=
  ringChar.eq (GaloisField 2 2) 2

private lemma galoisField_two_two_natCard : Nat.card (GaloisField 2 2) = 4 := by
  rw [GaloisField.card 2 2 two_ne_zero]; norm_num

/-! ### 2. Subsection 6.2: Partition `μ = {1, 1, 2}` -/

private lemma part112_eqs {F : Type u} [Field F] (t : Fin 4 → Fˣ) (X : Matrix (Fin 4) (Fin 4) F)
    (hlin : ∀ i j : Fin 4,
      (t i : F) * X i j -
        (t j : F) ^ 2 * X (permOfPartition part112 i) (permOfPartition part112 j) = 0) :
    (∀ i ∈ ({0, 1} : Finset (Fin 4)), ∀ j ∈ ({0, 1} : Finset (Fin 4)),
      ((t i : F) - (t j : F) ^ 2) * X i j = 0) ∧
    (∀ i ∈ ({0, 1} : Finset (Fin 4)),
      (t i : F) * X i 2 - (t 2 : F) ^ 2 * X i 3 = 0 ∧
      (t i : F) * X i 3 - (t 3 : F) ^ 2 * X i 2 = 0 ∧
      ((t i : F) ^ 2 - (t 2 : F) ^ 2 * (t 3 : F) ^ 2) * X i 2 = 0) ∧
    (∀ j ∈ ({0, 1} : Finset (Fin 4)),
      (t 2 : F) * X 2 j - (t j : F) ^ 2 * X 3 j = 0 ∧
      (t 3 : F) * X 3 j - (t j : F) ^ 2 * X 2 j = 0 ∧
      ((t 2 : F) * (t 3 : F) - (t j : F) ^ 4) * X 3 j = 0) ∧
    ((t 2 : F) * X 2 2 - (t 2 : F) ^ 2 * X 3 3 = 0 ∧
      (t 3 : F) * X 3 3 - (t 3 : F) ^ 2 * X 2 2 = 0 ∧
      (t 2 : F) * X 2 3 - (t 3 : F) ^ 2 * X 3 2 = 0 ∧
      (t 3 : F) * X 3 2 - (t 2 : F) ^ 2 * X 2 3 = 0 ∧
      (t 2 : F) * (t 3 : F) * (1 - (t 2 : F) * (t 3 : F)) * X 3 3 = 0 ∧
      (t 2 : F) * (t 3 : F) * (1 - (t 2 : F) * (t 3 : F)) * X 3 2 = 0) := by
  have hswap : ∀ i ∈ ({0, 1} : Finset (Fin 4)), Equiv.swap (2 : Fin 4) 3 i = i := fun i hi ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl <;> decide
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    have h := hlin i j; simp only [permOfPartition_part112, hswap i hi, hswap j hj] at h
    linear_combination h
  · intro i hi
    have h2 := hlin i 2; have h3 := hlin i 3
    simp only [permOfPartition_part112, hswap i hi, Equiv.swap_apply_left,
      Equiv.swap_apply_right] at h2 h3
    exact ⟨h2, h3, by linear_combination (t i : F) * h2 + (t 2 : F) ^ 2 * h3⟩
  · intro j hj
    have h2 := hlin 2 j; have h3 := hlin 3 j
    simp only [permOfPartition_part112, hswap j hj, Equiv.swap_apply_left,
      Equiv.swap_apply_right] at h2 h3
    exact ⟨h2, h3, by linear_combination (t j : F) ^ 2 * h2 + (t 2 : F) * h3⟩
  · have h22 := hlin 2 2; have h33 := hlin 3 3
    have h23 := hlin 2 3; have h32 := hlin 3 2
    simp only [permOfPartition_part112, Equiv.swap_apply_left,
      Equiv.swap_apply_right] at h22 h33 h23 h32
    exact ⟨h22, h33, h23, h32,
      by linear_combination (t 3 : F) ^ 2 * h22 + (t 2 : F) * h33,
      by linear_combination (t 2 : F) ^ 2 * h23 + (t 2 : F) * h32⟩

private lemma part112_det_eq_zero_of_not {F : Type u} [Field F] {t : Fin 4 → Fˣ}
    (hnot : ¬ ((t 0 = 1 ∧ t 1 = 1 ∧ t 2 * t 3 = 1) ∨
      (t 0 ≠ 1 ∧ t 1 ≠ 1 ∧ t 0 ≠ t 1 ∧ t 0 ^ 3 = 1 ∧ t 1 ^ 3 = 1 ∧ t 2 * t 3 = 1)))
    {X : Matrix (Fin 4) (Fin 4) F}
    (hlin : ∀ i j : Fin 4,
      (t i : F) * X i j -
        (t j : F) ^ 2 * X (permOfPartition part112 i) (permOfPartition part112 j) = 0) :
    X.det = 0 := by
  by_contra hdet
  obtain ⟨h01, h02, h20, h22⟩ := part112_eqs t X hlin
  have ht2_ne : (t 2 : F) ≠ 0 := Units.ne_zero _
  have ht3_ne : (t 3 : F) ≠ 0 := Units.ne_zero _
  have h23_one : t 2 * t 3 = 1 := by
    by_contra hne
    have hne_val : (1 - (t 2 : F) * (t 3 : F)) ≠ 0 := sub_ne_zero.mpr fun h ↦ hne <|
      Units.ext (by simpa using h.symm)
    have hfac_ne : (t 2 : F) * (t 3 : F) * (1 - (t 2 : F) * (t 3 : F)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero ht2_ne ht3_ne) hne_val
    obtain ⟨h_22, _, h_23, _, h33_eq, h32_eq⟩ := h22
    have x33 : X 3 3 = 0 := (mul_eq_zero.mp h33_eq).resolve_left hfac_ne
    have x32 : X 3 2 = 0 := (mul_eq_zero.mp h32_eq).resolve_left hfac_ne
    have x22 : X 2 2 = 0 := (mul_eq_zero.mp (by simpa [x33] using h_22)).resolve_left ht2_ne
    have x23 : X 2 3 = 0 := (mul_eq_zero.mp (by simpa [x32] using h_23)).resolve_left ht2_ne
    have h30_ne : X 3 0 ≠ 0 := fun x30 ↦ by
      have x20 : X 2 0 = 0 :=
        (mul_eq_zero.mp (by simpa [x30] using (h20 0 (by decide)).1)).resolve_left ht2_ne
      by_cases x31 : X 3 1 = 0
      · exact hdet (det_eq_zero_of_row_zero X 3 fun j ↦ by
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp) with
            rfl | rfl | rfl | rfl <;> assumption)
      · exact hdet (det_eq_zero_of_row_linComb X ![0, 0, -X 3 1, X 2 1]
          ⟨2, neg_ne_zero.mpr x31⟩ fun j ↦ by
            rw [Fin.sum_univ_four]
            rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp) with
              rfl | rfl | rfl | rfl <;>
              (dsimp; simp [x20, x30, x22, x32, x23, x33])
            ring)
    have h31_ne : X 3 1 ≠ 0 := fun x31 ↦ by
      have x21 : X 2 1 = 0 :=
        (mul_eq_zero.mp (by simpa [x31] using (h20 1 (by decide)).1)).resolve_left ht2_ne
      exact hdet (det_eq_zero_of_row_linComb X ![0, 0, -X 3 0, X 2 0]
        ⟨2, neg_ne_zero.mpr h30_ne⟩ fun j ↦ by
          rw [Fin.sum_univ_four]
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp) with
            rfl | rfl | rfl | rfl <;>
            (dsimp; simp [x21, x31, x22, x32, x23, x33])
          ring)
    have ht04 : (t 2 : F) * (t 3 : F) = (t 0 : F) ^ 4 :=
      sub_eq_zero.mp ((mul_eq_zero.mp (h20 0 (by decide)).2.2).resolve_right h30_ne)
    have ht14 : (t 2 : F) * (t 3 : F) = (t 1 : F) ^ 4 :=
      sub_eq_zero.mp ((mul_eq_zero.mp (h20 1 (by decide)).2.2).resolve_right h31_ne)
    have hsq_ne : (t 0 : F) ^ 2 ≠ (t 1 : F) ^ 2 := fun hsq ↦
      hdet (det_eq_zero_of_row_linComb X ![0, 0, (t 2 : F), -(t 0 : F) ^ 2] ⟨2, ht2_ne⟩ fun j ↦ by
        rw [Fin.sum_univ_four]
        have h20_0 := (h20 0 (by decide)).1; have h20_1 := (h20 1 (by decide)).1
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp) with
          rfl | rfl | rfl | rfl
        · dsimp; linear_combination h20_0
        · dsimp; linear_combination h20_1 - hsq * X 3 1
        · dsimp; simp [x22, x32]
        · dsimp; simp [x23, x33])
    have hsq_neg : (t 1 : F) ^ 2 = -(t 0 : F) ^ 2 := by
      have hdiff : ((t 1 : F) ^ 2 - (t 0 : F) ^ 2) * ((t 1 : F) ^ 2 + (t 0 : F) ^ 2) = 0 := by
        calc ((t 1 : F) ^ 2 - (t 0 : F) ^ 2) * ((t 1 : F) ^ 2 + (t 0 : F) ^ 2) =
              (t 1 : F) ^ 4 - (t 0 : F) ^ 4 := by ring
          _ = 0 := by rw [← ht14, ← ht04, sub_self]
      have hsum := (mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hsq_ne.symm)
      linear_combination hsum
    have h00_ne : (t 0 : F) - (t 0 : F) ^ 2 ≠ 0 := fun h ↦ hne_val <| by
      have h0_one : (t 0 : F) = 1 := sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h :
        (t 0 : F) * ((t 0 : F) - 1) = 0)).resolve_left (Units.ne_zero _))
      rw [ht04, h0_one]; norm_num
    have h01_ne : (t 0 : F) - (t 1 : F) ^ 2 ≠ 0 := fun h ↦ hne_val <| by
      have hadd : (t 0 : F) + 1 = 0 := (mul_eq_zero.mp (by linear_combination h + hsq_neg :
        (t 0 : F) * ((t 0 : F) + 1) = 0)).resolve_left (Units.ne_zero _)
      rw [ht04, show (t 0 : F) = -1 by linear_combination hadd]; norm_num
    have h02_ne : (t 0 : F) ^ 2 - (t 2 : F) ^ 2 * (t 3 : F) ^ 2 ≠ 0 := fun heq ↦ by
      have hsq : (t 0 : F) ^ 2 = ((t 2 : F) * (t 3 : F)) ^ 2 := by linear_combination heq
      have ht06 : (t 0 : F) ^ 6 = 1 := by
        have h8 : (t 0 : F) ^ 2 * ((t 0 : F) ^ 6 - 1) = 0 := by
          calc (t 0 : F) ^ 2 * ((t 0 : F) ^ 6 - 1) = ((t 0 : F) ^ 4) ^ 2 - (t 0 : F) ^ 2 := by ring
            _ = ((t 2 : F) * (t 3 : F)) ^ 2 - (t 0 : F) ^ 2 := by rw [← ht04]
            _ = 0 := by rw [hsq, sub_self]
        exact sub_eq_zero.mp ((mul_eq_zero.mp h8).resolve_left (pow_ne_zero 2 (Units.ne_zero _)))
      have ht16 : (t 1 : F) ^ 6 = -1 := by
        calc (t 1 : F) ^ 6 = ((t 1 : F) ^ 2) ^ 3 := by ring
          _ = (-(t 0 : F) ^ 2) ^ 3 := by rw [hsq_neg]
          _ = -(t 0 : F) ^ 6 := by ring
          _ = -1 := by rw [ht06]
      have htwo_ne : (2 : F) ≠ 0 := fun h2 ↦
        hsq_ne (by linear_combination -hsq_neg + h2 * (t 0 : F) ^ 2)
      have h10_ne : (t 1 : F) - (t 0 : F) ^ 2 ≠ 0 := fun h ↦ by
        have h13 : (t 1 : F) ^ 3 = 1 := by
          calc (t 1 : F) ^ 3 = ((t 0 : F) ^ 2) ^ 3 := by rw [sub_eq_zero.mp h]
            _ = (t 0 : F) ^ 6 := by ring
            _ = 1 := ht06
        have h16 : (t 1 : F) ^ 6 = 1 := by
          calc (t 1 : F) ^ 6 = ((t 1 : F) ^ 3) ^ 2 := by ring
            _ = 1 := by rw [h13, one_pow]
        exact htwo_ne (by linear_combination ht16 - h16)
      have h11_ne : (t 1 : F) - (t 1 : F) ^ 2 ≠ 0 := fun h ↦ hne_val <| by
        have h1_one : (t 1 : F) = 1 := sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h :
          (t 1 : F) * ((t 1 : F) - 1) = 0)).resolve_left (Units.ne_zero _))
        rw [ht14, h1_one]; norm_num
      have h12_ne : (t 1 : F) ^ 2 - (t 2 : F) ^ 2 * (t 3 : F) ^ 2 ≠ 0 := fun h ↦
        hsq_ne (by linear_combination heq - h)
      have x10 : X 1 0 = 0 := (mul_eq_zero.mp (h01 1 (by decide) 0 (by decide))).resolve_left h10_ne
      have x11 : X 1 1 = 0 := (mul_eq_zero.mp (h01 1 (by decide) 1 (by decide))).resolve_left h11_ne
      have x12 : X 1 2 = 0 := (mul_eq_zero.mp (h02 1 (by decide)).2.2).resolve_left h12_ne
      have x13 : X 1 3 = 0 := by simpa [x12] using (h02 1 (by decide)).2.1
      exact hdet (det_eq_zero_of_row_zero X 1 fun j ↦ by
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp) with
          rfl | rfl | rfl | rfl <;> assumption)
    have x00 : X 0 0 = 0 := (mul_eq_zero.mp (h01 0 (by decide) 0 (by decide))).resolve_left h00_ne
    have x01 : X 0 1 = 0 := (mul_eq_zero.mp (h01 0 (by decide) 1 (by decide))).resolve_left h01_ne
    have x02 : X 0 2 = 0 := (mul_eq_zero.mp (h02 0 (by decide)).2.2).resolve_left h02_ne
    have x03 : X 0 3 = 0 := by simpa [x02] using (h02 0 (by decide)).2.1
    exact hdet (det_eq_zero_of_row_zero X 0 fun j ↦ by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp) with
        rfl | rfl | rfl | rfl <;> assumption)
  have ht23_val : (t 2 : F) * (t 3 : F) = 1 := by simpa using congrArg Units.val h23_one
  have ht3_inv : (t 3 : F) = (t 2 : F)⁻¹ := eq_inv_of_mul_eq_one_right ht23_val
  have hrow01_cond : ∀ i ∈ ({0, 1} : Finset (Fin 4)),
      (t i : F) ^ 2 = 1 ∨ (i = 0 ∧ (t 0 : F) = (t 1 : F) ^ 2) ∨
        (i = 1 ∧ (t 1 : F) = (t 0 : F) ^ 2) := fun i hi ↦ by
    by_cases hsq : (t i : F) ^ 2 = 1
    · exact Or.inl hsq
    · right
      have hfac2 : (t i : F) ^ 2 - (t 2 : F) ^ 2 * (t 3 : F) ^ 2 ≠ 0 := by
        rw [show (t 2 : F) ^ 2 * (t 3 : F) ^ 2 = ((t 2 : F) * (t 3 : F)) ^ 2 by ring,
          ht23_val, one_pow]
        exact sub_ne_zero.mpr hsq
      have xi2 : X i 2 = 0 := (mul_eq_zero.mp (h02 i hi).2.2).resolve_left hfac2
      have xi3 : X i 3 = 0 := by simpa [xi2] using (h02 i hi).2.1
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl
      · left; refine ⟨rfl, ?_⟩; by_contra hne01
        have x00 : X 0 0 = 0 := (mul_eq_zero.mp (h01 0 (by decide) 0 (by decide))).resolve_left
          fun h ↦ hsq <| by
            have h1 : (t 0 : F) = 1 := sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h :
              (t 0 : F) * ((t 0 : F) - 1) = 0)).resolve_left (Units.ne_zero _))
            rw [h1, one_pow]
        have x01 : X 0 1 = 0 := (mul_eq_zero.mp (h01 0 (by decide) 1 (by decide))).resolve_left
          (sub_ne_zero.mpr hne01)
        exact hdet (det_eq_zero_of_row_zero X 0 fun j ↦ by
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp) with
            rfl | rfl | rfl | rfl <;> assumption)
      · right; refine ⟨rfl, ?_⟩; by_contra hne10
        have x10 : X 1 0 = 0 := (mul_eq_zero.mp (h01 1 (by decide) 0 (by decide))).resolve_left
          (sub_ne_zero.mpr hne10)
        have x11 : X 1 1 = 0 := (mul_eq_zero.mp (h01 1 (by decide) 1 (by decide))).resolve_left
          fun h ↦ hsq <| by
            have h1 : (t 1 : F) = 1 := sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination -h :
              (t 1 : F) * ((t 1 : F) - 1) = 0)).resolve_left (Units.ne_zero _))
            rw [h1, one_pow]
        exact hdet (det_eq_zero_of_row_zero X 1 fun j ↦ by
          rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp) with
            rfl | rfl | rfl | rfl <;> assumption)
  have hneg_row_dep : ∀ i ∈ ({0, 1} : Finset (Fin 4)), (t i : F) = -1 → False := fun i hi hneg ↦ by
    have hnot_two : (2 : F) ≠ 0 := fun h2 ↦ by
      have hi1 : (t i : F) = 1 := by linear_combination hneg - h2
      rcases (show i = 0 ∨ i = 1 by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hi; exact hi) with rfl | rfl
      · rcases hrow01_cond 1 (by decide) with h1sq | ⟨h10'', _⟩ | ⟨_, h1eq⟩
        · have h1_one : (t 1 : F) = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero
            (by linear_combination h1sq - h2 * (t 1 : F) + h2 : ((t 1 : F) - 1) ^ 2 = 0))
          exact hnot (Or.inl ⟨Units.ext hi1, Units.ext h1_one, h23_one⟩)
        · exact absurd h10'' (by decide)
        · exact hnot (Or.inl ⟨Units.ext hi1,
            Units.ext (by rw [h1eq, hi1, one_pow]; rfl), h23_one⟩)
      · rcases hrow01_cond 0 (by decide) with h0sq | ⟨_, h0eq⟩ | ⟨h01'', _⟩
        · have h0_one : (t 0 : F) = 1 := sub_eq_zero.mp (eq_zero_of_pow_eq_zero
            (by linear_combination h0sq - h2 * (t 0 : F) + h2 : ((t 0 : F) - 1) ^ 2 = 0))
          exact hnot (Or.inl ⟨Units.ext h0_one, Units.ext hi1, h23_one⟩)
        · exact hnot (Or.inl ⟨Units.ext (by rw [h0eq, hi1, one_pow]; rfl),
            Units.ext hi1, h23_one⟩)
        · exact absurd h01'' (by decide)
    have hsq_other : ∀ j ∈ ({0, 1} : Finset (Fin 4)), (t j : F) ^ 2 ≠ -1 := fun j hj hnegj ↦ by
      rcases hrow01_cond j hj with hjsq | ⟨rfl, hjeq⟩ | ⟨rfl, hjeq⟩
      · exact hnot_two (by linear_combination hnegj - hjsq)
      · rcases (show i = 0 ∨ i = 1 by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi; exact hi) with rfl | rfl
        · rw [hneg] at hnegj; exact hnot_two (by linear_combination hnegj)
        · rw [hneg] at hjeq; rw [hjeq] at hnegj; exact hnot_two (by linear_combination hnegj)
      · rcases (show i = 0 ∨ i = 1 by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hi; exact hi) with rfl | rfl
        · rw [hneg] at hjeq; rw [hjeq] at hnegj; exact hnot_two (by linear_combination hnegj)
        · rw [hneg] at hnegj; exact hnot_two (by linear_combination hnegj)
    have x_i0 : X i 0 = 0 := (mul_eq_zero.mp (h01 i hi 0 (by decide))).resolve_left fun h ↦
      hsq_other 0 (by decide) (by linear_combination -h + hneg)
    have x_i1 : X i 1 = 0 := (mul_eq_zero.mp (h01 i hi 1 (by decide))).resolve_left fun h ↦
      hsq_other 1 (by decide) (by linear_combination -h + hneg)
    have xi_rel : X i 2 = -(t 2 : F) ^ 2 * X i 3 := by
      have h := (h02 i hi).1; rw [hneg] at h; linear_combination -h
    have hxi3_ne : X i 3 ≠ 0 := fun xi3 ↦ by
      have xi2 : X i 2 = 0 := by rw [xi_rel, xi3, mul_zero]
      exact hdet (det_eq_zero_of_row_zero X i fun j ↦ by
        rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp) with
          rfl | rfl | rfl | rfl <;> assumption)
    obtain ⟨h_22, _, h_23, _⟩ := h22
    have hcol : ∀ j ∈ ({0, 1} : Finset (Fin 4)), (t 2 : F) * X 2 j - X 3 j = 0 := fun j hj ↦ by
      by_cases hjs : (t j : F) ^ 2 = 1
      · linear_combination (h20 j hj).1 + hjs * X 3 j
      · have hj4 : (t 2 : F) * (t 3 : F) - (t j : F) ^ 4 ≠ 0 := fun h4 ↦ by
          rw [ht23_val] at h4
          have hsq4 : ((t j : F) ^ 2) ^ 2 = 1 := by linear_combination -h4
          rcases sq_eq_one_iff.mp hsq4 with hp | hm
          · exact hjs hp
          · exact hsq_other j hj hm
        have x3j : X 3 j = 0 := (mul_eq_zero.mp (h20 j hj).2.2).resolve_left hj4
        have h2j := (h20 j hj).1; rw [x3j, mul_zero, sub_zero] at h2j
        rw [h2j, x3j, sub_zero]
    have hi3 : i ≠ 3 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> decide
    let w : Fin 4 → F := fun k ↦
      if k = i then X 3 3 - (t 3 : F) ^ 2 * X 3 2
      else if k = 2 then (t 2 : F) * X i 3 else if k = 3 then -X i 3 else 0
    have hw3 : w 3 ≠ 0 := by
      simp only [w, hi3.symm, ↓reduceIte, show (3 : Fin 4) ≠ 2 by decide]
      exact neg_ne_zero.mpr hxi3_ne
    have hsum_w : ∀ j : Fin 4, ∑ k : Fin 4, w k * X k j =
        (X 3 3 - (t 3 : F) ^ 2 * X 3 2) * X i j + ((t 2 : F) * X i 3) * X 2 j +
          (-X i 3) * X 3 j := fun j ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> (rw [Fin.sum_univ_four]; dsimp [w]; ring)
    exact hdet (det_eq_zero_of_row_linComb X w ⟨3, hw3⟩ fun j ↦ by
      rw [hsum_w]
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp) with
        rfl | rfl | rfl | rfl
      · rw [x_i0, mul_zero, zero_add]; linear_combination X i 3 * hcol 0 (by decide)
      · rw [x_i1, mul_zero, zero_add]; linear_combination X i 3 * hcol 1 (by decide)
      · rw [xi_rel, ht3_inv]
        have h22' : (t 2 : F) * X 2 2 = (t 2 : F) ^ 2 * X 3 3 := sub_eq_zero.mp h_22
        calc (X 3 3 - (t 2 : F)⁻¹ ^ 2 * X 3 2) * (-(t 2 : F) ^ 2 * X i 3) +
              (t 2 : F) * X i 3 * X 2 2 + -X i 3 * X 3 2 =
            (X 3 3 - (t 2 : F)⁻¹ ^ 2 * X 3 2) * (-(t 2 : F) ^ 2 * X i 3) +
              X i 3 * ((t 2 : F) * X 2 2) - X i 3 * X 3 2 := by ring
          _ = (X 3 3 - (t 2 : F)⁻¹ ^ 2 * X 3 2) * (-(t 2 : F) ^ 2 * X i 3) +
              X i 3 * ((t 2 : F) ^ 2 * X 3 3) - X i 3 * X 3 2 := by rw [h22']
          _ = 0 := by field_simp; ring
      · linear_combination X i 3 * h_23)
  rcases hrow01_cond 0 (by decide) with h0sq | ⟨_, h0eq⟩ | ⟨h01'', _⟩ <;>
    rcases hrow01_cond 1 (by decide) with h1sq | ⟨h10'', _⟩ | ⟨_, h1eq⟩
  · rcases sq_eq_one_iff.mp h0sq with h0 | h0
    · rcases sq_eq_one_iff.mp h1sq with h1 | h1
      · exact hnot (Or.inl ⟨Units.ext h0, Units.ext h1, h23_one⟩)
      · exact hneg_row_dep 1 (by decide) h1
    · exact hneg_row_dep 0 (by decide) h0
  · exact absurd h10'' (by decide)
  · rcases sq_eq_one_iff.mp h0sq with h0 | h0
    · exact hnot (Or.inl ⟨Units.ext h0,
        Units.ext (by rw [h1eq, h0, one_pow]; rfl), h23_one⟩)
    · exact hneg_row_dep 0 (by decide) h0
  · rcases sq_eq_one_iff.mp h1sq with h1 | h1
    · exact hnot (Or.inl ⟨Units.ext (by rw [h0eq, h1, one_pow]; rfl),
        Units.ext h1, h23_one⟩)
    · exact hneg_row_dep 1 (by decide) h1
  · exact absurd h10'' (by decide)
  · have ht0_ne1 : t 0 ≠ 1 := fun h1 ↦
      hnot (Or.inl ⟨h1, Units.ext (by rw [h1eq, h1, Units.val_one, one_pow]), h23_one⟩)
    have ht1_ne1 : t 1 ≠ 1 := fun h1 ↦
      hnot (Or.inl ⟨Units.ext (by rw [h0eq, h1, Units.val_one, one_pow]), h1, h23_one⟩)
    have ht0_cube : t 0 ^ 3 = 1 := Units.ext <| by
      have h4 : (t 0 : F) * ((t 0 : F) ^ 3 - 1) = 0 := by
        calc (t 0 : F) * ((t 0 : F) ^ 3 - 1) = ((t 0 : F) ^ 2) ^ 2 - (t 0 : F) := by ring
          _ = (t 1 : F) ^ 2 - (t 0 : F) := by rw [← h1eq]
          _ = 0 := by rw [← h0eq, sub_self]
      simpa using sub_eq_zero.mp ((mul_eq_zero.mp h4).resolve_left (Units.ne_zero _))
    have ht1_cube : t 1 ^ 3 = 1 := Units.ext <| by
      simpa [Units.val_pow_eq_pow_val] using
        calc (t 1 : F) ^ 3 = ((t 0 : F) ^ 2) ^ 3 := by rw [h1eq]
          _ = ((t 0 : F) ^ 3) ^ 2 := by ring
          _ = 1 := by
            rw [show (t 0 : F) ^ 3 = 1 from by simpa using congrArg Units.val ht0_cube]; norm_num
    have ht0_ne_t1 : t 0 ≠ t 1 := fun heq ↦ ht0_ne1 <| Units.ext <| by
      have hquad : (t 0 : F) * ((t 0 : F) - 1) = 0 := by
        calc (t 0 : F) * ((t 0 : F) - 1) = (t 0 : F) ^ 2 - (t 0 : F) := by ring
          _ = (t 1 : F) - (t 0 : F) := by rw [← h1eq]
          _ = 0 := by rw [heq, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp hquad).resolve_left (Units.ne_zero _))
    exact hnot (Or.inr ⟨ht0_ne1, ht1_ne1, ht0_ne_t1, ht0_cube, ht1_cube, h23_one⟩)
  · exact absurd h01'' (by decide)
  · exact absurd h01'' (by decide)
  · exact absurd h01'' (by decide)

/-- Outside the two contributing torus families for `part112`, no invertible matrix is fixed. -/
theorem fixedMatrixCount_part112_eq_zero_of_not (F : Type u) [Field F] {t : Fin 4 → Fˣ}
    (hnot : ¬ ((t 0 = 1 ∧ t 1 = 1 ∧ t 2 * t 3 = 1) ∨
      (t 0 ≠ 1 ∧ t 1 ≠ 1 ∧ t 0 ≠ t 1 ∧ t 0 ^ 3 = 1 ∧ t 1 ^ 3 = 1 ∧ t 2 * t 3 = 1))) :
    fixedMatrixCount F part112 t = 0 := by
  rw [fixedMatrixCount_eq_natCard_det_ne_zero]
  have hemp : IsEmpty {X : Matrix (Fin 4) (Fin 4) F //
      (∀ i j : Fin 4,
        (t i : F) * X i j -
          (t j : F) ^ 2 * X (permOfPartition part112 i) (permOfPartition part112 j) = 0) ∧
        X.det ≠ 0} :=
    ⟨fun ⟨_, hlin, hdet⟩ ↦ hdet (part112_det_eq_zero_of_not hnot hlin)⟩
  exact Nat.card_of_isEmpty

private lemma part112_caseA_det {F : Type u} [Field F] {u : F} (hu : u ≠ 0)
    (a₁ b₁ c₁ a₂ b₂ c₂ x₀ x₁ x₂ x₃ : F) :
    (Matrix.of fun i j : Fin 4 ↦
      if i = 0 then ![a₁, b₁, u ^ 2 * c₁, c₁] j
      else if i = 1 then ![a₂, b₂, u ^ 2 * c₂, c₂] j
      else if i = 2 then ![u⁻¹ * x₀, u⁻¹ * x₁, u * x₃, u⁻¹ ^ 3 * x₂] j
      else ![x₀, x₁, x₂, x₃] j).det =
      u⁻¹ * (x₃ - u⁻¹ ^ 2 * x₂) *
        (Matrix.of fun i j : Fin 3 ↦
          if i = 0 then ![a₁, b₁, 2 * u ^ 2 * c₁] j
          else if i = 1 then ![a₂, b₂, 2 * u ^ 2 * c₂] j
          else ![x₀, x₁, u ^ 2 * x₃ + x₂] j).det := by
  rw [det_fin4_expand, Matrix.det_fin_three]; dsimp; field_simp; ring

/-- Fixed-matrix count for `μ = {1, 1, 2}` when `t_0 = t_1 = 1` and `t_2 t_3 = 1`:
`q^6 (q - 1)^3 (q + 1)` if `ringChar F = 2` and `q^3 (q - 1)^4 (q + 1) (q^2 + q + 1)`
otherwise. -/
theorem fixedMatrixCount_part112_caseA (F : Type u) [Field F] [Fintype F]
    {t : Fin 4 → Fˣ} (ht0 : t 0 = 1) (ht1 : t 1 = 1) (ht23 : t 2 * t 3 = 1) :
    fixedMatrixCount F part112 t =
      let q := Fintype.card F
      if ringChar F = 2 then q ^ 6 * (q - 1) ^ 3 * (q + 1)
      else q ^ 3 * (q - 1) ^ 4 * (q + 1) * (q ^ 2 + q + 1) := by
  classical
  dsimp only; set q := Fintype.card F
  rw [fixedMatrixCount_eq_natCard_det_ne_zero]
  set u : F := (t 2 : F)
  have hu_def : (t 2 : F) = u := rfl
  have hu : u ≠ 0 := Units.ne_zero _
  have ht0_val : (t 0 : F) = 1 := by simp [ht0]
  have ht1_val : (t 1 : F) = 1 := by simp [ht1]
  have ht23_val : u * (t 3 : F) = 1 := by simpa [u] using congrArg Units.val ht23
  have ht3_val : (t 3 : F) = u⁻¹ := eq_inv_of_mul_eq_one_right ht23_val
  have hrec : ∀ {X : Matrix (Fin 4) (Fin 4) F},
      (∀ i j : Fin 4,
        (t i : F) * X i j -
          (t j : F) ^ 2 * X (permOfPartition part112 i) (permOfPartition part112 j) = 0) →
      X = Matrix.of fun i j : Fin 4 ↦
        if i = 0 then ![X 0 0, X 0 1, u ^ 2 * X 0 3, X 0 3] j
        else if i = 1 then ![X 1 0, X 1 1, u ^ 2 * X 1 3, X 1 3] j
        else if i = 2 then ![u⁻¹ * X 3 0, u⁻¹ * X 3 1, u * X 3 3, u⁻¹ ^ 3 * X 3 2] j
        else ![X 3 0, X 3 1, X 3 2, X 3 3] j := fun {X} hlin ↦ by
    obtain ⟨_, h02, h20, h22⟩ := part112_eqs t X hlin
    have hx02 : X 0 2 = u ^ 2 * X 0 3 := by
      have h := (h02 0 (by decide)).1; rw [ht0_val, hu_def, one_mul] at h; exact sub_eq_zero.mp h
    have hx12 : X 1 2 = u ^ 2 * X 1 3 := by
      have h := (h02 1 (by decide)).1; rw [ht1_val, hu_def, one_mul] at h; exact sub_eq_zero.mp h
    have hx20 : X 2 0 = u⁻¹ * X 3 0 := by
      have h := sub_eq_zero.mp (h20 0 (by decide)).1; rw [ht0_val, hu_def, one_pow, one_mul] at h
      calc X 2 0 = u⁻¹ * (u * X 2 0) := by field_simp
        _ = u⁻¹ * X 3 0 := by rw [h]
    have hx21 : X 2 1 = u⁻¹ * X 3 1 := by
      have h := sub_eq_zero.mp (h20 1 (by decide)).1; rw [ht1_val, hu_def, one_pow, one_mul] at h
      calc X 2 1 = u⁻¹ * (u * X 2 1) := by field_simp
        _ = u⁻¹ * X 3 1 := by rw [h]
    have hx22 : X 2 2 = u * X 3 3 := by
      have h := sub_eq_zero.mp h22.1; rw [hu_def] at h
      calc X 2 2 = u⁻¹ * (u * X 2 2) := by field_simp
        _ = u⁻¹ * (u ^ 2 * X 3 3) := by rw [h]
        _ = u * X 3 3 := by field_simp
    have hx23 : X 2 3 = u⁻¹ ^ 3 * X 3 2 := by
      have h := sub_eq_zero.mp h22.2.2.1; rw [hu_def, ht3_val] at h
      calc X 2 3 = u⁻¹ * (u * X 2 3) := by field_simp
        _ = u⁻¹ * (u⁻¹ ^ 2 * X 3 2) := by rw [h]
        _ = u⁻¹ ^ 3 * X 3 2 := by field_simp
    ext i j; fin_cases i <;> fin_cases j <;> simp [hx02, hx12, hx20, hx21, hx22, hx23]
  let P : (F × F × F × F × F × F × F × F × F × F) → Prop := fun p ↦
    let (a₁, b₁, c₁, a₂, b₂, c₂, x₀, x₁, x₂, x₃) := p
    (x₃ - u⁻¹ ^ 2 * x₂) *
      (Matrix.of fun i j : Fin 3 ↦
        if i = 0 then ![a₁, b₁, 2 * u ^ 2 * c₁] j
        else if i = 1 then ![a₂, b₂, 2 * u ^ 2 * c₂] j
        else ![x₀, x₁, u ^ 2 * x₃ + x₂] j).det ≠ 0
  have hequiv :
      {X : Matrix (Fin 4) (Fin 4) F //
        (∀ i j : Fin 4,
          (t i : F) * X i j -
            (t j : F) ^ 2 * X (permOfPartition part112 i) (permOfPartition part112 j) = 0) ∧
          X.det ≠ 0} ≃ {p // P p} :=
    { toFun := fun ⟨X, hlin, hdet⟩ ↦
        ⟨(X 0 0, X 0 1, X 0 3, X 1 0, X 1 1, X 1 3, X 3 0, X 3 1, X 3 2, X 3 3), by
          rw [hrec hlin, part112_caseA_det hu] at hdet
          exact right_ne_zero_of_mul (by rwa [mul_assoc] at hdet)⟩
      invFun := fun ⟨(a₁, b₁, c₁, a₂, b₂, c₂, x₀, x₁, x₂, x₃), hp⟩ ↦
        ⟨Matrix.of fun i j : Fin 4 ↦
            if i = 0 then ![a₁, b₁, u ^ 2 * c₁, c₁] j
            else if i = 1 then ![a₂, b₂, u ^ 2 * c₂, c₂] j
            else if i = 2 then ![u⁻¹ * x₀, u⁻¹ * x₁, u * x₃, u⁻¹ ^ 3 * x₂] j
            else ![x₀, x₁, x₂, x₃] j,
          ⟨fun i j ↦ by
              rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with
                  rfl | rfl | rfl | rfl <;>
                rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp) with
                    rfl | rfl | rfl | rfl <;>
                (simp only [permOfPartition_part112, ht0_val, ht1_val, hu_def, ht3_val,
                  Matrix.of_apply, Equiv.swap_apply_left, Equiv.swap_apply_right,
                  Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2)
                    (by decide : (0 : Fin 4) ≠ 3),
                  Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 2)
                    (by decide : (1 : Fin 4) ≠ 3)];
                  dsimp; field_simp; ring),
            by rw [part112_caseA_det hu, mul_assoc]; exact mul_ne_zero (inv_ne_zero hu) hp⟩⟩
      left_inv := fun ⟨X, hlin, _⟩ ↦ Subtype.ext (hrec hlin).symm
      right_inv := fun ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩ ↦ rfl }
  rw [Nat.card_congr hequiv]
  by_cases hchar : ringChar F = 2
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hchar).elim]
    have h2 : (2 : F) = 0 := by
      have h := CharP.cast_eq_zero F (ringChar F); rw [hchar] at h; exact_mod_cast h
    let eChar2 : {p // P p} ≃ GL (Fin 2) F × Fˣ × F × F × F × F × F :=
      { toFun := fun ⟨(a₁, b₁, c₁, a₂, b₂, c₂, x₀, x₁, x₂, x₃), hp⟩ ↦
          (Matrix.nonsingInvUnit (Matrix.of fun i j : Fin 2 ↦
              if i = 0 then ![a₁, b₁] j else ![a₂, b₂] j) (by
            rw [isUnit_iff_ne_zero]
            have hdet3 :
                (Matrix.of fun i j : Fin 3 ↦
                  if i = 0 then ![a₁, b₁, 2 * u ^ 2 * c₁] j
                  else if i = 1 then ![a₂, b₂, 2 * u ^ 2 * c₂] j
                  else ![x₀, x₁, u ^ 2 * x₃ + x₂] j).det =
                  (u ^ 2 * x₃ + x₂) * (a₁ * b₂ - b₁ * a₂) := by
              rw [Matrix.det_fin_three]; dsimp; rw [h2]; ring
            dsimp only [P] at hp
            rw [hdet3] at hp; rw [Matrix.det_fin_two]; dsimp at hp ⊢
            exact right_ne_zero_of_mul (right_ne_zero_of_mul hp)),
            Units.mk0 (x₃ - u⁻¹ ^ 2 * x₂) (left_ne_zero_of_mul hp), c₁, c₂, x₀, x₁, x₂)
        invFun := fun ⟨B, d, c₁, c₂, x₀, x₁, x₂⟩ ↦
          ⟨(B.val 0 0, B.val 0 1, c₁, B.val 1 0, B.val 1 1, c₂,
              x₀, x₁, x₂, (d : F) + u⁻¹ ^ 2 * x₂), by
            dsimp [P]
            have hdetB : B.val 0 0 * B.val 1 1 - B.val 0 1 * B.val 1 0 ≠ 0 := by
              have h := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det B.val).mp B.isUnit)
              rwa [Matrix.det_fin_two] at h
            have hsum : u ^ 2 * ((d : F) + u⁻¹ ^ 2 * x₂) + x₂ = u ^ 2 * (d : F) := by
              have h2' : u ^ 2 * u⁻¹ ^ 2 + 1 = 0 := by
                have hmul : u ^ 2 * u⁻¹ ^ 2 = 1 := by field_simp
                rw [hmul, show (1 : F) + 1 = 2 by norm_num, h2]
              linear_combination x₂ * h2'
            have hdet3 :
                (Matrix.of fun i j : Fin 3 ↦
                  if i = 0 then ![B.val 0 0, B.val 0 1, 2 * u ^ 2 * c₁] j
                  else if i = 1 then ![B.val 1 0, B.val 1 1, 2 * u ^ 2 * c₂] j
                  else ![x₀, x₁, u ^ 2 * ((d : F) + u⁻¹ ^ 2 * x₂) + x₂] j).det =
                  (u ^ 2 * ((d : F) + u⁻¹ ^ 2 * x₂) + x₂) *
                    (B.val 0 0 * B.val 1 1 - B.val 0 1 * B.val 1 0) := by
              rw [Matrix.det_fin_three]; dsimp; rw [h2]; ring
            rw [add_sub_cancel_right, hdet3, hsum]
            exact mul_ne_zero (Units.ne_zero d)
              (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hu) (Units.ne_zero d)) hdetB)⟩
        left_inv := fun ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, _⟩ ↦ by ext <;> simp [Units.mk0]
        right_inv := fun ⟨B, d, c₁, c₂, x₀, x₁, x₂⟩ ↦ by
          refine Prod.ext (Units.ext ?_) (Prod.ext (Units.ext ?_) rfl)
          · ext i j; fin_cases i <;> fin_cases j <;> simp
          · simp }
    rw [Nat.card_congr eChar2, Nat.card_prod, Nat.card_prod, Nat.card_prod, Nat.card_prod,
      Nat.card_prod, Nat.card_prod, natCard_gl_two, natCard_unit_eq_sub_one,
      Nat.card_eq_fintype_card]
    dsimp only [q]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ (hchar h).elim]
    have h2 : (2 : F) ≠ 0 := two_ne_zero_of_char_ne_two hchar
    have hc_scale : 2 * u ^ 2 ≠ 0 := mul_ne_zero h2 (pow_ne_zero 2 hu)
    let eCharOdd : {p // P p} ≃ GL (Fin 3) F × Fˣ :=
      { toFun := fun ⟨(a₁, b₁, c₁, a₂, b₂, c₂, x₀, x₁, x₂, x₃), hp⟩ ↦
          (Matrix.nonsingInvUnit (Matrix.of fun i j : Fin 3 ↦
              if i = 0 then ![a₁, b₁, 2 * u ^ 2 * c₁] j
              else if i = 1 then ![a₂, b₂, 2 * u ^ 2 * c₂] j
              else ![x₀, x₁, u ^ 2 * x₃ + x₂] j)
            (isUnit_iff_ne_zero.mpr (right_ne_zero_of_mul hp)),
            Units.mk0 (x₃ - u⁻¹ ^ 2 * x₂) (left_ne_zero_of_mul hp))
        invFun := fun ⟨B, d⟩ ↦
          ⟨(B.val 0 0, B.val 0 1, (2 * u ^ 2)⁻¹ * B.val 0 2,
              B.val 1 0, B.val 1 1, (2 * u ^ 2)⁻¹ * B.val 1 2,
              B.val 2 0, B.val 2 1, 2⁻¹ * (B.val 2 2 - u ^ 2 * (d : F)),
              (2 * u ^ 2)⁻¹ * (B.val 2 2 + u ^ 2 * (d : F))), by
            dsimp [P]
            have hdiff :
                (2 * u ^ 2)⁻¹ * (B.val 2 2 + u ^ 2 * (d : F)) -
                  u⁻¹ ^ 2 * (2⁻¹ * (B.val 2 2 - u ^ 2 * (d : F))) = (d : F) := by
              field_simp; ring
            have hmat :
                (Matrix.of fun i j : Fin 3 ↦
                  if i = 0 then ![B.val 0 0, B.val 0 1,
                    2 * u ^ 2 * ((2 * u ^ 2)⁻¹ * B.val 0 2)] j
                  else if i = 1 then ![B.val 1 0, B.val 1 1,
                    2 * u ^ 2 * ((2 * u ^ 2)⁻¹ * B.val 1 2)] j
                  else ![B.val 2 0, B.val 2 1,
                    u ^ 2 * ((2 * u ^ 2)⁻¹ * (B.val 2 2 + u ^ 2 * (d : F))) +
                      2⁻¹ * (B.val 2 2 - u ^ 2 * (d : F))] j) = B.val := by
              ext i j; fin_cases i <;> fin_cases j <;> dsimp <;> field_simp; ring
            rw [hdiff, hmat]
            exact mul_ne_zero (Units.ne_zero d)
              (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det B.val).mp B.isUnit))⟩
        left_inv := fun ⟨(a₁, b₁, c₁, a₂, b₂, c₂, x₀, x₁, x₂, x₃), _⟩ ↦ by
          ext <;> simp only [nonsingInvUnit_apply, Units.val_mk0] <;> dsimp <;> field_simp <;> ring
        right_inv := fun ⟨B, d⟩ ↦ by
          refine Prod.ext (Units.ext ?_) (Units.ext ?_)
          · ext i j; fin_cases i <;> fin_cases j <;>
              simp only [nonsingInvUnit_val] <;> dsimp <;> field_simp; ring
          · simp only [Units.val_mk0]; field_simp; ring }
    rw [Nat.card_congr eCharOdd, Nat.card_prod, natCard_gl_three, natCard_unit_eq_sub_one]
    dsimp only [q]; ring

private lemma part112_caseC2_det {F : Type u} [Field F] {u : F} (hu : u ≠ 0) (a b x₂ x₃ : F) :
    (Matrix.of fun i j : Fin 4 ↦
      if i = 0 then ![0, a, 0, 0] j
      else if i = 1 then ![b, 0, 0, 0] j
      else if i = 2 then ![0, 0, u * x₃, u⁻¹ ^ 3 * x₂] j
      else ![0, 0, x₂, x₃] j).det =
      -a * b * u * (x₃ - u⁻¹ ^ 2 * x₂) * (x₃ + u⁻¹ ^ 2 * x₂) := by
  rw [det_fin4_expand]; dsimp; field_simp; ring

/-- Fixed-matrix count for `μ = {1, 1, 2}` when `t_0, t_1` are distinct nontrivial cube roots of
unity and `t_2 t_3 = 1`: `q (q - 1)^3` if `ringChar F = 2` and `(q - 1)^4` otherwise. -/
theorem fixedMatrixCount_part112_caseC2 (F : Type u) [Field F] [Fintype F]
    {t : Fin 4 → Fˣ} (ht0 : t 0 ≠ 1) (ht1 : t 1 ≠ 1) (ht01 : t 0 ≠ t 1)
    (hc0 : t 0 ^ 3 = 1) (hc1 : t 1 ^ 3 = 1) (ht23 : t 2 * t 3 = 1) :
    fixedMatrixCount F part112 t =
      let q := Fintype.card F
      if ringChar F = 2 then q * (q - 1) ^ 3 else (q - 1) ^ 4 := by
  classical
  dsimp only; set q := Fintype.card F
  rw [fixedMatrixCount_eq_natCard_det_ne_zero]
  set u : F := (t 2 : F)
  have hu_def : (t 2 : F) = u := rfl
  have hu : u ≠ 0 := Units.ne_zero _
  have ht23_raw : (t 2 : F) * (t 3 : F) = 1 := by simpa using congrArg Units.val ht23
  have ht23_val : u * (t 3 : F) = 1 := ht23_raw
  have ht3_val : (t 3 : F) = u⁻¹ := eq_inv_of_mul_eq_one_right ht23_val
  have ht0_sq_eq : t 1 = t 0 ^ 2 := by
    have h0_val : (t 0 : F) ^ 3 = 1 := by simpa using congrArg Units.val hc0
    have h1_val : (t 1 : F) ^ 3 = 1 := by simpa using congrArg Units.val hc1
    have hcyc0 : (t 0 : F) ^ 2 + (t 0 : F) + 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination h0_val :
        ((t 0 : F) - 1) * ((t 0 : F) ^ 2 + (t 0 : F) + 1) = 0)).resolve_left
        (sub_ne_zero.mpr fun h ↦ ht0 (Units.ext h))
    have hcyc1 : (t 1 : F) ^ 2 + (t 1 : F) + 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination h1_val :
        ((t 1 : F) - 1) * ((t 1 : F) ^ 2 + (t 1 : F) + 1) = 0)).resolve_left
        (sub_ne_zero.mpr fun h ↦ ht1 (Units.ext h))
    have hsum01 : (t 1 : F) + (t 0 : F) + 1 = 0 :=
      (mul_eq_zero.mp (by linear_combination hcyc1 - hcyc0 :
        ((t 1 : F) - (t 0 : F)) * ((t 1 : F) + (t 0 : F) + 1) = 0)).resolve_left
        (sub_ne_zero.mpr fun h ↦ ht01 (Units.ext h).symm)
    exact Units.ext (by simpa [Units.val_pow_eq_pow_val] using
      (by linear_combination hsum01 - hcyc0 : (t 1 : F) = (t 0 : F) ^ 2))
  have ht1_sq_eq : t 0 = t 1 ^ 2 := by
    calc t 0 = t 0 ^ 3 * t 0 := by rw [hc0, one_mul]
      _ = (t 0 ^ 2) ^ 2 := by group
      _ = t 1 ^ 2 := by rw [← ht0_sq_eq]
  have h01_val : (t 0 : F) = (t 1 : F) ^ 2 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val ht1_sq_eq
  have h10_val : (t 1 : F) = (t 0 : F) ^ 2 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val ht0_sq_eq
  have hrec : ∀ {X : Matrix (Fin 4) (Fin 4) F},
      (∀ i j : Fin 4,
        (t i : F) * X i j -
          (t j : F) ^ 2 * X (permOfPartition part112 i) (permOfPartition part112 j) = 0) →
      X = Matrix.of fun i j : Fin 4 ↦
        if i = 0 then ![0, X 0 1, 0, 0] j
        else if i = 1 then ![X 1 0, 0, 0, 0] j
        else if i = 2 then ![0, 0, u * X 3 3, u⁻¹ ^ 3 * X 3 2] j
        else ![0, 0, X 3 2, X 3 3] j := fun {X} hlin ↦ by
    obtain ⟨h01, h02, h20, h22⟩ := part112_eqs t X hlin
    have x00 : X 0 0 = 0 := (mul_eq_zero.mp (h01 0 (by decide) 0 (by decide))).resolve_left
      (sub_ne_zero.mpr fun h ↦ ht01 (Units.ext (h.trans h10_val.symm)))
    have x11 : X 1 1 = 0 := (mul_eq_zero.mp (h01 1 (by decide) 1 (by decide))).resolve_left
      (sub_ne_zero.mpr fun h ↦ ht01 (Units.ext (h01_val.trans h.symm)))
    have x02 : X 0 2 = 0 := (mul_eq_zero.mp (h02 0 (by decide)).2.2).resolve_left <| by
      rw [show (t 2 : F) ^ 2 * (t 3 : F) ^ 2 = ((t 2 : F) * (t 3 : F)) ^ 2 by ring,
        ht23_raw, one_pow]
      exact sub_ne_zero.mpr fun h ↦ ht1 (Units.ext (h10_val.trans h))
    have x03 : X 0 3 = 0 := by simpa [x02] using (h02 0 (by decide)).2.1
    have x12 : X 1 2 = 0 := (mul_eq_zero.mp (h02 1 (by decide)).2.2).resolve_left <| by
      rw [show (t 2 : F) ^ 2 * (t 3 : F) ^ 2 = ((t 2 : F) * (t 3 : F)) ^ 2 by ring,
        ht23_raw, one_pow]
      exact sub_ne_zero.mpr fun h ↦ ht0 (Units.ext (h01_val.trans h))
    have x13 : X 1 3 = 0 := by simpa [x12] using (h02 1 (by decide)).2.1
    have h04 : (t 0 : F) ^ 4 ≠ 1 := fun h ↦ ht0 <| Units.ext <| by
      have h0_val : (t 0 : F) ^ 3 = 1 := by simpa using congrArg Units.val hc0
      calc (t 0 : F) = (t 0 : F) ^ 3 * (t 0 : F) := by rw [h0_val, one_mul]
        _ = (t 0 : F) ^ 4 := by ring
        _ = 1 := h
    have h14 : (t 1 : F) ^ 4 ≠ 1 := fun h ↦ ht1 <| Units.ext <| by
      have h1_val : (t 1 : F) ^ 3 = 1 := by simpa using congrArg Units.val hc1
      calc (t 1 : F) = (t 1 : F) ^ 3 * (t 1 : F) := by rw [h1_val, one_mul]
        _ = (t 1 : F) ^ 4 := by ring
        _ = 1 := h
    have x30 : X 3 0 = 0 := (mul_eq_zero.mp (h20 0 (by decide)).2.2).resolve_left <| by
      rw [ht23_raw]; exact sub_ne_zero.mpr h04.symm
    have x20 : X 2 0 = 0 := by simpa [x30] using (h20 0 (by decide)).1
    have x31 : X 3 1 = 0 := (mul_eq_zero.mp (h20 1 (by decide)).2.2).resolve_left <| by
      rw [ht23_raw]; exact sub_ne_zero.mpr h14.symm
    have x21 : X 2 1 = 0 := by simpa [x31] using (h20 1 (by decide)).1
    have x22 : X 2 2 = u * X 3 3 := by
      have h := sub_eq_zero.mp h22.1; rw [hu_def] at h
      calc X 2 2 = u⁻¹ * (u * X 2 2) := by field_simp
        _ = u⁻¹ * (u ^ 2 * X 3 3) := by rw [h]
        _ = u * X 3 3 := by field_simp
    have x23 : X 2 3 = u⁻¹ ^ 3 * X 3 2 := by
      have h := sub_eq_zero.mp h22.2.2.1; rw [hu_def, ht3_val] at h
      calc X 2 3 = u⁻¹ * (u * X 2 3) := by field_simp
        _ = u⁻¹ * (u⁻¹ ^ 2 * X 3 2) := by rw [h]
        _ = u⁻¹ ^ 3 * X 3 2 := by field_simp
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [x00, x11, x02, x03, x12, x13, x30, x20, x31, x21, x22, x23]
  let P : F × F → Prop := fun p ↦ p.2 ≠ u⁻¹ ^ 2 * p.1 ∧ p.2 ≠ -(u⁻¹ ^ 2 * p.1)
  have hequiv :
      {X : Matrix (Fin 4) (Fin 4) F //
        (∀ i j : Fin 4,
          (t i : F) * X i j -
            (t j : F) ^ 2 * X (permOfPartition part112 i) (permOfPartition part112 j) = 0) ∧
          X.det ≠ 0} ≃ Fˣ × Fˣ × {p : F × F // P p} :=
    { toFun := fun ⟨X, hlin, hdet⟩ ↦
        have hdet' :
            -X 0 1 * X 1 0 * u * (X 3 3 - u⁻¹ ^ 2 * X 3 2) *
              (X 3 3 + u⁻¹ ^ 2 * X 3 2) ≠ 0 := by
          rw [hrec hlin, part112_caseC2_det hu] at hdet; exact hdet
        (Units.mk0 (X 0 1) (fun h0 ↦ hdet' (by simp [h0])),
          Units.mk0 (X 1 0) (fun h0 ↦ hdet' (by simp [h0])),
          ⟨(X 3 2, X 3 3),
            ⟨fun heq ↦ right_ne_zero_of_mul (left_ne_zero_of_mul hdet') (sub_eq_zero.mpr heq),
              fun heq ↦ right_ne_zero_of_mul hdet'
                (by dsimp only at heq; rw [heq, neg_add_cancel])⟩⟩)
      invFun := fun ⟨a, b, ⟨p, hp⟩⟩ ↦
        ⟨Matrix.of fun i j : Fin 4 ↦
            if i = 0 then ![0, (a : F), 0, 0] j
            else if i = 1 then ![(b : F), 0, 0, 0] j
            else if i = 2 then ![0, 0, u * p.2, u⁻¹ ^ 3 * p.1] j
            else ![0, 0, p.1, p.2] j,
          ⟨fun i j ↦ by
              rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 by fin_cases i <;> simp) with
                  rfl | rfl | rfl | rfl <;>
                rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 by fin_cases j <;> simp) with
                    rfl | rfl | rfl | rfl <;>
                (simp only [permOfPartition_part112, hu_def, ht3_val, Matrix.of_apply,
                  Equiv.swap_apply_left, Equiv.swap_apply_right,
                  Equiv.swap_apply_of_ne_of_ne (by decide : (0 : Fin 4) ≠ 2)
                    (by decide : (0 : Fin 4) ≠ 3),
                  Equiv.swap_apply_of_ne_of_ne (by decide : (1 : Fin 4) ≠ 2)
                    (by decide : (1 : Fin 4) ≠ 3)];
                  dsimp; first | ring1 | (rw [h01_val]; ring1) | (rw [h10_val]; ring1) |
                    (field_simp; done) | (field_simp; ring1)),
            by
              rw [part112_caseC2_det hu]
              refine mul_ne_zero (mul_ne_zero
                (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (Units.ne_zero a)) (Units.ne_zero b))
                  hu) (sub_ne_zero.mpr hp.1)) ?_
              intro hadd; exact hp.2 (eq_neg_of_add_eq_zero_left hadd)⟩⟩
      left_inv := fun ⟨X, hlin, _⟩ ↦ Subtype.ext (hrec hlin).symm
      right_inv := fun ⟨_, _, ⟨⟨_, _⟩, _⟩⟩ ↦ by ext <;> simp }
  rw [Nat.card_congr hequiv, Nat.card_prod, Nat.card_prod, natCard_unit_eq_sub_one]
  by_cases hchar : ringChar F = 2
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hchar).elim]
    have h2 : (2 : F) = 0 := by
      have h := CharP.cast_eq_zero F (ringChar F); rw [hchar] at h; exact_mod_cast h
    have hneg : ∀ y : F, -y = y := fun y ↦
      neg_eq_iff_add_eq_zero.mpr (by linear_combination y * h2)
    let e2 : {p : F × F // P p} ≃ F × Fˣ :=
      { toFun := fun ⟨p, hp⟩ ↦ (p.1, Units.mk0 (p.2 - u⁻¹ ^ 2 * p.1) (sub_ne_zero.mpr hp.1))
        invFun := fun r ↦
          ⟨(r.1, (r.2 : F) + u⁻¹ ^ 2 * r.1),
            ⟨by simp [Units.ne_zero r.2], by rw [hneg]; simp [Units.ne_zero r.2]⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext <;> simp
        right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp }
    rw [Nat.card_congr e2, Nat.card_prod, Nat.card_eq_fintype_card,
      Nat.card_eq_fintype_card, Fintype.card_units]
    dsimp only [q]; ring
  · rw [ite_eq_right_iff.mpr fun h ↦ (hchar h).elim]
    have h2 : (2 : F) ≠ 0 := two_ne_zero_of_char_ne_two hchar
    have hc_ne : u⁻¹ ^ 2 ≠ 0 := pow_ne_zero 2 (inv_ne_zero hu)
    let eOdd : {p : F × F // P p} ≃ Fˣ × Fˣ :=
      { toFun := fun ⟨p, hp⟩ ↦
          (Units.mk0 (p.2 - u⁻¹ ^ 2 * p.1) (sub_ne_zero.mpr hp.1),
            Units.mk0 (p.2 + u⁻¹ ^ 2 * p.1)
              (fun hadd ↦ hp.2 (eq_neg_of_add_eq_zero_left hadd)))
        invFun := fun r ↦
          ⟨((2 * u⁻¹ ^ 2)⁻¹ * ((r.2 : F) - (r.1 : F)), 2⁻¹ * ((r.1 : F) + (r.2 : F))), by
            have hsub : 2⁻¹ * ((r.1 : F) + (r.2 : F)) -
                u⁻¹ ^ 2 * ((2 * u⁻¹ ^ 2)⁻¹ * ((r.2 : F) - (r.1 : F))) = (r.1 : F) := by
              field_simp; ring
            have hadd : 2⁻¹ * ((r.1 : F) + (r.2 : F)) +
                u⁻¹ ^ 2 * ((2 * u⁻¹ ^ 2)⁻¹ * ((r.2 : F) - (r.1 : F))) = (r.2 : F) := by
              field_simp; ring
            exact ⟨fun heq ↦ Units.ne_zero r.1 (by dsimp only at heq; rw [← hsub, heq, sub_self]),
              fun heq ↦ Units.ne_zero r.2
                (by dsimp only at heq; rw [← hadd, heq, neg_add_cancel])⟩⟩
        left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext <;> simp only [Units.val_mk0] <;> (field_simp; ring)
        right_inv := fun ⟨_, _⟩ ↦ by ext <;> simp only [Units.val_mk0] <;> (field_simp; ring) }
    rw [Nat.card_congr eOdd, Nat.card_prod, Nat.card_eq_fintype_card, Fintype.card_units]
    dsimp only [q]; ring

/-- Partition contribution `B({1, 1, 2})` over a finite field `F`. -/
theorem partitionContribution_part112 (F : Type u) [Field F] [Fintype F] :
    partitionContribution F part112 =
      let q : ℚ := Fintype.card F
      if ringChar F = 2 then
        q * (q - 1) ^ 4 * (q ^ 6 + q ^ 5 + 2 * factorIndicator 3 (Fintype.card F - 1)) / 4
      else
        (q - 1) ^ 5 *
          ((q ^ 4 + q ^ 3) * (q ^ 2 + q + 1) + 2 * factorIndicator 3 (Fintype.card F - 1)) / 4 := by
  classical
  dsimp only; set q : ℚ := (Fintype.card F : ℚ)
  rw [partitionContribution_eq_sum, partitionDenom_part112]
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  let A : Finset (Fin 4 → Fˣ) := Finset.univ.filter fun t ↦ t 0 = 1 ∧ t 1 = 1 ∧ t 2 * t 3 = 1
  let C2 : Finset (Fin 4 → Fˣ) := Finset.univ.filter fun t ↦
    t 0 ≠ 1 ∧ t 1 ≠ 1 ∧ t 0 ≠ t 1 ∧ t 0 ^ 3 = 1 ∧ t 1 ^ 3 = 1 ∧ t 2 * t 3 = 1
  have hdisj : Disjoint A C2 := Finset.disjoint_filter.mpr fun t _ hA hC ↦ hC.1 hA.1
  have hcardA : A.card = Fintype.card F - 1 := by
    have eA : {t : Fin 4 → Fˣ // t ∈ A} ≃ Fˣ :=
      { toFun := fun ⟨t, _⟩ ↦ t 2
        invFun := fun u ↦ ⟨![1, 1, u, u⁻¹], Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
        left_inv := fun ⟨t, ht⟩ ↦ by
          obtain ⟨h0, h1, h23⟩ := (Finset.mem_filter.mp ht).2
          have h3 : t 3 = (t 2)⁻¹ := eq_inv_of_mul_eq_one_right h23
          ext i; fin_cases i <;> simp [h0, h1, h3]
        right_inv := fun _ ↦ rfl }
    have h := Nat.card_congr eA
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, natCard_unit_eq_sub_one] at h; exact h
  have hcardC2 : C2.card = (if 3 ∣ Fintype.card F - 1 then 2 else 0) * (Fintype.card F - 1) := by
    have eC2 : {t : Fin 4 → Fˣ // t ∈ C2} ≃ {u : Fˣ // u ≠ 1 ∧ u ^ 3 = 1} × Fˣ :=
      { toFun := fun ⟨t, ht⟩ ↦
          let h := (Finset.mem_filter.mp ht).2; (⟨t 0, h.1, h.2.2.2.1⟩, t 2)
        invFun := fun ⟨⟨u, hu1, hu3⟩, v⟩ ↦
          ⟨![u, u ^ 2, v, v⁻¹], Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hu2_ne1 : u ^ 2 ≠ 1 := fun h1 ↦ hu1 <| by
              calc u = u ^ 3 * (u ^ 2)⁻¹ := by group
                _ = 1 := by rw [hu3, h1]; simp
            have hu_ne_u2 : u ≠ u ^ 2 := fun heq ↦ hu1 <| by
              calc u = u ^ 2 * u⁻¹ := by group
                _ = 1 := by rw [← heq]; group
            have hu2_cube : (u ^ 2) ^ 3 = 1 := by rw [← pow_mul, mul_comm, pow_mul, hu3, one_pow]
            simp [hu1, hu2_ne1, hu_ne_u2, hu3, hu2_cube]⟩⟩
        left_inv := fun ⟨t, ht⟩ ↦ by
          obtain ⟨ht0, ht1, ht01, hc0, hc1, h23⟩ := (Finset.mem_filter.mp ht).2
          have h3 : t 3 = (t 2)⁻¹ := eq_inv_of_mul_eq_one_right h23
          have h1_eq : t 1 = t 0 ^ 2 := by
            have h0_val : (t 0 : F) ^ 3 = 1 := by simpa using congrArg Units.val hc0
            have h1_val : (t 1 : F) ^ 3 = 1 := by simpa using congrArg Units.val hc1
            have hcyc0 : (t 0 : F) ^ 2 + (t 0 : F) + 1 = 0 :=
              (mul_eq_zero.mp (by linear_combination h0_val :
                ((t 0 : F) - 1) * ((t 0 : F) ^ 2 + (t 0 : F) + 1) = 0)).resolve_left
                (sub_ne_zero.mpr fun h ↦ ht0 (Units.ext h))
            have hcyc1 : (t 1 : F) ^ 2 + (t 1 : F) + 1 = 0 :=
              (mul_eq_zero.mp (by linear_combination h1_val :
                ((t 1 : F) - 1) * ((t 1 : F) ^ 2 + (t 1 : F) + 1) = 0)).resolve_left
                (sub_ne_zero.mpr fun h ↦ ht1 (Units.ext h))
            have hsum01 : (t 1 : F) + (t 0 : F) + 1 = 0 :=
              (mul_eq_zero.mp (by linear_combination hcyc1 - hcyc0 :
                ((t 1 : F) - (t 0 : F)) * ((t 1 : F) + (t 0 : F) + 1) = 0)).resolve_left
                (sub_ne_zero.mpr fun h ↦ ht01 (Units.ext h).symm)
            exact Units.ext (by simpa [Units.val_pow_eq_pow_val] using
              (by linear_combination hsum01 - hcyc0 : (t 1 : F) = (t 0 : F) ^ 2))
          ext i; fin_cases i <;> simp [h1_eq, h3]
        right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by ext <;> simp }
    have h := Nat.card_congr eC2
    rw [Nat.card_eq_fintype_card, Fintype.card_coe, Nat.card_prod,
      natCard_primCubeRoots_units, natCard_unit_eq_sub_one] at h; exact h
  have hsum :
      (∑ t : Fin 4 → Fˣ, (fixedMatrixCount F part112 t : ℚ)) =
        (∑ t ∈ A, (fixedMatrixCount F part112 t : ℚ)) +
          ∑ t ∈ C2, (fixedMatrixCount F part112 t : ℚ) := by
    rw [← Finset.sum_union hdisj]; symm
    refine Finset.sum_subset (Finset.subset_univ _) fun t _ hnot ↦ ?_
    simp only [Finset.mem_union, A, C2, Finset.mem_filter, Finset.mem_univ, true_and] at hnot
    rw [fixedMatrixCount_part112_eq_zero_of_not F hnot, Nat.cast_zero]
  rw [hsum]
  by_cases hchar : ringChar F = 2
  · simp only [hchar, ↓reduceIte]
    have hA : (∑ t ∈ A, (fixedMatrixCount F part112 t : ℚ)) =
        (A.card : ℚ) * (q ^ 6 * (q - 1) ^ 3 * (q + 1)) := by
      have hcongr : ∀ t ∈ A, (fixedMatrixCount F part112 t : ℚ) =
          q ^ 6 * (q - 1) ^ 3 * (q + 1) := fun t ht ↦ by
        obtain ⟨h0, h1, h23⟩ := (Finset.mem_filter.mp ht).2
        rw [fixedMatrixCount_part112_caseA F h0 h1 h23]
        dsimp only
        simp only [hchar, ↓reduceIte, Nat.cast_mul, Nat.cast_pow,
          Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_add, Nat.cast_one]; rfl
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    have hC2 : (∑ t ∈ C2, (fixedMatrixCount F part112 t : ℚ)) =
        (C2.card : ℚ) * (q * (q - 1) ^ 3) := by
      have hcongr : ∀ t ∈ C2, (fixedMatrixCount F part112 t : ℚ) = q * (q - 1) ^ 3 :=
        fun t ht ↦ by
          obtain ⟨h0, h1, h01, hc0, hc1, h23⟩ := (Finset.mem_filter.mp ht).2
          rw [fixedMatrixCount_part112_caseC2 F h0 h1 h01 hc0 hc1 h23]
          dsimp only
          simp only [hchar, ↓reduceIte, Nat.cast_mul, Nat.cast_pow,
            Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one]; rfl
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hA, hC2, hcardA, hcardC2, Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one]
    by_cases hdvd : 3 ∣ Fintype.card F - 1
    · rw [factorIndicator_of_dvd hdvd]
      simp only [hdvd, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one]
      dsimp only [q]; ring
    · rw [factorIndicator_of_not_dvd hdvd]
      simp only [hdvd, ↓reduceIte, Nat.cast_zero, zero_mul]
      dsimp only [q]; ring
  · simp only [hchar, ↓reduceIte]
    have hA : (∑ t ∈ A, (fixedMatrixCount F part112 t : ℚ)) =
        (A.card : ℚ) * (q ^ 3 * (q - 1) ^ 4 * (q + 1) * (q ^ 2 + q + 1)) := by
      have hcongr : ∀ t ∈ A, (fixedMatrixCount F part112 t : ℚ) =
          q ^ 3 * (q - 1) ^ 4 * (q + 1) * (q ^ 2 + q + 1) := fun t ht ↦ by
        obtain ⟨h0, h1, h23⟩ := (Finset.mem_filter.mp ht).2
        rw [fixedMatrixCount_part112_caseA F h0 h1 h23]
        dsimp only
        simp only [hchar, ↓reduceIte, Nat.cast_mul, Nat.cast_pow,
          Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_add, Nat.cast_one]; rfl
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    have hC2 : (∑ t ∈ C2, (fixedMatrixCount F part112 t : ℚ)) =
        (C2.card : ℚ) * ((q - 1) ^ 4) := by
      have hcongr : ∀ t ∈ C2, (fixedMatrixCount F part112 t : ℚ) = (q - 1) ^ 4 :=
        fun t ht ↦ by
          obtain ⟨h0, h1, h01, hc0, hc1, h23⟩ := (Finset.mem_filter.mp ht).2
          rw [fixedMatrixCount_part112_caseC2 F h0 h1 h01 hc0 hc1 h23]
          dsimp only
          simp only [hchar, ↓reduceIte, Nat.cast_pow,
            Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one]; rfl
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    rw [hA, hC2, hcardA, hcardC2, Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one]
    by_cases hdvd : 3 ∣ Fintype.card F - 1
    · rw [factorIndicator_of_dvd hdvd]
      simp only [hdvd, ↓reduceIte, Nat.cast_mul, Nat.cast_ofNat,
        Nat.cast_sub (by omega : 1 ≤ Fintype.card F), Nat.cast_one]
      dsimp only [q]; ring
    · rw [factorIndicator_of_not_dvd hdvd]
      simp only [hdvd, ↓reduceIte, Nat.cast_zero, zero_mul]
      dsimp only [q]; ring

/-- Normalized contribution `B({1, 1, 2}) / (q - 1)^4` equal to `dimFourTermB1 q` when
`ringChar F = 2` and `dimFourTermB1' q` otherwise. -/
theorem partitionContribution_part112_div (F : Type u) [Field F] [Fintype F] :
    partitionContribution F part112 / (((Fintype.card F : ℚ) - 1) ^ 4) =
      if ringChar F = 2 then dimFourTermB1 (Fintype.card F)
      else dimFourTermB1' (Fintype.card F) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hq1 : ((Fintype.card F : ℚ) - 1) ≠ 0 := by
    have : (2 : ℚ) ≤ (Fintype.card F : ℚ) := by exact_mod_cast hq
    linarith
  rw [partitionContribution_part112, dimFourTermB1_def, dimFourTermB1'_def]
  by_cases hchar : ringChar F = 2
  · simp only [hchar, ↓reduceIte]; field_simp
  · simp only [hchar, ↓reduceIte]; field_simp

/-- Concrete witness on `GaloisField 2 2`: the normalized contribution for `part112` equals
`5122`, which differs from the alternative expression `4 (4^6 + 4^5 + 2 · 4 P_3) / 4 = 5128`. -/
theorem partitionContribution_part112_div_galoisField_2_2 :
    partitionContribution (GaloisField 2 2) part112 /
        (((Nat.card (GaloisField 2 2) : ℚ) - 1) ^ 4) = 5122 ∧
      (5122 : ℚ) ≠
        (4 : ℚ) * ((4 : ℚ) ^ 6 + (4 : ℚ) ^ 5 + 2 * 4 * factorIndicator 3 (4 - 1)) / 4 := by
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, galoisField_two_two_natCard]
  rw [Nat.card_eq_fintype_card, partitionContribution_part112_div, galoisField_two_two_char, hcard]
  simp only [↓reduceIte, dimFourTermB1_def]
  have hdvd : 3 ∣ 4 - 1 := by decide
  rw [factorIndicator_of_dvd hdvd]; norm_num


/-- Full support characterization for `b({1, 1, 2}, t)` over a finite field `F`. -/
theorem fixedMatrixCount_part112_ne_zero_iff (F : Type u) [Field F] [Finite F]
    (t : Fin 4 → Fˣ) :
    fixedMatrixCount F part112 t ≠ 0 ↔
      (t 0 = 1 ∧ t 1 = 1 ∧ t 2 * t 3 = 1) ∨
        (t 0 ≠ 1 ∧ t 1 ≠ 1 ∧ t 0 ≠ t 1 ∧ t 0 ^ 3 = 1 ∧ t 1 ^ 3 = 1 ∧ t 2 * t 3 = 1) := by
  let _ : Fintype F := Fintype.ofFinite F
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  refine ⟨fun hne ↦ by_contra fun hn ↦ hne (fixedMatrixCount_part112_eq_zero_of_not F hn), ?_⟩
  rintro (⟨h0, h1, h23⟩ | ⟨h0, h1, h01, hc0, hc1, h23⟩)
  · rw [fixedMatrixCount_part112_caseA F h0 h1 h23]; dsimp only; split_ifs
    · exact Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega))
        (Nat.pow_pos (by omega))) (by omega))
    · exact Nat.ne_of_gt (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega))
        (Nat.pow_pos (by omega))) (by omega)) (by omega))
  · rw [fixedMatrixCount_part112_caseC2 F h0 h1 h01 hc0 hc1 h23]; dsimp only; split_ifs
    · exact Nat.ne_of_gt (Nat.mul_pos (by omega) (Nat.pow_pos (by omega)))
    · exact Nat.ne_of_gt (Nat.pow_pos (by omega))

end

end Papers.arxiv_2310_12368
