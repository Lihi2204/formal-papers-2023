module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ali Azimi, R. B. Bapat, and Mohammad Farrokhi
Derakhshandeh Ghouchan, "Moore-Penrose inverses of incidence matrices", arXiv:2305.12929 (v1),
https://arxiv.org/abs/2305.12929v1. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors
is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Papers.arxiv_2305_12929.SetInclusion

import Mathlib.Algebra.Group.ForwardDiff

/-!
# Moore–Penrose Inverses of Set Inclusion Incidence Matrices: Main Theorems

This module formalizes the one-sided inverse identities (Lemma 2.2), symmetry and
Moore–Penrose pseudoinverse formula `M⁺ = M*` (Theorem 2.3), prime-characteristic criterion via
integer denominator clearing, and concrete `Fin 4` / `Fin 3` benchmarks from Section 2 of
A. Azimi, R. B. Bapat, and M. Farrokhi D. G., *Moore-Penrose inverses of incidence matrices*,
`arXiv:2305.12929v1`, building on `Papers.arxiv_2305_12929.SetInclusion`.

## Main declarations

- One-sided inverses (Lemma 2.2): `setInclusionMatrix_mul_setInclusionCandidate_eq_one`,
  `setInclusionMatrixFin_mul_setInclusionCandidateFin_eq_one`,
  `setInclusionCandidate_mul_setInclusionMatrix_eq_one`,
  `setInclusionCandidateFin_mul_setInclusionMatrixFin_eq_one`.
- Symmetry & Moore–Penrose pseudoinverse (Theorem 2.3):
  `isSymm_setInclusionMatrix_mul_setInclusionCandidate`,
  `isSymm_setInclusionCandidate_mul_setInclusionMatrix`,
  `isMoorePenroseInverse_setInclusionMatrix`, `pinv_setInclusionMatrix`,
  `pinv_setInclusionMatrix_real`, `pinv_setInclusionMatrixFin`, `pinv_setInclusionMatrixFin_real`.
- Prime-characteristic criterion: `setInclusionCandidate_moorePenrose_of_charP`,
  `isMoorePenroseInverse_setInclusionMatrix_of_charP`,
  `setInclusionCandidate_moorePenrose_of_max_lt_charP`.
- Intended-domain benchmarks: `setInclusion_witness_fin_four_one_two`,
  `setInclusion_witness_fin_four_two_three`, `setInclusion_witness_fin_three_two_two`.
-/

public section

namespace Papers.arxiv_2305_12929

open Finset Matrix

/-! ### One-sided inverse identities (Lemma 2.2) -/

section OneSidedInverses

private lemma choose_fac_eq {n k m : ℕ} (hkn : k ≤ n) (hm : n - k = m) :
    n.choose k * k.factorial * m.factorial = n.factorial :=
  hm ▸ Nat.choose_mul_factorial_mul_factorial hkn

private lemma binom_identity_row {n r c k i : ℕ}
    (hki : k ≤ i) (hir : i ≤ r) (hkr : k < r) (hrc : r < c) (hrcn : r + c ≤ n) :
    (if r + i ≤ c + k then
        (r - k).choose (i - k) * (n - 2 * r + k).choose (c + k - (r + i))
      else 0) * (c - 1 - i).choose (r - i) * ((r - k) * (n - r).choose (r - k)) =
      (c - r) * (c - 1 - i).choose (r - 1 - k) * (r - k).choose (i - k) *
        ((n - r).choose (c - r) * (n - c).choose (r - i)) := by
  split_ifs with hric
  · set a₁ := c + k - (r + i)
    set b₁ := n - c - (r - i)
    set a₂ := r - i
    set b₂ := c - 1 - r
    set a₃ := r - k
    set a₄ := r - 1 - k
    set a₅ := c - r
    have h1 := choose_fac_eq (n := n - 2 * r + k) (k := a₁) (m := b₁) (by omega) (by omega)
    have h2 := choose_fac_eq (n := c - 1 - i) (k := a₂) (m := b₂) (by omega) (by omega)
    have h3 := choose_fac_eq (n := n - r) (k := a₃) (m := n - 2 * r + k) (by omega) (by omega)
    have h4 := choose_fac_eq (n := c - 1 - i) (k := a₄) (m := a₁) (by omega) (by omega)
    have h5 := choose_fac_eq (n := n - r) (k := a₅) (m := n - c) (by omega) (by omega)
    have h6 := choose_fac_eq (n := n - c) (k := a₂) (m := b₁) (by omega) (by omega)
    have hf4 : a₃ * a₄.factorial = a₃.factorial := by
      rw [show a₃ = a₄ + 1 by omega, Nat.factorial_succ]
    have hf5 : a₅ * b₂.factorial = a₅.factorial := by
      rw [show a₅ = b₂ + 1 by omega, Nat.factorial_succ]
    set P := a₁.factorial * b₁.factorial * a₂.factorial * b₂.factorial * a₄.factorial
    refine Nat.mul_right_cancel (by positivity : 0 < P) ?_
    calc a₃.choose (i - k) * (n - 2 * r + k).choose a₁ * (c - 1 - i).choose a₂ *
            (a₃ * (n - r).choose a₃) * P
        = a₃.choose (i - k) * ((n - 2 * r + k).choose a₁ * a₁.factorial * b₁.factorial) *
            ((c - 1 - i).choose a₂ * a₂.factorial * b₂.factorial) *
            ((n - r).choose a₃ * (a₃ * a₄.factorial)) := by dsimp [P]; ring
      _ = a₃.choose (i - k) * (c - 1 - i).factorial *
            ((n - r).choose a₃ * a₃.factorial * (n - 2 * r + k).factorial) := by
            rw [h1, h2, hf4]; ring
      _ = a₃.choose (i - k) * (c - 1 - i).factorial * (n - r).factorial := by rw [h3]
      _ = a₃.choose (i - k) * (c - 1 - i).factorial *
            ((n - r).choose a₅ * a₅.factorial * (n - c).factorial) := by rw [← h5]
      _ = a₃.choose (i - k) * ((c - 1 - i).choose a₄ * a₄.factorial * a₁.factorial) *
            ((n - c).choose a₂ * a₂.factorial * b₁.factorial) *
            ((n - r).choose a₅ * (a₅ * b₂.factorial)) := by rw [← h4, ← h6, ← hf5]; ring
      _ = a₅ * (c - 1 - i).choose a₄ * a₃.choose (i - k) *
            ((n - r).choose a₅ * (n - c).choose a₂) * P := by dsimp [P]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : c - 1 - i < r - 1 - k)]; simp

private lemma binom_identity_col {r c k i : ℕ}
    (hir : i ≤ r) (hkc : k < c) (hrc : r < c) :
    k.choose i * (c - k).choose (r - i) * (c - 1 - i).choose (r - i) * ((c - k) * c.choose k) =
      (c - r) * (c - 1 - i).choose (c - 1 - k) * (c - k).choose (r - i) *
        (c.choose r * r.choose i) := by
  by_cases hik : i ≤ k
  · set a₁ := r - i
    set b₁ := c - 1 - r
    set a₂ := c - k
    set a₃ := c - 1 - k
    set a₄ := c - r
    have h1 := Nat.choose_mul_factorial_mul_factorial hik
    have h2 := choose_fac_eq (n := c - 1 - i) (k := a₁) (m := b₁) (by omega) (by omega)
    have h3 := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt hkc)
    have h4 := choose_fac_eq (n := c - 1 - i) (k := a₃) (m := k - i) (by omega) (by omega)
    have h5 := Nat.choose_mul_factorial_mul_factorial (Nat.le_of_lt hrc)
    have h6 := Nat.choose_mul_factorial_mul_factorial hir
    have hf3 : a₂ * a₃.factorial = a₂.factorial := by
      rw [show a₂ = a₃ + 1 by omega, Nat.factorial_succ]
    have hf4 : a₄ * b₁.factorial = a₄.factorial := by
      rw [show a₄ = b₁ + 1 by omega, Nat.factorial_succ]
    set Q := i.factorial * (k - i).factorial * a₁.factorial * b₁.factorial * a₃.factorial
    refine Nat.mul_right_cancel (by positivity : 0 < Q) ?_
    calc k.choose i * a₂.choose a₁ * (c - 1 - i).choose a₁ * (a₂ * c.choose k) * Q
        = a₂.choose a₁ * (k.choose i * i.factorial * (k - i).factorial) *
            ((c - 1 - i).choose a₁ * a₁.factorial * b₁.factorial) *
            (c.choose k * (a₂ * a₃.factorial)) := by dsimp [Q]; ring
      _ = a₂.choose a₁ * (c - 1 - i).factorial *
            (c.choose k * k.factorial * a₂.factorial) := by rw [h1, h2, hf3]; ring
      _ = a₂.choose a₁ * (c - 1 - i).factorial * c.factorial := by rw [h3]
      _ = a₂.choose a₁ * (c - 1 - i).factorial *
            (c.choose r * r.factorial * a₄.factorial) := by rw [← h5]
      _ = a₂.choose a₁ * ((c - 1 - i).choose a₃ * a₃.factorial * (k - i).factorial) *
            (r.choose i * i.factorial * a₁.factorial) *
            (c.choose r * (a₄ * b₁.factorial)) := by rw [← h4, ← h6, ← hf4]; ring
      _ = a₄ * (c - 1 - i).choose a₃ * a₂.choose a₁ * (c.choose r * r.choose i) * Q := by
            dsimp [Q]; ring
  · rw [Nat.choose_eq_zero_of_lt (by omega : k < i),
      Nat.choose_eq_zero_of_lt (by omega : c - 1 - i < c - 1 - k)]; simp

private lemma natDegree_scaled_descPochhammer_comp_lt {K : Type*} [Field K] {d : ℕ}
    (hd : 1 ≤ d) {Q : Polynomial K} (hQ : Q.natDegree ≤ 1) :
    (Polynomial.C (((d - 1).factorial : K)⁻¹) *
      (descPochhammer K (d - 1)).comp Q).natDegree < d := by
  have h1 := Polynomial.natDegree_C_mul_le (((d - 1).factorial : K)⁻¹)
    ((descPochhammer K (d - 1)).comp Q)
  have h2 : ((descPochhammer K (d - 1)).comp Q).natDegree ≤ d - 1 := by
    refine (Polynomial.natDegree_comp_le.trans ?_).trans (Nat.mul_one (d - 1)).le
    rw [descPochhammer_natDegree]
    exact Nat.mul_le_mul_left (d - 1) hQ
  exact lt_of_le_of_lt (h1.trans h2) (Nat.sub_lt hd Nat.zero_lt_one)

private lemma sum_neg_one_pow_choose_mul_choose_sub_eq_zero {K : Type*} [Field K] [CharZero K]
    {d A : ℕ} (hd : 1 ≤ d) (hdA : d ≤ A) :
    ∑ j ∈ range (d + 1), (-1 : K) ^ j * (d.choose j : K) * ((A - j).choose (d - 1) : K) = 0 := by
  set m := d - 1
  let Q : Polynomial K := Polynomial.C (A : K) - Polynomial.X
  let P : Polynomial K := Polynomial.C ((m.factorial : K)⁻¹) * (descPochhammer K m).comp Q
  have hQ : Q.natDegree ≤ 1 := by
    dsimp only [Q]
    rw [sub_eq_add_neg, add_comm, ← neg_one_mul, ← Polynomial.C_1, ← Polynomial.C_neg]
    exact Polynomial.natDegree_linear_le
  have hdeg : P.natDegree < d := natDegree_scaled_descPochhammer_comp_lt hd hQ
  have heval : ∀ j ∈ range (d + 1), P.eval (j : K) = ((A - j).choose m : K) := by
    intro j hj
    have hjA : j ≤ A := by have := mem_range.mp hj; omega
    simp only [P, Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_sub, Polynomial.eval_X]
    rw [← Nat.cast_sub hjA, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
  rw [← sum_neg_one_pow_mul_choose_mul_eval_eq_zero_of_natDegree_lt hdeg]
  exact sum_congr rfl fun j hj ↦ by rw [heval j hj]

private lemma sum_neg_one_pow_choose_mul_choose_add_eq_zero {K : Type*} [Field K] [CharZero K]
    {d B : ℕ} (hd : 1 ≤ d) :
    ∑ j ∈ range (d + 1), (-1 : K) ^ j * (d.choose j : K) * ((B + j).choose (d - 1) : K) = 0 := by
  set m := d - 1
  let Q : Polynomial K := Polynomial.C (B : K) + Polynomial.X
  let P : Polynomial K := Polynomial.C ((m.factorial : K)⁻¹) * (descPochhammer K m).comp Q
  have hQ : Q.natDegree ≤ 1 := by
    dsimp only [Q]
    rw [add_comm, ← one_mul Polynomial.X, ← Polynomial.C_1]
    exact Polynomial.natDegree_linear_le
  have hdeg : P.natDegree < d := natDegree_scaled_descPochhammer_comp_lt hd hQ
  have heval : ∀ j ∈ range (d + 1), P.eval (j : K) = ((B + j).choose m : K) := by
    intro j _
    simp only [P, Q, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_X]
    rw [← Nat.cast_add, descPochhammer_eval_eq_descFactorial,
      Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul,
      inv_mul_cancel_left₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))]
  rw [← sum_neg_one_pow_mul_choose_mul_eval_eq_zero_of_natDegree_lt hdeg]
  exact sum_congr rfl fun j hj ↦ by rw [heval j hj]

/-- Over a characteristic-zero field `K`, if `r ≤ c` and `r + c ≤ Fintype.card α`, then
`setInclusionMatrix K α r c * setInclusionCandidate K α r c = 1`. -/
theorem setInclusionMatrix_mul_setInclusionCandidate_eq_one {K α : Type*} [Field K] [CharZero K]
    [Fintype α] [DecidableEq α] {r c : ℕ} (hrc : r ≤ c) (hrcn : r + c ≤ Fintype.card α) :
    setInclusionMatrix K α r c * setInclusionCandidate K α r c = 1 := by
  rcases eq_or_lt_of_le hrc with rfl | hrlt
  · rw [setInclusionMatrix_self_eq_one, setInclusionCandidate_self_eq_one, Matrix.mul_one]
  set n := Fintype.card α
  have hN : max n (r + c) = n := max_eq_left hrcn
  ext R R'
  rw [Matrix.mul_apply]
  have hfilt : (∑ C : Johnson.Slice α c,
      setInclusionMatrix K α r c R C * setInclusionCandidate K α r c C R') =
      ∑ C ∈ univ.filter (fun C : Johnson.Slice α c ↦ R.1 ⊆ C.1),
        setInclusionCandidate K α r c C R' := by
    rw [sum_filter]
    exact sum_congr rfl fun C _ ↦ by by_cases hsub : R.1 ⊆ C.1 <;> simp [hsub]
  rw [hfilt]
  by_cases hRR' : R = R'
  · subst hRR'
    simp only [Matrix.one_apply_eq]
    have hconst : ∀ C ∈ univ.filter (fun C : Johnson.Slice α c ↦ R.1 ⊆ C.1),
        setInclusionCandidate K α r c C R = (((n - r).choose (c - r) : K))⁻¹ := by
      intro C hC
      have hinter : #(R.1 ∩ C.1) = r := by rw [inter_eq_left.mpr (mem_filter.mp hC).2, R.2]
      rw [setInclusionCandidate_apply]; dsimp only
      rw [hN, hinter, Nat.sub_self, pow_zero, one_mul, Ring.choose_zero_right, Int.cast_one,
        Nat.choose_zero_right, Nat.cast_one, mul_one, one_div]
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
    have hc := Johnson.card_slice_filter_subset (subset_univ R.1) c
    simp only [subset_univ, and_true, R.2, card_univ, hrc, ↓reduceIte] at hc
    rw [hc]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne')
  · simp only [Matrix.one_apply_ne hRR']
    set k := #(R.1 ∩ R'.1)
    have hkr : k < r := by
      refine lt_of_le_of_ne ((card_le_card inter_subset_left).trans_eq R.2) fun heq ↦ hRR' ?_
      have hEq : R.1 ∩ R'.1 = R.1 :=
        eq_of_subset_of_card_le inter_subset_left (R.2.trans_le heq.symm.le)
      exact Subtype.ext (eq_of_subset_of_card_le (hEq ▸ inter_subset_right) (by rw [R'.2, R.2]))
    have hmaps : ∀ C ∈ univ.filter (fun C : Johnson.Slice α c ↦ R.1 ⊆ C.1),
        #(C.1 ∩ R'.1) ∈ Icc k r := fun C hC ↦
      mem_Icc.mpr ⟨card_le_card (inter_subset_inter_right (mem_filter.mp hC).2),
        (card_le_card inter_subset_right).trans_eq R'.2⟩
    rw [← sum_fiberwise_of_maps_to hmaps]
    have hfiber : ∀ i ∈ Icc k r,
        (∑ C ∈ (univ.filter fun C : Johnson.Slice α c ↦ R.1 ⊆ C.1).filter
            (fun C ↦ #(C.1 ∩ R'.1) = i), setInclusionCandidate K α r c C R') =
          (((c - r : ℕ) : K) * (-1 : K) ^ r /
            (((r - k : ℕ) : K) * ((n - r).choose (r - k) : K))) *
          ((-1 : K) ^ i * (((c - 1 - i).choose (r - 1 - k) : K) *
            ((r - k).choose (i - k) : K))) := by
      intro i hi
      rcases mem_Icc.mp hi with ⟨hki, hir⟩
      rw [filter_filter]
      have hconst : ∀ C ∈ univ.filter
          (fun C : Johnson.Slice α c ↦ R.1 ⊆ C.1 ∧ #(C.1 ∩ R'.1) = i),
          setInclusionCandidate K α r c C R' =
            (-1 : K) ^ (r - i) * (((c - 1 - i).choose (r - i) : K)) /
              (((n - r).choose (c - r) : K) * ((n - c).choose (r - i) : K)) := by
        intro C hC
        have hCi : #(R'.1 ∩ C.1) = i := by rw [inter_comm, (mem_filter.mp hC).2.2]
        rw [setInclusionCandidate_apply]; dsimp only
        rw [hN, hCi, show (c : ℤ) - (i : ℤ) - 1 = ((c - 1 - i : ℕ) : ℤ) by omega,
          Ring.choose_natCast, Int.cast_natCast]
      rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul,
        card_slice_superset_inter_eq hrc hrcn R R' hki]
      dsimp only
      set cnt : ℕ := if r + i ≤ c + k then
        (r - k).choose (i - k) * (n - 2 * r + k).choose (c + k - (r + i)) else 0
      have hbinK : (cnt : K) * ((c - 1 - i).choose (r - i) : K) *
          (((r - k : ℕ) : K) * ((n - r).choose (r - k) : K)) =
          ((c - r : ℕ) : K) * ((c - 1 - i).choose (r - 1 - k) : K) *
          ((r - k).choose (i - k) : K) *
          (((n - r).choose (c - r) : K) * ((n - c).choose (r - i) : K)) := by
        exact_mod_cast binom_identity_row hki hir hkr hrlt hrcn
      have hden1 : (((n - r).choose (c - r) : K) * ((n - c).choose (r - i) : K)) ≠ 0 := by
        exact_mod_cast (Nat.mul_pos (Nat.choose_pos (by omega)) (Nat.choose_pos (by omega))).ne'
      have hden2 : (((r - k : ℕ) : K) * ((n - r).choose (r - k) : K)) ≠ 0 := by
        exact_mod_cast (Nat.mul_pos (by omega) (Nat.choose_pos (by omega))).ne'
      have hsign : (-1 : K) ^ (r - i) = (-1 : K) ^ r * (-1 : K) ^ i := by
        calc (-1 : K) ^ (r - i)
            = (-1 : K) ^ (r - i) * ((-1 : K) * (-1 : K)) ^ i := by simp
          _ = ((-1 : K) ^ (r - i) * (-1 : K) ^ i) * (-1 : K) ^ i := by rw [mul_pow]; ring
          _ = (-1 : K) ^ r * (-1 : K) ^ i := by rw [← pow_add, Nat.sub_add_cancel hir]
      rw [mul_div_assoc', div_eq_iff hden1]
      calc (cnt : K) * ((-1 : K) ^ (r - i) * ((c - 1 - i).choose (r - i) : K))
          = (-1 : K) ^ (r - i) * ((cnt : K) * ((c - 1 - i).choose (r - i) : K) *
              (((r - k : ℕ) : K) * ((n - r).choose (r - k) : K)) /
              (((r - k : ℕ) : K) * ((n - r).choose (r - k) : K))) := by
              rw [mul_div_cancel_right₀ _ hden2]; ring
        _ = (-1 : K) ^ r * (-1 : K) ^ i *
              (((c - r : ℕ) : K) * ((c - 1 - i).choose (r - 1 - k) : K) *
                ((r - k).choose (i - k) : K) *
                (((n - r).choose (c - r) : K) * ((n - c).choose (r - i) : K)) /
              (((r - k : ℕ) : K) * ((n - r).choose (r - k) : K))) := by rw [hbinK, hsign]
        _ = ((c - r : ℕ) : K) * (-1 : K) ^ r /
              (((r - k : ℕ) : K) * ((n - r).choose (r - k) : K)) *
              ((-1 : K) ^ i * (((c - 1 - i).choose (r - 1 - k) : K) *
                ((r - k).choose (i - k) : K))) *
              (((n - r).choose (c - r) : K) * ((n - c).choose (r - i) : K)) := by ring
    rw [sum_congr rfl hfiber, ← mul_sum]
    suffices hzero : ∑ i ∈ Icc k r, (-1 : K) ^ i *
        (((c - 1 - i).choose (r - 1 - k) : K) * ((r - k).choose (i - k) : K)) = 0 by
      rw [hzero, mul_zero]
    have hshift : ∑ i ∈ Icc k r, (-1 : K) ^ i *
        (((c - 1 - i).choose (r - 1 - k) : K) * ((r - k).choose (i - k) : K)) =
        (-1 : K) ^ k * ∑ j ∈ range (r - k + 1),
          (-1 : K) ^ j * ((r - k).choose j : K) * ((c - 1 - k - j).choose (r - k - 1) : K) := by
      rw [mul_sum]
      refine sum_bij (fun i _ ↦ i - k)
        (fun i hi ↦ mem_range.mpr (by have := (mem_Icc.mp hi).2; omega))
        (fun i₁ hi₁ i₂ hi₂ h ↦ by
          have := (mem_Icc.mp hi₁).1; have := (mem_Icc.mp hi₂).1; omega)
        (fun j hj ↦ ⟨k + j, mem_Icc.mpr ⟨by omega, by have := mem_range.mp hj; omega⟩, by omega⟩)
        fun i hi ↦ ?_
      rcases mem_Icc.mp hi with ⟨hki, _⟩
      have hpow : (-1 : K) ^ i = (-1 : K) ^ k * (-1 : K) ^ (i - k) := by
        conv_lhs => rw [show i = k + (i - k) by omega, pow_add]
      rw [hpow, show c - 1 - i = c - 1 - k - (i - k) by omega,
        show r - 1 - k = r - k - 1 by omega]; ring
    rw [hshift, sum_neg_one_pow_choose_mul_choose_sub_eq_zero (by omega) (by omega), mul_zero]

/-- `Fin n` specialization of `setInclusionMatrix_mul_setInclusionCandidate_eq_one`. -/
theorem setInclusionMatrixFin_mul_setInclusionCandidateFin_eq_one {K : Type*} [Field K]
    [CharZero K] {n r c : ℕ} (hrc : r ≤ c) (hrcn : r + c ≤ n) :
    setInclusionMatrixFin K n r c * setInclusionCandidateFin K n r c = 1 := by
  rw [setInclusionMatrixFin_def, setInclusionCandidateFin_def]
  exact setInclusionMatrix_mul_setInclusionCandidate_eq_one hrc (by rwa [Fintype.card_fin])

/-- Over a characteristic-zero field `K`, if `r ≤ c` and `Fintype.card α ≤ r + c`, then
`setInclusionCandidate K α r c * setInclusionMatrix K α r c = 1`. -/
theorem setInclusionCandidate_mul_setInclusionMatrix_eq_one {K α : Type*} [Field K] [CharZero K]
    [Fintype α] [DecidableEq α] {r c : ℕ} (hrc : r ≤ c) (hn : Fintype.card α ≤ r + c) :
    setInclusionCandidate K α r c * setInclusionMatrix K α r c = 1 := by
  rcases eq_or_lt_of_le hrc with rfl | hrlt
  · rw [setInclusionCandidate_self_eq_one, setInclusionMatrix_self_eq_one, Matrix.mul_one]
  have hN : max (Fintype.card α) (r + c) = r + c := max_eq_right hn
  ext C C'
  rw [Matrix.mul_apply]
  have hfilt : (∑ R : Johnson.Slice α r,
      setInclusionCandidate K α r c C R * setInclusionMatrix K α r c R C') =
      ∑ R ∈ univ.filter (fun R : Johnson.Slice α r ↦ R.1 ⊆ C'.1),
        setInclusionCandidate K α r c C R := by
    rw [sum_filter]
    exact sum_congr rfl fun R _ ↦ by by_cases hsub : R.1 ⊆ C'.1 <;> simp [hsub]
  rw [hfilt]
  by_cases hCC' : C = C'
  · subst hCC'
    simp only [Matrix.one_apply_eq]
    have hconst : ∀ R ∈ univ.filter (fun R : Johnson.Slice α r ↦ R.1 ⊆ C.1),
        setInclusionCandidate K α r c C R = (c.choose r : K)⁻¹ := by
      intro R hR
      have hinter : #(R.1 ∩ C.1) = r := by rw [inter_eq_left.mpr (mem_filter.mp hR).2, R.2]
      rw [setInclusionCandidate_apply]; dsimp only
      rw [hN, hinter, Nat.sub_self, pow_zero, one_mul, Ring.choose_zero_right, Int.cast_one,
        Nat.add_sub_cancel_left, Nat.add_sub_cancel, Nat.choose_zero_right, Nat.cast_one, mul_one,
        Nat.choose_symm hrc, one_div]
    rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul]
    have hc := Johnson.card_slice_filter_subset (empty_subset C.1) r
    simp only [empty_subset, true_and, card_empty, Nat.zero_le, ↓reduceIte, C.2, Nat.sub_zero] at hc
    rw [hc]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Nat.choose_pos hrc).ne')
  · simp only [Matrix.one_apply_ne hCC']
    set k := #(C.1 ∩ C'.1)
    have hkc : k < c := by
      refine lt_of_le_of_ne ((card_le_card inter_subset_left).trans_eq C.2) fun heq ↦ hCC' ?_
      have hEq : C.1 ∩ C'.1 = C.1 :=
        eq_of_subset_of_card_le inter_subset_left (C.2.trans_le heq.symm.le)
      exact Subtype.ext (eq_of_subset_of_card_le (hEq ▸ inter_subset_right) (by rw [C'.2, C.2]))
    have hck_le_r : c - k ≤ r := by
      have hu := card_union_add_card_inter C.1 C'.1
      have hle : #(C.1 ∪ C'.1) ≤ Fintype.card α := card_le_univ _
      rw [C.2, C'.2] at hu; change #(C.1 ∪ C'.1) + k = c + c at hu; omega
    have hmaps : ∀ R ∈ univ.filter (fun R : Johnson.Slice α r ↦ R.1 ⊆ C'.1),
        #(R.1 ∩ C.1) ∈ range (r + 1) := fun R _ ↦
      mem_range.mpr (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans_eq R.2))
    rw [← sum_fiberwise_of_maps_to hmaps]
    have hfiber : ∀ i ∈ range (r + 1),
        (∑ R ∈ (univ.filter fun R : Johnson.Slice α r ↦ R.1 ⊆ C'.1).filter
            (fun R ↦ #(R.1 ∩ C.1) = i), setInclusionCandidate K α r c C R) =
          (((c - r : ℕ) : K) / (((c - k : ℕ) : K) * (c.choose k : K))) *
          ((-1 : K) ^ (r - i) * (((c - 1 - i).choose (c - 1 - k) : K) *
            ((c - k).choose (r - i) : K))) := by
      intro i hi
      have hir : i ≤ r := Nat.le_of_lt_succ (mem_range.mp hi)
      rw [filter_filter]
      have hconst : ∀ R ∈ univ.filter
          (fun R : Johnson.Slice α r ↦ R.1 ⊆ C'.1 ∧ #(R.1 ∩ C.1) = i),
          setInclusionCandidate K α r c C R =
            (-1 : K) ^ (r - i) * (((c - 1 - i).choose (r - i) : K)) /
              ((c.choose r : K) * (r.choose i : K)) := by
        intro R hR
        rw [setInclusionCandidate_apply]; dsimp only
        rw [hN, (mem_filter.mp hR).2.2, show (c : ℤ) - (i : ℤ) - 1 = ((c - 1 - i : ℕ) : ℤ) by omega,
          Ring.choose_natCast, Int.cast_natCast, Nat.add_sub_cancel_left, Nat.add_sub_cancel,
          Nat.choose_symm hrc, Nat.choose_symm hir]
      rw [sum_congr rfl hconst, sum_const, nsmul_eq_mul, card_slice_subset_inter_eq hir C C']
      set cnt : ℕ := k.choose i * (c - k).choose (r - i)
      have hbinK : (cnt : K) * ((c - 1 - i).choose (r - i) : K) *
          (((c - k : ℕ) : K) * (c.choose k : K)) =
          ((c - r : ℕ) : K) * ((c - 1 - i).choose (c - 1 - k) : K) *
          ((c - k).choose (r - i) : K) * ((c.choose r : K) * (r.choose i : K)) := by
        exact_mod_cast binom_identity_col hir hkc hrlt
      have hden1 : ((c.choose r : K) * (r.choose i : K)) ≠ 0 := by
        exact_mod_cast (Nat.mul_pos (Nat.choose_pos hrc) (Nat.choose_pos hir)).ne'
      have hden2 : (((c - k : ℕ) : K) * (c.choose k : K)) ≠ 0 := by
        exact_mod_cast (Nat.mul_pos (by omega) (Nat.choose_pos (Nat.le_of_lt hkc))).ne'
      rw [mul_div_assoc', div_eq_iff hden1]
      calc (cnt : K) * ((-1 : K) ^ (r - i) * ((c - 1 - i).choose (r - i) : K))
          = (-1 : K) ^ (r - i) * ((cnt : K) * ((c - 1 - i).choose (r - i) : K) *
              (((c - k : ℕ) : K) * (c.choose k : K)) /
              (((c - k : ℕ) : K) * (c.choose k : K))) := by
              rw [mul_div_cancel_right₀ _ hden2]; ring
        _ = (-1 : K) ^ (r - i) *
              (((c - r : ℕ) : K) * ((c - 1 - i).choose (c - 1 - k) : K) *
                ((c - k).choose (r - i) : K) * ((c.choose r : K) * (r.choose i : K)) /
              (((c - k : ℕ) : K) * (c.choose k : K))) := by rw [hbinK]
        _ = ((c - r : ℕ) : K) / (((c - k : ℕ) : K) * (c.choose k : K)) *
              ((-1 : K) ^ (r - i) * (((c - 1 - i).choose (c - 1 - k) : K) *
                ((c - k).choose (r - i) : K))) *
              ((c.choose r : K) * (r.choose i : K)) := by ring
    rw [sum_congr rfl hfiber, ← mul_sum]
    suffices hzero : ∑ i ∈ range (r + 1), (-1 : K) ^ (r - i) *
        (((c - 1 - i).choose (c - 1 - k) : K) * ((c - k).choose (r - i) : K)) = 0 by
      rw [hzero, mul_zero]
    have hreflect : ∑ i ∈ range (r + 1), (-1 : K) ^ (r - i) *
        (((c - 1 - i).choose (c - 1 - k) : K) * ((c - k).choose (r - i) : K)) =
        ∑ j ∈ range (r + 1),
          (-1 : K) ^ j * ((c - k).choose j : K) * ((c - 1 - r + j).choose (c - k - 1) : K) := by
      rw [← sum_range_reflect]
      refine sum_congr rfl fun j hj ↦ ?_
      have hjr : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hj)
      rw [Nat.succ_sub_one, show r - (r - j) = j by omega,
        show c - 1 - (r - j) = c - 1 - r + j by omega, show c - 1 - k = c - k - 1 by omega]; ring
    have hsub_range : range (c - k + 1) ⊆ range (r + 1) :=
      fun j hj ↦ mem_range.mpr (by have := mem_range.mp hj; omega)
    rw [hreflect, ← sum_subset hsub_range]
    · exact sum_neg_one_pow_choose_mul_choose_add_eq_zero (by omega)
    · intro j _ hjnot
      rw [Nat.choose_eq_zero_of_lt (by rw [mem_range] at hjnot; omega), Nat.cast_zero,
        mul_zero, zero_mul]

/-- `Fin n` specialization of `setInclusionCandidate_mul_setInclusionMatrix_eq_one`. -/
theorem setInclusionCandidateFin_mul_setInclusionMatrixFin_eq_one {K : Type*} [Field K]
    [CharZero K] {n r c : ℕ} (hrc : r ≤ c) (hn : n ≤ r + c) :
    setInclusionCandidateFin K n r c * setInclusionMatrixFin K n r c = 1 := by
  rw [setInclusionCandidateFin_def, setInclusionMatrixFin_def]
  exact setInclusionCandidate_mul_setInclusionMatrix_eq_one hrc (by rwa [Fintype.card_fin])

end OneSidedInverses

/-! ### Symmetry and Moore–Penrose pseudoinverse formula (Theorem 2.3) -/

section MoorePenrose

/-- Over any field `K`, `setInclusionMatrix K α r c * setInclusionCandidate K α r c` is a symmetric
matrix because its `(R, R')`-entry depends only on `#(R.1 ∩ R'.1)`. -/
theorem isSymm_setInclusionMatrix_mul_setInclusionCandidate (K α : Type*) [Field K] [Fintype α]
    (r c : ℕ) :
    (setInclusionMatrix K α r c * setInclusionCandidate K α r c).IsSymm := by
  classical
  set N := max (Fintype.card α) (r + c)
  let w : ℕ → K := fun i ↦
    (-1 : K) ^ (r - i) * ((Ring.choose ((c : ℤ) - (i : ℤ) - 1) (r - i) : ℤ) : K) /
      (((N - r).choose (c - r) : K) * ((N - c).choose (r - i) : K))
  have hentry : ∀ R R' : Johnson.Slice α r,
      (setInclusionMatrix K α r c * setInclusionCandidate K α r c) R R' =
        ∑ i ∈ range (r + 1),
          ((if #(R.1 ∩ R'.1) ≤ i ∧ r + i ≤ c + #(R.1 ∩ R'.1) then
              (r - #(R.1 ∩ R'.1)).choose (i - #(R.1 ∩ R'.1)) *
                (Fintype.card α - (2 * r - #(R.1 ∩ R'.1))).choose
                  (c + #(R.1 ∩ R'.1) - (r + i))
            else 0 : ℕ) : K) * w i := by
    intro R R'
    rw [Matrix.mul_apply]
    have hfilt : (∑ C : Johnson.Slice α c,
        setInclusionMatrix K α r c R C * setInclusionCandidate K α r c C R') =
        ∑ C ∈ univ.filter (fun C : Johnson.Slice α c ↦ R.1 ⊆ C.1), w #(C.1 ∩ R'.1) := by
      rw [sum_filter]
      refine sum_congr rfl fun C _ ↦ ?_
      by_cases hsub : R.1 ⊆ C.1
      · simp only [hsub, setInclusionMatrix_apply_of_subset, one_mul, ↓reduceIte,
          setInclusionCandidate_apply, inter_comm C.1 R'.1]; rfl
      · simp [hsub]
    rw [hfilt]
    have hmaps : ∀ C ∈ univ.filter (fun C : Johnson.Slice α c ↦ R.1 ⊆ C.1),
        #(C.1 ∩ R'.1) ∈ range (r + 1) := fun C _ ↦
      mem_range.mpr (Nat.lt_succ_of_le ((card_le_card inter_subset_right).trans_eq R'.2))
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun i _ ↦ ?_
    rw [filter_filter, sum_congr rfl (fun C hC ↦ by rw [(mem_filter.mp hC).2.2]), sum_const,
      nsmul_eq_mul, card_slice_superset_inter_eq_aux R R' i]
  ext R R'
  rw [Matrix.transpose_apply, hentry R' R, hentry R R', inter_comm]

/-- Over any field `K`, `setInclusionCandidate K α r c * setInclusionMatrix K α r c` is a symmetric
matrix because its `(C, C')`-entry depends only on `#(C.1 ∩ C'.1)`. -/
theorem isSymm_setInclusionCandidate_mul_setInclusionMatrix (K α : Type*) [Field K] [Fintype α]
    (r c : ℕ) :
    (setInclusionCandidate K α r c * setInclusionMatrix K α r c).IsSymm := by
  classical
  set N := max (Fintype.card α) (r + c)
  let w : ℕ → K := fun i ↦
    (-1 : K) ^ (r - i) * ((Ring.choose ((c : ℤ) - (i : ℤ) - 1) (r - i) : ℤ) : K) /
      (((N - r).choose (c - r) : K) * ((N - c).choose (r - i) : K))
  have hentry : ∀ C C' : Johnson.Slice α c,
      (setInclusionCandidate K α r c * setInclusionMatrix K α r c) C C' =
        ∑ i ∈ range (r + 1),
          (((#(C.1 ∩ C'.1)).choose i * (c - #(C.1 ∩ C'.1)).choose (r - i) : ℕ) : K) * w i := by
    intro C C'
    rw [Matrix.mul_apply]
    have hfilt : (∑ R : Johnson.Slice α r,
        setInclusionCandidate K α r c C R * setInclusionMatrix K α r c R C') =
        ∑ R ∈ univ.filter (fun R : Johnson.Slice α r ↦ R.1 ⊆ C'.1), w #(R.1 ∩ C.1) := by
      rw [sum_filter]
      refine sum_congr rfl fun R _ ↦ ?_
      by_cases hsub : R.1 ⊆ C'.1
      · simp only [hsub, setInclusionMatrix_apply_of_subset, mul_one, ↓reduceIte,
          setInclusionCandidate_apply]; rfl
      · simp [hsub]
    rw [hfilt]
    have hmaps : ∀ R ∈ univ.filter (fun R : Johnson.Slice α r ↦ R.1 ⊆ C'.1),
        #(R.1 ∩ C.1) ∈ range (r + 1) := fun R _ ↦
      mem_range.mpr (Nat.lt_succ_of_le ((card_le_card inter_subset_left).trans_eq R.2))
    rw [← sum_fiberwise_of_maps_to hmaps]
    refine sum_congr rfl fun i hi ↦ ?_
    have hir : i ≤ r := Nat.le_of_lt_succ (mem_range.mp hi)
    rw [filter_filter, sum_congr rfl (fun R hR ↦ by rw [(mem_filter.mp hR).2.2]), sum_const,
      nsmul_eq_mul, card_slice_subset_inter_eq hir C C']
  ext C C'
  rw [Matrix.transpose_apply, hentry C' C, hentry C C', inter_comm]

/-- Over a characteristic-zero field `K` with trivial star involution, for `r ≤ c`,
`setInclusionCandidate K α r c` is the Moore–Penrose `{1,2,3,4}`-inverse of
`setInclusionMatrix K α r c`. -/
theorem isMoorePenroseInverse_setInclusionMatrix {K α : Type*} [Field K] [CharZero K]
    [StarRing K] [TrivialStar K] [Fintype α] {r c : ℕ} (hrc : r ≤ c) :
    IsMoorePenroseInverse (setInclusionMatrix K α r c) (setInclusionCandidate K α r c) := by
  classical
  set M := setInclusionMatrix K α r c
  set Mstar := setInclusionCandidate K α r c
  have hsymm1 : (M * Mstar).IsHermitian :=
    isHermitian_iff_isSymm.mpr (isSymm_setInclusionMatrix_mul_setInclusionCandidate K α r c)
  have hsymm2 : (Mstar * M).IsHermitian :=
    isHermitian_iff_isSymm.mpr (isSymm_setInclusionCandidate_mul_setInclusionMatrix K α r c)
  rcases le_total (r + c) (Fintype.card α) with hrcn | hn
  · have hMM : M * Mstar = 1 := setInclusionMatrix_mul_setInclusionCandidate_eq_one hrc hrcn
    exact ⟨by rw [hMM, Matrix.one_mul], by rw [Matrix.mul_assoc, hMM, Matrix.mul_one],
      hsymm1, hsymm2⟩
  · have hMM : Mstar * M = 1 := setInclusionCandidate_mul_setInclusionMatrix_eq_one hrc hn
    exact ⟨by rw [Matrix.mul_assoc, hMM, Matrix.mul_one], by rw [hMM, Matrix.one_mul],
      hsymm1, hsymm2⟩

private lemma charZero_of_starOrderedField (K : Type*) [Field K] [PartialOrder K] [StarRing K]
    [StarOrderedRing K] : CharZero K := by
  have hpos : ∀ d : ℕ, 0 < d → (0 : K) < d := by
    intro d hd
    induction d with
    | zero => omega
    | succ d ih =>
      rcases d.eq_zero_or_pos with rfl | hd'
      · simp
      · rw [Nat.cast_succ]; exact add_pos (ih hd') zero_lt_one
  refine ⟨fun a b hab ↦ ?_⟩
  rcases lt_trichotomy a b with hlt | rfl | hgt
  · have hp : (0 : K) < ((b - a : ℕ) : K) := hpos (b - a) (Nat.sub_pos_of_lt hlt)
    rw [Nat.cast_sub hlt.le, hab, sub_self] at hp
    exact (lt_irrefl (0 : K) hp).elim
  · rfl
  · have hp : (0 : K) < ((a - b : ℕ) : K) := hpos (a - b) (Nat.sub_pos_of_lt hgt)
    rw [Nat.cast_sub hgt.le, hab, sub_self] at hp
    exact (lt_irrefl (0 : K) hp).elim

/-- Explicit Moore–Penrose pseudoinverse formula `(setInclusionMatrix K α r c).pinv =
setInclusionCandidate K α r c` over any star-ordered field with trivial star involution when
`r ≤ c`. -/
theorem pinv_setInclusionMatrix {K α : Type*} [Field K] [PartialOrder K] [StarRing K]
    [StarOrderedRing K] [TrivialStar K] [Fintype α] {r c : ℕ} (hrc : r ≤ c) :
    (setInclusionMatrix K α r c).pinv = setInclusionCandidate K α r c := by
  have : CharZero K := charZero_of_starOrderedField K
  exact pinv_eq_iff_isMoorePenroseInverse.mpr (isMoorePenroseInverse_setInclusionMatrix hrc)

/-- Real specialization `(setInclusionMatrix ℝ α r c).pinv = setInclusionCandidate ℝ α r c` for
`r ≤ c`. -/
theorem pinv_setInclusionMatrix_real {α : Type*} [Fintype α] {r c : ℕ} (hrc : r ≤ c) :
    (setInclusionMatrix ℝ α r c).pinv = setInclusionCandidate ℝ α r c :=
  pinv_setInclusionMatrix hrc

/-- `Fin n` specialization `(setInclusionMatrixFin K n r c).pinv = setInclusionCandidateFin K n r c`
for `r ≤ c`. -/
theorem pinv_setInclusionMatrixFin {K : Type*} [Field K] [PartialOrder K] [StarRing K]
    [StarOrderedRing K] [TrivialStar K] {n r c : ℕ} (hrc : r ≤ c) :
    (setInclusionMatrixFin K n r c).pinv = setInclusionCandidateFin K n r c := by
  rw [setInclusionMatrixFin_def, setInclusionCandidateFin_def]
  exact pinv_setInclusionMatrix hrc

/-- Concrete real `Fin n` Moore–Penrose pseudoinverse formula for `r ≤ c`. -/
theorem pinv_setInclusionMatrixFin_real {n r c : ℕ} (hrc : r ≤ c) :
    (setInclusionMatrixFin ℝ n r c).pinv = setInclusionCandidateFin ℝ n r c :=
  pinv_setInclusionMatrixFin hrc

end MoorePenrose

/-! ### Prime-characteristic Moore–Penrose formulas via integer denominator clearing -/

section PrimeCharacteristic

private noncomputable def setInclusionIntScaled (α : Type*) [Fintype α] (r c : ℕ) :
    Matrix (Johnson.Slice α c) (Johnson.Slice α r) ℤ :=
  Matrix.of fun C R ↦
    let N := max (Fintype.card α) (r + c)
    let i := by classical exact #(R.1 ∩ C.1)
    let cofac : ℕ := ∏ j ∈ (range (r + 1)).erase (r - i), (N - c).choose j
    (-1 : ℤ) ^ (r - i) * Ring.choose ((c : ℤ) - (i : ℤ) - 1) (r - i) * (cofac : ℤ)

private lemma denom_prod_pos (α : Type*) [Fintype α] (r c : ℕ) :
    let N := max (Fintype.card α) (r + c)
    0 < (N - r).choose (c - r) * ∏ j ∈ range (r + 1), (N - c).choose j := by
  dsimp only
  refine Nat.mul_pos (Nat.choose_pos (by omega)) (Finset.prod_pos fun j hj ↦ ?_)
  have hjr : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hj)
  exact Nat.choose_pos (by omega)

private lemma map_intCast_mul {K l m q : Type*} [Field K] [Fintype m]
    (A : Matrix l m ℤ) (B : Matrix m q ℤ) :
    (A * B).map (Int.cast : ℤ → K) = A.map (Int.cast : ℤ → K) * B.map (Int.cast : ℤ → K) := by
  ext i j; simp [Matrix.mul_apply]

private lemma map_intCast_smul {K l m : Type*} [Field K] (d : ℕ) (A : Matrix l m ℤ) :
    (((d : ℤ) • A).map (Int.cast : ℤ → K)) = (d : K) • A.map (Int.cast : ℤ → K) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast]

private lemma smul_setInclusionCandidate_eq_map_intScaled {K α : Type*} [Field K] [Fintype α]
    (r c : ℕ)
    (hD : (((max (Fintype.card α) (r + c) - r).choose (c - r) *
      ∏ j ∈ range (r + 1), (max (Fintype.card α) (r + c) - c).choose j : ℕ) : K) ≠ 0) :
    let D : ℕ := (max (Fintype.card α) (r + c) - r).choose (c - r) *
      ∏ j ∈ range (r + 1), (max (Fintype.card α) (r + c) - c).choose j
    (D : K) • setInclusionCandidate K α r c =
      (setInclusionIntScaled α r c).map (Int.cast : ℤ → K) := by
  classical
  dsimp only
  set N := max (Fintype.card α) (r + c)
  ext C R
  rw [Matrix.smul_apply, smul_eq_mul, Matrix.map_apply, setInclusionCandidate_apply]
  dsimp only [setInclusionIntScaled]
  rw [Matrix.of_apply]
  set i := #(R.1 ∩ C.1)
  have hmem : r - i ∈ range (r + 1) := mem_range.mpr (by omega)
  have hprod : ∏ j ∈ range (r + 1), (N - c).choose j =
      (N - c).choose (r - i) * ∏ j ∈ (range (r + 1)).erase (r - i), (N - c).choose j :=
    (Finset.mul_prod_erase (range (r + 1)) (fun j ↦ (N - c).choose j) hmem).symm
  have hD_fact : (((N - r).choose (c - r) * ∏ j ∈ range (r + 1), (N - c).choose j : ℕ) : K) =
      (((N - r).choose (c - r) : K) * ((N - c).choose (r - i) : K)) *
        ((∏ j ∈ (range (r + 1)).erase (r - i), (N - c).choose j : ℕ) : K) := by
    rw [hprod]; push_cast; ring
  have hden_ne : (((N - r).choose (c - r) : K) * ((N - c).choose (r - i) : K)) ≠ 0 :=
    fun hzero ↦ hD (by rw [hD_fact, hzero, zero_mul])
  rw [hD_fact]
  push_cast
  calc (((N - r).choose (c - r) : K) * ((N - c).choose (r - i) : K)) *
          (∏ x ∈ (range (r + 1)).erase (r - i), ((N - c).choose x : K)) *
          ((-1 : K) ^ (r - i) * ((Ring.choose ((c : ℤ) - (i : ℤ) - 1) (r - i) : ℤ) : K) /
            (((N - r).choose (c - r) : K) * ((N - c).choose (r - i) : K)))
      = (∏ x ∈ (range (r + 1)).erase (r - i), ((N - c).choose x : K)) *
          ((((N - r).choose (c - r) : K) * ((N - c).choose (r - i) : K)) *
            ((-1 : K) ^ (r - i) * ((Ring.choose ((c : ℤ) - (i : ℤ) - 1) (r - i) : ℤ) : K) /
              (((N - r).choose (c - r) : K) * ((N - c).choose (r - i) : K)))) := by ring
    _ = (-1 : K) ^ (r - i) * ((Ring.choose ((c : ℤ) - (i : ℤ) - 1) (r - i) : ℤ) : K) *
          (∏ x ∈ (range (r + 1)).erase (r - i), ((N - c).choose x : K)) := by
          rw [mul_div_cancel₀ _ hden_ne]; ring

private lemma setInclusionIntScaled_identities {α : Type*} [Fintype α] {r c : ℕ} (hrc : r ≤ c) :
    let D : ℤ := ((max (Fintype.card α) (r + c) - r).choose (c - r) *
      ∏ j ∈ range (r + 1), (max (Fintype.card α) (r + c) - c).choose j : ℕ)
    let M := setInclusionMatrix ℤ α r c
    let Z := setInclusionIntScaled α r c
    M * Z * M = D • M ∧ Z * M * Z = D • Z := by
  dsimp only
  set Dnat : ℕ := (max (Fintype.card α) (r + c) - r).choose (c - r) *
    ∏ j ∈ range (r + 1), (max (Fintype.card α) (r + c) - c).choose j
  have hDq : (Dnat : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (denom_prod_pos α r c).ne'
  have hMP := isMoorePenroseInverse_setInclusionMatrix (K := ℚ) (α := α) hrc
  have hZ := smul_setInclusionCandidate_eq_map_intScaled (K := ℚ) (α := α) r c hDq
  dsimp only at hZ
  have hM : (setInclusionMatrix ℤ α r c).map (Int.cast : ℤ → ℚ) = setInclusionMatrix ℚ α r c :=
    map_setInclusionMatrix (Int.cast : ℤ → ℚ) Int.cast_zero Int.cast_one r c
  refine ⟨?_, ?_⟩
  · have hq : ((setInclusionMatrix ℤ α r c * setInclusionIntScaled α r c *
        setInclusionMatrix ℤ α r c).map (Int.cast : ℤ → ℚ)) =
        (((Dnat : ℤ) • setInclusionMatrix ℤ α r c).map (Int.cast : ℤ → ℚ)) := by
      rw [map_intCast_mul (K := ℚ), map_intCast_mul (K := ℚ), map_intCast_smul (K := ℚ),
        hM, ← hZ, Matrix.mul_smul, Matrix.smul_mul, hMP.1]
    ext A B
    exact Int.cast_injective (by simpa only [Matrix.map_apply] using congr_fun₂ hq A B)
  · have hq : ((setInclusionIntScaled α r c * setInclusionMatrix ℤ α r c *
        setInclusionIntScaled α r c).map (Int.cast : ℤ → ℚ)) =
        (((Dnat : ℤ) • setInclusionIntScaled α r c).map (Int.cast : ℤ → ℚ)) := by
      rw [map_intCast_mul (K := ℚ), map_intCast_mul (K := ℚ), map_intCast_smul (K := ℚ),
        hM, ← hZ, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, hMP.2.1]
    ext C R
    exact Int.cast_injective (by simpa only [Matrix.map_apply] using congr_fun₂ hq C R)

/-- Over a field `K` of characteristic `p`, if `r ≤ c` and `p` does not divide
`(N - r).choose (c - r) * ∏ j ∈ range (r + 1), (N - c).choose j` with
`N = max (Fintype.card α) (r + c)`, then `M = setInclusionMatrix K α r c` and
`Mstar = setInclusionCandidate K α r c` satisfy all four Moore–Penrose equations. -/
theorem setInclusionCandidate_moorePenrose_of_charP {K α : Type*} [Field K] {p : ℕ} [CharP K p]
    [Fintype α] {r c : ℕ} (hrc : r ≤ c)
    (hp : ¬ (p ∣ (max (Fintype.card α) (r + c) - r).choose (c - r) *
      ∏ j ∈ range (r + 1), (max (Fintype.card α) (r + c) - c).choose j)) :
    let M := setInclusionMatrix K α r c
    let Mstar := setInclusionCandidate K α r c
    M * Mstar * M = M ∧ Mstar * M * Mstar = Mstar ∧
      (M * Mstar).transpose = M * Mstar ∧ (Mstar * M).transpose = Mstar * M := by
  dsimp only
  set D : ℕ := (max (Fintype.card α) (r + c) - r).choose (c - r) *
    ∏ j ∈ range (r + 1), (max (Fintype.card α) (r + c) - c).choose j
  have hDK : (D : K) ≠ 0 := fun h0 ↦ hp ((CharP.cast_eq_zero_iff K p D).mp h0)
  have hZ := smul_setInclusionCandidate_eq_map_intScaled (K := K) (α := α) r c hDK
  dsimp only at hZ
  obtain ⟨hInt1, hInt2⟩ := setInclusionIntScaled_identities (α := α) hrc
  change setInclusionMatrix ℤ α r c * setInclusionIntScaled α r c *
      setInclusionMatrix ℤ α r c = (D : ℤ) • setInclusionMatrix ℤ α r c at hInt1
  change setInclusionIntScaled α r c * setInclusionMatrix ℤ α r c *
      setInclusionIntScaled α r c = (D : ℤ) • setInclusionIntScaled α r c at hInt2
  have hM : (setInclusionMatrix ℤ α r c).map (Int.cast : ℤ → K) = setInclusionMatrix K α r c :=
    map_setInclusionMatrix (Int.cast : ℤ → K) Int.cast_zero Int.cast_one r c
  refine ⟨?_, ?_, isSymm_setInclusionMatrix_mul_setInclusionCandidate K α r c,
    isSymm_setInclusionCandidate_mul_setInclusionMatrix K α r c⟩
  · have h1 := congrArg (fun X ↦ X.map (Int.cast : ℤ → K)) hInt1
    rw [map_intCast_mul (K := K), map_intCast_mul (K := K), map_intCast_smul (K := K),
      hM, ← hZ, Matrix.mul_smul, Matrix.smul_mul] at h1
    exact (smul_right_inj hDK).mp h1
  · have h2 := congrArg (fun X ↦ X.map (Int.cast : ℤ → K)) hInt2
    rw [map_intCast_mul (K := K), map_intCast_mul (K := K), map_intCast_smul (K := K),
      hM, ← hZ, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_smul] at h2
    exact (smul_right_inj (mul_ne_zero hDK hDK)).mp h2

/-- `IsMoorePenroseInverse` formulation over a field of characteristic `p` with trivial star
involution when `p` does not divide the universal binomial denominator. -/
theorem isMoorePenroseInverse_setInclusionMatrix_of_charP {K α : Type*} [Field K] {p : ℕ}
    [CharP K p] [StarRing K] [TrivialStar K] [Fintype α] {r c : ℕ} (hrc : r ≤ c)
    (hp : ¬ (p ∣ (max (Fintype.card α) (r + c) - r).choose (c - r) *
      ∏ j ∈ range (r + 1), (max (Fintype.card α) (r + c) - c).choose j)) :
    IsMoorePenroseInverse (setInclusionMatrix K α r c) (setInclusionCandidate K α r c) := by
  obtain ⟨h1, h2, h3, h4⟩ := setInclusionCandidate_moorePenrose_of_charP (K := K) (α := α) hrc hp
  exact ⟨h1, h2, isHermitian_iff_isSymm.mpr h3, isHermitian_iff_isSymm.mpr h4⟩

private lemma exists_dvd_of_prime_dvd_prod {p : ℕ} (hp : Nat.Prime p) {s : Finset ℕ} {f : ℕ → ℕ}
    (h : p ∣ ∏ j ∈ s, f j) : ∃ j ∈ s, p ∣ f j := by
  induction s using Finset.induction_on with
  | empty => exact False.elim (Nat.Prime.not_dvd_one hp h)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha] at h
    rcases (Nat.Prime.dvd_mul hp).mp h with hpa | hps
    · exact ⟨a, mem_insert_self a s, hpa⟩
    · obtain ⟨j, hjs, hpj⟩ := ih hps
      exact ⟨j, mem_insert_of_mem hjs, hpj⟩

private lemma prime_not_dvd_factorial_of_lt {p a : ℕ} (hp : Nat.Prime p) (ha : a < p) :
    ¬ (p ∣ a.factorial) := by
  induction a with
  | zero => exact Nat.Prime.not_dvd_one hp
  | succ a ih =>
    rw [Nat.factorial_succ]
    intro hdvd
    rcases (Nat.Prime.dvd_mul hp).mp hdvd with h1 | h2
    · exact absurd (Nat.le_of_dvd (Nat.succ_pos a) h1) (by omega)
    · exact ih (by omega) h2

/-- Prime-characteristic sufficient condition: if `p` is prime, `r ≤ c`, and
`max (Fintype.card α - r) c < p`, then `setInclusionCandidate K α r c` satisfies all four
Moore–Penrose equations for `setInclusionMatrix K α r c`. -/
theorem setInclusionCandidate_moorePenrose_of_max_lt_charP {K α : Type*} [Field K] {p : ℕ}
    [CharP K p] [Fintype α] {r c : ℕ} (hp_prime : Nat.Prime p) (hrc : r ≤ c)
    (hp_gt : max (Fintype.card α - r) c < p) :
    let M := setInclusionMatrix K α r c
    let Mstar := setInclusionCandidate K α r c
    M * Mstar * M = M ∧ Mstar * M * Mstar = Mstar ∧
      (M * Mstar).transpose = M * Mstar ∧ (Mstar * M).transpose = Mstar * M := by
  have hnot_dvd_choose : ∀ {a b : ℕ}, b ≤ a → a < p → ¬ (p ∣ a.choose b) := by
    intro a b hba hap hdvd
    have hfac : a.choose b ∣ a.factorial :=
      ⟨b.factorial * (a - b).factorial, by
        rw [← mul_assoc, Nat.choose_mul_factorial_mul_factorial hba]⟩
    exact prime_not_dvd_factorial_of_lt hp_prime hap (dvd_trans hdvd hfac)
  refine setInclusionCandidate_moorePenrose_of_charP hrc fun hdvd ↦ ?_
  rcases (Nat.Prime.dvd_mul hp_prime).mp hdvd with hdvd1 | hdvd2
  · exact hnot_dvd_choose (by omega) (by omega) hdvd1
  · obtain ⟨j, hj, hdvdj⟩ := exists_dvd_of_prime_dvd_prod hp_prime hdvd2
    have hjr : j ≤ r := Nat.le_of_lt_succ (mem_range.mp hj)
    exact hnot_dvd_choose (by omega) (by omega) hdvdj

end PrimeCharacteristic

/-! ### Intended-domain concrete non-vacuity benchmarks -/

section Benchmarks

/-- Concrete full-row-rank rectangular witness on `Fin 4` (`r = 1, c = 2`, dimensions `4 × 6`,
`n = 4 > 3 = r + c`): `M * M* = 1`, `M* * M ≠ 1`, `M.pinv = M*`, and explicit entry values `1 / 3`
(incident pair) and `-1 / 6` (disjoint pair). -/
theorem setInclusion_witness_fin_four_one_two :
    Fintype.card (Johnson.Slice (Fin 4) 1) = 4 ∧
      Fintype.card (Johnson.Slice (Fin 4) 2) = 6 ∧
      setInclusionMatrixFin ℝ 4 1 2 * setInclusionCandidateFin ℝ 4 1 2 = 1 ∧
      setInclusionCandidateFin ℝ 4 1 2 * setInclusionMatrixFin ℝ 4 1 2 ≠ 1 ∧
      (setInclusionMatrixFin ℝ 4 1 2).pinv = setInclusionCandidateFin ℝ 4 1 2 ∧
      setInclusionCandidateFin ℝ 4 1 2 ⟨{0, 1}, by decide⟩ ⟨{0}, by decide⟩ = 1 / 3 ∧
      setInclusionCandidateFin ℝ 4 1 2 ⟨{2, 3}, by decide⟩ ⟨{0}, by decide⟩ = -1 / 6 := by
  have hc1 : Fintype.card (Johnson.Slice (Fin 4) 1) = 4 := by
    rw [Johnson.card_slice, Fintype.card_fin]; decide
  have hc2 : Fintype.card (Johnson.Slice (Fin 4) 2) = 6 := by
    rw [Johnson.card_slice, Fintype.card_fin]; decide
  refine ⟨hc1, hc2, setInclusionMatrixFin_mul_setInclusionCandidateFin_eq_one (by decide)
    (by decide), ?_, pinv_setInclusionMatrixFin_real (by decide), ?_, ?_⟩
  · intro heq
    have hr1 : (setInclusionCandidateFin ℝ 4 1 2 * setInclusionMatrixFin ℝ 4 1 2).rank = 6 := by
      rw [heq, Matrix.rank_one, hc2]
    have hr2 : (setInclusionCandidateFin ℝ 4 1 2 * setInclusionMatrixFin ℝ 4 1 2).rank ≤ 4 :=
      (Matrix.rank_mul_le_right _ _).trans (hc1 ▸ Matrix.rank_le_card_height _)
    omega
  · rw [setInclusionCandidateFin_apply]
    have hi : #( ({0} : Finset (Fin 4)) ∩ {0, 1} ) = 1 := by decide
    rw [hi]; simp
  · rw [setInclusionCandidateFin_apply]
    have hi : #( ({0} : Finset (Fin 4)) ∩ {2, 3} ) = 0 := by decide
    rw [hi]
    dsimp only
    rw [show ((2 : ℕ) : ℤ) - ((0 : ℕ) : ℤ) - 1 = 1 by decide,
      show 1 - 0 = 1 by rfl, Ring.choose_one_right]
    norm_num

/-- Concrete full-column-rank rectangular witness on `Fin 4` (`r = 2, c = 3`, dimensions `6 × 4`,
`n = 4 < 5 = r + c`, exercising `N = r + c > n`): `M* * M = 1`, `M * M* ≠ 1`, `M.pinv = M*`, and
explicit entry values `1 / 3` and `-1 / 6`. -/
theorem setInclusion_witness_fin_four_two_three :
    Fintype.card (Johnson.Slice (Fin 4) 2) = 6 ∧
      Fintype.card (Johnson.Slice (Fin 4) 3) = 4 ∧
      setInclusionCandidateFin ℝ 4 2 3 * setInclusionMatrixFin ℝ 4 2 3 = 1 ∧
      setInclusionMatrixFin ℝ 4 2 3 * setInclusionCandidateFin ℝ 4 2 3 ≠ 1 ∧
      (setInclusionMatrixFin ℝ 4 2 3).pinv = setInclusionCandidateFin ℝ 4 2 3 ∧
      setInclusionCandidateFin ℝ 4 2 3 ⟨{0, 1, 2}, by decide⟩ ⟨{0, 1}, by decide⟩ = 1 / 3 ∧
      setInclusionCandidateFin ℝ 4 2 3 ⟨{0, 1, 2}, by decide⟩ ⟨{2, 3}, by decide⟩ = -1 / 6 := by
  have hc2 : Fintype.card (Johnson.Slice (Fin 4) 2) = 6 := by
    rw [Johnson.card_slice, Fintype.card_fin]; decide
  have hc3 : Fintype.card (Johnson.Slice (Fin 4) 3) = 4 := by
    rw [Johnson.card_slice, Fintype.card_fin]; decide
  refine ⟨hc2, hc3, setInclusionCandidateFin_mul_setInclusionMatrixFin_eq_one (by decide)
    (by decide), ?_, pinv_setInclusionMatrixFin_real (by decide), ?_, ?_⟩
  · intro heq
    have hr1 : (setInclusionMatrixFin ℝ 4 2 3 * setInclusionCandidateFin ℝ 4 2 3).rank = 6 := by
      rw [heq, Matrix.rank_one, hc2]
    have hr2 : (setInclusionMatrixFin ℝ 4 2 3 * setInclusionCandidateFin ℝ 4 2 3).rank ≤ 4 :=
      (Matrix.rank_mul_le_left _ _).trans (hc3 ▸ Matrix.rank_le_card_width _)
    omega
  · rw [setInclusionCandidateFin_apply]
    have hi : #( ({0, 1} : Finset (Fin 4)) ∩ {0, 1, 2} ) = 2 := by decide
    rw [hi]; simp
  · rw [setInclusionCandidateFin_apply]
    have hi : #( ({2, 3} : Finset (Fin 4)) ∩ {0, 1, 2} ) = 1 := by decide
    rw [hi]
    dsimp only
    rw [show ((3 : ℕ) : ℤ) - ((1 : ℕ) : ℤ) - 1 = 1 by decide,
      show 2 - 1 = 1 by rfl, Ring.choose_one_right]
    norm_num

/-- Concrete `r = c` boundary witness on `Fin 3` (`r = 2, c = 2`, dimensions `3 × 3`, exercising
`Ring.choose (-1 : ℤ) 0 = 1` on the diagonal): `M = 1`, `M* = 1`, and `M.pinv = 1`. -/
theorem setInclusion_witness_fin_three_two_two :
    Fintype.card (Johnson.Slice (Fin 3) 2) = 3 ∧
      setInclusionMatrixFin ℝ 3 2 2 = 1 ∧
      setInclusionCandidateFin ℝ 3 2 2 = 1 ∧
      (setInclusionMatrixFin ℝ 3 2 2).pinv = 1 := by
  have hc : Fintype.card (Johnson.Slice (Fin 3) 2) = 3 := by
    rw [Johnson.card_slice, Fintype.card_fin]; decide
  have hM : setInclusionMatrixFin ℝ 3 2 2 = 1 := by
    rw [setInclusionMatrixFin_def]
    exact setInclusionMatrix_self_eq_one ℝ (Fin 3) 2
  have hMstar : setInclusionCandidateFin ℝ 3 2 2 = 1 := by
    rw [setInclusionCandidateFin_def]
    exact setInclusionCandidate_self_eq_one ℝ (Fin 3) 2
  refine ⟨hc, hM, hMstar, ?_⟩
  rw [pinv_setInclusionMatrixFin_real le_rfl, hMstar]

end Benchmarks

end Papers.arxiv_2305_12929
