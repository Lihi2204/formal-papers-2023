module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tomislav Došlić, Luka Podrug, "Sweet
   division problems: from chocolate bars to honeycomb strips and back", arXiv:2304.12121,
   https://arxiv.org/abs/2304.12121. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Papers.arxiv_2304_12121.ChocolateBars

import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.Polynomial.Degree.Lemmas
import Mathlib.Algebra.Polynomial.Eval.Coeff
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Column and Diagonal Polynomials for Chocolate Bar Divisions

This module proves the polynomiality of every column $r_k(n)$ (degree $2k - 2$) and every
near-top diagonal $r_{2n - k}(n)$ (degree $k$ with leading coefficient $3^k / k!$), together with
the explicit evaluations of the first three diagonals $k = 0, 1, 2$, for divisions of $2 \times n$
chocolate bars under standard Lean axioms.

## Main declarations

- **Column polynomiality**: `rRect_column_polynomial`.
- **Explicit near-top diagonals**: `rRect_diagonal_zero`, `rRect_diagonal_one`,
  `rRect_diagonal_two`, `rRect_diagonal_two_nat`.
- **General diagonal polynomial theorem**: `rRect_diagonal_polynomial`.

## Source correspondence

Corresponds to Section 3 (`main.tex` lines 683–710, including `\label{r_{n-k}(n)}`) of
`main.tex` (`arXiv:2304.12121v1`).
-/

public section

namespace Papers.arxiv_2304_12121

open Finset Polynomial

/-! ### 1. Polynomial Forward-Difference Antidifferentiation over `ℚ` -/

private theorem natDegree_and_leadingCoeff_of_coeff {P : Polynomial ℚ} {d : ℕ} {c : ℚ}
    (hc : c ≠ 0) (hcd : P.coeff d = c) (hgt : ∀ j, d < j → P.coeff j = 0) :
    P.natDegree = d ∧ P.leadingCoeff = c := by
  have hd : P.natDegree = d := le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr hgt)
    (le_natDegree_of_ne_zero (hcd ▸ hc))
  exact ⟨hd, by rw [leadingCoeff, hd, hcd]⟩

private theorem finset_sum_coeff_eq {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial ℚ) (m : ℕ) : (∑ i ∈ s, f i).coeff m = ∑ i ∈ s, (f i).coeff m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hnot ih => rw [Finset.sum_insert hnot, coeff_add, ih, Finset.sum_insert hnot]

private theorem coeff_X_add_C_pow (a : ℚ) (m j : ℕ) :
    ((X + C a : Polynomial ℚ) ^ m).coeff j =
      if j ≤ m then a ^ (m - j) * (m.choose j : ℚ) else 0 := by
  rw [add_pow, finset_sum_coeff_eq]
  have hterm (i : ℕ) : (X ^ i * (C a) ^ (m - i) * (m.choose i : Polynomial ℚ)).coeff j =
      (if j = i then (1 : ℚ) else 0) * (a ^ (m - i) * (m.choose i : ℚ)) := by
    rw [← C_eq_natCast, ← C_pow, mul_assoc, ← C_mul, coeff_mul_C, coeff_X_pow]
  simp_rw [hterm]
  by_cases hjm : j ≤ m
  · rw [ite_eq_left_iff.mpr fun h ↦ (h hjm).elim, Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij.symm]
    · intro hnot; exact absurd (Finset.mem_range.mpr (by omega)) hnot
  · rw [ite_eq_right_iff.mpr fun h ↦ (hjm h).elim]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [Finset.mem_range] at hi
    simp [show ¬(j = i) by omega]

private theorem coeff_X_add_one_pow (m j : ℕ) :
    ((X + 1 : Polynomial ℚ) ^ m).coeff j = if j ≤ m then (m.choose j : ℚ) else 0 := by
  simpa using coeff_X_add_C_pow 1 m j

private theorem poly_eq_sum_range (P : Polynomial ℚ) {N : ℕ} (hN : P.natDegree < N) :
    P = ∑ i ∈ Finset.range N, C (P.coeff i) * X ^ i := by
  conv_lhs => rw [P.as_sum_range' N hN]
  simp_rw [C_mul_X_pow_eq_monomial]

private theorem coeff_comp_X_add_C_eq_zero_of_lt (a : ℚ) {P : Polynomial ℚ} {d j : ℕ}
    (hd : P.natDegree ≤ d) (hj : d < j) : (P.comp (X + C a)).coeff j = 0 := by
  rw [poly_eq_sum_range P (N := d + 1) (by omega)]
  simp only [Polynomial.sum_comp, mul_comp, C_comp, pow_comp, X_comp, finset_sum_coeff_eq,
    coeff_C_mul]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  rw [Finset.mem_range] at hi
  rw [coeff_X_add_C_pow, ite_eq_right_iff.mpr (fun hij ↦ absurd hij (by omega)), mul_zero]

private theorem coeff_comp_X_add_one_eq_zero_of_lt {P : Polynomial ℚ} {j : ℕ}
    (hj : P.natDegree < j) : (P.comp (X + 1)).coeff j = 0 := by
  simpa using coeff_comp_X_add_C_eq_zero_of_lt 1 le_rfl hj

private theorem coeff_comp_X_add_one_natDegree (P : Polynomial ℚ) :
    (P.comp (X + 1)).coeff P.natDegree = P.leadingCoeff := by
  let d := P.natDegree
  have hcomp : P.comp (X + 1) =
      (∑ i ∈ Finset.range (d + 1), C (P.coeff i) * X ^ i).comp (X + 1) :=
    congrArg (fun R : Polynomial ℚ ↦ R.comp (X + 1))
      (poly_eq_sum_range P (Nat.lt_succ_self d))
  change (P.comp (X + 1)).coeff d = P.leadingCoeff
  rw [hcomp]
  simp only [Polynomial.sum_comp, mul_comp, C_comp, pow_comp, X_comp, finset_sum_coeff_eq,
    coeff_C_mul]
  rw [Finset.sum_eq_single d]
  · rw [coeff_X_add_one_pow d d, ite_eq_left_iff.mpr (fun h ↦ (h le_rfl).elim),
      Nat.choose_self, Nat.cast_one, mul_one, leadingCoeff]
  · intro i hi hid
    rw [Finset.mem_range] at hi
    rw [coeff_X_add_one_pow, ite_eq_right_iff.mpr (fun hdi ↦ absurd hdi (by omega)), mul_zero]
  · intro hnot; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) hnot

private theorem exists_poly_forwardDiff_eq (Q : Polynomial ℚ) (hQ : Q ≠ 0) :
    ∃ P : Polynomial ℚ,
      P.comp (X + 1) - P = Q ∧
        P.natDegree = Q.natDegree + 1 ∧
        P.leadingCoeff = Q.leadingCoeff / ((Q.natDegree : ℚ) + 1) := by
  suffices hmain : ∀ n : ℕ, ∀ Q : Polynomial ℚ, Q ≠ 0 → Q.natDegree ≤ n →
      ∃ P : Polynomial ℚ, P.comp (X + 1) - P = Q ∧
        P.natDegree = Q.natDegree + 1 ∧
        P.leadingCoeff = Q.leadingCoeff / ((Q.natDegree : ℚ) + 1) from
    hmain Q.natDegree Q hQ le_rfl
  intro n; induction n with
  | zero =>
    intro Q hQ hd0
    have hd : Q.natDegree = 0 := Nat.eq_zero_of_le_zero hd0
    let c := Q.leadingCoeff
    have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr hQ
    have hQeq : Q = C c := by
      ext j
      rcases eq_or_ne j 0 with rfl | hj
      · simp [c, leadingCoeff, hd]
      · rw [coeff_C_of_ne_zero hj, coeff_eq_zero_of_natDegree_lt (by omega)]
    refine ⟨C c * X, ?_, ?_⟩
    · rw [hQeq]; simp [mul_add]
    · have hdeg := natDegree_and_leadingCoeff_of_coeff (P := C c * X) (d := 1) hc
        (by simp) (fun j hj ↦ by rw [coeff_C_mul, coeff_X_of_ne_one (by omega), mul_zero])
      simpa [hd, c] using hdeg
  | succ n ih =>
    intro Q hQ hdn
    rcases lt_or_eq_of_le hdn with hlt | hd
    · exact ih Q hQ (Nat.le_of_lt_succ hlt)
    · let d := n + 1
      have hd' : Q.natDegree = d := hd
      let c := Q.leadingCoeff
      have hc : c ≠ 0 := leadingCoeff_ne_zero.mpr hQ
      have hd1_ne : ((d : ℚ) + 1) ≠ 0 := by positivity
      let a : ℚ := c / ((d : ℚ) + 1)
      have ha : a ≠ 0 := div_ne_zero hc hd1_ne
      let M : Polynomial ℚ := C a * X ^ (d + 1)
      have hM_diff : M.comp (X + 1) - M = C a * ((X + 1) ^ (d + 1) - X ^ (d + 1)) := by
        simp [M, mul_sub]
      let Q' : Polynomial ℚ := Q - (M.comp (X + 1) - M)
      have hQ'_coeff_zero : ∀ j, d ≤ j → Q'.coeff j = 0 := by
        intro j hj
        rw [show Q' = Q - C a * ((X + 1) ^ (d + 1) - X ^ (d + 1)) from by rw [← hM_diff],
          coeff_sub, coeff_C_mul, coeff_sub, coeff_X_add_one_pow, coeff_X_pow]
        rcases eq_or_lt_of_le hj with rfl | hjlt
        · have hchoose : ((d + 1).choose d : ℚ) = (d : ℚ) + 1 := by
            rw [Nat.choose_succ_self_right]; push_cast; ring
          simp only [Nat.le_succ, ite_true, show ¬(d = d + 1) by omega, ite_false, sub_zero,
            hchoose]
          have hQc : Q.coeff d = c := by rw [← hd', ← leadingCoeff]
          rw [hQc]; dsimp [a]; rw [div_mul_cancel₀ c hd1_ne, sub_self]
        · rcases eq_or_lt_of_le (show d + 1 ≤ j by omega) with rfl | hjgt
          · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
            simp [Nat.choose_self]
          · rw [coeff_eq_zero_of_natDegree_lt (by omega)]
            simp [show ¬(j ≤ d + 1) by omega, show ¬(j = d + 1) by omega]
      have hM_deg : M.natDegree = d + 1 ∧ M.leadingCoeff = a :=
        natDegree_and_leadingCoeff_of_coeff ha
          (by simp [M]) (fun j hj ↦ by simp [M, show ¬(j = d + 1) by omega])
      by_cases hQ'0 : Q' = 0
      · have hQM : Q = M.comp (X + 1) - M := sub_eq_zero.mp hQ'0
        exact ⟨M, hQM.symm, by rw [hd']; exact hM_deg.1, by rw [hd']; exact hM_deg.2⟩
      · have hQ'_le : Q'.natDegree ≤ n :=
          natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ hQ'_coeff_zero j (by omega)
        obtain ⟨R, hR_diff, hR_deg, _⟩ := ih Q' hQ'0 hQ'_le
        refine ⟨M + R, ?_, ?_⟩
        · rw [add_comp, add_sub_add_comm, hR_diff]
          dsimp [Q']; ring
        · have hPR := natDegree_and_leadingCoeff_of_coeff (P := M + R) (d := d + 1) ha
            (by
              rw [coeff_add, show M.coeff (d + 1) = a by simp [M],
                coeff_eq_zero_of_natDegree_lt (by omega), add_zero])
            (fun j hj ↦ by
              rw [coeff_add, coeff_eq_zero_of_natDegree_lt (by omega),
                coeff_eq_zero_of_natDegree_lt (by omega), add_zero])
          simpa [hd', a, c] using hPR

/-! ### 2. Column Polynomiality (`main.tex` lines 683–689) -/

private theorem rRect_column_polynomial_strong {k : ℕ} (hk : 1 ≤ k) :
    ∃ P : Polynomial ℚ,
      P.natDegree = 2 * k - 2 ∧
        0 < P.leadingCoeff ∧
        ∀ n : ℕ, 1 ≤ n → (rRect n k : ℚ) = P.eval (n : ℚ) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases eq_or_lt_of_le hk with rfl | hk2
    · refine ⟨1, by simp, by simp, fun n hn ↦ ?_⟩
      rw [show ((1 : ℕ) : ℤ) = 1 from rfl, rRect_of_pos_one hn]; simp
    · rcases eq_or_lt_of_le (show 2 ≤ k by omega) with rfl | hk3
      · let P₂ : Polynomial ℚ := C 2 * X ^ 2 - X
        have hdeg : P₂.natDegree = 2 ∧ P₂.leadingCoeff = 2 :=
          natDegree_and_leadingCoeff_of_coeff (by norm_num)
            (by
              rw [coeff_sub, coeff_C_mul, coeff_X_pow, coeff_X_of_ne_one (by norm_num)]
              norm_num)
            (fun j hj ↦ by
              rw [coeff_sub, coeff_C_mul, coeff_X_pow,
                ite_eq_right_iff.mpr (fun h ↦ absurd h (by omega)), mul_zero,
                coeff_X_of_ne_one (by omega), sub_zero])
        refine ⟨P₂, hdeg.1, by rw [hdeg.2]; norm_num, fun n hn ↦ ?_⟩
        rw [show ((2 : ℕ) : ℤ) = 2 from rfl, rRect_two_closed_form n]
        have hsub : ((2 * n - 1 : ℕ) : ℚ) = 2 * (n : ℚ) - 1 := by
          have : 1 ≤ 2 * n := by omega
          rw [Nat.cast_sub this]; push_cast; ring
        push_cast [hsub]; simp [P₂]; ring
      · obtain ⟨P₁, hP₁_deg, hP₁_pos, hP₁_eval⟩ := ih (k - 1) (by omega) (by omega)
        obtain ⟨P₂, hP₂_deg, _, hP₂_eval⟩ := ih (k - 2) (by omega) (by omega)
        let d := 2 * k - 4
        have hd_P₁ : P₁.natDegree = d := by dsimp [d]; omega
        have hd_P₂ : P₂.natDegree < d := by dsimp [d]; omega
        let Q : Polynomial ℚ := C 3 * P₁.comp (X + 1) + P₁ + P₂.comp (X + 1) + P₂
        have hQ_coeff_d : Q.coeff d = 4 * P₁.leadingCoeff := by
          simp only [Q, coeff_add, coeff_C_mul]
          rw [← hd_P₁, coeff_comp_X_add_one_natDegree P₁, hd_P₁,
            show P₁.coeff d = P₁.leadingCoeff by rw [leadingCoeff, hd_P₁],
            coeff_comp_X_add_one_eq_zero_of_lt hd_P₂, coeff_eq_zero_of_natDegree_lt hd_P₂]
          ring
        have hQ_gt : ∀ j, d < j → Q.coeff j = 0 := by
          intro j hj
          simp only [Q, coeff_add, coeff_C_mul]
          rw [coeff_comp_X_add_one_eq_zero_of_lt (by omega),
            coeff_eq_zero_of_natDegree_lt (by omega),
            coeff_comp_X_add_one_eq_zero_of_lt (by omega),
            coeff_eq_zero_of_natDegree_lt (by omega)]
          ring
        have hQ_lc_pos : 0 < 4 * P₁.leadingCoeff := by linarith
        have hQ_deg := natDegree_and_leadingCoeff_of_coeff (ne_of_gt hQ_lc_pos) hQ_coeff_d hQ_gt
        have hQ_ne : Q ≠ 0 := fun h ↦ by rw [h, coeff_zero] at hQ_coeff_d; linarith
        obtain ⟨R, hR_diff, hR_deg, hR_lc⟩ := exists_poly_forwardDiff_eq Q hQ_ne
        have hR_lc_pos : 0 < R.leadingCoeff := by
          rw [hR_lc, hQ_deg.2]; exact div_pos hQ_lc_pos (by positivity)
        have hR_ne : R ≠ 0 := leadingCoeff_ne_zero.mp (ne_of_gt hR_lc_pos)
        obtain ⟨P₀, hP₀_diff, hP₀_deg, hP₀_lc⟩ := exists_poly_forwardDiff_eq R hR_ne
        have hP₀_lc_pos : 0 < P₀.leadingCoeff := by
          rw [hP₀_lc]; exact div_pos hR_lc_pos (by positivity)
        have hP₀_d2 : P₀.natDegree = 2 * k - 2 := by
          rw [hP₀_deg, hR_deg, hQ_deg.1]; dsimp [d]; omega
        let e₁ : ℚ := (rRect 1 k : ℚ) - P₀.eval 1
        let e₂ : ℚ := (rRect 2 k : ℚ) - P₀.eval 2
        let L : Polynomial ℚ := C (e₂ - e₁) * X + C (2 * e₁ - e₂)
        have hL_coeff : ∀ j, 2 ≤ j → L.coeff j = 0 := by
          intro j hj
          rw [coeff_add, coeff_C_mul, coeff_X_of_ne_one (by omega), mul_zero,
            coeff_C_of_ne_zero (by omega), add_zero]
        let P : Polynomial ℚ := P₀ + L
        have hP_deg : P.natDegree = 2 * k - 2 ∧ P.leadingCoeff = P₀.leadingCoeff := by
          refine natDegree_and_leadingCoeff_of_coeff (ne_of_gt hP₀_lc_pos) ?_ ?_
          · rw [coeff_add, show P₀.coeff (2 * k - 2) = P₀.leadingCoeff by
              rw [leadingCoeff, hP₀_d2], hL_coeff _ (by omega), add_zero]
          · intro j hj
            rw [coeff_add, coeff_eq_zero_of_natDegree_lt (by omega),
              hL_coeff _ (by omega), add_zero]
        have hP_diff2 (x : ℚ) :
            P.eval (x + 2) - 2 * P.eval (x + 1) + P.eval x = Q.eval x := by
          have hR_ev (y : ℚ) : P₀.eval (y + 1) - P₀.eval y = R.eval y := by
            have h := congrArg (eval y) hP₀_diff
            simpa [eval_sub, eval_comp, eval_add, eval_X, eval_one] using h
          have hQ_ev : R.eval (x + 1) - R.eval x = Q.eval x := by
            have h := congrArg (eval x) hR_diff
            simpa [eval_sub, eval_comp, eval_add, eval_X, eval_one] using h
          have hR1 := hR_ev (x + 1)
          rw [show x + 1 + 1 = x + 2 by ring] at hR1
          have hR0 := hR_ev x
          have hL_ev (y : ℚ) : L.eval y = (e₂ - e₁) * y + (2 * e₁ - e₂) := by simp [L]
          simp only [P, eval_add, hL_ev]
          linarith
        refine ⟨P, hP_deg.1, by rw [hP_deg.2]; exact hP₀_lc_pos, fun n hn ↦ ?_⟩
        induction n using Nat.strongRecOn with
        | ind n ihn =>
          rcases eq_or_lt_of_le hn with rfl | hn2
          · simp only [Nat.cast_one, P, L, eval_add, eval_mul, eval_C, eval_X]
            dsimp [e₁, e₂]; ring
          · rcases eq_or_lt_of_le (show 2 ≤ n by omega) with rfl | hn3
            · simp only [Nat.cast_ofNat, P, L, eval_add, eval_mul, eval_C, eval_X]
              dsimp [e₁, e₂]; ring
            · let m := n - 2
              have hm1 : 1 ≤ m := by dsimp [m]; omega
              have hnm : n = m + 2 := by dsimp [m]; omega
              have hrec_z := rRect_recurrence (n := m + 1) (by omega) k
              rw [show m + 1 + 1 = m + 2 from rfl, show m + 1 - 1 = m from rfl,
                show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega,
                show (k : ℤ) - 2 = ((k - 2 : ℕ) : ℤ) by omega] at hrec_z
              have hrec_q : (rRect (m + 2) k : ℚ) =
                  (rRect (m + 1) (k - 2 : ℕ) : ℚ) + 3 * (rRect (m + 1) (k - 1 : ℕ) : ℚ) +
                    2 * (rRect (m + 1) k : ℚ) + (rRect m (k - 2 : ℕ) : ℚ) +
                    (rRect m (k - 1 : ℕ) : ℚ) - (rRect m k : ℚ) := by
                exact_mod_cast hrec_z
              have hQ_m : Q.eval (m : ℚ) =
                  3 * P₁.eval ((m : ℚ) + 1) + P₁.eval (m : ℚ) +
                    P₂.eval ((m : ℚ) + 1) + P₂.eval (m : ℚ) := by
                simp [Q, eval_comp]
              have ih_m1 := ihn (m + 1) (by omega) (by omega)
              have ih_m0 := ihn m (by omega) hm1
              rw [hnm, hrec_q, ih_m1, ih_m0, hP₁_eval (m + 1) (by omega), hP₁_eval m hm1,
                hP₂_eval (m + 1) (by omega), hP₂_eval m hm1]
              have hP_m := hP_diff2 (m : ℚ)
              push_cast at *
              linarith

/-- For every fixed $k \ge 1$, the $k$-th column $n \mapsto r_k(n)$ of the chocolate-bar division
triangle agrees for all $n \ge 1$ with a rational polynomial of degree $2k - 2$. -/
theorem rRect_column_polynomial {k : ℕ} (hk : 1 ≤ k) :
    ∃ P : Polynomial ℚ,
      P.natDegree = 2 * k - 2 ∧
        ∀ n : ℕ, 1 ≤ n → (rRect n k : ℚ) = P.eval (n : ℚ) := by
  obtain ⟨P, hdeg, _, heval⟩ := rRect_column_polynomial_strong hk
  exact ⟨P, hdeg, heval⟩

/-! ### 3. Explicit Near-Top Diagonals $k = 0, 1, 2$ (`main.tex` lines 691–705) -/

private theorem qRect_le_rRect' (n : ℕ) (k : ℤ) : qRect n k ≤ rRect n k := by
  have h := rRect_eq_tRect_add_qRect n k; omega

private theorem qRect_eq_zero_of_two_mul_lt' {n : ℕ} {k : ℤ} (hk : 2 * (n : ℤ) < k) :
    qRect n k = 0 := by
  have hle := qRect_le_rRect' n k
  rw [rRect_eq_zero_of_two_mul_lt hk] at hle; omega

/-- Zeroth diagonal: $r_{2n}(n) = 1$ for all $n \ge 0$. -/
theorem rRect_diagonal_zero (n : ℕ) : rRect n (2 * (n : ℤ)) = 1 :=
  rRect_two_mul_self n

/-- First sub-top diagonal: $r_{2n - 1}(n) = 3n - 2$ for all $n \ge 1$ (counting single-edge
mergers in the $2 \times n$ ladder graph). -/
theorem rRect_diagonal_one {n : ℕ} (hn : 1 ≤ n) :
    rRect n (2 * (n : ℤ) - 1) = 3 * n - 2 := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m with
  | zero => simpa using rRect_of_pos_one le_rfl
  | succ m ih =>
    have hrec := rRect_step_recurrence (n := m + 1) (by omega)
      (2 * ((m + 2 : ℕ) : ℤ) - 1)
    have hk1 : 2 * ((m + 2 : ℕ) : ℤ) - 1 - 1 = 2 * ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    have hk2 : 2 * ((m + 2 : ℕ) : ℤ) - 1 - 2 = 2 * ((m + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
    rw [hk1, hk2, rRect_eq_zero_of_two_mul_lt (n := m + 1) (by omega),
      rRect_two_mul_self (m + 1), ih,
      qRect_eq_zero_of_two_mul_lt' (n := m + 1) (by omega)] at hrec
    have hm2 : ((m + 1 + 1 : ℕ) : ℤ) = ((m + 2 : ℕ) : ℤ) := rfl
    rw [hm2]
    omega

private theorem qRect_two_mul_self {n : ℕ} (hn : 1 ≤ n) : qRect n (2 * (n : ℤ)) = 1 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simpa using qRect_one_two
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : 1 ≤ m := by omega
    have hrec := qRect_recurrence hm (2 * ((m + 1 : ℕ) : ℤ))
    have hk1 : 2 * ((m + 1 : ℕ) : ℤ) - 1 = 2 * (m : ℤ) + 1 := by push_cast; ring
    have hk2 : 2 * ((m + 1 : ℕ) : ℤ) - 2 = 2 * (m : ℤ) := by push_cast; ring
    rw [hk1, hk2, rRect_eq_zero_of_two_mul_lt (n := m) (by omega), rRect_two_mul_self m,
      qRect_eq_zero_of_two_mul_lt' (n := m) (by omega)] at hrec
    omega

private theorem qRect_diagonal_one {n : ℕ} (hn : 1 ≤ n) :
    qRect n (2 * (n : ℤ) - 1) = 3 * n - 3 := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · simpa using qRect_one_one
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
    have hm : 1 ≤ m := by omega
    have hrec := qRect_recurrence hm (2 * ((m + 1 : ℕ) : ℤ) - 1)
    have hk1 : 2 * ((m + 1 : ℕ) : ℤ) - 1 - 1 = 2 * (m : ℤ) := by push_cast; ring
    have hk2 : 2 * ((m + 1 : ℕ) : ℤ) - 1 - 2 = 2 * (m : ℤ) - 1 := by push_cast; ring
    rw [hk1, hk2, rRect_two_mul_self m, rRect_diagonal_one hm,
      qRect_eq_zero_of_two_mul_lt' (n := m) (by omega)] at hrec
    omega

/-- Natural-number form of the second sub-top diagonal:
$2 r_{2n - 2}(n) = (n - 1)(9n - 6)$ for all $n \ge 1$ (OEIS A081266). -/
theorem rRect_diagonal_two_nat {n : ℕ} (hn : 1 ≤ n) :
    2 * rRect n (2 * (n : ℤ) - 2) = (n - 1) * (9 * n - 6) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = m + 1 := ⟨n - 1, by omega⟩
  clear hn
  induction m with
  | zero => simpa using rRect_of_pos_zero le_rfl
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := by omega
    have hrec := rRect_step_recurrence hm1 (2 * ((m + 2 : ℕ) : ℤ) - 2)
    have hk0 : 2 * ((m + 2 : ℕ) : ℤ) - 2 = 2 * ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    have hk1 : 2 * ((m + 2 : ℕ) : ℤ) - 2 - 1 = 2 * ((m + 1 : ℕ) : ℤ) - 1 := by push_cast; ring
    have hk2 : 2 * ((m + 2 : ℕ) : ℤ) - 2 - 2 = 2 * ((m + 1 : ℕ) : ℤ) - 2 := by push_cast; ring
    rw [hk1, hk2] at hrec
    conv_rhs at hrec => rw [hk0]
    rw [rRect_two_mul_self (m + 1), rRect_diagonal_one hm1, qRect_two_mul_self hm1] at hrec
    have hlin : (m + 1) * (9 * (m + 2) - 6) = m * (9 * (m + 1) - 6) + (18 * m + 12) := by
      have hsub1 : ((9 * (m + 2) - 6 : ℕ) : ℤ) = 9 * (m : ℤ) + 12 := by omega
      have hsub2 : ((9 * (m + 1) - 6 : ℕ) : ℤ) = 9 * (m : ℤ) + 3 := by omega
      apply Int.ofNat.inj
      change (((m + 1) * (9 * (m + 2) - 6) : ℕ) : ℤ) =
        ((m * (9 * (m + 1) - 6) + (18 * m + 12) : ℕ) : ℤ)
      push_cast [hsub1, hsub2]; ring
    have hm2 : ((m + 1 + 1 : ℕ) : ℤ) = ((m + 2 : ℕ) : ℤ) := rfl
    rw [hm2, show m + 1 + 1 - 1 = m + 1 from rfl, hlin]
    rw [show m + 1 - 1 = m from rfl] at ih
    omega

/-- Second sub-top diagonal:
$r_{2n - 2}(n) = \frac{9}{2}(n - 1)(n - \frac{2}{3})$ for all $n \ge 1$ (OEIS A081266). -/
theorem rRect_diagonal_two {n : ℕ} (hn : 1 ≤ n) :
    (rRect n (2 * (n : ℤ) - 2) : ℚ) =
      (9 / 2 : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2 / 3) := by
  have hnat := rRect_diagonal_two_nat hn
  have hq : (2 : ℚ) * (rRect n (2 * (n : ℤ) - 2) : ℚ) =
      ((n : ℚ) - 1) * (9 * (n : ℚ) - 6) := by
    have h1 : ((n - 1 : ℕ) : ℚ) = (n : ℚ) - 1 := by rw [Nat.cast_sub hn]; simp
    have h2 : ((9 * n - 6 : ℕ) : ℚ) = 9 * (n : ℚ) - 6 := by
      rw [Nat.cast_sub (by omega)]; push_cast; ring
    have hcast : ((2 * rRect n (2 * (n : ℤ) - 2) : ℕ) : ℚ) =
        (((n - 1) * (9 * n - 6) : ℕ) : ℚ) := by exact_mod_cast hnat
    simpa [Nat.cast_mul, h1, h2] using hcast
  linarith [show (9 / 2 : ℚ) * ((n : ℚ) - 1) * ((n : ℚ) - 2 / 3) =
    (((n : ℚ) - 1) * (9 * (n : ℚ) - 6)) / 2 by ring]

/-! ### 4. General Diagonal Polynomial Theorem (`\label{r_{n-k}(n)}`, `main.tex` lines 706–709) -/

private def diagStartD (k : ℕ) : ℕ :=
  if k = 0 then 0 else max 1 (k / 2)

private def diagStartQ (k : ℕ) : ℕ :=
  k / 2 + 1

private theorem rRect_and_qRect_diagonal_poly_joint (k : ℕ) :
    (∃ P : Polynomial ℚ,
      P.natDegree = k ∧
        P.leadingCoeff = (3 : ℚ) ^ k / (k.factorial : ℚ) ∧
        ∀ n : ℕ, diagStartD k ≤ n →
          (rRect n (2 * (n : ℤ) - (k : ℤ)) : ℚ) = P.eval (n : ℚ)) ∧
    (∃ R : Polynomial ℚ,
      R.natDegree ≤ k ∧
        ∀ n : ℕ, diagStartQ k ≤ n →
          (qRect n (2 * (n : ℤ) - (k : ℤ)) : ℚ) = R.eval (n : ℚ)) := by
  induction k using Nat.strongRecOn with
  | ind k ih =>
    rcases k with _ | k₀
    · refine ⟨⟨1, by simp, by simp, fun n _ ↦ ?_⟩, ⟨1, by simp, fun n hn ↦ ?_⟩⟩
      · simp [rRect_two_mul_self n]
      · have hn1 : 1 ≤ n := by dsimp [diagStartQ] at hn; omega
        simp [qRect_two_mul_self hn1]
    · rcases k₀ with _ | k₁
      · let P₁ : Polynomial ℚ := C 3 * X - C 2
        let R₁ : Polynomial ℚ := C 3 * X - C 3
        have hP₁ : P₁.natDegree = 1 ∧ P₁.leadingCoeff = 3 :=
          natDegree_and_leadingCoeff_of_coeff (by norm_num)
            (by simp [P₁])
            (fun j hj ↦ by
              rw [coeff_sub, coeff_C_mul, coeff_X_of_ne_one (by omega), mul_zero,
                coeff_C_of_ne_zero (by omega), sub_zero])
        have hR₁ : R₁.natDegree ≤ 1 := natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
          rw [coeff_sub, coeff_C_mul, coeff_X_of_ne_one (by omega), mul_zero,
            coeff_C_of_ne_zero (by omega), sub_zero]
        refine ⟨⟨P₁, hP₁.1, by rw [hP₁.2]; norm_num, fun n hn ↦ ?_⟩,
          ⟨R₁, hR₁, fun n hn ↦ ?_⟩⟩
        · have hn1 : 1 ≤ n := by dsimp [diagStartD] at hn; omega
          rw [show ((0 + 1 : ℕ) : ℤ) = 1 by norm_num, rRect_diagonal_one hn1,
            Nat.cast_sub (by omega)]
          simp [P₁]
        · have hn1 : 1 ≤ n := by dsimp [diagStartQ] at hn; omega
          rw [show ((0 + 1 : ℕ) : ℤ) = 1 by norm_num, qRect_diagonal_one hn1,
            Nat.cast_sub (by omega)]
          simp [R₁]
      · let k := k₁ + 2
        obtain ⟨⟨P₁, hP₁_deg, hP₁_lc, hP₁_ev⟩, _⟩ := ih (k - 1) (by omega)
        obtain ⟨⟨P₂, hP₂_deg, _, hP₂_ev⟩, ⟨R₂, hR₂_deg, hR₂_ev⟩⟩ := ih (k - 2) (by omega)
        let S : Polynomial ℚ := C 3 * P₁ + P₂ + C 2 * R₂
        have hP₁_pos : 0 < P₁.leadingCoeff := by rw [hP₁_lc]; positivity
        have hS_coeff : S.coeff (k - 1) = 3 * P₁.leadingCoeff := by
          simp only [S, coeff_add, coeff_C_mul]
          rw [show P₁.coeff (k - 1) = P₁.leadingCoeff by rw [leadingCoeff, hP₁_deg],
            coeff_eq_zero_of_natDegree_lt (by omega),
            coeff_eq_zero_of_natDegree_lt (by omega)]
          ring
        have hS_gt : ∀ j, k - 1 < j → S.coeff j = 0 := by
          intro j hj
          simp only [S, coeff_add, coeff_C_mul]
          rw [coeff_eq_zero_of_natDegree_lt (by omega),
            coeff_eq_zero_of_natDegree_lt (by omega),
            coeff_eq_zero_of_natDegree_lt (by omega)]
          ring
        have hS_lc_pos : 0 < 3 * P₁.leadingCoeff := by linarith
        have hS_deg := natDegree_and_leadingCoeff_of_coeff (ne_of_gt hS_lc_pos) hS_coeff hS_gt
        have hS_ne : S ≠ 0 := fun h ↦ by rw [h, coeff_zero] at hS_coeff; linarith
        obtain ⟨P₀, hP₀_diff, hP₀_deg, hP₀_lc⟩ := exists_poly_forwardDiff_eq S hS_ne
        have hP₀_k : P₀.natDegree = k := by rw [hP₀_deg, hS_deg.1]; omega
        have hP₀_lc_val : P₀.leadingCoeff = (3 : ℚ) ^ k / (k.factorial : ℚ) := by
          rw [hP₀_lc, hS_deg.2, hP₁_lc, hS_deg.1]
          have hsub : ((k - 1 : ℕ) : ℚ) + 1 = (k : ℚ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; ring
          have hfac : (k.factorial : ℚ) = (k : ℚ) * ((k - 1).factorial : ℚ) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, Nat.factorial_succ]
            rw [show k - 1 + 1 = k by omega]; push_cast; rfl
          have hpow : (3 : ℚ) ^ k = 3 * (3 : ℚ) ^ (k - 1) := by
            conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ']
          rw [hsub, hfac, hpow]
          have hk_ne : (k : ℚ) ≠ 0 := by positivity
          have hf_ne : ((k - 1).factorial : ℚ) ≠ 0 := by positivity
          field_simp
        let n₀ := diagStartD k
        have hn₀_val : n₀ = k / 2 := by
          dsimp [n₀, diagStartD]
          exact max_eq_right (by dsimp [k]; omega)
        let c₀ : ℚ := (rRect n₀ (2 * (n₀ : ℤ) - (k : ℤ)) : ℚ) - P₀.eval (n₀ : ℚ)
        let P : Polynomial ℚ := P₀ + C c₀
        have hP_lc_ne : ((3 : ℚ) ^ k / (k.factorial : ℚ)) ≠ 0 := by positivity
        have hP_deg : P.natDegree = k ∧
            P.leadingCoeff = (3 : ℚ) ^ k / (k.factorial : ℚ) := by
          refine natDegree_and_leadingCoeff_of_coeff hP_lc_ne ?_ ?_
          · rw [coeff_add, show P₀.coeff k = P₀.leadingCoeff by rw [leadingCoeff, hP₀_k],
              coeff_C_of_ne_zero (by omega), add_zero, hP₀_lc_val]
          · intro j hj
            rw [coeff_add, coeff_eq_zero_of_natDegree_lt (by omega),
              coeff_C_of_ne_zero (by omega), add_zero]
        have hP_ev_all : ∀ n : ℕ, n₀ ≤ n →
            (rRect n (2 * (n : ℤ) - (k : ℤ)) : ℚ) = P.eval (n : ℚ) := by
          intro n hn
          obtain ⟨d, rfl⟩ : ∃ d : ℕ, n = n₀ + d := ⟨n - n₀, by omega⟩
          clear hn
          induction d with
          | zero => simp [P, c₀]
          | succ d ihd =>
            let m := n₀ + d
            have hm_eq : n₀ + d = m := rfl
            rw [hm_eq] at ihd
            have hm1 : 1 ≤ m := by omega
            have hm_D1 : diagStartD (k - 1) ≤ m := by
              dsimp [diagStartD]; split_ifs <;> omega
            have hm_D2 : diagStartD (k - 2) ≤ m := by
              dsimp [diagStartD]; split_ifs <;> omega
            have hm_Q2 : diagStartQ (k - 2) ≤ m := by dsimp [diagStartQ]; omega
            have hrec := rRect_step_recurrence hm1 (2 * ((m + 1 : ℕ) : ℤ) - (k : ℤ))
            have hk0 : 2 * ((m + 1 : ℕ) : ℤ) - (k : ℤ) =
                2 * (m : ℤ) - ((k - 2 : ℕ) : ℤ) := by omega
            have hk1 : 2 * ((m + 1 : ℕ) : ℤ) - (k : ℤ) - 1 =
                2 * (m : ℤ) - ((k - 1 : ℕ) : ℤ) := by omega
            have hk2 : 2 * ((m + 1 : ℕ) : ℤ) - (k : ℤ) - 2 =
                2 * (m : ℤ) - (k : ℤ) := by omega
            rw [hk1, hk2] at hrec
            conv_rhs at hrec => rw [hk0]
            have hrec_q : (rRect (m + 1) (2 * ((m + 1 : ℕ) : ℤ) - (k : ℤ)) : ℚ) =
                (rRect m (2 * (m : ℤ) - ((k - 2 : ℕ) : ℤ)) : ℚ) +
                  3 * (rRect m (2 * (m : ℤ) - ((k - 1 : ℕ) : ℤ)) : ℚ) +
                  (rRect m (2 * (m : ℤ) - (k : ℤ)) : ℚ) +
                  2 * (qRect m (2 * (m : ℤ) - ((k - 2 : ℕ) : ℤ)) : ℚ) := by
              exact_mod_cast hrec
            have hP_step : P.eval ((m : ℚ) + 1) - P.eval (m : ℚ) = S.eval (m : ℚ) := by
              have h := congrArg (eval (m : ℚ)) hP₀_diff
              have h0 : P₀.eval ((m : ℚ) + 1) - P₀.eval (m : ℚ) = S.eval (m : ℚ) := by
                simpa [eval_sub, eval_comp, eval_add, eval_X, eval_one] using h
              simp only [P, eval_add, eval_C]
              linarith
            have hm1_cast : ((m + 1 : ℕ) : ℚ) = (m : ℚ) + 1 := by push_cast; rfl
            change (rRect (m + 1) (2 * ((m + 1 : ℕ) : ℤ) - (k : ℤ)) : ℚ) =
              P.eval ((m + 1 : ℕ) : ℚ)
            rw [hrec_q, hP₂_ev m hm_D2, hP₁_ev m hm_D1, ihd, hR₂_ev m hm_Q2, hm1_cast]
            have hS_m : S.eval (m : ℚ) =
                3 * P₁.eval (m : ℚ) + P₂.eval (m : ℚ) + 2 * R₂.eval (m : ℚ) := by simp [S]
            linarith
        let T : Polynomial ℚ := C 2 * P₁ + P + R₂
        let R : Polynomial ℚ := T.comp (X + C (-1))
        have hT_deg : T.natDegree ≤ k := natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦ by
          simp only [T, coeff_add, coeff_C_mul]
          rw [coeff_eq_zero_of_natDegree_lt (by omega),
            coeff_eq_zero_of_natDegree_lt (by omega),
            coeff_eq_zero_of_natDegree_lt (by omega)]
          ring
        have hR_deg : R.natDegree ≤ k :=
          natDegree_le_iff_coeff_eq_zero.mpr fun j hj ↦
            coeff_comp_X_add_C_eq_zero_of_lt (-1) hT_deg hj
        refine ⟨⟨P, hP_deg.1, hP_deg.2, hP_ev_all⟩, ⟨R, hR_deg, fun m hm ↦ ?_⟩⟩
        have hm2 : 2 ≤ m := by dsimp [diagStartQ] at hm; omega
        let n := m - 1
        have hmn : m = n + 1 := by dsimp [n]; omega
        have hn1 : 1 ≤ n := by dsimp [n]; omega
        have hn_D1 : diagStartD (k - 1) ≤ n := by
          dsimp [diagStartD, n]; dsimp [diagStartQ] at hm; split_ifs <;> omega
        have hn_Dk : n₀ ≤ n := by dsimp [n]; dsimp [diagStartQ] at hm; omega
        have hn_Q2 : diagStartQ (k - 2) ≤ n := by
          dsimp [diagStartQ, n] at *; omega
        have hrec := qRect_recurrence hn1 (2 * ((n + 1 : ℕ) : ℤ) - (k : ℤ))
        have hk1 : 2 * ((n + 1 : ℕ) : ℤ) - (k : ℤ) - 1 =
            2 * (n : ℤ) - ((k - 1 : ℕ) : ℤ) := by omega
        have hk2 : 2 * ((n + 1 : ℕ) : ℤ) - (k : ℤ) - 2 =
            2 * (n : ℤ) - (k : ℤ) := by omega
        have hk0 : 2 * ((n + 1 : ℕ) : ℤ) - (k : ℤ) =
            2 * (n : ℤ) - ((k - 2 : ℕ) : ℤ) := by omega
        rw [hk1, hk2] at hrec
        conv_rhs at hrec => rw [hk0]
        have hrec_q : (qRect (n + 1) (2 * ((n + 1 : ℕ) : ℤ) - (k : ℤ)) : ℚ) =
            2 * (rRect n (2 * (n : ℤ) - ((k - 1 : ℕ) : ℤ)) : ℚ) +
              (rRect n (2 * (n : ℤ) - (k : ℤ)) : ℚ) +
              (qRect n (2 * (n : ℤ) - ((k - 2 : ℕ) : ℤ)) : ℚ) := by
          exact_mod_cast hrec
        rw [hmn, hrec_q, hP₁_ev n hn_D1, hP_ev_all n hn_Dk, hR₂_ev n hn_Q2]
        simp only [R, T, eval_comp, eval_add, eval_mul, eval_C, eval_X, Nat.cast_add,
          Nat.cast_one]
        have harg : (n : ℚ) + 1 + -1 = (n : ℚ) := by ring
        rw [harg]

/-- For every fixed $k \ge 0$, the $k$-th sub-top diagonal $n \mapsto r_{2n - k}(n)$ agrees across
all meaningful entries $k \le 2n$ with a rational polynomial of exact degree $k$ and leading
coefficient $3^k / k!$. -/
theorem rRect_diagonal_polynomial (k : ℕ) :
    ∃ P : Polynomial ℚ,
      P.natDegree = k ∧
        P.leadingCoeff = (3 : ℚ) ^ k / (k.factorial : ℚ) ∧
        ∀ n : ℕ, k ≤ 2 * n → (rRect n (2 * (n : ℤ) - (k : ℤ)) : ℚ) = P.eval (n : ℚ) := by
  obtain ⟨⟨P, hdeg, hlc, hev⟩, _⟩ := rRect_and_qRect_diagonal_poly_joint k
  refine ⟨P, hdeg, hlc, fun n hkn ↦ hev n ?_⟩
  dsimp [diagStartD]; split_ifs <;> omega

end Papers.arxiv_2304_12121
