module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiaoyang Xu, Hu Ding, "A Novel Skip
   Orthogonal List for Dynamic Optimal Transport Problem", arXiv:2310.18446 (v1),
   https://arxiv.org/abs/2310.18446, DOI: https://doi.org/10.1609/aaai.v38i18.30073. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_18446.Defs

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Choose.Sum

/-!
# Diagonal and Off-Diagonal Cut Affected-Node Recurrences

Formalization of the binomial identities, geometric-run sums, general inductive recurrence bounds,
and the literal diagonal and off-diagonal cut recurrences `diagCutExp` (`appendix.tex:295-300`)
and `offDiagCutExp` (`appendix.tex:309-317`) of `arXiv:2310.18446v1` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2310_18446.sum_Icc_shift`, `Papers.arxiv_2310_18446.sum_fin_succ_split`,
  `Papers.arxiv_2310_18446.sum_fin_prod_last_indicator`
- `Papers.arxiv_2310_18446.sum_geom_run_le`,
  `Papers.arxiv_2310_18446.sum_geom_run_mul_le`,
  `Papers.arxiv_2310_18446.sum_binom_eq_one`,
  `Papers.arxiv_2310_18446.sum_binom_mul_eq`
- `Papers.arxiv_2310_18446.diag_rec_bound`,
  `Papers.arxiv_2310_18446.offDiag_rec_bound`
- `Papers.arxiv_2310_18446.diagCutExp`, `Papers.arxiv_2310_18446.diagCutExp_zero`,
  `Papers.arxiv_2310_18446.diagCutExp_succ`, `Papers.arxiv_2310_18446.diagCutExp_le`
- `Papers.arxiv_2310_18446.offDiagCutExp`, `Papers.arxiv_2310_18446.offDiagCutExp_le`

## Source correspondence

- `appendix.tex` (`arXiv:2310.18446v1`, Appendix B.1, lines
  246–317): inductive recurrences for `𝔼[g(n)]` (`diagCutExp`) and `𝔼[G(n, m)]`
  (`offDiagCutExp`).
-/

public section

noncomputable section

namespace Papers.arxiv_2310_18446

open Finset Function
open scoped BigOperators

section CutRecurrences

/-- Shift a sum over `Finset.Icc 1 n` to `Finset.range n` by `k ↦ k - 1`. -/
theorem sum_Icc_shift (n : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.Icc 1 n, f k = ∑ j ∈ Finset.range n, f (j + 1) :=
  Finset.sum_bij (fun k _ ↦ k - 1)
    (fun _ hk ↦ Finset.mem_range.mpr (by simp only [Finset.mem_Icc] at hk; omega))
    (fun _ hk₁ _ hk₂ h ↦ by simp only [Finset.mem_Icc] at hk₁ hk₂; omega)
    (fun j hj ↦ ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, Finset.mem_range.mp hj⟩, by omega⟩)
    (fun k hk ↦ by rw [Nat.sub_add_cancel (Finset.mem_Icc.mp hk).1])

/-- Split `∑ k ∈ Finset.range (N + 1), f k` into `∑ k : Fin N, f k.1` and `f N`. -/
theorem sum_fin_succ_split (N : ℕ) (f : ℕ → ℝ) :
    ∑ k ∈ Finset.range (N + 1), f k = (∑ k : Fin N, f k.1) + f N := by
  rw [Finset.sum_range_succ, Fin.sum_univ_eq_sum_range]

/-- Double sum of an indicator supported solely at `(Fin.last n, Fin.last m)` equals `c`. -/
theorem sum_fin_prod_last_indicator (n m : ℕ) (c : ℝ) :
    ∑ i : Fin (n + 1), ∑ j : Fin (m + 1), (if i.1 = n ∧ j.1 = m then c else 0) = c := by
  rw [Finset.sum_eq_single (Fin.last n) (fun _ _ h ↦ Finset.sum_eq_zero fun _ _ ↦
      ite_eq_right_iff.mpr fun hc ↦ absurd (Fin.ext hc.1) h) (by simp),
    Finset.sum_eq_single (Fin.last m) (fun _ _ h ↦
      ite_eq_right_iff.mpr fun hc ↦ absurd (Fin.ext hc.2) h) (by simp)]; simp

/-- Partial geometric sum `∑ k ∈ Finset.Icc 1 n, a ^ (k - 1) * (1 - a) ≤ 1` for `0 ≤ a`. -/
theorem sum_geom_run_le (n : ℕ) {a : ℝ} (ha₀ : 0 ≤ a) :
    ∑ k ∈ Finset.Icc 1 n, a ^ (k - 1) * (1 - a) ≤ 1 := by
  rw [sum_Icc_shift, ← Finset.sum_mul]; simp only [Nat.add_sub_cancel_right]
  linarith [geom_sum_mul a n, pow_nonneg ha₀ n]

/-- Weighted geometric run sum `∑ k ∈ Finset.Icc 1 n, a ^ (k - 1) * (1 - a) * k ≤ 1 / (1 - a)`
for `0 ≤ a < 1`. -/
theorem sum_geom_run_mul_le (n : ℕ) {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) :
    ∑ k ∈ Finset.Icc 1 n, a ^ (k - 1) * (1 - a) * (k : ℝ) ≤ 1 / (1 - a) := by
  have hid : ∀ N : ℕ, (1 - a) * (∑ j ∈ Finset.range N, ((j : ℝ) + 1) * a ^ j) +
      (N : ℝ) * a ^ N = ∑ j ∈ Finset.range N, a ^ j := fun N ↦ by
    induction N with
    | zero => simp
    | succ N ih =>
      rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add]; push_cast
      linarith [ih, show (1 - a) * (((N : ℝ) + 1) * a ^ N) + ((N : ℝ) + 1) * a ^ (N + 1) -
        (N : ℝ) * a ^ N = a ^ N by rw [pow_succ']; ring]
  have hmul : ∑ k ∈ Finset.Icc 1 n, a ^ (k - 1) * (1 - a) * (k : ℝ) =
      (1 - a) * ∑ j ∈ Finset.range n, ((j : ℝ) + 1) * a ^ j := by
    rw [sum_Icc_shift, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Nat.add_sub_cancel_right, Nat.cast_add, Nat.cast_one]; ring
  have hsum_le : ∑ j ∈ Finset.range n, a ^ j ≤ 1 / (1 - a) := by
    rw [le_div_iff₀ (sub_pos.mpr ha₁)]; linarith [geom_sum_mul a n, pow_nonneg ha₀ n]
  linarith [hid n, mul_nonneg (Nat.cast_nonneg n) (pow_nonneg ha₀ n)]

/-- Binomial identity `∑ k ≤ n, C(n, k) * p ^ k * (1 - p) ^ (n - k) = 1`. -/
theorem sum_binom_eq_one (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) = 1 := by
  have h := (add_pow p (1 - p) n).symm; rw [add_sub_cancel, one_pow] at h
  exact (Finset.sum_congr rfl fun _ _ ↦ by ring).trans h

/-- First binomial moment `∑ k ≤ n, C(n, k) * p ^ k * (1 - p) ^ (n - k) * k = n * p`. -/
theorem sum_binom_mul_eq (n : ℕ) (p : ℝ) :
    ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * (k : ℝ) =
      (n : ℝ) * p := by
  cases n with
  | zero => simp
  | succ m =>
    rw [Finset.sum_range_succ']; simp only [Nat.cast_zero, mul_zero, add_zero]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        ((m + 1).choose (j + 1) : ℝ) * p ^ (j + 1) * (1 - p) ^ (m + 1 - (j + 1)) *
          ((j + 1 : ℕ) : ℝ) =
          ((m + 1 : ℕ) : ℝ) * p * ((m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)) := fun j _ ↦ by
      have hch : ((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ) =
          ((j + 1 : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ) := by
        exact_mod_cast (by simpa [mul_comm] using Nat.add_one_mul_choose_eq m j)
      rw [show m + 1 - (j + 1) = m - j by omega, pow_succ]
      calc ((m + 1).choose (j + 1) : ℝ) * (p ^ j * p) * (1 - p) ^ (m - j) * ((j + 1 : ℕ) : ℝ)
          = (((j + 1 : ℕ) : ℝ) * ((m + 1).choose (j + 1) : ℝ)) *
              (p * p ^ j * (1 - p) ^ (m - j)) := by ring
        _ = (((m + 1 : ℕ) : ℝ) * (m.choose j : ℝ)) * (p * p ^ j * (1 - p) ^ (m - j)) := by rw [hch]
        _ = ((m + 1 : ℕ) : ℝ) * p * ((m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, sum_binom_eq_one]; ring

private lemma diag_rec_step_le {p C : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) (m : ℕ)
    (f : ℕ → ℝ) (hf : ∀ k < m + 1, f k ≤ C * (k : ℝ)) :
    ∑ k : Fin (m + 1), ((m + 1).choose k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (m + 1 - k.1) * f k.1 ≤
      C * (((m + 1 : ℕ) : ℝ) * p - ((m + 1 : ℕ) : ℝ) * p ^ (m + 1)) := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp₁.le
  have hsum := sum_binom_mul_eq (m + 1) p
  rw [sum_fin_succ_split, Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one,
    one_mul, mul_one] at hsum
  refine (Finset.sum_le_sum fun k _ ↦ mul_le_mul_of_nonneg_left (hf k.1 k.isLt)
    (by positivity)).trans_eq ?_
  simp_rw [mul_left_comm _ C _, ← Finset.mul_sum]
  rw [show ∑ k : Fin (m + 1), ((m + 1).choose k.1 : ℝ) * p ^ k.1 *
    (1 - p) ^ (m + 1 - k.1) * (k.1 : ℝ) =
    ((m + 1 : ℕ) : ℝ) * p - ((m + 1 : ℕ) : ℝ) * p ^ (m + 1) by linarith]

private lemma offDiag_binom_step_le {p C : ℝ} (hp₀ : 0 ≤ p) (hp₁ : p < 1) {n m : ℕ}
    (f : ℕ → ℕ → ℝ)
    (hf : ∀ i j, i ≤ n → j ≤ m → ¬ (i = n ∧ j = m) → f i j ≤ C * ((i : ℝ) + j)) :
    (∑ i : Fin (n + 1), ∑ j : Fin (m + 1), if i.1 = n ∧ j.1 = m then 0
      else (n.choose i.1 : ℝ) * (m.choose j.1 : ℝ) * p ^ (i.1 + j.1) *
        (1 - p) ^ (n + m - i.1 - j.1) * f i.1 j.1) ≤
      C * (((n : ℝ) + m) * p - ((n : ℝ) + m) * p ^ (n + m)) := by
  have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp₁.le
  have hsum_full : ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
      (n.choose i.1 : ℝ) * (m.choose j.1 : ℝ) * p ^ (i.1 + j.1) *
        (1 - p) ^ (n + m - i.1 - j.1) * ((i.1 : ℝ) + j.1) = ((n : ℝ) + m) * p := by
    have hrew : ∀ i : Fin (n + 1), ∑ j : Fin (m + 1),
        (n.choose i.1 : ℝ) * (m.choose j.1 : ℝ) * p ^ (i.1 + j.1) *
          (1 - p) ^ (n + m - i.1 - j.1) * ((i.1 : ℝ) + j.1) =
        ((n.choose i.1 : ℝ) * p ^ i.1 * (1 - p) ^ (n - i.1) * (i.1 : ℝ)) *
          (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j)) +
        ((n.choose i.1 : ℝ) * p ^ i.1 * (1 - p) ^ (n - i.1)) *
          (∑ j ∈ Finset.range (m + 1), (m.choose j : ℝ) * p ^ j * (1 - p) ^ (m - j) * (j : ℝ)) :=
      fun i ↦ by
      rw [← Fin.sum_univ_eq_sum_range, ← Fin.sum_univ_eq_sum_range,
        Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hi := Nat.lt_succ_iff.mp i.isLt; have hj := Nat.lt_succ_iff.mp j.isLt
      rw [show n + m - i.1 - j.1 = (n - i.1) + (m - j.1) by omega, pow_add, pow_add]; ring
    simp_rw [hrew, sum_binom_eq_one, sum_binom_mul_eq, mul_one]
    rw [Finset.sum_add_distrib, Fin.sum_univ_eq_sum_range (n := n + 1) (f := fun k ↦
        (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k) * (k : ℝ)), sum_binom_mul_eq,
      ← Finset.sum_mul, Fin.sum_univ_eq_sum_range (n := n + 1) (f := fun k ↦
        (n.choose k : ℝ) * p ^ k * (1 - p) ^ (n - k)), sum_binom_eq_one]; ring
  have hdiag : (∑ i : Fin (n + 1), ∑ j : Fin (m + 1), if i.1 = n ∧ j.1 = m then (0 : ℝ)
      else (n.choose i.1 : ℝ) * (m.choose j.1 : ℝ) * p ^ (i.1 + j.1) *
        (1 - p) ^ (n + m - i.1 - j.1) * ((i.1 : ℝ) + j.1)) =
      ((n : ℝ) + m) * p - ((n : ℝ) + m) * p ^ (n + m) := by
    rw [← hsum_full, ← sum_fin_prod_last_indicator n m (((n : ℝ) + m) * p ^ (n + m)),
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ (Finset.sum_congr rfl fun j _ ↦ ?_).trans
      (Finset.sum_sub_distrib ..)
    split_ifs with hij
    · simp [hij.1, hij.2, Nat.choose_self, pow_add]; ring
    · ring
  have hle : (∑ i : Fin (n + 1), ∑ j : Fin (m + 1), if i.1 = n ∧ j.1 = m then (0 : ℝ)
      else (n.choose i.1 : ℝ) * (m.choose j.1 : ℝ) * p ^ (i.1 + j.1) *
        (1 - p) ^ (n + m - i.1 - j.1) * f i.1 j.1) ≤
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1), if i.1 = n ∧ j.1 = m then (0 : ℝ)
      else (n.choose i.1 : ℝ) * (m.choose j.1 : ℝ) * p ^ (i.1 + j.1) *
        (1 - p) ^ (n + m - i.1 - j.1) * (C * ((i.1 : ℝ) + j.1)) := by
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    split_ifs with hij
    · exact le_rfl
    · exact mul_le_mul_of_nonneg_left
        (hf i.1 j.1 (Nat.lt_succ_iff.mp i.isLt) (Nat.lt_succ_iff.mp j.isLt) hij) (by positivity)
  refine hle.trans_eq ?_
  have hmul_ite : ∀ (i : Fin (n + 1)) (j : Fin (m + 1)),
      (if i.1 = n ∧ j.1 = m then (0 : ℝ)
        else (n.choose i.1 : ℝ) * (m.choose j.1 : ℝ) * p ^ (i.1 + j.1) *
          (1 - p) ^ (n + m - i.1 - j.1) * (C * ((i.1 : ℝ) + j.1))) =
      C * (if i.1 = n ∧ j.1 = m then 0
        else (n.choose i.1 : ℝ) * (m.choose j.1 : ℝ) * p ^ (i.1 + j.1) *
          (1 - p) ^ (n + m - i.1 - j.1) * ((i.1 : ℝ) + j.1)) := fun _ _ ↦ by
    split_ifs <;> ring
  simp_rw [hmul_ite, ← Finset.mul_sum, hdiag]

private lemma offDiag_run_sum_le {n m : ℕ} {a : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) :
    ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m, a ^ (i + j - 2) * (1 - a) ^ 2 *
      ((n : ℝ) * m - (((n - i : ℕ) : ℝ)) * (((m - j : ℕ) : ℝ))) ≤ ((n : ℝ) + m) / (1 - a) := by
  have h1a : 0 ≤ 1 - a := sub_nonneg.mpr ha₁.le
  have hterm : ∀ i ∈ Finset.Icc 1 n, ∀ j ∈ Finset.Icc 1 m,
      a ^ (i + j - 2) * (1 - a) ^ 2 * ((n : ℝ) * m - (((n - i : ℕ) : ℝ)) * (((m - j : ℕ) : ℝ))) ≤
        (m : ℝ) * ((a ^ (i - 1) * (1 - a) * (i : ℝ)) * (a ^ (j - 1) * (1 - a))) +
        (n : ℝ) * ((a ^ (i - 1) * (1 - a)) * (a ^ (j - 1) * (1 - a) * (j : ℝ))) :=
    fun i hi j hj ↦ by
    rw [Nat.cast_sub (Finset.mem_Icc.mp hi).2, Nat.cast_sub (Finset.mem_Icc.mp hj).2]
    have hi1 := (Finset.mem_Icc.mp hi).1; have hj1 := (Finset.mem_Icc.mp hj).1
    have hfac : a ^ (i + j - 2) * (1 - a) ^ 2 =
        (a ^ (i - 1) * (1 - a)) * (a ^ (j - 1) * (1 - a)) := by
      rw [show i + j - 2 = (i - 1) + (j - 1) by omega, pow_add]; ring
    have hm := mul_le_mul_of_nonneg_left (by linarith [show 0 ≤ (i : ℝ) * j by positivity] :
        (n : ℝ) * m - ((n : ℝ) - i) * ((m : ℝ) - j) ≤ (m : ℝ) * i + (n : ℝ) * j)
      (by positivity : 0 ≤ a ^ (i + j - 2) * (1 - a) ^ 2)
    linarith [show a ^ (i + j - 2) * (1 - a) ^ 2 * ((m : ℝ) * i + (n : ℝ) * j) =
      (m : ℝ) * ((a ^ (i - 1) * (1 - a) * (i : ℝ)) * (a ^ (j - 1) * (1 - a))) +
      (n : ℝ) * ((a ^ (i - 1) * (1 - a)) * (a ^ (j - 1) * (1 - a) * (j : ℝ))) by rw [hfac]; ring]
  refine (Finset.sum_le_sum fun i hi ↦ Finset.sum_le_sum fun j hj ↦ hterm i hi j hj).trans ?_
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  have hs1 := mul_le_mul (mul_le_mul_of_nonneg_left (sum_geom_run_mul_le n ha₀ ha₁)
    (Nat.cast_nonneg m)) (sum_geom_run_le m ha₀)
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  have hs2 := mul_le_mul (mul_le_mul_of_nonneg_left (sum_geom_run_le n ha₀)
    (Nat.cast_nonneg n)) (sum_geom_run_mul_le m ha₀ ha₁)
    (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
  have h1 : (m : ℝ) * ((∑ i ∈ Finset.Icc 1 n, a ^ (i - 1) * (1 - a) * (i : ℝ)) *
      ((∑ j ∈ Finset.Icc 1 m, a ^ (j - 1)) * (1 - a))) ≤ (m : ℝ) * (1 / (1 - a)) * 1 := by
    simpa only [Finset.sum_mul, mul_assoc] using hs1
  have h2 : (n : ℝ) * ((∑ i ∈ Finset.Icc 1 n, a ^ (i - 1)) * (1 - a) *
      ∑ j ∈ Finset.Icc 1 m, a ^ (j - 1) * (1 - a) * (j : ℝ)) ≤ (n : ℝ) * 1 * (1 / (1 - a)) := by
    simpa only [Finset.sum_mul, mul_assoc] using hs2
  linarith [show (m : ℝ) * (1 / (1 - a)) * 1 + (n : ℝ) * 1 * (1 / (1 - a)) =
    ((n : ℝ) + m) / (1 - a) by ring]

/-- General 1D binomial + geometric-run recurrence linear bound `f n ≤ C * n`. -/
theorem diag_rec_bound {a b C : ℝ} (ha₀ : 0 ≤ a) (ha₁ : a < 1) (hb₀ : 0 ≤ b) (hb₁ : b < 1)
    (hC : 2 + 2 / (1 - a) ≤ C * (1 - b)) (f : ℕ → ℝ) (hf0 : f 0 = 0)
    (hf_rec : ∀ m : ℕ, (1 - b ^ (m + 1)) * f (m + 1) ≤
      (1 - b) ^ (m + 1) * (2 * ((m + 1 : ℕ) : ℝ) - 1) +
      ∑ k ∈ Finset.Icc 1 (m + 1), a ^ (k - 1) * (1 - a) *
        (((m + 1 : ℕ) : ℝ) ^ 2 - (((m + 1 - k : ℕ) : ℝ)) ^ 2) +
      ∑ k : Fin (m + 1), ((m + 1).choose k.1 : ℝ) * b ^ k.1 * (1 - b) ^ (m + 1 - k.1) * f k.1) :
    ∀ n : ℕ, f n ≤ C * (n : ℝ) := by
  intro n; have h1a : 0 < 1 - a := sub_pos.mpr ha₁; have h1b : 0 < 1 - b := sub_pos.mpr hb₁
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    cases n with
    | zero => simp [hf0]
    | succ m =>
      let N : ℕ := m + 1
      have hden : 0 < 1 - b ^ N := sub_pos.mpr (pow_lt_one₀ hb₀ hb₁ (Nat.succ_ne_zero m))
      have hN : (1 : ℝ) ≤ N := by exact_mod_cast Nat.succ_pos m
      have hbase : (1 - b) ^ N * (2 * (N : ℝ) - 1) ≤ 2 * (N : ℝ) := by
        linarith [mul_le_mul_of_nonneg_right (pow_le_one₀ h1b.le (by linarith) (n := N))
          (by linarith : 0 ≤ 2 * (N : ℝ) - 1)]
      have hrun : ∑ k ∈ Finset.Icc 1 N, a ^ (k - 1) * (1 - a) *
          ((N : ℝ) ^ 2 - (((N - k : ℕ) : ℝ)) ^ 2) ≤ 2 * (N : ℝ) / (1 - a) := by
        have hs1 : ∑ k ∈ Finset.Icc 1 N, a ^ (k - 1) * (1 - a) *
            ((N : ℝ) ^ 2 - (((N - k : ℕ) : ℝ)) ^ 2) ≤
            2 * (N : ℝ) * ∑ k ∈ Finset.Icc 1 N, a ^ (k - 1) * (1 - a) * (k : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [Nat.cast_sub (Finset.mem_Icc.mp hk).2]
          linarith [mul_le_mul_of_nonneg_left
            (by linarith [sq_nonneg (k : ℝ)] : (N : ℝ) ^ 2 - ((N : ℝ) - k) ^ 2 ≤ 2 * (N : ℝ) * k)
            (by positivity : 0 ≤ a ^ (k - 1) * (1 - a))]
        linarith [mul_le_mul_of_nonneg_left (sum_geom_run_mul_le N ha₀ ha₁)
          (by positivity : 0 ≤ 2 * (N : ℝ)),
          show 2 * (N : ℝ) * (1 / (1 - a)) = 2 * (N : ℝ) / (1 - a) by ring]
      exact le_of_mul_le_mul_left (by
        linarith [hf_rec m, diag_rec_step_le hb₀ hb₁ m f ih,
          mul_le_mul_of_nonneg_left hC (Nat.cast_nonneg N),
          show (N : ℝ) * (2 + 2 / (1 - a)) = 2 * (N : ℝ) + 2 * (N : ℝ) / (1 - a) by ring,
          show (N : ℝ) * (C * (1 - b)) + C * ((N : ℝ) * b - (N : ℝ) * b ^ N) =
            (1 - b ^ N) * (C * (N : ℝ)) by ring]) hden

/-- General 2D off-diagonal binomial recurrence linear bound `f n m ≤ C * (n + m)`. -/
theorem offDiag_rec_bound {b L C : ℝ} (hb₀ : 0 ≤ b) (hb₁ : b < 1) (hL : 0 ≤ L)
    (hC : L ≤ C * (1 - b)) (f : ℕ → ℕ → ℝ) (hf0 : ∀ n m : ℕ, n = 0 ∨ m = 0 → f n m = 0)
    (hf_rec : ∀ n m : ℕ, n ≠ 0 → m ≠ 0 →
      (1 - b ^ (n + m)) * f n m ≤ L * ((n : ℝ) + m) +
        ∑ i : Fin (n + 1), ∑ j : Fin (m + 1), if i.1 = n ∧ j.1 = m then 0
          else (n.choose i.1 : ℝ) * (m.choose j.1 : ℝ) * b ^ (i.1 + j.1) *
            (1 - b) ^ (n + m - i.1 - j.1) * f i.1 j.1) :
    ∀ n m : ℕ, f n m ≤ C * ((n : ℝ) + m) := by
  have h1b : 0 < 1 - b := sub_pos.mpr hb₁
  have hC0 : 0 ≤ C := nonneg_of_mul_nonneg_left (hL.trans hC) h1b
  have key : ∀ s n m : ℕ, n + m = s → f n m ≤ C * ((n : ℝ) + m) := fun s ↦ by
    induction s using Nat.strong_induction_on with
    | _ s ih =>
      intro n m hnm; by_cases h0 : n = 0 ∨ m = 0
      · rw [hf0 n m h0]; positivity
      push Not at h0
      exact le_of_mul_le_mul_left (by
        linarith [hf_rec n m h0.1 h0.2,
          offDiag_binom_step_le (n := n) (m := m) hb₀ hb₁ f
            (fun i j _ _ hij ↦ ih (i + j) (by omega) i j rfl),
          mul_le_mul_of_nonneg_left hC (by positivity : 0 ≤ (n : ℝ) + m),
          show ((n : ℝ) + m) * (C * (1 - b)) +
            C * (((n : ℝ) + m) * b - ((n : ℝ) + m) * b ^ (n + m)) =
            (1 - b ^ (n + m)) * (C * ((n : ℝ) + m)) by ring])
        (sub_pos.mpr (pow_lt_one₀ hb₀ hb₁ (by omega)))
  exact fun n m ↦ key (n + m) n m rfl

/-- Exact paper recurrence `gExp(n)` (`appendix.tex:295`) for diagonal cut expectation. -/
def diagCutExp (p : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    (((1 - p) ^ (n + 1) * (2 * ((n + 1 : ℕ) : ℝ) - 1) +
      ∑ k ∈ Finset.Icc 1 (n + 1), p ^ (k - 1) * (1 - p) *
        (((n + 1 : ℕ) : ℝ) ^ 2 - (((n + 1 - k : ℕ) : ℝ)) ^ 2) +
      ∑ k : Fin (n + 1), (((n + 1).choose k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (n + 1 - k.1) *
        diagCutExp p k.1))) / (1 - p ^ (n + 1))

/-- Base case `diagCutExp p 0 = 0`. -/
@[simp]
theorem diagCutExp_zero (p : ℝ) : diagCutExp p 0 = 0 := by rw [diagCutExp]

/-- Exact recurrence identity (`appendix.tex:295`) for `diagCutExp p (n + 1)`. -/
theorem diagCutExp_succ {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (n : ℕ) :
    diagCutExp p (n + 1) =
      (1 - p) ^ (n + 1) * (2 * ((n + 1 : ℕ) : ℝ) - 1) +
      ∑ k ∈ Finset.Icc 1 (n + 1), p ^ (k - 1) * (1 - p) *
        (((n + 1 : ℕ) : ℝ) ^ 2 - (((n + 1 - k : ℕ) : ℝ)) ^ 2) +
      ∑ k ∈ Finset.range (n + 2),
        ((n + 1).choose k : ℝ) * p ^ k * (1 - p) ^ (n + 1 - k) * diagCutExp p k := by
  have hden := ne_of_gt (sub_pos.mpr (pow_lt_one₀ hp₀.le hp₁ (Nat.succ_ne_zero n)))
  have hsplit := sum_fin_succ_split (n + 1) fun k ↦
    ((n + 1).choose k : ℝ) * p ^ k * (1 - p) ^ (n + 1 - k) * diagCutExp p k
  simp only [Nat.choose_self, Nat.sub_self, pow_zero, Nat.cast_one, one_mul, mul_one] at hsplit
  have hdef : diagCutExp p (n + 1) * (1 - p ^ (n + 1)) =
      (1 - p) ^ (n + 1) * (2 * ((n + 1 : ℕ) : ℝ) - 1) +
      ∑ k ∈ Finset.Icc 1 (n + 1), p ^ (k - 1) * (1 - p) *
        (((n + 1 : ℕ) : ℝ) ^ 2 - (((n + 1 - k : ℕ) : ℝ)) ^ 2) +
      ∑ k : Fin (n + 1), ((n + 1).choose k.1 : ℝ) * p ^ k.1 * (1 - p) ^ (n + 1 - k.1) *
        diagCutExp p k.1 := by
    rw [diagCutExp, div_mul_cancel₀ _ hden]
  linarith

/-- Inductive bound (`appendix.tex:300`): `diagCutExp p n ≤ (4 - 2 * p) / (1 - p)^2 * n`. -/
theorem diagCutExp_le {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (n : ℕ) :
    diagCutExp p n ≤ (4 - 2 * p) / (1 - p) ^ 2 * (n : ℝ) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  refine diag_rec_bound hp₀.le hp₁ hp₀.le hp₁
    (by exact (show 2 + 2 / (1 - p) = ((4 - 2 * p) / (1 - p) ^ 2) * (1 - p) by
          field_simp [h1p.ne']; ring).le)
    (diagCutExp p) (diagCutExp_zero p) (fun m ↦ ?_) n
  rw [mul_comm, diagCutExp, div_mul_cancel₀ _
    (ne_of_gt (sub_pos.mpr (pow_lt_one₀ hp₀.le hp₁ (Nat.succ_ne_zero m))))]

/-- Exact paper recurrence `GExp(n, m)` (`appendix.tex:309-314`) for off-diagonal cut
expectation. -/
def offDiagCutExp (p : ℝ) (n m : ℕ) : ℝ :=
  if n = 0 ∨ m = 0 then 0
  else
    (((1 - p) ^ n + (1 - p) ^ m - (1 - p) ^ (n + m)) * ((n : ℝ) + m - 1) +
      ∑ i ∈ Finset.Icc 1 n, ∑ j ∈ Finset.Icc 1 m, p ^ (i + j - 2) * (1 - p) ^ 2 *
        ((n : ℝ) * m - (((n - i : ℕ) : ℝ)) * (((m - j : ℕ) : ℝ))) +
      ∑ i : Fin (n + 1), ∑ j : Fin (m + 1),
        if i.1 = n ∧ j.1 = m then 0
        else (n.choose i.1 : ℝ) * (m.choose j.1 : ℝ) * p ^ (i.1 + j.1) *
          (1 - p) ^ (n + m - i.1 - j.1) * offDiagCutExp p i.1 j.1) / (1 - p ^ (n + m))
termination_by n + m
decreasing_by
  have hi := Nat.lt_succ_iff.mp i.isLt; have hj := Nat.lt_succ_iff.mp j.isLt; omega

/-- Inductive bound (`appendix.tex:316-317`):
`offDiagCutExp p n m ≤ (2 - p) / (1 - p)^2 * (n + m)`. -/
theorem offDiagCutExp_le {p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1) (n m : ℕ) :
    offDiagCutExp p n m ≤ (2 - p) / (1 - p) ^ 2 * ((n : ℝ) + m) := by
  have h1p : 0 < 1 - p := sub_pos.mpr hp₁
  refine offDiag_rec_bound (L := 1 + 1 / (1 - p)) hp₀.le hp₁ (by positivity)
    (by exact (show 1 + 1 / (1 - p) = ((2 - p) / (1 - p) ^ 2) * (1 - p) by
          field_simp [h1p.ne']; ring).le)
    (offDiagCutExp p) (fun a b h0 ↦ by rw [offDiagCutExp, ite_eq_left_iff.mpr fun h ↦ absurd h0 h])
    (fun a b ha hb ↦ ?_) n m
  rw [mul_comm, offDiagCutExp, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega),
    div_mul_cancel₀ _ (ne_of_gt (sub_pos.mpr (pow_lt_one₀ hp₀.le hp₁ (by omega))))]
  have ha1 := pow_le_one₀ h1p.le (by linarith : 1 - p ≤ 1) (n := a)
  have hb1 := pow_le_one₀ h1p.le (by linarith : 1 - p ≤ 1) (n := b)
  have hprob : (1 - p) ^ a + (1 - p) ^ b - (1 - p) ^ (a + b) ≤ 1 := by
    rw [pow_add]; nlinarith [pow_nonneg h1p.le a, pow_nonneg h1p.le b]
  have h2 : (2 : ℝ) ≤ (a : ℝ) + b := by exact_mod_cast (by omega : 2 ≤ a + b)
  have hbase : ((1 - p) ^ a + (1 - p) ^ b - (1 - p) ^ (a + b)) * ((a : ℝ) + b - 1) ≤
      (a : ℝ) + b := by
    linarith [mul_le_mul_of_nonneg_right hprob (by linarith : 0 ≤ (a : ℝ) + b - 1)]
  linarith [offDiag_run_sum_le (n := a) (m := b) hp₀.le hp₁,
    show (1 + 1 / (1 - p)) * ((a : ℝ) + b) = ((a : ℝ) + b) + ((a : ℝ) + b) / (1 - p) by ring]

end CutRecurrences

end Papers.arxiv_2310_18446
