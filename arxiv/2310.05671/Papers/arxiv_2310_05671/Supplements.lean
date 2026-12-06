module

/- Source paper attribution (adapted work):
Authors/Creators: S. R. Mane.
Title: Convexity and monotonicity of the probability mass function of the Poisson distribution of
order k.
Source: arXiv:2310.05671 (staged preprint dated 2023-10-09), https://arxiv.org/abs/2310.05671.
Copyright: Copyright © 2023 S. R. Mane (retained under CC BY 4.0).
License: Creative Commons Attribution 4.0 International (CC BY 4.0),
https://creativecommons.org/licenses/by/4.0/ (legalcode:
https://creativecommons.org/licenses/by/4.0/legalcode); provided without warranties (Section 5).
Modifications: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: No endorsement by the original author is implied. -/

public import TauCeti.Analysis.CompletelyMonotone.Basic
public import Papers.arxiv_2310_05671.SecondBlock

import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Completely Monotonic Functions (Definition 3.2) and Large-$k$ Table 1 Bounds

Formalizes Feller's definition of completely monotonic functions (`Definition 3.2`,
`CC23_8.tex:530-536`) via `TauCeti.IsCompletelyMonotoneOnIoi` together with the exponential
examples (`CC23_8.tex:543-545`), and proves the remaining rational brackets in Table 1
(`CC23_8.tex:942-947`) for `k ∈ {100, 1000, 10000, 20000, 30000, 40000}` for S. R. Mane's preprint
*Convexity and monotonicity of the probability mass function of the Poisson distribution of order
$k$* (`CC23_8.tex`, `arXiv:2310.05671`, dated 2023-10-09).

## Main declarations

- **Completely monotonic functions (Definition 3.2)**:
  `Papers.arxiv_2310_05671.IsCompletelyMonotonic`,
  `Papers.arxiv_2310_05671.isCompletelyMonotonic_iff`,
  `Papers.arxiv_2310_05671.isCompletelyMonotonic_nonneg`,
  `Papers.arxiv_2310_05671.isCompletelyMonotonic_exp_neg`,
  `Papers.arxiv_2310_05671.exp_neg_one_ne_exp_neg_two`,
  `Papers.arxiv_2310_05671.iteratedDeriv_exp_pos`,
  `Papers.arxiv_2310_05671.not_isCompletelyMonotonic_exp`.
- **Large-$k$ Table 1 rational brackets (`k ∈ {100, 1000, 10000, 20000, 30000, 40000}`)**:
  `Papers.arxiv_2310_05671.poissonOrderAdjRoot_table_bounds_large`.

## Source correspondence (`CC23_8.tex`, `arXiv:2310.05671`)

- Definition 3.2 (`CC23_8.tex:530-536`) and Notes 2–3 (`CC23_8.tex:543-545`):
  `Papers.arxiv_2310_05671.IsCompletelyMonotonic` through
  `Papers.arxiv_2310_05671.not_isCompletelyMonotonic_exp`.
- Table 1, rows `k ∈ {100, 1000, 10000, 20000, 30000, 40000}` (`CC23_8.tex:942-947`):
  `Papers.arxiv_2310_05671.poissonOrderAdjRoot_table_bounds_large`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped BigOperators ContDiff Nat

namespace Papers.arxiv_2310_05671

/-! ### Feller's completely monotonic functions (Definition 3.2) -/

/-- Feller's definition of a completely monotonic function on `(0, ∞)` (Definition 3.2,
`CC23_8.tex:530-536`): `f` is smooth (`C^∞`) on `(0, ∞)` and satisfies
`(-1) ^ n * f^{(n)}(x) ≥ 0` for all `n : ℕ` and all `x > 0`, realized via
`TauCeti.IsCompletelyMonotoneOnIoi`. In particular (`n = 0`), `f` maps `(0, ∞)` into
`[0, ∞)`. -/
abbrev IsCompletelyMonotonic (f : ℝ → ℝ) : Prop :=
  TauCeti.IsCompletelyMonotoneOnIoi f

/-- Definitional unfolding of `Papers.arxiv_2310_05671.IsCompletelyMonotonic`. -/
lemma isCompletelyMonotonic_iff (f : ℝ → ℝ) :
    IsCompletelyMonotonic f ↔
      ContDiffOn ℝ ∞ f (Set.Ioi 0) ∧
        ∀ (n : ℕ) (x : ℝ), 0 < x → 0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n f x :=
  Iff.rfl

/-- Any completely monotonic function maps `(0, ∞)` into `[0, ∞)` (the `n = 0` case). -/
theorem isCompletelyMonotonic_nonneg {f : ℝ → ℝ} (hf : IsCompletelyMonotonic f) {x : ℝ}
    (hx : 0 < x) : 0 ≤ f x :=
  hf.nonneg hx

/-- The negative exponential `x ↦ exp (-x)` is completely monotonic on `(0, ∞)`
(`CC23_8.tex:543`). -/
theorem isCompletelyMonotonic_exp_neg :
    IsCompletelyMonotonic (fun x : ℝ ↦ Real.exp (-x)) := by
  have h : TauCeti.IsCompletelyMonotone (fun t : ℝ ↦ Real.exp (-1 * t)) :=
    TauCeti.isCompletelyMonotone_exp_neg_mul zero_le_one
  simpa only [neg_mul, one_mul] using h.isCompletelyMonotoneOnIoi

/-- Non-constancy witness for `x ↦ exp (-x)` on `(0, ∞)`. -/
theorem exp_neg_one_ne_exp_neg_two : Real.exp (-1) ≠ Real.exp (-2) :=
  Real.exp_injective.ne (by norm_num)

/-- Every iterated derivative of `Real.exp` is strictly positive on `(0, ∞)`
(`CC23_8.tex:545`). -/
theorem iteratedDeriv_exp_pos (n : ℕ) {x : ℝ} (_hx : 0 < x) :
    0 < iteratedDeriv n Real.exp x := by
  have hfun : Real.exp = fun y : ℝ ↦ Real.exp ((1 : ℝ) * y) := by ext y; simp
  rw [hfun, iteratedDeriv_exp_const_mul]
  positivity

/-- `Real.exp` is not completely monotonic on `(0, ∞)` (`CC23_8.tex:545`), despite having
strictly positive derivatives of all orders. -/
theorem not_isCompletelyMonotonic_exp : ¬ IsCompletelyMonotonic Real.exp := by
  intro h
  have h1 := h.2 1 1 (by norm_num : (0 : ℝ) < 1)
  have hpos := iteratedDeriv_exp_pos 1 (by norm_num : (0 : ℝ) < 1)
  linarith

/-! ### Table 1 rational brackets for `k ∈ {100, 1000, 10000, 20000, 30000, 40000}` -/

private def adjPartialSum (k M : ℕ) (x : ℝ) : ℝ :=
  (-1 / 2 : ℝ) +
    ∑ m ∈ Finset.Icc 1 M,
      ((∏ i ∈ Finset.range m, ((k - i : ℕ) : ℝ)) / ((m ! : ℝ) * ((m + 2)! : ℝ))) * x ^ m

private lemma choose_eq_prod_range_div_factorial (k m : ℕ) :
    (k.choose m : ℝ) = (∏ i ∈ Finset.range m, ((k - i : ℕ) : ℝ)) / (m ! : ℝ) := by
  have hdesc : k.descFactorial m = ∏ i ∈ Finset.range m, (k - i) :=
    Nat.descFactorial_eq_prod_range k m
  have hmul : k.descFactorial m = m ! * k.choose m :=
    Nat.descFactorial_eq_factorial_mul_choose k m
  have hcast :
      ((∏ i ∈ Finset.range m, (k - i) : ℕ) : ℝ) = (m ! : ℝ) * (k.choose m : ℝ) := by
    exact_mod_cast hdesc.symm.trans hmul
  rw [Nat.cast_prod] at hcast
  rw [hcast, mul_div_cancel_left₀ _ (by positivity)]

private lemma eval_poissonOrderAdjPoly_eq_sum_Icc' (k : ℕ) (x : ℝ) :
    (poissonOrderAdjPoly k).eval x =
      (-1 / 2 : ℝ) +
        ∑ m ∈ Finset.Icc 1 k, ((k.choose m : ℝ) / ((m + 2)! : ℝ)) * x ^ m := by
  rw [poissonOrderAdjPoly_def, Polynomial.eval_finsetSum,
    Finset.sum_range_eq_add_Ico _ (Nat.succ_pos k)]
  simp only [↓reduceIte, Polynomial.eval_C, show Finset.Ico 1 (k + 1) = Finset.Icc 1 k from rfl]
  congr 1; refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hm0 : m ≠ 0 := by have := (Finset.mem_Icc.mp hm).1; omega
  simp [hm0]

private lemma adjPartialSum_le_eval {k M : ℕ} (hMk : M ≤ k) {x : ℝ} (hx : 0 ≤ x) :
    adjPartialSum k M x ≤ (poissonOrderAdjPoly k).eval x := by
  rw [eval_poissonOrderAdjPoly_eq_sum_Icc', adjPartialSum]
  have hsplit : Finset.Icc 1 k = Finset.Icc 1 M ∪ Finset.Ioc M k := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
  have hdisj : Disjoint (Finset.Icc 1 M) (Finset.Ioc M k) := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    simp only [Finset.mem_Icc, Finset.mem_Ioc] at hm1 hm2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hpart :
      ∑ m ∈ Finset.Icc 1 M,
          ((∏ i ∈ Finset.range m, ((k - i : ℕ) : ℝ)) /
              ((m ! : ℝ) * ((m + 2)! : ℝ))) * x ^ m =
        ∑ m ∈ Finset.Icc 1 M, ((k.choose m : ℝ) / ((m + 2)! : ℝ)) * x ^ m := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [choose_eq_prod_range_div_factorial, div_div]
  have htail :
      0 ≤ ∑ m ∈ Finset.Ioc M k, ((k.choose m : ℝ) / ((m + 2)! : ℝ)) * x ^ m :=
    Finset.sum_nonneg fun m _ ↦ by positivity
  linarith

private lemma pow_div_factorial_prod_le_ten (m : ℕ) :
    (3 : ℝ) ^ (11 + m) / (((11 + m)! : ℝ) * ((13 + m)! : ℝ)) ≤
      ((3 : ℝ) ^ 11 / ((11! : ℝ) * (13! : ℝ))) * (1 / 2 : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show 11 + (m + 1) = (11 + m) + 1 by omega,
      show 13 + (m + 1) = (13 + m) + 1 by omega,
      pow_succ _ (11 + m), pow_succ _ m,
      Nat.factorial_succ (11 + m), Nat.factorial_succ (13 + m),
      Nat.cast_mul, Nat.cast_mul]
    have hstep :
        (3 : ℝ) / (((11 + m + 1 : ℕ) : ℝ) * ((13 + m + 1 : ℕ) : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      have h1 : (12 : ℝ) ≤ ((11 + m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 12 ≤ 11 + m + 1)
      have h2 : (14 : ℝ) ≤ ((13 + m + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 14 ≤ 13 + m + 1)
      nlinarith
    have hsplit :
        (3 : ℝ) ^ (11 + m) * 3 /
            ((((11 + m + 1 : ℕ) : ℝ) * ((11 + m)! : ℝ)) *
              (((13 + m + 1 : ℕ) : ℝ) * ((13 + m)! : ℝ))) =
          ((3 : ℝ) ^ (11 + m) / (((11 + m)! : ℝ) * ((13 + m)! : ℝ))) *
            ((3 : ℝ) / (((11 + m + 1 : ℕ) : ℝ) * ((13 + m + 1 : ℕ) : ℝ))) := by
      ring
    rw [hsplit]
    calc
      ((3 : ℝ) ^ (11 + m) / (((11 + m)! : ℝ) * ((13 + m)! : ℝ))) *
            ((3 : ℝ) / (((11 + m + 1 : ℕ) : ℝ) * ((13 + m + 1 : ℕ) : ℝ)))
          ≤ (((3 : ℝ) ^ 11 / ((11! : ℝ) * (13! : ℝ))) * (1 / 2 : ℝ) ^ m) *
              (1 / 2 : ℝ) := by
        gcongr
      _ = ((3 : ℝ) ^ 11 / ((11! : ℝ) * (13! : ℝ))) * ((1 / 2 : ℝ) ^ m * (1 / 2 : ℝ)) := by
        ring

private lemma sum_half_pow_eq (N : ℕ) :
    ∑ t ∈ Finset.range N, (1 / 2 : ℝ) ^ t = 2 - 2 * (1 / 2 : ℝ) ^ N := by
  induction N with
  | zero => norm_num
  | succ k hk =>
    rw [Finset.sum_range_succ, hk, pow_succ]
    ring

private lemma sum_half_pow_le_two (N : ℕ) :
    ∑ t ∈ Finset.range N, (1 / 2 : ℝ) ^ t ≤ 2 := by
  rw [sum_half_pow_eq]
  linarith [show (0 : ℝ) ≤ (1 / 2 : ℝ) ^ N by positivity]

private lemma prod_sub_range_le_pow (k m : ℕ) :
    ∏ i ∈ Finset.range m, ((k - i : ℕ) : ℝ) ≤ (k : ℝ) ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, pow_succ]
    exact mul_le_mul ih (by exact_mod_cast Nat.sub_le k m) (Nat.cast_nonneg _) (by positivity)

private lemma eval_le_adjPartialSum_add_tail {k : ℕ} (hk : 10 ≤ k) {x : ℝ} (hx0 : 0 ≤ x)
    (hkx : (k : ℝ) * x ≤ 3) :
    (poissonOrderAdjPoly k).eval x ≤
      adjPartialSum k 10 x + 2 * ((3 : ℝ) ^ 11 / ((11! : ℝ) * (13! : ℝ))) := by
  rw [eval_poissonOrderAdjPoly_eq_sum_Icc', adjPartialSum]
  have hsplit : Finset.Icc 1 k = Finset.Icc 1 10 ∪ Finset.Icc 11 k := by
    ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 10) (Finset.Icc 11 k) := by
    rw [Finset.disjoint_left]; intro m hm1 hm2
    simp only [Finset.mem_Icc] at hm1 hm2; omega
  rw [hsplit, Finset.sum_union hdisj]
  have hpart :
      ∑ m ∈ Finset.Icc 1 10, ((k.choose m : ℝ) / ((m + 2)! : ℝ)) * x ^ m =
        ∑ m ∈ Finset.Icc 1 10,
          ((∏ i ∈ Finset.range m, ((k - i : ℕ) : ℝ)) / ((m ! : ℝ) * ((m + 2)! : ℝ))) *
            x ^ m := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [choose_eq_prod_range_div_factorial, div_div]
  have hterm :
      ∀ m ∈ Finset.Icc 11 k,
        ((k.choose m : ℝ) / ((m + 2)! : ℝ)) * x ^ m ≤
          (3 : ℝ) ^ m / ((m ! : ℝ) * ((m + 2)! : ℝ)) := by
    intro m _
    have hchoose : (k.choose m : ℝ) ≤ (k : ℝ) ^ m / (m ! : ℝ) := by
      rw [choose_eq_prod_range_div_factorial]
      exact div_le_div_of_nonneg_right (prod_sub_range_le_pow k m) (Nat.cast_nonneg _)
    calc
      ((k.choose m : ℝ) / ((m + 2)! : ℝ)) * x ^ m
          ≤ (((k : ℝ) ^ m / (m ! : ℝ)) / ((m + 2)! : ℝ)) * x ^ m := by gcongr
      _ = ((k : ℝ) * x) ^ m / ((m ! : ℝ) * ((m + 2)! : ℝ)) := by rw [mul_pow]; ring
      _ ≤ (3 : ℝ) ^ m / ((m ! : ℝ) * ((m + 2)! : ℝ)) := by gcongr
  have htail1 :
      ∑ m ∈ Finset.Icc 11 k, ((k.choose m : ℝ) / ((m + 2)! : ℝ)) * x ^ m ≤
        ∑ m ∈ Finset.Icc 11 k, (3 : ℝ) ^ m / ((m ! : ℝ) * ((m + 2)! : ℝ)) :=
    Finset.sum_le_sum hterm
  have hbij :
      ∑ m ∈ Finset.Icc 11 k, (3 : ℝ) ^ m / ((m ! : ℝ) * ((m + 2)! : ℝ)) =
        ∑ t ∈ Finset.range (k - 10),
          (3 : ℝ) ^ (11 + t) / (((11 + t)! : ℝ) * ((13 + t)! : ℝ)) := by
    refine Finset.sum_bij (fun m _ ↦ m - 11)
      (fun m hm ↦ Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hm; omega))
      (fun a ha b hb hab ↦ by
        have ha' := Finset.mem_Icc.mp ha; have hb' := Finset.mem_Icc.mp hb; omega)
      (fun t ht ↦ ⟨11 + t, Finset.mem_Icc.mpr (by have := Finset.mem_range.mp ht; omega),
        by omega⟩)
      (fun m hm ↦ by
        have hm' := Finset.mem_Icc.mp hm
        rw [show 11 + (m - 11) = m by omega, show 13 + (m - 11) = m + 2 by omega])
  have htail2 :
      ∑ t ∈ Finset.range (k - 10),
          (3 : ℝ) ^ (11 + t) / (((11 + t)! : ℝ) * ((13 + t)! : ℝ)) ≤
        2 * ((3 : ℝ) ^ 11 / ((11! : ℝ) * (13! : ℝ))) := by
    calc
      ∑ t ∈ Finset.range (k - 10),
          (3 : ℝ) ^ (11 + t) / (((11 + t)! : ℝ) * ((13 + t)! : ℝ))
          ≤ ∑ t ∈ Finset.range (k - 10),
              ((3 : ℝ) ^ 11 / ((11! : ℝ) * (13! : ℝ))) * (1 / 2 : ℝ) ^ t :=
        Finset.sum_le_sum fun t _ ↦ pow_div_factorial_prod_le_ten t
      _ = ((3 : ℝ) ^ 11 / ((11! : ℝ) * (13! : ℝ))) *
            ∑ t ∈ Finset.range (k - 10), (1 / 2 : ℝ) ^ t := by rw [← Finset.mul_sum]
      _ ≤ ((3 : ℝ) ^ 11 / ((11! : ℝ) * (13! : ℝ))) * 2 := by
        gcongr; exact sum_half_pow_le_two (k - 10)
      _ = 2 * ((3 : ℝ) ^ 11 / ((11! : ℝ) * (13! : ℝ))) := by ring
  linarith [hpart, htail1, hbij, htail2]

private lemma large_table_row_bounds {k : ℕ} (hk : 10 ≤ k) {lo hi : ℝ} (hlo0 : 0 ≤ lo)
    (hhi0 : 0 ≤ hi) (hlo_mul : (k : ℝ) * lo ≤ 3)
    (hlo_eval :
      adjPartialSum k 10 lo + 2 * ((3 : ℝ) ^ 11 / ((11! : ℝ) * (13! : ℝ))) < 0)
    (hhi_eval : 0 < adjPartialSum k 10 hi) :
    lo < poissonOrderAdjRoot k (by omega) ∧ poissonOrderAdjRoot k (by omega) < hi := by
  have hk1 : 1 ≤ k := by omega
  have hmono := strictMonoOn_eval_poissonOrderAdjPoly hk1
  have hroot := poissonOrderAdjRoot_adjPoly_eq_zero hk1
  have hr_pos := poissonOrderAdjRoot_pos hk1
  have hlo_lt : (poissonOrderAdjPoly k).eval lo < 0 :=
    (eval_le_adjPartialSum_add_tail hk hlo0 hlo_mul).trans_lt hlo_eval
  have hhi_gt : 0 < (poissonOrderAdjPoly k).eval hi :=
    hhi_eval.trans_le (adjPartialSum_le_eval hk hhi0)
  exact ⟨(hmono.lt_iff_lt hlo0 hr_pos.le).mp (hlo_lt.trans_eq hroot.symm),
    (hmono.lt_iff_lt hr_pos.le hhi0).mp (hroot.trans_lt hhi_gt)⟩

/-- Table 1 rational brackets for `λ_{k+1,k+2}` at `k ∈ {100, 1000, 10000, 20000, 30000, 40000}`
(`CC23_8.tex:942-947`). -/
theorem poissonOrderAdjRoot_table_bounds_large :
    ((0.022632528 : ℝ) < poissonOrderAdjRoot 100 (by omega) ∧
        poissonOrderAdjRoot 100 (by omega) < 0.022632529) ∧
      ((0.002258052 : ℝ) < poissonOrderAdjRoot 1000 (by omega) ∧
        poissonOrderAdjRoot 1000 (by omega) < 0.002258053) ∧
      ((0.000225753 : ℝ) < poissonOrderAdjRoot 10000 (by omega) ∧
        poissonOrderAdjRoot 10000 (by omega) < 0.000225754) ∧
      ((0.000112875 : ℝ) < poissonOrderAdjRoot 20000 (by omega) ∧
        poissonOrderAdjRoot 20000 (by omega) < 0.000112876) ∧
      ((0.0000752498 : ℝ) < poissonOrderAdjRoot 30000 (by omega) ∧
        poissonOrderAdjRoot 30000 (by omega) < 0.0000752499) ∧
      ((0.0000564372 : ℝ) < poissonOrderAdjRoot 40000 (by omega) ∧
        poissonOrderAdjRoot 40000 (by omega) < 0.0000564373) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact large_table_row_bounds (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [adjPartialSum]; norm_num [Finset.sum_Icc_succ_top, Finset.prod_range_succ,
        Nat.factorial])
      (by simp only [adjPartialSum]; norm_num [Finset.sum_Icc_succ_top, Finset.prod_range_succ,
        Nat.factorial])
  · exact large_table_row_bounds (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [adjPartialSum]; norm_num [Finset.sum_Icc_succ_top, Finset.prod_range_succ,
        Nat.factorial])
      (by simp only [adjPartialSum]; norm_num [Finset.sum_Icc_succ_top, Finset.prod_range_succ,
        Nat.factorial])
  · exact large_table_row_bounds (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [adjPartialSum]; norm_num [Finset.sum_Icc_succ_top, Finset.prod_range_succ,
        Nat.factorial])
      (by simp only [adjPartialSum]; norm_num [Finset.sum_Icc_succ_top, Finset.prod_range_succ,
        Nat.factorial])
  · exact large_table_row_bounds (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [adjPartialSum]; norm_num [Finset.sum_Icc_succ_top, Finset.prod_range_succ,
        Nat.factorial])
      (by simp only [adjPartialSum]; norm_num [Finset.sum_Icc_succ_top, Finset.prod_range_succ,
        Nat.factorial])
  · exact large_table_row_bounds (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [adjPartialSum]; norm_num [Finset.sum_Icc_succ_top, Finset.prod_range_succ,
        Nat.factorial])
      (by simp only [adjPartialSum]; norm_num [Finset.sum_Icc_succ_top, Finset.prod_range_succ,
        Nat.factorial])
  · exact large_table_row_bounds (by omega) (by norm_num) (by norm_num) (by norm_num)
      (by simp only [adjPartialSum]; norm_num [Finset.sum_Icc_succ_top, Finset.prod_range_succ,
        Nat.factorial])
      (by simp only [adjPartialSum]; norm_num [Finset.sum_Icc_succ_top, Finset.prod_range_succ,
        Nat.factorial])

end Papers.arxiv_2310_05671
