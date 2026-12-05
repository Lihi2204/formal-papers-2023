module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Binlong Li, Nika Salia, Casey
   Tompkins, "A note on universal graphs for spanning trees", arXiv:2311.01488,
   https://arxiv.org/abs/2311.01488. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2311_01488.StarForestColoring

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Main Theorem: Lower Bound $n \log n - O(n) \le \mathrm{s}^*(n)$

This module completes the proof of Theorem 1 of Győri, Li, Salia, and Tompkins,
*A note on universal graphs for spanning trees* (`arXiv:2311.01488`).

Following the analytic chain at the end of Section 2, we prove:

1. For every `n : ℕ`,
   $$\sum_{k=1}^{\lfloor n/2 \rfloor} \left(\frac{n}{k} - 2\right)
     \le \sum_{k=1}^{\lfloor n/2 \rfloor} \left(\left\lfloor \frac{n}{k} \right\rfloor - 1\right),$$
   with strict inequality for `2 ≤ n` (`sum_div_sub_two_lt_sum_natDiv_sub_one`).
2. For every `n ≥ 2`,
   $$\int_{1}^{\lfloor n/2 \rfloor} \left(\frac{n}{x} - 2\right)\,dx
     \le \sum_{k=1}^{\lfloor n/2 \rfloor} \left(\frac{n}{k} - 2\right),$$
   with strict inequality for `3 ≤ n` (`integral_div_sub_two_le_sum`,
   `integral_div_sub_two_lt_sum`), and evaluate the integral explicitly as
   $n \log \lfloor n/2 \rfloor - 2(\lfloor n/2 \rfloor - 1)$ (`integral_div_sub_two_eq`).
3. Combining this with the combinatorial red-edge lower bound from `StarForestColoring.lean`,
   we obtain for every positive integer $n \ge 1$:
   $$n \log n - (1 + \log 3)\,n \le \mathrm{s}^*(n) \le \mathrm{s}(n)$$
   (`treeUniversalEdgeMin_ge_mul_log_sub_explicit`), together with the linear-constant form
   (`treeUniversalEdgeMin_ge_mul_log_sub_linear`), the `Asymptotics.IsBigO` form
   (`treeUniversalEdgeMin_ge_mul_log_sub_isBigO`), and the corresponding lower bounds for
   $\mathrm{s}(n)$.

## Main declarations

- `Papers.arxiv_2311_01488.sum_div_sub_two_le_sum_natDiv_sub_one`
- `Papers.arxiv_2311_01488.sum_div_sub_two_lt_sum_natDiv_sub_one`
- `Papers.arxiv_2311_01488.integral_div_sub_two_le_sum`
- `Papers.arxiv_2311_01488.integral_div_sub_two_lt_sum`
- `Papers.arxiv_2311_01488.integral_div_sub_two_eq`
- `Papers.arxiv_2311_01488.treeUniversalEdgeMin_ge_mul_log_sub_explicit`
- `Papers.arxiv_2311_01488.treeUniversalEdgeMin_ge_mul_log_sub_linear`
- `Papers.arxiv_2311_01488.treeUniversalEdgeMin_ge_mul_log_sub_isBigO`
- `Papers.arxiv_2311_01488.spanningTreeUniversalEdgeMin_ge_mul_log_sub_explicit`
- `Papers.arxiv_2311_01488.spanningTreeUniversalEdgeMin_ge_mul_log_sub_linear`
- `Papers.arxiv_2311_01488.spanningTreeUniversalEdgeMin_ge_mul_log_sub_isBigO`

## Source correspondence

- `main.tex` (`\label{main}`, lines 129–132; Section 2,
  lines 152–158): analytic comparison and Theorem 1 (`arXiv:2311.01488`).

## Formalization Notes

None.
-/

namespace Papers.arxiv_2311_01488

open Asymptotics Filter MeasureTheory

private lemma div_sub_two_lt_natDiv_sub_one {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ n / 2) :
    (n : ℝ) / k - 2 < ((n / k - 1 : ℕ) : ℝ) := by
  have h2k : 2 * k ≤ n := by omega
  have hdiv : 2 ≤ n / k := (Nat.le_div_iff_mul_le (by omega)).mpr (by omega)
  have hlt_nat : n < k * (n / k + 1) := Nat.lt_mul_div_succ n (by omega)
  have hlt_real : (n : ℝ) < (k : ℝ) * ((n / k : ℕ) + 1) := by exact_mod_cast hlt_nat
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hdiv_lt : (n : ℝ) / k < (n / k : ℕ) + 1 := by
    rw [div_lt_iff₀ hk_pos]
    linarith
  have hcast : ((n / k - 1 : ℕ) : ℝ) = (n / k : ℕ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  linarith

private lemma antitoneOn_div_sub_two {n : ℕ} {a b : ℝ} (ha : 0 < a) :
    AntitoneOn (fun x : ℝ ↦ (n : ℝ) / x - 2) (Set.Icc a b) := by
  intro x hx y hy hxy
  have hx_pos : 0 < x := lt_of_lt_of_le ha hx.1
  have hdiv : (n : ℝ) / y ≤ (n : ℝ) / x :=
    div_le_div_of_nonneg_left (Nat.cast_nonneg n) hx_pos hxy
  linarith

private lemma intervalIntegrable_div_sub_two (n : ℕ) {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun x : ℝ ↦ (n : ℝ) / x - 2) volume a b := by
  have hne : ∀ x ∈ Set.uIcc a b, x ≠ 0 := by
    intro x hx
    rw [Set.uIcc_of_le hab] at hx
    linarith [hx.1]
  have hint_inv : IntervalIntegrable (fun x : ℝ ↦ (n : ℝ) * x⁻¹) volume a b :=
    (intervalIntegral.intervalIntegrable_inv hne continuousOn_id).const_mul (n : ℝ)
  have hrew : (fun x : ℝ ↦ (n : ℝ) / x - 2) = fun x : ℝ ↦ (n : ℝ) * x⁻¹ - 2 := by
    ext x
    rw [div_eq_mul_inv]
  rw [hrew]
  exact hint_inv.sub intervalIntegrable_const

public section

/-- Floor lower bound on the red-edge sum:
$\sum_{k=1}^{\lfloor n/2 \rfloor} (n/k - 2) \le \sum_{k=1}^{\lfloor n/2 \rfloor}
(\lfloor n/k \rfloor - 1)$. -/
theorem sum_div_sub_two_le_sum_natDiv_sub_one (n : ℕ) :
    ∑ k ∈ Finset.Icc 1 (n / 2), ((n : ℝ) / k - 2) ≤
      ((∑ k ∈ Finset.Icc 1 (n / 2), (n / k - 1) : ℕ) : ℝ) := by
  push_cast
  refine Finset.sum_le_sum fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  exact (div_sub_two_lt_natDiv_sub_one hk.1 hk.2).le

/-- Strict floor lower bound for `2 ≤ n`:
$\sum_{k=1}^{\lfloor n/2 \rfloor} (n/k - 2) < \sum_{k=1}^{\lfloor n/2 \rfloor}
(\lfloor n/k \rfloor - 1)$. -/
theorem sum_div_sub_two_lt_sum_natDiv_sub_one {n : ℕ} (hn : 2 ≤ n) :
    ∑ k ∈ Finset.Icc 1 (n / 2), ((n : ℝ) / k - 2) <
      ((∑ k ∈ Finset.Icc 1 (n / 2), (n / k - 1) : ℕ) : ℝ) := by
  push_cast
  have hne : (Finset.Icc 1 (n / 2)).Nonempty :=
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩⟩
  refine Finset.sum_lt_sum_of_nonempty hne fun k hk ↦ ?_
  rw [Finset.mem_Icc] at hk
  exact div_sub_two_lt_natDiv_sub_one hk.1 hk.2

/-- Explicit evaluation of the comparison integral for `1 ≤ m`:
$\int_{1}^{m} (n/x - 2)\,dx = n \log m - 2 (m - 1)$. -/
theorem integral_div_sub_two_eq (n : ℕ) {m : ℕ} (hm : 1 ≤ m) :
    ∫ x in (1 : ℝ)..(m : ℝ), ((n : ℝ) / x - 2) =
      (n : ℝ) * Real.log m - 2 * ((m : ℝ) - 1) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
  have hm_ge : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hne : ∀ x ∈ Set.uIcc (1 : ℝ) (m : ℝ), x ≠ 0 := by
    intro x hx
    rw [Set.uIcc_of_le hm_ge] at hx
    linarith [hx.1]
  have hint_inv : IntervalIntegrable (fun x : ℝ ↦ (n : ℝ) * x⁻¹) volume 1 (m : ℝ) :=
    (intervalIntegral.intervalIntegrable_inv hne continuousOn_id).const_mul (n : ℝ)
  have hint_const : IntervalIntegrable (fun _ : ℝ ↦ (2 : ℝ)) volume 1 (m : ℝ) :=
    intervalIntegrable_const
  have hrew : (fun x : ℝ ↦ (n : ℝ) / x - 2) = fun x : ℝ ↦ (n : ℝ) * x⁻¹ - 2 := by
    ext x
    rw [div_eq_mul_inv]
  rw [hrew, intervalIntegral.integral_sub hint_inv hint_const,
    intervalIntegral.integral_const_mul, integral_inv_of_pos zero_lt_one hm_pos,
    div_one, intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Sum-integral comparison for `2 ≤ n`:
$\int_{1}^{\lfloor n/2 \rfloor} (n/x - 2)\,dx \le \sum_{k=1}^{\lfloor n/2 \rfloor} (n/k - 2)$. -/
theorem integral_div_sub_two_le_sum {n : ℕ} (hn : 2 ≤ n) :
    ∫ x in (1 : ℝ)..((n / 2 : ℕ) : ℝ), ((n : ℝ) / x - 2) ≤
      ∑ k ∈ Finset.Icc 1 (n / 2), ((n : ℝ) / k - 2) := by
  set m := n / 2
  have hm : 1 ≤ m := by omega
  have hanti : AntitoneOn (fun x : ℝ ↦ (n : ℝ) / x - 2) (Set.Icc ((1 : ℕ) : ℝ) (m : ℝ)) := by
    simpa only [Nat.cast_one] using antitoneOn_div_sub_two (n := n) (b := (m : ℝ)) zero_lt_one
  have hint :
      ∫ x in (1 : ℝ)..(m : ℝ), ((n : ℝ) / x - 2) ≤
        ∑ k ∈ Finset.Ico 1 m, ((n : ℝ) / k - 2) := by
    simpa only [Nat.cast_one] using hanti.integral_le_sum_Ico hm
  have hlast_nonneg : 0 ≤ (n : ℝ) / m - 2 := by
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have h2m : (2 : ℝ) * m ≤ n := by exact_mod_cast (show 2 * m ≤ n by omega)
    rw [sub_nonneg, le_div_iff₀ hm_pos]
    linarith
  have hsum_split :
      ∑ k ∈ Finset.Icc 1 m, ((n : ℝ) / k - 2) =
        (∑ k ∈ Finset.Ico 1 m, ((n : ℝ) / k - 2)) + ((n : ℝ) / m - 2) := by
    rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one, Finset.sum_Ico_succ_top hm]
  linarith

/-- Strict sum-integral comparison for `3 ≤ n`:
$\int_{1}^{\lfloor n/2 \rfloor} (n/x - 2)\,dx < \sum_{k=1}^{\lfloor n/2 \rfloor} (n/k - 2)$. -/
theorem integral_div_sub_two_lt_sum {n : ℕ} (hn : 3 ≤ n) :
    ∫ x in (1 : ℝ)..((n / 2 : ℕ) : ℝ), ((n : ℝ) / x - 2) <
      ∑ k ∈ Finset.Icc 1 (n / 2), ((n : ℝ) / k - 2) := by
  set m := n / 2 with hm_def
  by_cases hm1 : m = 1
  · have hn3 : n = 3 := by omega
    rw [hm1, hn3]
    simp only [Nat.cast_one, Nat.cast_ofNat, intervalIntegral.integral_same, Finset.Icc_self,
      Finset.sum_singleton, div_one]
    norm_num
  · have hm2 : 2 ≤ m := by omega
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
    have h12 : ∫ x in (1 : ℝ)..(2 : ℝ), ((n : ℝ) / x - 2) < (n : ℝ) / (1 : ℕ) - 2 := by
      have heq := integral_div_sub_two_eq n (m := 2) (by omega)
      simp only [Nat.cast_ofNat, Nat.cast_one, div_one] at heq ⊢
      have hlog2 : Real.log 2 < 1 := by
        have h := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)
        linarith
      have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
      have hmul : (n : ℝ) * Real.log 2 < (n : ℝ) * 1 := mul_lt_mul_of_pos_left hlog2 hn_pos
      linarith
    have h2m : ∫ x in (2 : ℝ)..(m : ℝ), ((n : ℝ) / x - 2) ≤
        ∑ k ∈ Finset.Ico 2 m, ((n : ℝ) / k - 2) := by
      have hanti : AntitoneOn (fun x : ℝ ↦ (n : ℝ) / x - 2) (Set.Icc ((2 : ℕ) : ℝ) (m : ℝ)) := by
        simpa only [Nat.cast_ofNat] using
          antitoneOn_div_sub_two (n := n) (a := 2) (b := (m : ℝ)) (by norm_num)
      simpa only [Nat.cast_ofNat] using hanti.integral_le_sum_Ico hm2
    have hint12 : IntervalIntegrable (fun x : ℝ ↦ (n : ℝ) / x - 2) volume 1 2 :=
      intervalIntegrable_div_sub_two n zero_lt_one (by norm_num)
    have hint2m : IntervalIntegrable (fun x : ℝ ↦ (n : ℝ) / x - 2) volume 2 (m : ℝ) :=
      intervalIntegrable_div_sub_two n (by norm_num) (by exact_mod_cast hm2)
    have hadd :
        ∫ x in (1 : ℝ)..(m : ℝ), ((n : ℝ) / x - 2) =
          (∫ x in (1 : ℝ)..(2 : ℝ), ((n : ℝ) / x - 2)) +
            ∫ x in (2 : ℝ)..(m : ℝ), ((n : ℝ) / x - 2) :=
      (intervalIntegral.integral_add_adjacent_intervals hint12 hint2m).symm
    have hlast_nonneg : 0 ≤ (n : ℝ) / m - 2 := by
      have h2m_le : (2 : ℝ) * m ≤ n := by exact_mod_cast (show 2 * m ≤ n by omega)
      rw [sub_nonneg, le_div_iff₀ hm_pos]
      linarith
    have hsum_split :
        ∑ k ∈ Finset.Icc 1 m, ((n : ℝ) / k - 2) =
          ((n : ℝ) / (1 : ℕ) - 2) + (∑ k ∈ Finset.Ico 2 m, ((n : ℝ) / k - 2)) +
            ((n : ℝ) / m - 2) := by
      rw [← Finset.Ico_succ_right_eq_Icc, Order.succ_eq_add_one,
        Finset.sum_Ico_succ_top (by omega : 1 ≤ m),
        Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < m)]
    linarith

/-- Explicit lower bound for every positive integer $n \ge 1$:
$$n \log n - (1 + \log 3)\,n \le \mathrm{s}^*(n).$$ -/
theorem treeUniversalEdgeMin_ge_mul_log_sub_explicit {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - (1 + Real.log 3) * n ≤ (treeUniversalEdgeMin n : ℝ) := by
  by_cases hn1 : n = 1
  · subst hn1
    have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
    simp only [Nat.cast_one, Real.log_one, mul_zero, zero_sub, mul_one]
    have hnonneg : (0 : ℝ) ≤ (treeUniversalEdgeMin 1 : ℝ) := Nat.cast_nonneg _
    linarith
  · have hn2 : 2 ≤ n := by omega
    set m := n / 2
    have hm : 1 ≤ m := by omega
    have hcomb : ((∑ k ∈ Finset.Icc 1 m, (n / k - 1) : ℕ) : ℝ) ≤ (treeUniversalEdgeMin n : ℝ) :=
      Nat.cast_le.mpr (sum_div_sub_one_le_treeUniversalEdgeMin n)
    have hfloor := sum_div_sub_two_le_sum_natDiv_sub_one n
    have hint := integral_div_sub_two_le_sum hn2
    have heval := integral_div_sub_two_eq n hm
    have h3m : (n : ℝ) ≤ 3 * (m : ℝ) := by
      exact_mod_cast (show n ≤ 3 * m by omega)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hdiv3_le : (n : ℝ) / 3 ≤ (m : ℝ) := by linarith
    have hlog_le : Real.log n - Real.log 3 ≤ Real.log m := by
      rw [← Real.log_div (ne_of_gt hn_pos) (by norm_num : (3 : ℝ) ≠ 0)]
      exact Real.log_le_log (by positivity) hdiv3_le
    have hmul_log : (n : ℝ) * (Real.log n - Real.log 3) ≤ (n : ℝ) * Real.log m :=
      mul_le_mul_of_nonneg_left hlog_le (Nat.cast_nonneg n)
    have h2m_le : 2 * ((m : ℝ) - 1) ≤ (n : ℝ) := by
      have h2m : (2 : ℝ) * m ≤ n := by exact_mod_cast (show 2 * m ≤ n by omega)
      linarith
    linarith

/-- Linear-constant lower bound: there exists an absolute constant $C > 0$ such that for every
positive integer $n$, $n \log n - C n \le \mathrm{s}^*(n)$. -/
theorem treeUniversalEdgeMin_ge_mul_log_sub_linear :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * Real.log n - C * n ≤ (treeUniversalEdgeMin n : ℝ) := by
  refine ⟨1 + Real.log 3, ?_, fun _ hn ↦ treeUniversalEdgeMin_ge_mul_log_sub_explicit hn⟩
  have hlog3 : 0 ≤ Real.log 3 := Real.log_nonneg (by norm_num)
  linarith

/-- Asymptotic $O(n)$ lower bound: there exists $f : \mathbb{N} \to \mathbb{R}$ with
$f(n) = O(n)$ such that for every positive integer $n$, $n \log n - f(n) \le \mathrm{s}^*(n)$. -/
theorem treeUniversalEdgeMin_ge_mul_log_sub_isBigO :
    ∃ f : ℕ → ℝ, f =O[atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) * Real.log n - f n ≤ (treeUniversalEdgeMin n : ℝ) := by
  refine ⟨fun n : ℕ ↦ (1 + Real.log 3) * (n : ℝ), ?_,
    fun _ hn ↦ treeUniversalEdgeMin_ge_mul_log_sub_explicit hn⟩
  exact (isBigO_refl (fun n : ℕ ↦ (n : ℝ)) atTop).const_mul_left (1 + Real.log 3)

/-- Explicit corollary for $\mathrm{s}(n)$: for every positive integer $n \ge 1$,
$$n \log n - (1 + \log 3)\,n \le \mathrm{s}(n).$$ -/
theorem spanningTreeUniversalEdgeMin_ge_mul_log_sub_explicit {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) * Real.log n - (1 + Real.log 3) * n ≤ (spanningTreeUniversalEdgeMin n : ℝ) :=
  (treeUniversalEdgeMin_ge_mul_log_sub_explicit hn).trans
    (Nat.cast_le.mpr (treeUniversalEdgeMin_le_spanningTreeUniversalEdgeMin n))

/-- Linear-constant corollary for $\mathrm{s}(n)$: there exists $C > 0$ such that for every
positive integer $n$, $n \log n - C n \le \mathrm{s}(n)$. -/
theorem spanningTreeUniversalEdgeMin_ge_mul_log_sub_linear :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 1 ≤ n →
      (n : ℝ) * Real.log n - C * n ≤ (spanningTreeUniversalEdgeMin n : ℝ) := by
  rcases treeUniversalEdgeMin_ge_mul_log_sub_linear with ⟨C, hC, h⟩
  exact ⟨C, hC, fun n hn ↦ (h n hn).trans
    (Nat.cast_le.mpr (treeUniversalEdgeMin_le_spanningTreeUniversalEdgeMin n))⟩

/-- Asymptotic $O(n)$ corollary for $\mathrm{s}(n)$: there exists $f(n) = O(n)$ such that for
every positive integer $n$, $n \log n - f(n) \le \mathrm{s}(n)$. -/
theorem spanningTreeUniversalEdgeMin_ge_mul_log_sub_isBigO :
    ∃ f : ℕ → ℝ, f =O[atTop] (fun n : ℕ ↦ (n : ℝ)) ∧
      ∀ n : ℕ, 1 ≤ n → (n : ℝ) * Real.log n - f n ≤ (spanningTreeUniversalEdgeMin n : ℝ) := by
  rcases treeUniversalEdgeMin_ge_mul_log_sub_isBigO with ⟨f, hf, h⟩
  exact ⟨f, hf, fun n hn ↦ (h n hn).trans
    (Nat.cast_le.mpr (treeUniversalEdgeMin_le_spanningTreeUniversalEdgeMin n))⟩

end

end Papers.arxiv_2311_01488
