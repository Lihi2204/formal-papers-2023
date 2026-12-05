module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Junda Pan, "An Elementary Proof of the
   Prime Number Theorem based on M\"obius Function", arXiv:2302.12218 (v1),
   https://arxiv.org/abs/2302.12218. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.SelbergAsymptotic
public import PaperLib.NumberTheory.ArithmeticFunction.Mertens.Basic
public import PaperLib.NumberTheory.ExplicitPrimeAbundancy.MoebiusReciprocal
public import Papers.arxiv_2302_12218.Defs
public import Papers.arxiv_2302_12218.Lemmas

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.AbelSummation

/-!
# Literal Smoothing Inequalities Eqs. (16)–(18) and (7) for `arXiv:2302.12218v1`

This module unconditionally proves the literal statements of Equations (16), (17), (18), and
Lemma 1 Equation (7) of Junda Pan's paper *"An Elementary Proof of the Prime Number Theorem based
on Möbius Function"* (`arXiv:2302.12218v1`), using the logarithmic decay bound
$\sum_{d \le x} \mu(d) / d = \mathcal{O}(1 / \max(1, \log x))$ from
`PaperLib.NumberTheory.ExplicitPrimeAbundancy.MoebiusReciprocal`:

- `abs_mertens_le_div_log`: $|M(x)| \le C_1 x / \max(1, \log x)$ for $x \ge 1$.
- `abs_mertensLogAvg_le_div_log`: $|\mathcal{F}(x)| \le C_2 x / \max(1, \log x)$ for $x \ge 1$.
- `abs_mertensLogAvg_mul_log_sq_le_vonMangoldt_log_div` (**Eq. 16**).
- `abs_mertensLogAvg_mul_log_sq_le_selbergTheta_log_div` (**Eq. 17**).
- `abs_mertensLogAvg_mul_log_sq_le_sum_log_div` (**Eq. 18**).
- `lemma1_scaledMertensLogAvg_eq7` (**Lemma 1, Eq. 7**).

Note that `Papers.arxiv_2302_12218.MainResults` does NOT import this module; its elementary
proof of Theorem 1, Corollary 1, and Eq. (2) proceeds solely via Selberg's asymptotic formula
and the logarithmic-coordinate smoothing inequality in `Lemmas.lean`.
-/

public section

open Filter MeasureTheory Set PaperLib
open scoped ArithmeticFunction ArithmeticFunction.Moebius

namespace Papers.arxiv_2302_12218

private lemma intervalIntegrable_one_div_max_one_log {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    IntervalIntegrable (fun t : ℝ ↦ (1 : ℝ) / max 1 (Real.log t)) volume a b := by
  have hcont : ContinuousOn (fun t : ℝ ↦ (1 : ℝ) / max 1 (Real.log t)) (Set.uIcc a b) := by
    rw [Set.uIcc_of_le hab]
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hmax_pos : max (1 : ℝ) (Real.log t) ≠ 0 := by
      linarith [le_max_left (1 : ℝ) (Real.log t)]
    exact (continuousAt_const.div
      ((continuousAt_const (y := (1 : ℝ))).max (Real.differentiableAt_log ht0).continuousAt)
      hmax_pos).continuousWithinAt
  exact hcont.intervalIntegrable

private lemma integral_one_div_max_one_log_le {x : ℝ} (hx : 1 ≤ x) :
    (∫ t in (1 : ℝ)..x, (1 : ℝ) / max 1 (Real.log t)) ≤ 4 * x / max 1 (Real.log x) := by
  have hs_ge1 : 1 ≤ Real.sqrt x := Real.one_le_sqrt.mpr hx
  have hs_le_x : Real.sqrt x ≤ x := by
    have h1 : Real.sqrt x ^ 2 = x := Real.sq_sqrt (by linarith)
    nlinarith
  have hmax_pos : 0 < max 1 (Real.log x) := by positivity
  have hi1 := intervalIntegrable_one_div_max_one_log le_rfl hs_ge1
  have hi2 := intervalIntegrable_one_div_max_one_log hs_ge1 hs_le_x
  have hsp := intervalIntegral.integral_add_adjacent_intervals hi1 hi2
  have hhead : (∫ t in (1 : ℝ)..Real.sqrt x, (1 : ℝ) / max 1 (Real.log t)) ≤
      2 * x / max 1 (Real.log x) := by
    have h1 : (∫ t in (1 : ℝ)..Real.sqrt x, (1 : ℝ) / max 1 (Real.log t)) ≤ Real.sqrt x := by
      calc (∫ t in (1 : ℝ)..Real.sqrt x, (1 : ℝ) / max 1 (Real.log t))
          ≤ ∫ _ in (1 : ℝ)..Real.sqrt x, (1 : ℝ) := by
            refine intervalIntegral.integral_mono_on hs_ge1 hi1 intervalIntegrable_const ?_
            intro t _
            rw [div_le_one (by positivity)]
            exact le_max_left _ _
        _ = Real.sqrt x - 1 := by rw [intervalIntegral.integral_const, smul_eq_mul]; ring
        _ ≤ Real.sqrt x := by linarith
    have h2 : Real.sqrt x ≤ 2 * x / max 1 (Real.log x) := by
      rw [le_div_iff₀ hmax_pos]
      by_cases hlog : Real.log x ≤ 1
      · rw [max_eq_left hlog]
        nlinarith
      · push Not at hlog
        rw [max_eq_right hlog.le]
        have hlog_eq : Real.log x = 2 * Real.log (Real.sqrt x) := by
          rw [Real.log_sqrt (by linarith)]
          ring
        have hlog_le : Real.log (Real.sqrt x) ≤ Real.sqrt x := by
          linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < Real.sqrt x)]
        have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt (by linarith)
        nlinarith [Real.sqrt_nonneg x]
    exact h1.trans h2
  have htail : (∫ t in Real.sqrt x..x, (1 : ℝ) / max 1 (Real.log t)) ≤
      2 * x / max 1 (Real.log x) := by
    calc (∫ t in Real.sqrt x..x, (1 : ℝ) / max 1 (Real.log t))
        ≤ ∫ _ in Real.sqrt x..x, (2 / max 1 (Real.log x)) := by
          refine intervalIntegral.integral_mono_on hs_le_x hi2 intervalIntegrable_const ?_
          intro t ht
          have ht_pos : 0 < t := by linarith [ht.1]
          have hhalf_le : 1 / 2 * max 1 (Real.log x) ≤ max 1 (Real.log t) := by
            have h1 : (1 / 2 : ℝ) * 1 ≤ max 1 (Real.log t) := by
              linarith [le_max_left (1 : ℝ) (Real.log t)]
            have h2 : (1 / 2 : ℝ) * Real.log x ≤ max 1 (Real.log t) := by
              have hls : (1 / 2 : ℝ) * Real.log x = Real.log (Real.sqrt x) := by
                rw [Real.log_sqrt (by linarith)]; ring
              rw [hls]
              exact (Real.log_le_log (by linarith) ht.1).trans (le_max_right _ _)
            rw [mul_max_of_nonneg _ _ (by norm_num)]
            exact max_le h1 h2
          rw [div_le_div_iff₀ (by positivity) hmax_pos]
          linarith
      _ = (2 / max 1 (Real.log x)) * (x - Real.sqrt x) := by
          rw [intervalIntegral.integral_const, smul_eq_mul]; ring
      _ ≤ 2 * x / max 1 (Real.log x) := by
          have hsub : x - Real.sqrt x ≤ x := by linarith [Real.sqrt_nonneg x]
          have hmul := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ 2 / max 1 (Real.log x))
          linarith [show (2 / max 1 (Real.log x)) * x = 2 * x / max 1 (Real.log x) by ring]
  calc (∫ t in (1 : ℝ)..x, (1 : ℝ) / max 1 (Real.log t))
      = (∫ t in (1 : ℝ)..Real.sqrt x, (1 : ℝ) / max 1 (Real.log t)) +
          (∫ t in Real.sqrt x..x, (1 : ℝ) / max 1 (Real.log t)) := hsp.symm
    _ ≤ 2 * x / max 1 (Real.log x) + 2 * x / max 1 (Real.log x) := add_le_add hhead htail
    _ = 4 * x / max 1 (Real.log x) := by ring

/-- Logarithmic decay bound $|M(x)| \le C_1 x / \max(1, \log x)$ for all $x \ge 1$. -/
theorem abs_mertens_le_div_log :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 1 ≤ x →
      |ArithmeticFunction.mertens x| ≤ C * x / max 1 (Real.log x) := by
  obtain ⟨C₀, hC₀, hS⟩ := ArithmeticFunction.exists_abs_sum_Icc_moebius_div_le_div_log
  refine ⟨5 * C₀, by positivity, fun {x} hx ↦ ?_⟩
  let c : ℕ → ℝ := fun n ↦ (ArithmeticFunction.moebius n : ℝ) / n
  let S : ℝ → ℝ := fun t ↦ ∑ d ∈ Finset.Icc 1 ⌊t⌋₊, (ArithmeticFunction.moebius d : ℝ) / d
  have hc0 : c 0 = 0 := by simp [c]
  have hS_eq : ∀ t : ℝ, (∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) = S t := fun t ↦ by
    have hIcc : Finset.Icc 0 ⌊t⌋₊ = insert 0 (Finset.Icc 1 ⌊t⌋₊) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), hc0, zero_add]
  have habel := sum_mul_eq_sub_integral_mul₀ c hc0 x
    (fun t _ ↦ differentiableAt_id)
    ((continuousOn_const (c := (1 : ℝ))).integrableOn_Icc.congr_fun
      (fun t _ ↦ by simp) measurableSet_Icc)
  have hlhs : (∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (k : ℝ) * c k) = ArithmeticFunction.mertens x := by
    have hIcc : Finset.Icc 0 ⌊x⌋₊ = insert 0 (Finset.Icc 1 ⌊x⌋₊) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), hc0, mul_zero, zero_add, ArithmeticFunction.mertens_def]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := (Finset.mem_Icc.mp hk).1; omega)
    dsimp [c]
    field_simp [hk0]
  have hint_eq : (∫ t in Set.Ioc (1 : ℝ) x, deriv id t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k) =
      ∫ t in (1 : ℝ)..x, S t := by
    rw [intervalIntegral.integral_of_le hx]
    refine MeasureTheory.setIntegral_congr_fun measurableSet_Ioc fun t _ ↦ ?_
    simp [hS_eq t]
  change (∑ k ∈ Finset.Icc 0 ⌊x⌋₊, (k : ℝ) * c k) =
    x * ∑ k ∈ Finset.Icc 0 ⌊x⌋₊, c k -
      ∫ t in Set.Ioc (1 : ℝ) x, deriv id t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, c k at habel
  rw [hlhs, hS_eq x, hint_eq] at habel
  have hS_int : IntervalIntegrable S volume 1 x := by
    refine IntervalIntegrable.mono_fun'
      (g := fun _ : ℝ ↦ C₀) intervalIntegrable_const ?_ ?_
    · have hm : Measurable S := by
        have heq : S =
            (fun n : ℕ ↦ ∑ d ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius d : ℝ) / d) ∘
              Nat.floor := by
          ext t; rfl
        rw [heq]
        exact (measurable_of_countable _).comp Nat.floor_mono.measurable
      exact hm.aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with t ht
      rw [Set.uIoc_of_le hx] at ht
      rw [Real.norm_eq_abs]
      calc |S t| ≤ C₀ / max 1 (Real.log t) := hS t ht.1.le
        _ ≤ C₀ := div_le_self hC₀.le (le_max_left _ _)
  have hint_bd : |∫ t in (1 : ℝ)..x, S t| ≤ 4 * C₀ * x / max 1 (Real.log x) := by
    calc |∫ t in (1 : ℝ)..x, S t|
        ≤ ∫ t in (1 : ℝ)..x, |S t| := intervalIntegral.abs_integral_le_integral_abs hx
      _ ≤ ∫ t in (1 : ℝ)..x, (C₀ * (1 / max 1 (Real.log t))) := by
          refine intervalIntegral.integral_mono_on hx hS_int.norm
            ((intervalIntegrable_one_div_max_one_log le_rfl hx).const_mul C₀) fun t ht ↦ ?_
          rw [mul_one_div]
          exact hS t ht.1
      _ = C₀ * ∫ t in (1 : ℝ)..x, (1 : ℝ) / max 1 (Real.log t) :=
          intervalIntegral.integral_const_mul C₀ _
      _ ≤ C₀ * (4 * x / max 1 (Real.log x)) :=
          mul_le_mul_of_nonneg_left (integral_one_div_max_one_log_le hx) hC₀.le
      _ = 4 * C₀ * x / max 1 (Real.log x) := by ring
  have hmain_bd : |x * S x| ≤ C₀ * x / max 1 (Real.log x) := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < x), mul_comm x, ← div_mul_eq_mul_div]
    exact mul_le_mul_of_nonneg_right (hS x hx) (by linarith)
  rw [habel]
  have htri := abs_sub (x * S x) (∫ t in (1 : ℝ)..x, S t)
  linarith [show (5 * C₀) * x / max 1 (Real.log x) =
    C₀ * x / max 1 (Real.log x) + 4 * C₀ * x / max 1 (Real.log x) by ring]

/-- Logarithmic decay bound $|\mathcal{F}(x)| \le C_2 x / \max(1, \log x)$ for $x \ge 1$. -/
theorem abs_mertensLogAvg_le_div_log :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 1 ≤ x →
      |mertensLogAvg x| ≤ C * x / max 1 (Real.log x) := by
  obtain ⟨C₁, hC₁, hM⟩ := abs_mertens_le_div_log
  refine ⟨4 * C₁, by positivity, fun {x} hx ↦ ?_⟩
  rw [mertensLogAvg_eq_integral hx]
  have hint : IntervalIntegrable (fun y ↦ ArithmeticFunction.mertens y / y) volume 1 x := by
    refine IntervalIntegrable.mono_fun'
      (g := fun _ : ℝ ↦ (1 : ℝ)) intervalIntegrable_const ?_ ?_
    · have hm : Measurable ArithmeticFunction.mertens := by
        have h1 : ArithmeticFunction.mertens =
            (fun n : ℕ ↦ ∑ k ∈ Finset.Icc 1 n, (ArithmeticFunction.moebius k : ℝ)) ∘
              Nat.floor := by
          ext y
          exact ArithmeticFunction.mertens_def y
        rw [h1]
        exact (measurable_of_countable _).comp Nat.floor_mono.measurable
      exact (hm.div measurable_id).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem measurableSet_uIoc] with y hy
      rw [Set.uIoc_of_le hx] at hy
      have hy0 : 0 < y := by linarith [hy.1]
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hy0, div_le_one hy0]
      exact ArithmeticFunction.abs_mertens_le hy0.le
  calc |∫ y in (1 : ℝ)..x, ArithmeticFunction.mertens y / y|
      ≤ ∫ y in (1 : ℝ)..x, |ArithmeticFunction.mertens y / y| :=
        intervalIntegral.abs_integral_le_integral_abs hx
    _ ≤ ∫ y in (1 : ℝ)..x, (C₁ * (1 / max 1 (Real.log y))) := by
        refine intervalIntegral.integral_mono_on hx hint.norm
          ((intervalIntegrable_one_div_max_one_log le_rfl hx).const_mul C₁) fun y hy ↦ ?_
        have hy0 : 0 < y := by linarith [hy.1]
        rw [abs_div, abs_of_pos hy0, div_le_iff₀ hy0, mul_one_div]
        have hMy := hM hy.1
        linarith [show C₁ / max 1 (Real.log y) * y = C₁ * y / max 1 (Real.log y) by ring]
    _ = C₁ * ∫ y in (1 : ℝ)..x, (1 : ℝ) / max 1 (Real.log y) :=
        intervalIntegral.integral_const_mul C₁ _
    _ ≤ C₁ * (4 * x / max 1 (Real.log x)) :=
        mul_le_mul_of_nonneg_left (integral_one_div_max_one_log_le hx) hC₁.le
    _ = (4 * C₁) * x / max 1 (Real.log x) := by ring

private lemma abs_mertensLogAvg_mul_log_sq_le_O_x_log_x :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 2 ≤ x →
      |mertensLogAvg x| * Real.log x ^ 2 ≤ C * x * Real.log x := by
  obtain ⟨C₂, hC₂, hF⟩ := abs_mertensLogAvg_le_div_log
  refine ⟨C₂, hC₂, fun {x} hx ↦ ?_⟩
  have hx1 : 1 ≤ x := by linarith
  have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1
  have hmax_pos : 0 < max 1 (Real.log x) := by positivity
  have hFx := hF hx1
  have hlog_le_max : Real.log x ≤ max 1 (Real.log x) := le_max_right _ _
  calc |mertensLogAvg x| * Real.log x ^ 2
      ≤ (C₂ * x / max 1 (Real.log x)) * Real.log x ^ 2 :=
        mul_le_mul_of_nonneg_right hFx (sq_nonneg _)
    _ = C₂ * x * Real.log x * (Real.log x / max 1 (Real.log x)) := by ring
    _ ≤ C₂ * x * Real.log x * 1 := by
        refine mul_le_mul_of_nonneg_left ((div_le_one hmax_pos).mpr hlog_le_max) ?_
        positivity
    _ = C₂ * x * Real.log x := mul_one _

/-- **Equation (16)** of `arXiv:2302.12218v1`:
$|\mathcal{F}(x)| (\log x)^2 \le 2 \sum_{n \le x} \Lambda(n) |\mathcal{F}(x/n)| \log(x/n) +
C x \log x$ for $x \ge 2$. -/
theorem abs_mertensLogAvg_mul_log_sq_le_vonMangoldt_log_div :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 2 ≤ x →
      |mertensLogAvg x| * Real.log x ^ 2 ≤
        2 * (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
          ArithmeticFunction.vonMangoldt n * |mertensLogAvg (x / n)| * Real.log (x / n)) +
          C * x * Real.log x := by
  obtain ⟨C, hC, hbd⟩ := abs_mertensLogAvg_mul_log_sq_le_O_x_log_x
  refine ⟨C, hC, fun {x} hx ↦ ?_⟩
  have hsum_nn : 0 ≤ 2 * ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
      ArithmeticFunction.vonMangoldt n * |mertensLogAvg (x / n)| * Real.log (x / n) := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hn).1
    have hn_le : (n : ℝ) ≤ x :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2).trans (Nat.floor_le (by linarith))
    have hlog_nn : 0 ≤ Real.log (x / n) := Real.log_nonneg ((one_le_div hn_pos).mpr hn_le)
    exact mul_nonneg (mul_nonneg ArithmeticFunction.vonMangoldt_nonneg (abs_nonneg _)) hlog_nn
  linarith [hbd hx]

/-- **Equation (17)** of `arXiv:2302.12218v1`:
$|\mathcal{F}(x)| (\log x)^2 \le 2 \sum_{n \le x} \Theta(n) |\mathcal{F}(x/n)| \log(x/n) +
C x \log x$ for $x \ge 2$. -/
theorem abs_mertensLogAvg_mul_log_sq_le_selbergTheta_log_div :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 2 ≤ x →
      |mertensLogAvg x| * Real.log x ^ 2 ≤
        2 * (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
          ArithmeticFunction.selbergTheta n * |mertensLogAvg (x / n)| * Real.log (x / n)) +
          C * x * Real.log x := by
  obtain ⟨C, hC, hbd⟩ := abs_mertensLogAvg_mul_log_sq_le_O_x_log_x
  refine ⟨C, hC, fun {x} hx ↦ ?_⟩
  have hsum_nn : 0 ≤ 2 * ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
      ArithmeticFunction.selbergTheta n * |mertensLogAvg (x / n)| * Real.log (x / n) := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hn).1
    have hn_le : (n : ℝ) ≤ x :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2).trans (Nat.floor_le (by linarith))
    have hlog_nn : 0 ≤ Real.log (x / n) := Real.log_nonneg ((one_le_div hn_pos).mpr hn_le)
    exact mul_nonneg
      (mul_nonneg (ArithmeticFunction.selbergTheta_nonneg n) (abs_nonneg _)) hlog_nn
  linarith [hbd hx]

/-- **Equation (18)** of `arXiv:2302.12218v1`:
$|\mathcal{F}(x)| (\log x)^2 \le 2 \sum_{n \le x} |\mathcal{F}(x/n)| \log(x/n) + C x \log x$
for $x \ge 2$. -/
theorem abs_mertensLogAvg_mul_log_sq_le_sum_log_div :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 2 ≤ x →
      |mertensLogAvg x| * Real.log x ^ 2 ≤
        2 * (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, |mertensLogAvg (x / n)| * Real.log (x / n)) +
          C * x * Real.log x := by
  obtain ⟨C, hC, hbd⟩ := abs_mertensLogAvg_mul_log_sq_le_O_x_log_x
  refine ⟨C, hC, fun {x} hx ↦ ?_⟩
  have hsum_nn : 0 ≤ 2 * ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
      |mertensLogAvg (x / n)| * Real.log (x / n) := by
    refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun n hn ↦ ?_)
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Ioc.mp hn).1
    have hn_le : (n : ℝ) ≤ x :=
      (Nat.cast_le.mpr (Finset.mem_Ioc.mp hn).2).trans (Nat.floor_le (by linarith))
    exact mul_nonneg (abs_nonneg _) (Real.log_nonneg ((one_le_div hn_pos).mpr hn_le))
  linarith [hbd hx]

private lemma sum_Ioc_abs_mertensLogAvg_mul_log_div_le_integral {x : ℝ} (hx : 2 ≤ x) :
    (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, |mertensLogAvg (x / n)| * Real.log (x / n)) ≤
      (∫ t in (1 : ℝ)..x, |mertensLogAvg (x / t)| * Real.log (x / t)) + 6 * x * Real.log x := by
  set N := ⌊x⌋₊
  have hx0 : 0 < x := by linarith
  have hN2 : 2 ≤ N := Nat.le_floor hx
  have hN1 : 1 ≤ N := by omega
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le hx0.le
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hlog2 : (1 : ℝ) / 2 ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at h
    linarith
  have hlogx_ge : (1 : ℝ) / 2 ≤ Real.log x := hlog2.trans (Real.log_le_log (by norm_num) hx)
  have hint_fn : ∀ a b : ℝ, 1 ≤ a → a ≤ b →
      IntervalIntegrable (fun t : ℝ ↦ |mertensLogAvg (x / t)| * Real.log (x / t)) volume a b := by
    intro a b _ hab
    refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have hdiv0 : x / t ≠ 0 := (div_pos hx0 (by linarith [ht.1])).ne'
    exact (((continuous_mertensLogAvg.abs).continuousAt.comp
      (continuousAt_const.div continuousAt_id ht0)).mul
      ((Real.differentiableAt_log hdiv0).continuousAt.comp
        (continuousAt_const.div continuousAt_id ht0))).continuousWithinAt
  have hsplit_sum : (∑ n ∈ Finset.Ioc 0 N, |mertensLogAvg (x / n)| * Real.log (x / n)) =
      (∑ n ∈ Finset.Ico 1 N, |mertensLogAvg (x / n)| * Real.log (x / n)) +
        |mertensLogAvg (x / N)| * Real.log (x / N) := by
    have hset : Finset.Ioc 0 N = insert N (Finset.Ico 1 N) := by
      ext m; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hset, Finset.sum_insert (by simp), add_comm]
  have hlast : |mertensLogAvg (x / N)| * Real.log (x / N) ≤ x * Real.log x := by
    have hle_x : x / (N : ℝ) ≤ x := div_le_self hx0.le (by exact_mod_cast hN1)
    have hlog_nn : 0 ≤ Real.log (x / N) := Real.log_nonneg ((one_le_div hN_pos).mpr hN_le)
    exact mul_le_mul ((abs_mertensLogAvg_le (by positivity)).trans hle_x)
      (Real.log_le_log (div_pos hx0 hN_pos) hle_x) hlog_nn hx0.le
  have hblock : ∀ n ∈ Finset.Ico 1 N,
      |mertensLogAvg (x / n)| * Real.log (x / n) ≤
        (∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), |mertensLogAvg (x / t)| * Real.log (x / t)) +
          ((x / (n : ℝ) - x / ((n + 1 : ℕ) : ℝ)) * Real.log x + x / (n : ℝ) ^ 2) := by
    intro n hn
    rcases Finset.mem_Ico.mp hn with ⟨hn1, hnN⟩
    have hnpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hle : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have hnp1_le_x : ((n + 1 : ℕ) : ℝ) ≤ x := (Nat.cast_le.mpr hnN).trans hN_le
    have hlen : ((n + 1 : ℕ) : ℝ) - (n : ℝ) = 1 := by push_cast; ring
    have hconst : (∫ _ in (n : ℝ)..((n + 1 : ℕ) : ℝ),
        |mertensLogAvg (x / n)| * Real.log (x / n)) =
        |mertensLogAvg (x / n)| * Real.log (x / n) := by
      rw [intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul]
    have hint_n := hint_fn n ((n + 1 : ℕ) : ℝ) (by exact_mod_cast hn1) hle
    have hpt : ∀ t ∈ Set.Icc (n : ℝ) ((n + 1 : ℕ) : ℝ),
        |mertensLogAvg (x / n)| * Real.log (x / n) -
          |mertensLogAvg (x / t)| * Real.log (x / t) ≤
          (x / (n : ℝ) - x / ((n + 1 : ℕ) : ℝ)) * Real.log x + x / (n : ℝ) ^ 2 := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      have h1t : 1 ≤ x / t := (one_le_div ht_pos).mpr (ht.2.trans hnp1_le_x)
      have htn : x / t ≤ x / (n : ℝ) := div_le_div_of_nonneg_left hx0.le hnpos ht.1
      have ha1 : |mertensLogAvg (x / n)| - |mertensLogAvg (x / t)| ≤
          x / (n : ℝ) - x / ((n + 1 : ℕ) : ℝ) := by
        have h3 : x / ((n + 1 : ℕ) : ℝ) ≤ x / t :=
          div_le_div_of_nonneg_left hx0.le ht_pos ht.2
        exact ((le_abs_self _).trans ((abs_abs_sub_abs_le _ _).trans
          (abs_mertensLogAvg_sub_le h1t htn))).trans (by linarith)
      have hdiff1 : (|mertensLogAvg (x / n)| - |mertensLogAvg (x / t)|) * Real.log (x / n) ≤
          (x / (n : ℝ) - x / ((n + 1 : ℕ) : ℝ)) * Real.log x :=
        mul_le_mul ha1
          (Real.log_le_log (div_pos hx0 hnpos) (div_le_self hx0.le (by exact_mod_cast hn1)))
          (Real.log_nonneg ((one_le_div hnpos).mpr (by linarith [ht.1, hnp1_le_x])))
          (sub_nonneg.mpr (div_le_div_of_nonneg_left hx0.le hnpos hle))
      have hlog_diff : Real.log (x / n) - Real.log (x / t) ≤ 1 / (n : ℝ) := by
        rw [Real.log_div hx0.ne' hnpos.ne', Real.log_div hx0.ne' ht_pos.ne']
        have hlt_eq : Real.log t - Real.log n = Real.log (t / n) :=
          (Real.log_div ht_pos.ne' hnpos.ne').symm
        have hle_sub : Real.log (t / n) ≤ t / n - 1 :=
          Real.log_le_sub_one_of_pos (div_pos ht_pos hnpos)
        have ht_le : t ≤ (n : ℝ) + 1 := by exact_mod_cast ht.2
        have hdiv_le : t / n - 1 ≤ 1 / (n : ℝ) := by
          rw [div_sub_one hnpos.ne']
          exact div_le_div_of_nonneg_right (by linarith) hnpos.le
        linarith
      have hdiff2 : |mertensLogAvg (x / t)| * (Real.log (x / n) - Real.log (x / t)) ≤
          x / (n : ℝ) ^ 2 := by
        have hF_bd : |mertensLogAvg (x / t)| ≤ x / n :=
          (abs_mertensLogAvg_le (div_nonneg hx0.le ht_pos.le)).trans htn
        calc |mertensLogAvg (x / t)| * (Real.log (x / n) - Real.log (x / t))
            ≤ (x / n) * (1 / n) :=
              mul_le_mul hF_bd hlog_diff
                (sub_nonneg.mpr (Real.log_le_log (div_pos hx0 ht_pos) htn))
                (div_nonneg hx0.le hnpos.le)
          _ = x / (n : ℝ) ^ 2 := by ring
      have hid : |mertensLogAvg (x / n)| * Real.log (x / n) -
          |mertensLogAvg (x / t)| * Real.log (x / t) =
          (|mertensLogAvg (x / n)| - |mertensLogAvg (x / t)|) * Real.log (x / n) +
            |mertensLogAvg (x / t)| * (Real.log (x / n) - Real.log (x / t)) := by ring
      linarith
    have hint_diff := intervalIntegral.integral_mono_on hle
      (intervalIntegrable_const.sub hint_n) intervalIntegrable_const hpt
    rw [intervalIntegral.integral_sub intervalIntegrable_const hint_n, hconst,
      intervalIntegral.integral_const, smul_eq_mul, hlen, one_mul] at hint_diff
    linarith
  have h1N_eq : (∑ n ∈ Finset.Ico 1 N,
      ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), |mertensLogAvg (x / t)| * Real.log (x / t)) =
      ∫ t in (1 : ℝ)..(N : ℝ), |mertensLogAvg (x / t)| * Real.log (x / t) := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun t ↦ |mertensLogAvg (x / t)| * Real.log (x / t))
      (a := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) (n := N - 1) fun k _ ↦
        hint_fn _ _ (by exact_mod_cast (by omega : 1 ≤ k + 1)) (by exact_mod_cast Nat.le_succ _)
    rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun n : ℕ ↦
        ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), |mertensLogAvg (x / t)| * Real.log (x / t))
        0 (N - 1) 1,
      zero_add, Nat.sub_add_cancel hN1, show ((0 + 1 : ℕ) : ℝ) = 1 by norm_num] at hadj
    exact hadj
  have htele : (∑ n ∈ Finset.Ico 1 N, (x / (n : ℝ) - x / ((n + 1 : ℕ) : ℝ))) ≤ x := by
    have h1 := Finset.sum_Ico_sub (fun k : ℕ ↦ x / (k : ℝ)) hN1
    have hneg : (∑ n ∈ Finset.Ico 1 N, (x / (n : ℝ) - x / ((n + 1 : ℕ) : ℝ))) =
        x / (1 : ℕ) - x / (N : ℕ) := by
      have : (∑ n ∈ Finset.Ico 1 N, (x / (n : ℝ) - x / ((n + 1 : ℕ) : ℝ))) =
          -(∑ n ∈ Finset.Ico 1 N, (x / ((n + 1 : ℕ) : ℝ) - x / (n : ℝ))) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun _ _ ↦ (neg_sub _ _).symm
      linarith
    have : 0 ≤ x / (N : ℝ) := by positivity
    simp only [Nat.cast_one, div_one] at hneg
    linarith
  have hsq_sum : (∑ n ∈ Finset.Ico 1 N, x / (n : ℝ) ^ 2) ≤ 2 * x := by
    have hsplit_ico : Finset.Ico 1 N = insert 1 (Finset.Ico 2 N) := by
      ext m; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit_ico, Finset.sum_insert (by simp), Nat.cast_one, one_pow, div_one]
    have htail_sq : (∑ n ∈ Finset.Ico 2 N, x / (n : ℝ) ^ 2) ≤
        ∑ n ∈ Finset.Ico 2 N, (x / ((n - 1 : ℕ) : ℝ) - x / (n : ℝ)) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      have hn2 : 2 ≤ n := (Finset.mem_Ico.mp hn).1
      have hnpos : (0 : ℝ) < n := by positivity
      have hnm1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < n - 1)
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
      have hle_diff : x / (n : ℝ) ^ 2 ≤ x / ((n - 1 : ℕ) : ℝ) - x / (n : ℝ) := by
        rw [hcast]
        have heq : x / ((n : ℝ) - 1) - x / (n : ℝ) = x / ((n : ℝ) * ((n : ℝ) - 1)) := by
          field_simp [hnpos.ne', (by linarith : (n : ℝ) - 1 ≠ 0)]
          ring
        rw [heq]
        refine div_le_div_of_nonneg_left hx0.le (mul_pos hnpos (by linarith)) ?_
        nlinarith
      exact hle_diff
    have htele2 : (∑ n ∈ Finset.Ico 2 N, (x / ((n - 1 : ℕ) : ℝ) - x / (n : ℝ))) ≤ x := by
      have h1 := Finset.sum_Ico_sub (fun k : ℕ ↦ x / ((k - 1 : ℕ) : ℝ)) hN2
      have hneg : (∑ n ∈ Finset.Ico 2 N, (x / ((n - 1 : ℕ) : ℝ) - x / (n : ℝ))) =
          x / ((2 - 1 : ℕ) : ℝ) - x / ((N - 1 : ℕ) : ℝ) := by
        have : (∑ n ∈ Finset.Ico 2 N, (x / ((n - 1 : ℕ) : ℝ) - x / (n : ℝ))) =
            -(∑ n ∈ Finset.Ico 2 N,
              (x / (((n + 1) - 1 : ℕ) : ℝ) - x / ((n - 1 : ℕ) : ℝ))) := by
          rw [← Finset.sum_neg_distrib]
          exact Finset.sum_congr rfl fun n _ ↦ by
            simp only [Nat.add_sub_cancel]
            ring
        linarith
      have hnn : 0 ≤ x / ((N - 1 : ℕ) : ℝ) := by positivity
      simp only [show 2 - 1 = 1 by norm_num, Nat.cast_one, div_one] at hneg
      linarith
    linarith
  have htail_int : 0 ≤ ∫ t in (N : ℝ)..x, |mertensLogAvg (x / t)| * Real.log (x / t) := by
    refine intervalIntegral.integral_nonneg hN_le fun t ht ↦ ?_
    have ht_pos : 0 < t := hN_pos.trans_le ht.1
    exact mul_nonneg (abs_nonneg _) (Real.log_nonneg ((one_le_div ht_pos).mpr ht.2))
  have hadj_all := intervalIntegral.integral_add_adjacent_intervals
    (hint_fn 1 N le_rfl (by exact_mod_cast hN1)) (hint_fn N x (by exact_mod_cast hN1) hN_le)
  have hsum_Ico := Finset.sum_le_sum hblock
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, h1N_eq] at hsum_Ico
  have hmul_tele : (∑ n ∈ Finset.Ico 1 N, (x / (n : ℝ) - x / ((n + 1 : ℕ) : ℝ))) *
      Real.log x ≤ x * Real.log x :=
    mul_le_mul_of_nonneg_right htele (Real.log_nonneg (by linarith))
  have hx_bd : 2 * x ≤ 4 * x * Real.log x := by nlinarith
  linarith

/-- **Lemma 1 (Literal Equation 7)** of `arXiv:2302.12218v1`:
$|\mathcal{H}(x)| \le \frac{1}{x} \int_0^x |\mathcal{H}(y)| \, dy + \frac{C}{\sqrt{x}}$
for all $x > 0$. -/
theorem lemma1_scaledMertensLogAvg_eq7 :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 0 < x →
      |scaledMertensLogAvg x| ≤
        (1 / x) * (∫ y in (0 : ℝ)..x, |scaledMertensLogAvg y|) + C / Real.sqrt x := by
  obtain ⟨C₁, hC₁, h18⟩ := abs_mertensLogAvg_mul_log_sq_le_sum_log_div
  let C : ℝ := C₁ + 12
  refine ⟨C, by positivity, fun {x} hx ↦ ?_⟩
  by_cases hx1 : x < 1
  · have hint_nn : 0 ≤ (1 / x) * ∫ y in (0 : ℝ)..x, |scaledMertensLogAvg y| :=
      mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hx.le fun _ _ ↦ abs_nonneg _)
    have h1 : |scaledMertensLogAvg x| ≤ 1 := abs_scaledMertensLogAvg_le_one x
    have hsqx_le : Real.sqrt x ≤ 1 := (Real.sqrt_le_sqrt hx1.le).trans_eq Real.sqrt_one
    have h2 : 1 ≤ C / Real.sqrt x := by
      rw [le_div_iff₀ (Real.sqrt_pos.mpr hx)]
      dsimp [C]
      nlinarith
    linarith
  · push Not at hx1
    set S : ℝ := Real.sqrt x
    set z : ℝ := Real.exp S
    have hS1 : 1 ≤ S := Real.one_le_sqrt.mpr hx1
    have hS_pos : 0 < S := by linarith
    have hz2 : 2 ≤ z := by
      have h1 := Real.add_one_le_exp (1 : ℝ)
      exact (by linarith : (2 : ℝ) ≤ Real.exp 1).trans (Real.exp_le_exp.mpr hS1)
    have hz_pos : 0 < z := Real.exp_pos S
    have hlogz : Real.log z = S := Real.log_exp S
    have h18z := h18 hz2
    have hsum_int := sum_Ioc_abs_mertensLogAvg_mul_log_div_le_integral hz2
    have hcov := two_mul_integral_abs_mertensLogAvg_mul_log_div_eq hx.le
    rw [hlogz] at h18z hsum_int
    have hcomb : |mertensLogAvg z| * S ^ 2 ≤
        z * (∫ y in (0 : ℝ)..x, |scaledMertensLogAvg y|) + C * z * S := by
      dsimp [C]
      linarith
    have hH_eq : |mertensLogAvg z| = z * |scaledMertensLogAvg x| := by
      rw [scaledMertensLogAvg_apply, abs_mul, abs_of_pos (Real.exp_pos (-S))]
      calc |mertensLogAvg z| = (z * Real.exp (-S)) * |mertensLogAvg z| := by
            dsimp [z]; rw [← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
        _ = z * (Real.exp (-S) * |mertensLogAvg z|) := by ring
    rw [hH_eq] at hcomb
    have hS_sq : S ^ 2 = x := Real.sq_sqrt hx.le
    have hzx_pos : 0 < z * S ^ 2 := mul_pos hz_pos (sq_pos_of_pos hS_pos)
    have hlhs_div : (z * |scaledMertensLogAvg x| * S ^ 2) / (z * S ^ 2) =
        |scaledMertensLogAvg x| := by
      field_simp [hz_pos.ne', hS_pos.ne']
    have hrhs_div : (z * (∫ y in (0 : ℝ)..x, |scaledMertensLogAvg y|) + C * z * S) /
        (z * S ^ 2) =
        (1 / x) * (∫ y in (0 : ℝ)..x, |scaledMertensLogAvg y|) + C / S := by
      rw [add_div]
      congr 1
      · rw [hS_sq]
        field_simp [hz_pos.ne', hx.ne']
      · field_simp [hz_pos.ne', hS_pos.ne']
    rw [← hlhs_div, ← hrhs_div]
    exact div_le_div_of_nonneg_right hcomb hzx_pos.le

end Papers.arxiv_2302_12218
