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
public import Papers.arxiv_2302_12218.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Preliminary Identities and Bounds for `arXiv:2302.12218v1`

This module formalizes the four preliminary results of Junda Pan's paper
*"An Elementary Proof of the Prime Number Theorem based on Möbius Function"*
(`arXiv:2302.12218v1`):

- **Tatuzawa–Iseki identity (`tatuzawa_iseki_identity`)**: Möbius inversion with logarithmic
  weights for functions valued in any real vector space.
- **Selberg's asymptotic formulas (`selbergLambdaTwo_eq`, `selberg_asymptotic_formula`,
  `selberg_vonMangoldt_add_theta_asymptotic`)**: decomposition of $\Lambda_2 = \mu * \log^2$
  and asymptotic estimates for $\sum_{n \le x} \Lambda_2(n)$ and
  $\sum_{n \le x} (\Lambda(n) + \Theta(n))$.
- **Logarithmic-average divisor sum and integral bounds (`sum_Ioc_mertensLogAvg_div_eq_log`,
  `sum_Ioc_mertensLogAvg_div_isBigO`, `integral_mertensLogAvg_div_isBigO`,
  `exists_bound_abs_integral_logCoordMertensAvg`,
  `exists_bound_abs_integral_scaledMertensLogAvg_div_sqrt`)**: exact evaluation
  $\sum_{n \le x} \mathcal{F}(x/n) = \log x$, the integral bound
  $\int_1^x \mathcal{F}(x/t)\,dt = \mathcal{O}(x)$, and uniform bounds for integrals of
  $g(u) = e^{-u}\mathcal{F}(e^u)$ and $\mathcal{H}(y)/\sqrt{y}$.
- **Quadratic integral bound (`integral_le_half_mul_sq`)**: the estimate
  $\int_a^b f(x)\,dx \le \frac{1}{2} m (b - a)^2$ for nonnegative functions vanishing at $a$
  with derivative bounded by $m$.

All declarations are proved under standard Lean axioms.
-/

public section

open Asymptotics Filter MeasureTheory Set
open scoped ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta

namespace Papers.arxiv_2302_12218

/-! ### Tatuzawa–Iseki Identity -/

private lemma sum_Ioc_double_eq_sum_divisors {E : Type*} [AddCommGroup E]
    (g : ℕ → ℕ → E) {x : ℝ} (hx : 0 ≤ x) :
    (∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, ∑ k ∈ Finset.Ioc 0 ⌊x / d⌋₊, g d k) =
      ∑ m ∈ Finset.Ioc 0 ⌊x⌋₊, ∑ d ∈ m.divisors, g d (m / d) := by
  set N := ⌊x⌋₊
  have h1 : (∑ d ∈ Finset.Ioc 0 N, ∑ k ∈ Finset.Ioc 0 ⌊x / d⌋₊, g d k) =
      ∑ q ∈ (Finset.Ioc 0 N).sigma (fun d ↦ Finset.Ioc 0 ⌊x / d⌋₊), g q.1 q.2 := by
    rw [Finset.sum_sigma]
  have h2 : (∑ m ∈ Finset.Ioc 0 N, ∑ d ∈ m.divisors, g d (m / d)) =
      ∑ p ∈ (Finset.Ioc 0 N).sigma (fun m ↦ m.divisors), g p.2 (p.1 / p.2) := by
    rw [Finset.sum_sigma]
  rw [h1, h2]
  refine Finset.sum_nbij' (fun q ↦ ⟨q.1 * q.2, q.1⟩) (fun p ↦ ⟨p.2, p.1 / p.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨d, k⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors] at hq ⊢
    rcases hq with ⟨⟨hd0, _⟩, ⟨hk0, hk_fl⟩⟩
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
    have hk_le : (k : ℝ) ≤ x / d := (Nat.cast_le.mpr hk_fl).trans (Nat.floor_le (by positivity))
    have hdk_le : ((d * k : ℕ) : ℝ) ≤ x := by
      push_cast
      rw [le_div_iff₀ hdpos] at hk_le
      linarith
    exact ⟨⟨Nat.mul_pos hd0 hk0, Nat.le_floor hdk_le⟩,
      ⟨dvd_mul_right d k, (Nat.mul_pos hd0 hk0).ne'⟩⟩
  · rintro ⟨m, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Ioc, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hm0, hmN⟩, ⟨hdvd, _⟩⟩
    have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd hm0
    have hdpos : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
    have hk0 : 0 < m / d := Nat.div_pos (Nat.le_of_dvd hm0 hdvd) hd0
    have hdk_eq : d * (m / d) = m := Nat.mul_div_cancel' hdvd
    have hk_le : ((m / d : ℕ) : ℝ) ≤ x / d := by
      rw [le_div_iff₀ hdpos]
      have hm_le : (m : ℝ) ≤ x := (Nat.cast_le.mpr hmN).trans (Nat.floor_le hx)
      have hcast : (d : ℝ) * ((m / d : ℕ) : ℝ) = (m : ℝ) := by exact_mod_cast hdk_eq
      linarith
    exact ⟨⟨hd0, (Nat.le_of_dvd hm0 hdvd).trans hmN⟩, ⟨hk0, Nat.le_floor hk_le⟩⟩
  · rintro ⟨d, k⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_Ioc] at hq
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left k hq.1.1))
  · rintro ⟨m, d⟩ hp
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp
    exact Sigma.ext (Nat.mul_div_cancel' hp.2.1) (heq_of_eq rfl)
  · rintro ⟨d, k⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_Ioc] at hq
    rw [Nat.mul_div_cancel_left k hq.1.1]

private lemma sum_divisors_moebius_real (m : ℕ) :
    (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ)) = if m = 1 then 1 else 0 := by
  have h1 : ((μ : ArithmeticFunction ℝ) * (ζ : ArithmeticFunction ℝ)) m =
      ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (fun d k ↦ (μ : ArithmeticFunction ℝ) d * (ζ : ArithmeticFunction ℝ) k)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rcases Nat.mem_divisors.mp hd with ⟨hdvd, hm0⟩
    have hk0 : m / d ≠ 0 := (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hm0) hdvd)
      (Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hm0))).ne'
    simp [ArithmeticFunction.intCoe_apply, ArithmeticFunction.natCoe_apply, hk0]
  rw [← h1, ArithmeticFunction.coe_moebius_mul_coe_zeta, ArithmeticFunction.one_apply]

private lemma sum_divisors_moebius_mul_log_div (m : ℕ) :
    (∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log ((m : ℝ) / d)) =
      ArithmeticFunction.vonMangoldt m := by
  have h1 : ((μ : ArithmeticFunction ℝ) * ArithmeticFunction.log) m =
      ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) * Real.log ((m : ℝ) / d) := by
    rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
      (fun d k ↦ (μ : ArithmeticFunction ℝ) d * ArithmeticFunction.log k)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    rcases Nat.mem_divisors.mp hd with ⟨hdvd, hm0⟩
    have hd0 : (d : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.pos_of_dvd_of_pos hdvd (Nat.pos_of_ne_zero hm0)).ne'
    have hcast : ((m / d : ℕ) : ℝ) = (m : ℝ) / (d : ℝ) := Nat.cast_div hdvd hd0
    simp only [ArithmeticFunction.intCoe_apply, ArithmeticFunction.log_apply, hcast]
  rw [← h1, ArithmeticFunction.moebius_mul_log_eq_vonMangoldt]

/-- The Tatuzawa–Iseki Möbius inversion identity with logarithmic weights. -/
theorem tatuzawa_iseki_identity {E : Type*} [AddCommGroup E] [Module ℝ E]
    (F : ℝ → E) {x : ℝ} (hx : 1 ≤ x) :
    Real.log x • F x +
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.vonMangoldt n • F (x / n) =
      ∑ d ∈ Finset.Ioc 0 ⌊x⌋₊,
        (ArithmeticFunction.moebius d : ℝ) •
          (Real.log (x / d) • ∑ k ∈ Finset.Ioc 0 ⌊x / d⌋₊, F (x / (d * k))) := by
  have hx0 : 0 < x := by linarith
  have hrewrite :
      (∑ d ∈ Finset.Ioc 0 ⌊x⌋₊,
        (ArithmeticFunction.moebius d : ℝ) •
          (Real.log (x / d) • ∑ k ∈ Finset.Ioc 0 ⌊x / d⌋₊, F (x / (d * k)))) =
      ∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, ∑ k ∈ Finset.Ioc 0 ⌊x / d⌋₊,
        ((ArithmeticFunction.moebius d : ℝ) * Real.log (x / d)) • F (x / ((d * k : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.smul_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [smul_smul, Nat.cast_mul]
  rw [hrewrite, sum_Ioc_double_eq_sum_divisors _ hx0.le]
  have hinner : ∀ m ∈ Finset.Ioc 0 ⌊x⌋₊,
      (∑ d ∈ m.divisors,
        ((ArithmeticFunction.moebius d : ℝ) * Real.log (x / d)) •
          F (x / ((d * (m / d) : ℕ) : ℝ))) =
      ((if m = 1 then (1 : ℝ) else 0) * Real.log (x / m)) • F (x / m) +
        ArithmeticFunction.vonMangoldt m • F (x / m) := by
    intro m hm
    have hm0 : 0 < m := (Finset.mem_Ioc.mp hm).1
    have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm0
    have hterm : ∀ d ∈ m.divisors,
        ((ArithmeticFunction.moebius d : ℝ) * Real.log (x / d)) •
            F (x / ((d * (m / d) : ℕ) : ℝ)) =
          (((ArithmeticFunction.moebius d : ℝ) * Real.log (x / m)) +
            ((ArithmeticFunction.moebius d : ℝ) * Real.log ((m : ℝ) / d))) • F (x / m) := by
      intro d hd
      have hdvd : d ∣ m := (Nat.mem_divisors.mp hd).1
      have hd0 : 0 < d := Nat.pos_of_dvd_of_pos hdvd hm0
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
      have hdk : ((d * (m / d) : ℕ) : ℝ) = (m : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' hdvd
      have hdiv_eq : x / (d : ℝ) = (x / (m : ℝ)) * ((m : ℝ) / (d : ℝ)) := by
        field_simp [hm_pos.ne', hd_pos.ne']
      have hlog_eq : Real.log (x / d) = Real.log (x / m) + Real.log ((m : ℝ) / d) := by
        rw [hdiv_eq, Real.log_mul (div_pos hx0 hm_pos).ne' (div_pos hm_pos hd_pos).ne']
      rw [hdk, hlog_eq, mul_add]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_smul, Finset.sum_add_distrib,
      ← Finset.sum_mul, sum_divisors_moebius_real, sum_divisors_moebius_mul_log_div, add_smul]
  rw [Finset.sum_congr rfl hinner, Finset.sum_add_distrib]
  have h1_mem : 1 ∈ Finset.Ioc 0 ⌊x⌋₊ :=
    Finset.mem_Ioc.mpr ⟨zero_lt_one, Nat.le_floor (by exact_mod_cast hx)⟩
  have hfirst :
      (∑ m ∈ Finset.Ioc 0 ⌊x⌋₊,
        ((if m = 1 then (1 : ℝ) else 0) * Real.log (x / m)) • F (x / m)) =
      Real.log x • F x := by
    rw [Finset.sum_eq_single 1]
    · simp
    · intro m _ hm1; simp [hm1]
    · intro habs; exact absurd h1_mem habs
  rw [hfirst]

/-! ### Selberg's Asymptotic Formula -/

/-- Selberg's decomposition $\Lambda_2(n) = (\Lambda * \Lambda)(n) + \Lambda(n) \log n$. -/
theorem selbergLambdaTwo_eq (n : ℕ) :
    ArithmeticFunction.selbergLambdaTwo n =
      (Λ * Λ) n + Λ n * Real.log n :=
  ArithmeticFunction.selbergLambdaTwo_eq_vonMangoldt_mul_add n

/-- Selberg's asymptotic formula $\sum_{n \le x} \Lambda_2(n) = 2x \log x + \mathcal{O}(x)$. -/
theorem selberg_asymptotic_formula :
    (fun x : ℝ ↦ (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ArithmeticFunction.selbergLambdaTwo n) -
      2 * x * Real.log x) =O[atTop] (fun x : ℝ ↦ x) :=
  ArithmeticFunction.sum_Ioc_selbergLambdaTwo_sub_isBigO

/-- Summatory asymptotic
$\sum_{n \le x} (\Lambda(n) + \Theta(n)) = 2x + \mathcal{O}(x / \log x)$. -/
theorem selberg_vonMangoldt_add_theta_asymptotic :
    (fun x : ℝ ↦
      (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
        (ArithmeticFunction.vonMangoldt n + ArithmeticFunction.selbergTheta n)) - 2 * x)
      =O[atTop] (fun x : ℝ ↦ x / Real.log x) := by
  exact ArithmeticFunction.sum_Ioc_vonMangoldt_add_selbergTheta_sub_isBigO

/-! ### Divisor Sum and Integral Bounds for $\mathcal{F}$, $g$, and $\mathcal{H}$ -/

/-- Exact divisor identity $\sum_{n \le x} \mathcal{F}(x / n) = \log x$ for $x \ge 1$. -/
theorem sum_Ioc_mertensLogAvg_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, mertensLogAvg (x / n) = Real.log x := by
  have hx0 : 0 ≤ x := by linarith
  have hrewrite : (∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, mertensLogAvg (x / n)) =
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, ∑ k ∈ Finset.Ioc 0 ⌊x / n⌋₊,
        (ArithmeticFunction.moebius k : ℝ) * Real.log (x / ((n * k : ℕ) : ℝ)) := by
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [mertensLogAvg_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [div_div, Nat.cast_mul]
  rw [hrewrite, sum_Ioc_double_eq_sum_divisors _ hx0]
  have hinner : ∀ m ∈ Finset.Ioc 0 ⌊x⌋₊,
      (∑ n ∈ m.divisors,
        (ArithmeticFunction.moebius (m / n) : ℝ) * Real.log (x / ((n * (m / n) : ℕ) : ℝ))) =
      (if m = 1 then (1 : ℝ) else 0) * Real.log (x / m) := by
    intro m _
    have hterm : ∀ n ∈ m.divisors,
        (ArithmeticFunction.moebius (m / n) : ℝ) * Real.log (x / ((n * (m / n) : ℕ) : ℝ)) =
          (ArithmeticFunction.moebius (m / n) : ℝ) * Real.log (x / m) := by
      intro n hn
      have hcast : ((n * (m / n) : ℕ) : ℝ) = (m : ℝ) := by
        exact_mod_cast Nat.mul_div_cancel' (Nat.mem_divisors.mp hn).1
      rw [hcast]
    have hdiv_sum : (∑ n ∈ m.divisors, (ArithmeticFunction.moebius (m / n) : ℝ)) =
        ∑ d ∈ m.divisors, (ArithmeticFunction.moebius d : ℝ) := by
      refine Finset.sum_bij (fun n _ ↦ m / n) ?_ ?_ ?_ ?_
      · intro n hn
        rcases Nat.mem_divisors.mp hn with ⟨hdvd, hm0⟩
        exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hm0⟩
      · intro n₁ hn₁ n₂ hn₂ heq
        have h1 := Nat.mul_div_cancel' (Nat.mem_divisors.mp hn₁).1
        have h2 := Nat.mul_div_cancel' (Nat.mem_divisors.mp hn₂).1
        rw [heq] at h1
        exact Nat.eq_of_mul_eq_mul_right
          (Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hn₂).2)
            (Nat.mem_divisors.mp hn₂).1)
            (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hn₂).1
              (Nat.pos_of_ne_zero (Nat.mem_divisors.mp hn₂).2)))
          (h1.trans h2.symm)
      · intro d hd
        rcases Nat.mem_divisors.mp hd with ⟨hdvd, hm0⟩
        refine ⟨m / d, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hdvd, hm0⟩, ?_⟩
        exact Nat.div_div_self hdvd hm0
      · intro _ _; rfl
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, hdiv_sum, sum_divisors_moebius_real]
  rw [Finset.sum_congr rfl hinner, Finset.sum_eq_single 1]
  · simp
  · intro m _ hm1; simp [hm1]
  · intro habs
    exact absurd (Finset.mem_Ioc.mpr ⟨zero_lt_one, Nat.le_floor (by exact_mod_cast hx)⟩) habs

/-- Asymptotic estimate $\sum_{n \le x} \mathcal{F}(x / n) = \mathcal{O}(\log x)$. -/
theorem sum_Ioc_mertensLogAvg_div_isBigO :
    (fun x : ℝ ↦ ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊, mertensLogAvg (x / n)) =O[atTop] Real.log := by
  refine (isBigO_refl Real.log atTop).congr' ?_ EventuallyEq.rfl
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  exact (sum_Ioc_mertensLogAvg_div_eq_log hx).symm

private lemma intervalIntegrable_mertensLogAvg_div {x a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    IntervalIntegrable (fun t ↦ mertensLogAvg (x / t)) volume a b := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
  rw [Set.uIcc_of_le hab] at ht
  have ht0 : t ≠ 0 := by linarith [ht.1]
  exact (continuous_mertensLogAvg.continuousAt.comp
    ((continuousAt_const).div continuousAt_id ht0)).continuousWithinAt

private lemma abs_integral_mertensLogAvg_div_le {x : ℝ} (hx : 1 ≤ x) :
    |∫ t in (1 : ℝ)..x, mertensLogAvg (x / t)| ≤ 4 * x := by
  set N := ⌊x⌋₊
  have hN1 : 1 ≤ N := Nat.le_floor (by exact_mod_cast hx)
  have hN1_real : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_le : (N : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hx_lt : x < (N : ℝ) + 1 := Nat.lt_floor_add_one x
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN1
  have hint_1N : IntervalIntegrable (fun t ↦ mertensLogAvg (x / t)) volume 1 N :=
    intervalIntegrable_mertensLogAvg_div zero_lt_one hN1_real
  have hint_Nx : IntervalIntegrable (fun t ↦ mertensLogAvg (x / t)) volume N x :=
    intervalIntegrable_mertensLogAvg_div hN_pos hN_le
  have hsplit_int : (∫ t in (1 : ℝ)..x, mertensLogAvg (x / t)) =
      (∫ t in (1 : ℝ)..(N : ℝ), mertensLogAvg (x / t)) +
        ∫ t in (N : ℝ)..x, mertensLogAvg (x / t) :=
    (intervalIntegral.integral_add_adjacent_intervals hint_1N hint_Nx).symm
  have htail_int : |∫ t in (N : ℝ)..x, mertensLogAvg (x / t)| ≤ x := by
    calc |∫ t in (N : ℝ)..x, mertensLogAvg (x / t)|
        ≤ ∫ t in (N : ℝ)..x, |mertensLogAvg (x / t)| :=
          intervalIntegral.abs_integral_le_integral_abs hN_le
      _ ≤ ∫ _ in (N : ℝ)..x, (x / (N : ℝ)) := by
          refine intervalIntegral.integral_mono_on hN_le hint_Nx.norm intervalIntegrable_const
            fun t ht ↦ ?_
          have ht_pos : 0 < t := by linarith [ht.1]
          calc |mertensLogAvg (x / t)| ≤ x / t :=
                abs_mertensLogAvg_le (div_nonneg (by linarith) ht_pos.le)
            _ ≤ x / (N : ℝ) := div_le_div_of_nonneg_left (by linarith) hN_pos ht.1
      _ = (x - (N : ℝ)) * (x / (N : ℝ)) := by rw [intervalIntegral.integral_const]; ring
      _ ≤ 1 * (x / 1) := by
          have hdiv_le : x / (N : ℝ) ≤ x / 1 :=
            div_le_div_of_nonneg_left (by linarith) zero_lt_one hN1_real
          have hdiv_nn : 0 ≤ x / (N : ℝ) := div_nonneg (by linarith) hN_pos.le
          nlinarith
      _ = x := by ring
  have hsum_Ico : (∑ n ∈ Finset.Ico 1 N, mertensLogAvg (x / n)) + mertensLogAvg (x / N) =
      Real.log x := by
    have hIoc : Finset.Ioc 0 N = insert N (Finset.Ico 1 N) := by
      ext k; simp only [Finset.mem_Ioc, Finset.mem_insert, Finset.mem_Ico]; omega
    have hnot : N ∉ Finset.Ico 1 N := by simp
    rw [← sum_Ioc_mertensLogAvg_div_eq_log hx, hIoc, Finset.sum_insert hnot, add_comm]
  have hblock : ∀ n ∈ Finset.Ico 1 N,
      |(∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), mertensLogAvg (x / t)) - mertensLogAvg (x / n)| ≤
        x / (n : ℝ) - x / ((n + 1 : ℕ) : ℝ) := by
    intro n hn
    rcases Finset.mem_Ico.mp hn with ⟨hn1, hnN⟩
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
    have hle_np1 : (n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ n
    have hnp1_le_x : ((n + 1 : ℕ) : ℝ) ≤ x :=
      (Nat.cast_le.mpr hnN).trans hN_le
    have hint_n := intervalIntegrable_mertensLogAvg_div (x := x) hn_pos hle_np1
    have hconst : (∫ _ in (n : ℝ)..((n + 1 : ℕ) : ℝ), mertensLogAvg (x / n)) =
        mertensLogAvg (x / n) := by
      rw [intervalIntegral.integral_const, Nat.cast_add, Nat.cast_one]
      ring
    rw [← hconst, ← intervalIntegral.integral_sub hint_n intervalIntegrable_const]
    calc |∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), (mertensLogAvg (x / t) - mertensLogAvg (x / n))|
        ≤ ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), |mertensLogAvg (x / t) - mertensLogAvg (x / n)| :=
          intervalIntegral.abs_integral_le_integral_abs hle_np1
      _ ≤ ∫ _ in (n : ℝ)..((n + 1 : ℕ) : ℝ), (x / (n : ℝ) - x / ((n + 1 : ℕ) : ℝ)) := by
          refine intervalIntegral.integral_mono_on hle_np1
            (hint_n.sub intervalIntegrable_const).norm intervalIntegrable_const fun t ht ↦ ?_
          have ht_pos : 0 < t := by linarith [ht.1]
          have h1 : 1 ≤ x / t := (one_le_div ht_pos).mpr (ht.2.trans hnp1_le_x)
          have h2 : x / t ≤ x / (n : ℝ) := div_le_div_of_nonneg_left (by linarith) hn_pos ht.1
          have h3 : x / ((n + 1 : ℕ) : ℝ) ≤ x / t :=
            div_le_div_of_nonneg_left (by linarith) ht_pos ht.2
          rw [abs_sub_comm]
          exact (abs_mertensLogAvg_sub_le h1 h2).trans (sub_le_sub_left h3 (x / (n : ℝ)))
      _ = x / (n : ℝ) - x / ((n + 1 : ℕ) : ℝ) := by
          rw [intervalIntegral.integral_const, Nat.cast_add, Nat.cast_one]
          ring
  have h1N_eq : (∫ t in (1 : ℝ)..(N : ℝ), mertensLogAvg (x / t)) =
      ∑ n ∈ Finset.Ico 1 N, ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), mertensLogAvg (x / t) := by
    have hadj := intervalIntegral.sum_integral_adjacent_intervals
      (f := fun t ↦ mertensLogAvg (x / t)) (a := fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ)) (n := N - 1)
      fun k _ ↦ intervalIntegrable_mertensLogAvg_div (x := x) (by positivity)
        (by exact_mod_cast Nat.le_succ (k + 1))
    have hshift : (∑ k ∈ Finset.range (N - 1),
        ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 1 + 1 : ℕ) : ℝ), mertensLogAvg (x / t)) =
        ∑ n ∈ Finset.Ico 1 N, ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), mertensLogAvg (x / t) := by
      rw [Finset.range_eq_Ico, Finset.sum_Ico_add' (fun n : ℕ ↦
        ∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), mertensLogAvg (x / t)) 0 (N - 1) 1,
        zero_add, Nat.sub_add_cancel hN1]
    have h0 : (((0 + 1 : ℕ) : ℝ)) = 1 := by norm_num
    have hn_end : (((N - 1 + 1 : ℕ) : ℝ)) = (N : ℝ) := by
      congr 1; omega
    rw [hshift, h0, hn_end] at hadj
    exact hadj.symm
  have h1N_err :
      |(∫ t in (1 : ℝ)..(N : ℝ), mertensLogAvg (x / t)) -
        ∑ n ∈ Finset.Ico 1 N, mertensLogAvg (x / n)| ≤ x := by
    rw [h1N_eq, ← Finset.sum_sub_distrib]
    calc |∑ n ∈ Finset.Ico 1 N,
            ((∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), mertensLogAvg (x / t)) - mertensLogAvg (x / n))|
        ≤ ∑ n ∈ Finset.Ico 1 N,
            |(∫ t in (n : ℝ)..((n + 1 : ℕ) : ℝ), mertensLogAvg (x / t)) - mertensLogAvg (x / n)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Finset.Ico 1 N, (x / (n : ℝ) - x / ((n + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum hblock
      _ = x / (1 : ℕ) - x / (N : ℕ) := by
          have htele := Finset.sum_Ico_sub (fun k : ℕ ↦ x / (k : ℝ)) hN1
          have hneg : -(∑ n ∈ Finset.Ico 1 N, (x / ((n + 1 : ℕ) : ℝ) - x / (n : ℝ))) =
              ∑ n ∈ Finset.Ico 1 N, (x / (n : ℝ) - x / ((n + 1 : ℕ) : ℝ)) := by
            rw [← Finset.sum_neg_distrib]
            exact Finset.sum_congr rfl fun n _ ↦ neg_sub _ _
          linarith
      _ ≤ x := by
          have hnn : 0 ≤ x / (N : ℝ) := div_nonneg (by linarith) hN_pos.le
          simp only [Nat.cast_one, div_one]
          linarith
  have hlast_term : |mertensLogAvg (x / N)| ≤ x := by
    calc |mertensLogAvg (x / N)| ≤ x / (N : ℝ) :=
          abs_mertensLogAvg_le (div_nonneg (by linarith) hN_pos.le)
      _ ≤ x / 1 := div_le_div_of_nonneg_left (by linarith) zero_lt_one hN1_real
      _ = x := div_one x
  have hlog_bd : |Real.log x| ≤ x := by
    rw [abs_of_nonneg (Real.log_nonneg hx)]
    linarith [Real.log_le_sub_one_of_pos (by linarith : 0 < x)]
  have hdecomp : (∫ t in (1 : ℝ)..x, mertensLogAvg (x / t)) =
      ((∫ t in (1 : ℝ)..(N : ℝ), mertensLogAvg (x / t)) -
        ∑ n ∈ Finset.Ico 1 N, mertensLogAvg (x / n)) +
      (∫ t in (N : ℝ)..x, mertensLogAvg (x / t)) -
      mertensLogAvg (x / N) + Real.log x := by
    linarith
  rw [hdecomp]
  have htri1 := abs_sub
    (((∫ t in (1 : ℝ)..(N : ℝ), mertensLogAvg (x / t)) -
      ∑ n ∈ Finset.Ico 1 N, mertensLogAvg (x / n)) +
      (∫ t in (N : ℝ)..x, mertensLogAvg (x / t)))
    (mertensLogAvg (x / N))
  have htri2 := abs_add_le
    ((∫ t in (1 : ℝ)..(N : ℝ), mertensLogAvg (x / t)) -
      ∑ n ∈ Finset.Ico 1 N, mertensLogAvg (x / n))
    (∫ t in (N : ℝ)..x, mertensLogAvg (x / t))
  have htri3 := abs_add_le
    (((∫ t in (1 : ℝ)..(N : ℝ), mertensLogAvg (x / t)) -
      ∑ n ∈ Finset.Ico 1 N, mertensLogAvg (x / n)) +
      (∫ t in (N : ℝ)..x, mertensLogAvg (x / t)) -
      mertensLogAvg (x / N))
    (Real.log x)
  linarith

/-- Integral bound $\int_1^x \mathcal{F}(x / t)\,dt = \mathcal{O}(x)$ as $x \to \infty$. -/
theorem integral_mertensLogAvg_div_isBigO :
    (fun x : ℝ ↦ ∫ t in (1 : ℝ)..x, mertensLogAvg (x / t)) =O[atTop] (fun x : ℝ ↦ x) := by
  refine IsBigO.of_bound 4 ?_
  filter_upwards [eventually_ge_atTop (1 : ℝ)] with x hx
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (by linarith : 0 < x)]
  exact abs_integral_mertensLogAvg_div_le hx

private lemma abs_integral_zero_logCoordMertensAvg_le {u₂ : ℝ} (hu₂ : 0 ≤ u₂) :
    |∫ u in (0 : ℝ)..u₂, logCoordMertensAvg u| ≤ 4 := by
  let φ : ℝ → ℝ := fun u ↦ Real.exp (u₂ - u)
  let φ' : ℝ → ℝ := fun u ↦ -Real.exp (u₂ - u)
  let f : ℝ → ℝ := fun t ↦ mertensLogAvg (Real.exp u₂ / t)
  have hφ_deriv : ∀ u ∈ Set.uIcc (0 : ℝ) u₂, HasDerivAt φ (φ' u) u := by
    intro u _
    have hsub : HasDerivAt (fun s : ℝ ↦ u₂ - s) (0 - 1) u :=
      (hasDerivAt_const u u₂).sub (hasDerivAt_id u)
    rw [zero_sub] at hsub
    have hcomp_deriv := (Real.hasDerivAt_exp (u₂ - u)).comp u hsub
    rw [mul_neg_one] at hcomp_deriv
    exact hcomp_deriv
  have hφ'_cont : ContinuousOn φ' (Set.uIcc (0 : ℝ) u₂) :=
    (Real.continuous_exp.comp (continuous_const.sub continuous_id)).neg.continuousOn
  have hf_cont : ContinuousOn f (φ '' Set.uIcc (0 : ℝ) u₂) := by
    refine ContinuousOn.mono ?_ (fun t ht ↦ ?_) (s := Set.Ioi (0 : ℝ))
    · refine ContinuousOn.comp continuous_mertensLogAvg.continuousOn ?_ (fun _ _ ↦ Set.mem_univ _)
      exact continuousOn_const.div continuousOn_id fun t ht ↦ (Set.mem_Ioi.mp ht).ne'
    · rcases ht with ⟨u, _, rfl⟩
      exact Real.exp_pos _
  have hcomp := intervalIntegral.integral_comp_mul_deriv' hφ_deriv hφ'_cont hf_cont
  have hφ0 : φ 0 = Real.exp u₂ := by simp [φ]
  have hφu₂ : φ u₂ = 1 := by simp [φ]
  rw [hφ0, hφu₂, intervalIntegral.integral_symm 1 (Real.exp u₂)] at hcomp
  have hlhs_eq : (∫ u in (0 : ℝ)..u₂, (f ∘ φ) u * φ' u) =
      (-Real.exp u₂) * ∫ u in (0 : ℝ)..u₂, logCoordMertensAvg u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u _ ↦ ?_
    dsimp [Function.comp, f, φ, φ']
    have hexp_div : Real.exp u₂ / Real.exp (u₂ - u) = Real.exp u := by
      rw [← Real.exp_sub]
      ring_nf
    rw [hexp_div, logCoordMertensAvg_apply, sub_eq_add_neg, Real.exp_add]
    ring
  rw [hlhs_eq] at hcomp
  have hmain : Real.exp u₂ * |∫ u in (0 : ℝ)..u₂, logCoordMertensAvg u| ≤ Real.exp u₂ * 4 := by
    have habs : |(-Real.exp u₂) * ∫ u in (0 : ℝ)..u₂, logCoordMertensAvg u| =
        Real.exp u₂ * |∫ u in (0 : ℝ)..u₂, logCoordMertensAvg u| := by
      rw [abs_mul, abs_neg, abs_of_pos (Real.exp_pos u₂)]
    rw [← habs, hcomp, abs_neg, mul_comm]
    exact abs_integral_mertensLogAvg_div_le (Real.one_le_exp hu₂)
  exact (mul_le_mul_iff_of_pos_left (Real.exp_pos u₂)).mp hmain

/-- Uniform bound on integrals $\int_{u_1}^{u_2} g(u)\,du$ for $u_1, u_2 \ge 0$. -/
theorem exists_bound_abs_integral_logCoordMertensAvg :
    ∃ M₀ : ℝ, 0 < M₀ ∧ ∀ u₁ u₂ : ℝ, 0 ≤ u₁ → 0 ≤ u₂ →
      |∫ u in u₁..u₂, logCoordMertensAvg u| ≤ M₀ := by
  refine ⟨8, by norm_num, fun u₁ u₂ hu₁ hu₂ ↦ ?_⟩
  have hint1 : IntervalIntegrable logCoordMertensAvg volume 0 u₁ :=
    continuous_logCoordMertensAvg.intervalIntegrable 0 u₁
  have hint2 : IntervalIntegrable logCoordMertensAvg volume u₁ u₂ :=
    continuous_logCoordMertensAvg.intervalIntegrable u₁ u₂
  have hsub : (∫ u in u₁..u₂, logCoordMertensAvg u) =
      (∫ u in (0 : ℝ)..u₂, logCoordMertensAvg u) - ∫ u in (0 : ℝ)..u₁, logCoordMertensAvg u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, add_sub_cancel_left]
  rw [hsub]
  calc |(∫ u in (0 : ℝ)..u₂, logCoordMertensAvg u) - ∫ u in (0 : ℝ)..u₁, logCoordMertensAvg u|
      ≤ |∫ u in (0 : ℝ)..u₂, logCoordMertensAvg u| + |∫ u in (0 : ℝ)..u₁, logCoordMertensAvg u| :=
        abs_sub _ _
    _ ≤ 4 + 4 := add_le_add (abs_integral_zero_logCoordMertensAvg_le hu₂)
        (abs_integral_zero_logCoordMertensAvg_le hu₁)
    _ = 8 := by norm_num

private lemma intervalIntegrable_scaledMertensLogAvg_div_sqrt {x : ℝ} (hx : 0 ≤ x) :
    IntervalIntegrable (fun y ↦ scaledMertensLogAvg y / Real.sqrt y) volume 0 x := by
  have hrpow_int : IntervalIntegrable (fun y : ℝ ↦ y ^ (-(1 / 2 : ℝ))) volume 0 x :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  refine hrpow_int.mono_fun' ?_ ?_
  · have hcont : ContinuousOn (fun y ↦ scaledMertensLogAvg y / Real.sqrt y) (Set.uIoc 0 x) := by
      rw [Set.uIoc_of_le hx]
      refine continuous_scaledMertensLogAvg.continuousOn.div Real.continuous_sqrt.continuousOn ?_
      intro y hy
      exact (Real.sqrt_pos.mpr (Set.mem_Ioc.mp hy).1).ne'
    exact hcont.aestronglyMeasurable measurableSet_uIoc
  · rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_uIoc, Set.uIoc_of_le hx]
    refine Filter.Eventually.of_forall fun y hy ↦ ?_
    have hy0 : 0 < y := (Set.mem_Ioc.mp hy).1
    rw [Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr hy0),
      Real.rpow_neg hy0.le, ← Real.sqrt_eq_rpow, inv_eq_one_div]
    exact div_le_div_of_nonneg_right (abs_scaledMertensLogAvg_le_one y) (Real.sqrt_nonneg y)

private lemma intervalIntegrable_scaledMertensLogAvg_div_sqrt_of_nonneg {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) :
    IntervalIntegrable (fun y ↦ scaledMertensLogAvg y / Real.sqrt y) volume a b := by
  have hmax : IntervalIntegrable (fun y ↦ scaledMertensLogAvg y / Real.sqrt y) volume 0 (max a b) :=
    intervalIntegrable_scaledMertensLogAvg_div_sqrt (le_max_of_le_left ha)
  refine hmax.mono_set ?_
  rw [Set.uIcc_of_le (le_max_of_le_left ha)]
  exact Set.uIcc_subset_Icc ⟨ha, le_max_left a b⟩ ⟨hb, le_max_right a b⟩

private lemma abs_integral_pos_scaledMertensLogAvg_div_sqrt_le {a b : ℝ}
    (ha : 0 < a) (hab : a ≤ b) :
    |∫ y in a..b, scaledMertensLogAvg y / Real.sqrt y| ≤ 16 := by
  let ψ : ℝ → ℝ := fun u ↦ u ^ 2
  let ψ' : ℝ → ℝ := fun u ↦ 2 * u
  let h : ℝ → ℝ := fun y ↦ scaledMertensLogAvg y / Real.sqrt y
  have hψ_deriv : ∀ u ∈ Set.uIcc (Real.sqrt a) (Real.sqrt b), HasDerivAt ψ (ψ' u) u := by
    intro u _
    simpa [ψ, ψ'] using (hasDerivAt_pow 2 u)
  have hψ'_cont : ContinuousOn ψ' (Set.uIcc (Real.sqrt a) (Real.sqrt b)) :=
    (continuous_const.mul continuous_id).continuousOn
  have hh_cont : ContinuousOn h (ψ '' Set.uIcc (Real.sqrt a) (Real.sqrt b)) := by
    refine ContinuousOn.mono ?_ (fun y hy ↦ ?_) (s := Set.Ioi (0 : ℝ))
    · refine continuous_scaledMertensLogAvg.continuousOn.div
        Real.continuous_sqrt.continuousOn ?_
      intro y hy
      have hy0 : 0 < y := Set.mem_Ioi.mp hy
      exact (Real.sqrt_pos.mpr hy0).ne'
    · rcases hy with ⟨u, hu, rfl⟩
      rw [Set.uIcc_of_le (Real.sqrt_le_sqrt hab)] at hu
      have hu0 : 0 < u := (Real.sqrt_pos.mpr ha).trans_le hu.1
      exact sq_pos_of_pos hu0
  have hcomp := intervalIntegral.integral_comp_mul_deriv' hψ_deriv hψ'_cont hh_cont
  have hψa : ψ (Real.sqrt a) = a := Real.sq_sqrt ha.le
  have hψb : ψ (Real.sqrt b) = b := Real.sq_sqrt (ha.le.trans hab)
  rw [hψa, hψb] at hcomp
  have hlhs : (∫ u in (Real.sqrt a)..(Real.sqrt b), (h ∘ ψ) u * ψ' u) =
      2 * ∫ u in (Real.sqrt a)..(Real.sqrt b), logCoordMertensAvg u := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun u hu ↦ ?_
    rw [Set.uIcc_of_le (Real.sqrt_le_sqrt hab)] at hu
    have hu0 : 0 < u := (Real.sqrt_pos.mpr ha).trans_le hu.1
    dsimp [Function.comp, h, ψ, ψ']
    rw [Real.sqrt_sq hu0.le, logCoordMertensAvg_eq_scaledMertensLogAvg_sq hu0.le]
    field_simp [hu0.ne']
  rw [hlhs] at hcomp
  have hint1 : IntervalIntegrable logCoordMertensAvg volume 0 (Real.sqrt a) :=
    continuous_logCoordMertensAvg.intervalIntegrable 0 (Real.sqrt a)
  have hint2 : IntervalIntegrable logCoordMertensAvg volume (Real.sqrt a) (Real.sqrt b) :=
    continuous_logCoordMertensAvg.intervalIntegrable (Real.sqrt a) (Real.sqrt b)
  have hsub : (∫ u in (Real.sqrt a)..(Real.sqrt b), logCoordMertensAvg u) =
      (∫ u in (0 : ℝ)..(Real.sqrt b), logCoordMertensAvg u) -
        ∫ u in (0 : ℝ)..(Real.sqrt a), logCoordMertensAvg u := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2, add_sub_cancel_left]
  rw [← hcomp, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hsub]
  have hb1 := abs_integral_zero_logCoordMertensAvg_le (Real.sqrt_nonneg b)
  have hb2 := abs_integral_zero_logCoordMertensAvg_le (Real.sqrt_nonneg a)
  have htri := abs_sub
    (∫ u in (0 : ℝ)..(Real.sqrt b), logCoordMertensAvg u)
    (∫ u in (0 : ℝ)..(Real.sqrt a), logCoordMertensAvg u)
  linarith

/-- Uniform bound on integrals $\int_{x_1}^{x_2} \mathcal{H}(y) / \sqrt{y}\,dy$ for
$x_1, x_2 \ge 0$. -/
theorem exists_bound_abs_integral_scaledMertensLogAvg_div_sqrt :
    ∃ M : ℝ, 0 < M ∧ ∀ x₁ x₂ : ℝ, 0 ≤ x₁ → 0 ≤ x₂ →
      |∫ y in x₁..x₂, scaledMertensLogAvg y / Real.sqrt y| ≤ M := by
  have hzero_bound : ∀ x : ℝ, 0 ≤ x →
      |∫ y in (0 : ℝ)..x, scaledMertensLogAvg y / Real.sqrt y| ≤ 17 := by
    intro x hx
    rcases hx.eq_or_lt with rfl | hx_pos
    · simp
    · let ε : ℝ := min (x / 2) (1 / 4)
      have hε_pos : 0 < ε := lt_min (half_pos hx_pos) (by norm_num)
      have hε_le_x : ε ≤ x := (min_le_left _ _).trans (by linarith)
      have hε_le_quarter : ε ≤ 1 / 4 := min_le_right _ _
      have hint_0ε := intervalIntegrable_scaledMertensLogAvg_div_sqrt hε_pos.le
      have hint_εx := intervalIntegrable_scaledMertensLogAvg_div_sqrt_of_nonneg hε_pos.le hx_pos.le
      have hsplit : (∫ y in (0 : ℝ)..x, scaledMertensLogAvg y / Real.sqrt y) =
          (∫ y in (0 : ℝ)..ε, scaledMertensLogAvg y / Real.sqrt y) +
            ∫ y in ε..x, scaledMertensLogAvg y / Real.sqrt y :=
        (intervalIntegral.integral_add_adjacent_intervals hint_0ε hint_εx).symm
      have hhead : |∫ y in (0 : ℝ)..ε, scaledMertensLogAvg y / Real.sqrt y| ≤ 1 := by
        have hrpow_int : IntervalIntegrable (fun y : ℝ ↦ y ^ (-(1 / 2 : ℝ))) volume 0 ε :=
          intervalIntegral.intervalIntegrable_rpow' (by norm_num)
        calc |∫ y in (0 : ℝ)..ε, scaledMertensLogAvg y / Real.sqrt y|
            ≤ ∫ y in (0 : ℝ)..ε, |scaledMertensLogAvg y / Real.sqrt y| :=
              intervalIntegral.abs_integral_le_integral_abs hε_pos.le
          _ ≤ ∫ y in (0 : ℝ)..ε, y ^ (-(1 / 2 : ℝ)) := by
              rw [intervalIntegral.integral_of_le hε_pos.le,
                intervalIntegral.integral_of_le hε_pos.le]
              refine MeasureTheory.setIntegral_mono_on hint_0ε.norm.1
                hrpow_int.1 measurableSet_Ioc fun y hy ↦ ?_
              have hy0 : 0 < y := (Set.mem_Ioc.mp hy).1
              rw [abs_div, abs_of_pos (Real.sqrt_pos.mpr hy0),
                Real.rpow_neg hy0.le, ← Real.sqrt_eq_rpow, inv_eq_one_div]
              exact div_le_div_of_nonneg_right (abs_scaledMertensLogAvg_le_one y)
                (Real.sqrt_nonneg y)
          _ = (ε ^ (-(1 / 2 : ℝ) + 1) - (0 : ℝ) ^ (-(1 / 2 : ℝ) + 1)) / (-(1 / 2 : ℝ) + 1) :=
              integral_rpow (Or.inl (by norm_num))
          _ = 2 * Real.sqrt ε := by
              have hhalf : -(1 / 2 : ℝ) + 1 = 1 / 2 := by norm_num
              rw [hhalf, Real.zero_rpow (by norm_num), sub_zero, ← Real.sqrt_eq_rpow]
              ring
          _ ≤ 1 := by
              have hsq : Real.sqrt ε ≤ 1 / 2 := by
                calc Real.sqrt ε ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hε_le_quarter
                  _ = 1 / 2 := by
                      rw [show (1 : ℝ) / 4 = (1 / 2) ^ 2 by norm_num,
                        Real.sqrt_sq (by norm_num)]
              linarith
      rw [hsplit]
      have htri := abs_add_le
        (∫ y in (0 : ℝ)..ε, scaledMertensLogAvg y / Real.sqrt y)
        (∫ y in ε..x, scaledMertensLogAvg y / Real.sqrt y)
      have htail := abs_integral_pos_scaledMertensLogAvg_div_sqrt_le hε_pos hε_le_x
      linarith
  refine ⟨34, by norm_num, fun x₁ x₂ hx₁ hx₂ ↦ ?_⟩
  have hint1 := intervalIntegrable_scaledMertensLogAvg_div_sqrt hx₁
  have hint12 := intervalIntegrable_scaledMertensLogAvg_div_sqrt_of_nonneg hx₁ hx₂
  have hsub : (∫ y in x₁..x₂, scaledMertensLogAvg y / Real.sqrt y) =
      (∫ y in (0 : ℝ)..x₂, scaledMertensLogAvg y / Real.sqrt y) -
        ∫ y in (0 : ℝ)..x₁, scaledMertensLogAvg y / Real.sqrt y := by
    rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint12, add_sub_cancel_left]
  rw [hsub]
  have htri := abs_sub
    (∫ y in (0 : ℝ)..x₂, scaledMertensLogAvg y / Real.sqrt y)
    (∫ y in (0 : ℝ)..x₁, scaledMertensLogAvg y / Real.sqrt y)
  have hb1 := hzero_bound x₂ hx₂
  have hb2 := hzero_bound x₁ hx₁
  linarith

/-! ### Quadratic Integral Bound -/

/-- Quadratic integral bound $\int_a^b f(x)\,dx \le \frac{1}{2} m (b - a)^2$ for nonnegative
functions vanishing at $a$ with derivative bounded by $m$. -/
theorem integral_le_half_mul_sq {f : ℝ → ℝ} {a b m : ℝ}
    (hab : a ≤ b) (hm : 0 ≤ m)
    (hf_cont : ContinuousOn f (Set.Icc a b))
    (hf_diff : ∀ x ∈ Set.Ioo a b, DifferentiableAt ℝ f x)
    (hf_nonneg : ∀ x ∈ Set.Icc a b, 0 ≤ f x)
    (hfa : f a = 0)
    (hf_deriv : ∀ x ∈ Set.Ioo a b, |deriv f x| ≤ m) :
    (∫ x in a..b, f x) ≤ 1 / 2 * m * (b - a) ^ 2 := by
  have hlinear : ∀ x ∈ Set.Icc a b, f x ≤ m * (x - a) := by
    intro x hx
    rcases hx.1.eq_or_lt with rfl | hax
    · simp [hfa]
    · have hcont_ax : ContinuousOn f (Set.Icc a x) :=
        hf_cont.mono (Set.Icc_subset_Icc_right hx.2)
      have hdiff_ax : ∀ y ∈ Set.Ioo a x, HasDerivAt f (deriv f y) y := by
        intro y hy
        exact (hf_diff y ⟨hy.1, hy.2.trans_le hx.2⟩).hasDerivAt
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope f (deriv f) hax hcont_ax hdiff_ax
      have hc_ab : c ∈ Set.Ioo a b := ⟨hc.1, hc.2.trans_le hx.2⟩
      have hderiv_le : deriv f c ≤ m := (le_abs_self _).trans (hf_deriv c hc_ab)
      have hnonneg_x : 0 ≤ f x := hf_nonneg x hx
      have hm_mul_nn : 0 ≤ m * (x - a) := mul_nonneg hm (sub_nonneg.mpr hx.1)
      rw [hslope, hfa, sub_zero, div_le_iff₀ (sub_pos.mpr hax)] at hderiv_le
      linarith
  have hint_upper : IntervalIntegrable (fun x : ℝ ↦ m * (x - a)) volume a b :=
    ((continuous_id.sub continuous_const).const_mul m).intervalIntegrable a b
  have hint_eval : (∫ x in a..b, m * (x - a)) = 1 / 2 * m * (b - a) ^ 2 := by
    let F : ℝ → ℝ := fun x ↦ 1 / 2 * m * (x - a) ^ 2
    have hF : ∀ x ∈ Set.uIcc a b, HasDerivAt F (m * (x - a)) x := by
      intro x _
      have hsub : HasDerivAt (fun s : ℝ ↦ s - a) (1 - 0) x :=
        (hasDerivAt_id x).sub (hasDerivAt_const x a)
      rw [sub_zero] at hsub
      have hpow : HasDerivAt (fun s : ℝ ↦ (s - a) ^ 2) (2 * (x - a) ^ 1 * 1) x :=
        hsub.pow 2
      have hmul := hpow.const_mul (1 / 2 * m)
      have heq : 1 / 2 * m * (2 * (x - a) ^ 1 * 1) = m * (x - a) := by ring
      exact heq ▸ hmul
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hint_upper]
    simp [F]
  calc (∫ x in a..b, f x)
      ≤ ∫ x in a..b, m * (x - a) :=
        intervalIntegral.integral_mono_on hab (hf_cont.intervalIntegrable_of_Icc hab)
          hint_upper hlinear
    _ = 1 / 2 * m * (b - a) ^ 2 := hint_eval

end Papers.arxiv_2302_12218
