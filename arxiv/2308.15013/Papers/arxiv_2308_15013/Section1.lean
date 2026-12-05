module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taekyun Kim, Dae San Kim, "Some identities
   on degenerate harmonic and degenerate higher-order harmonic numbers", arXiv:2308.15013,
   https://arxiv.org/abs/2308.15013. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import PaperLib.Combinatorics.Enumerative.DegenerateStirling
public import PaperLib.NumberTheory.Harmonic.Defs
public import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta
public import Papers.arxiv_2308_15013.Defs

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.UniformLimitsDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.NumberTheory.Harmonic.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 1: Background Identities, Convergence Bounds, and Generating Functions

Formalizes all Section 1 identities and the shared analytical machinery of Kim and Kim
(`arXiv:2308.15013`, `main.tex:64-138`), together with the integral-series interchange helper
and the term-by-term derivative identity (`eq. (24)`) used across Section 2.

## Main declarations

- `harmonic_gf`: $-\log(1 - t) / (1 - t) = \sum_{n=1}^\infty H_n t^n$ for $|t| < 1$ (`eq. (1)`).
- `integral_pow_mul_one_sub_pow`, `integral_pow_mul_one_sub_pow_eq_choose`,
  `integral_pow_mul_one_sub_pow_eq_beta`: polynomial Beta evaluations on $[0, 1]$ (`eqs. (4)-(5)`).
- `degenCoeff_abs_le`, `degenHigherHarmonic_abs_le_rpow`, `degenHigherHarmonic_abs_le_const`:
  sharp growth bounds on `degenCoeff` and `degenHigherHarmonic`.
- `degenLog_degenExp`, `degenExp_degenLog`, `degenLog_one_add_eq_tsum`: compositional inverse
  identities on `Real.degenerateExp` (`eqs. (6)-(8)`) and power series of $\log_\lambda(1 + t)$.
- `degenLog_tendsto_log`, `degenCoeff_tendsto_one`, `degenHarmonic_tendsto_harmonic`,
  `degenHigherHarmonic_tendsto_genHarmonic`, `degenPolylog_tendsto`, `degenZeta_tendsto`:
  classical $\lambda \to 0$ limits (`main.tex:103, 108, 119, 124, 135`).
- `degenPolylog_one_eq_neg_degenLog`, `hasDerivAt_degenPolylog`,
  `hasDerivAt_degenPolylog_of_ne_zero`, `degenPolylog_one_eq_degenZeta`: properties of
  $\mathrm{Li}_{k,\lambda}(t)$ (`eq. (9)`, `main.tex:108`, `eq. (24)`).
- `neg_degenLog_div_one_sub_eq_tsum`, `degenPolylog_div_one_sub_eq_tsum`: generating functions
  for $H_{n,\lambda}$ (`eq. (10)`) and $H_{n,\lambda}^{(k)}$ (`eq. (13)`).
- `summable_degenZeta_of_lt`, `degenZeta_natCast`, `degenZeta_diverges_at_neg_two`: convergence
  on $\mathrm{Re}(s) > 1 - \lambda$ and counterexample to the unrestricted `eq. (12)` convergence
  claim at $\lambda = -2, s = 2$.
- `intervalIntegral_tsum_of_summable_integral_norm`: Tonelli/dominated-convergence helper on
  $[0, 1]$.
-/

public section

namespace Papers.arxiv_2308_15013

open Finset Filter MeasureTheory
open scoped Topology

/-! ### Beta and Gamma evaluations (`eqs. (4)-(5)`) -/


/-- Polynomial Beta integral on `[0, 1]`:
$\int_0^1 x^a (1 - x)^b\,dx = \frac{b!}{\prod_{j=0}^b (a + 1 + j)}$. -/
theorem integral_pow_mul_one_sub_pow (a b : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b =
      (b.factorial : ℝ) / ∏ j ∈ Finset.range (b + 1), (a + 1 + j : ℝ) := by
  induction b generalizing a with
  | zero =>
    simp only [pow_zero, mul_one, Nat.factorial_zero, Nat.cast_one, zero_add,
      Finset.prod_range_one, Nat.cast_zero, add_zero]
    rw [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero a), sub_zero]
  | succ b ih =>
    have hu_cont :
        ContinuousOn (fun t : ℝ => t ^ (a + 1) / (a + 1 : ℝ)) (Set.uIcc (0 : ℝ) 1) :=
      ((continuous_pow (a + 1)).div_const _).continuousOn
    have hv_cont : ContinuousOn (fun t : ℝ => (1 - t) ^ (b + 1)) (Set.uIcc (0 : ℝ) 1) :=
      ((continuous_const.sub continuous_id).pow (b + 1)).continuousOn
    have hu : ∀ x ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
        HasDerivAt (fun t : ℝ => t ^ (a + 1) / (a + 1 : ℝ)) (x ^ a) x := by
      intro x _
      have hpow : HasDerivAt (fun t : ℝ => t ^ (a + 1)) (((a + 1 : ℕ) : ℝ) * x ^ a) x :=
        hasDerivAt_pow (a + 1) x
      simpa [Nat.cast_add, Nat.cast_one, show (a + 1 : ℝ) ≠ 0 by positivity] using
        hpow.div_const (a + 1 : ℝ)
    have hv : ∀ x ∈ Set.Ioo (min (0 : ℝ) 1) (max (0 : ℝ) 1),
        HasDerivAt (fun t : ℝ => (1 - t) ^ (b + 1))
          (-((b + 1 : ℝ) * (1 - x) ^ b)) x := by
      intro x _
      have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) x := (hasDerivAt_id x).const_sub 1
      have h2 := (hasDerivAt_pow (b + 1) (1 - x)).comp x h1
      simpa [Function.comp_def, Nat.cast_add, Nat.cast_one, mul_comm, mul_left_comm, mul_assoc]
        using h2
    have hu_int : IntervalIntegrable (fun x : ℝ => x ^ a) volume 0 1 :=
      (continuous_pow a).intervalIntegrable 0 1
    have hv_int : IntervalIntegrable (fun x : ℝ => -((b + 1 : ℝ) * (1 - x) ^ b)) volume 0 1 :=
      ((continuous_const.mul ((continuous_const.sub continuous_id).pow b)).neg).intervalIntegrable
        0 1
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hu_cont hv_cont hu hv hu_int hv_int
    have hibp' : ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ (b + 1) =
        ((b + 1 : ℝ) / (a + 1 : ℝ)) * ∫ x in (0 : ℝ)..1, x ^ (a + 1) * (1 - x) ^ b := by
      have hboundary :
          (1 : ℝ) ^ (a + 1) / (a + 1 : ℝ) * (1 - 1 : ℝ) ^ (b + 1) -
            (0 : ℝ) ^ (a + 1) / (a + 1 : ℝ) * (1 - 0 : ℝ) ^ (b + 1) = 0 := by
        simp [zero_pow (Nat.succ_ne_zero a), zero_pow (Nat.succ_ne_zero b)]
      have hleft :
          ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ (b + 1) =
            -∫ x in (0 : ℝ)..1, x ^ (a + 1) / (a + 1 : ℝ) * -((b + 1 : ℝ) * (1 - x) ^ b) := by
        linarith [hibp, hboundary]
      rw [hleft]
      have hcongr :
          (fun x : ℝ => x ^ (a + 1) / (a + 1 : ℝ) * -((b + 1 : ℝ) * (1 - x) ^ b)) =
            fun x : ℝ => -(((b + 1 : ℝ) / (a + 1 : ℝ)) * (x ^ (a + 1) * (1 - x) ^ b)) := by
        ext x
        ring
      rw [hcongr, intervalIntegral.integral_neg, intervalIntegral.integral_const_mul, neg_neg]
    rw [hibp', ih (a + 1)]
    have hprod : ∏ j ∈ Finset.range (b + 2), (a + 1 + j : ℝ) =
        (a + 1 : ℝ) * ∏ j ∈ Finset.range (b + 1), ((a + 1 : ℕ) + 1 + j : ℝ) := by
      rw [Finset.prod_range_succ']
      simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
      rw [mul_comm]
      congr 1
      refine Finset.prod_congr rfl fun j _ => by ring
    rw [hprod, Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    have ha1 : (a + 1 : ℝ) ≠ 0 := by positivity
    have hp1 : (∏ j ∈ Finset.range (b + 1), ((a + 1 : ℕ) + 1 + j : ℝ)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => by positivity
    field_simp [ha1, hp1]
    push_cast
    rfl

/-- Combinatorial form of the polynomial Beta integral on `[0, 1]`:
$\int_0^1 x^a (1 - x)^b\,dx = \frac{1}{\binom{a + b}{b} (a + b + 1)}$. -/
theorem integral_pow_mul_one_sub_pow_eq_choose (a b : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b =
      ((Nat.choose (a + b) b : ℝ) * (a + b + 1 : ℝ))⁻¹ := by
  rw [integral_pow_mul_one_sub_pow]
  have hnat : b.factorial * (Nat.choose (a + b) b * (a + b + 1)) =
      ∏ j ∈ Finset.range (b + 1), (a + 1 + j) := by
    have hmul : (∏ j ∈ Finset.range (b + 1), (a + 1 + j)) * a.factorial =
        (a + b + 1).factorial := by
      induction b with
      | zero => simp [Nat.factorial_succ, mul_comm]
      | succ b ihb =>
        rw [Finset.prod_range_succ, mul_right_comm, ihb,
          show a + 1 + (b + 1) = a + (b + 1) + 1 by omega, Nat.factorial_succ (a + (b + 1)),
          mul_comm, show a + b + 1 = a + (b + 1) by omega]
    have hch := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left b a)
    rw [Nat.add_sub_cancel_right] at hch
    have h1 : b.factorial * (Nat.choose (a + b) b * (a + b + 1)) * a.factorial =
        (∏ j ∈ Finset.range (b + 1), (a + 1 + j)) * a.factorial := by
      calc b.factorial * (Nat.choose (a + b) b * (a + b + 1)) * a.factorial
          = (Nat.choose (a + b) b * b.factorial * a.factorial) * (a + b + 1) := by ring
        _ = (a + b).factorial * (a + b + 1) := by rw [hch]
        _ = (a + b + 1).factorial := by rw [Nat.factorial_succ (a + b), mul_comm]
        _ = (∏ j ∈ Finset.range (b + 1), (a + 1 + j)) * a.factorial := hmul.symm
    exact Nat.mul_right_cancel (Nat.factorial_pos a) h1
  have hreal : (b.factorial : ℝ) * ((Nat.choose (a + b) b : ℝ) * (a + b + 1 : ℝ)) =
      ∏ j ∈ Finset.range (b + 1), (a + 1 + j : ℝ) := by
    exact_mod_cast hnat
  have hden : (Nat.choose (a + b) b : ℝ) * (a + b + 1 : ℝ) ≠ 0 := by
    have hpos : 0 < Nat.choose (a + b) b := Nat.choose_pos (Nat.le_add_left b a)
    positivity
  have hp : (∏ j ∈ Finset.range (b + 1), (a + 1 + j : ℝ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by positivity
  rw [← hreal]
  have hb : (b.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero b)
  field_simp [hb, hden]

/-- Connection between `integral_pow_mul_one_sub_pow` and `Complex.betaIntegral`. -/
theorem integral_pow_mul_one_sub_pow_eq_beta (a b : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ a * (1 - x) ^ b =
      (Complex.betaIntegral (a + 1 : ℂ) (b + 1 : ℂ)).re := by
  have ha : 0 < ((a + 1 : ℂ)).re := by norm_num; positivity
  rw [Complex.betaIntegral_eval_nat_add_one_right ha b, integral_pow_mul_one_sub_pow]
  have hprod : ((∏ j ∈ Finset.range (b + 1), ((a + 1 : ℂ) + j) : ℂ)) =
      (((∏ j ∈ Finset.range (b + 1), (a + 1 + j : ℝ) : ℝ)) : ℂ) := by
    push_cast
    rfl
  rw [hprod]
  norm_cast

/-! ### Growth bounds for `degenCoeff` and `degenHigherHarmonic` -/

private lemma sum_inv_succ_Ico (K n : ℕ) (hKn : K ≤ n) :
    ∑ j ∈ Finset.Ico K n, (j + 1 : ℝ)⁻¹ = (harmonic n : ℝ) - (harmonic K : ℝ) := by
  rw [Finset.sum_Ico_eq_sub _ hKn]
  simp_rw [← Harmonic.genHarmonic_one, Harmonic.genHarmonic_eq_sum_range, Real.rpow_neg_one]

private lemma prod_one_sub_tail_bound {lam : ℝ} (K : ℕ) (hK : |lam| ≤ (K : ℝ))
    {n : ℕ} (hKn : K ≤ n) :
    ∏ j ∈ Finset.Ico K n, |1 - lam / (j + 1 : ℝ)| ≤
      Real.exp ((-lam) * ((harmonic n : ℝ) - (harmonic K : ℝ))) := by
  have hterm : ∀ j ∈ Finset.Ico K n,
      |1 - lam / (j + 1 : ℝ)| ≤ Real.exp (-lam / (j + 1 : ℝ)) := by
    intro j hj
    have hjK : K ≤ j := (Finset.mem_Ico.mp hj).1
    have hnonneg : 0 ≤ 1 - lam / (j + 1 : ℝ) := by
      have hj1 : (0 : ℝ) < j + 1 := by positivity
      have hlam_le : lam ≤ (j + 1 : ℝ) := by
        have h1 : lam ≤ |lam| := le_abs_self lam
        have h2 : (K : ℝ) ≤ j := Nat.cast_le.mpr hjK
        linarith
      rw [sub_nonneg, div_le_one hj1]
      exact hlam_le
    rw [abs_of_nonneg hnonneg, sub_eq_add_neg, ← neg_div, add_comm]
    exact Real.add_one_le_exp (-lam / (j + 1 : ℝ))
  calc ∏ j ∈ Finset.Ico K n, |1 - lam / (j + 1 : ℝ)|
      ≤ ∏ j ∈ Finset.Ico K n, Real.exp (-lam / (j + 1 : ℝ)) :=
        Finset.prod_le_prod₀ (fun j _ => abs_nonneg _) hterm
    _ = Real.exp (∑ j ∈ Finset.Ico K n, -lam / (j + 1 : ℝ)) := by rw [Real.exp_sum]
    _ = Real.exp ((-lam) * ((harmonic n : ℝ) - (harmonic K : ℝ))) := by
        congr 1
        simp_rw [neg_div, div_eq_mul_inv, ← neg_mul, ← Finset.mul_sum, sum_inv_succ_Ico K n hKn]

/-- Uniform polynomial growth bound on `|degenCoeff lam n|` valid for every `lam ≠ 0`. -/
theorem degenCoeff_abs_le {lam : ℝ} (hlam : lam ≠ 0) :
    ∃ C > 0, ∀ n : ℕ, |degenCoeff lam n| ≤ C * (n + 1 : ℝ) ^ (-lam) := by
  obtain ⟨K, hK⟩ := exists_nat_ge |lam|
  let M : ℝ := ∏ j ∈ Finset.range K, |1 - lam / (j + 1 : ℝ)|
  let C₀ : ℝ :=
    max 1 M * Real.exp (lam * (harmonic K : ℝ) + max 0 (-lam))
  let C₁ : ℝ :=
    1 + ∑ m ∈ Finset.range K, |degenCoeff lam m| / (m + 1 : ℝ) ^ (-lam)
  refine ⟨max C₀ C₁, lt_of_lt_of_le (by positivity) (le_max_left _ _), fun n => ?_⟩
  by_cases hn : K ≤ n
  · have hprod : |degenCoeff lam n| =
        M * ∏ j ∈ Finset.Ico K n, |1 - lam / (j + 1 : ℝ)| := by
      rw [degenCoeff_eq_prod_one_sub hlam, ← Finset.prod_range_mul_prod_Ico _ hn, abs_mul,
        Finset.abs_prod, Finset.abs_prod]
    have hexp_harm :
        (-lam) * (harmonic n : ℝ) ≤ (-lam) * Real.log (n + 1 : ℝ) + max 0 (-lam) := by
      by_cases hneg : lam < 0
      · have h0 : 0 < -lam := neg_pos.mpr hneg
        have hharm : (harmonic n : ℝ) ≤ 1 + Real.log (n + 1 : ℝ) := by
          rcases Nat.eq_zero_or_pos n with rfl | hn0
          · simp
          · have hlog : Real.log (n : ℝ) ≤ Real.log (n + 1 : ℝ) :=
              Real.log_le_log (by positivity) (by linarith)
            linarith [harmonic_le_one_add_log n]
        have hmul : (-lam) * (harmonic n : ℝ) ≤ (-lam) * (1 + Real.log (n + 1 : ℝ)) :=
          mul_le_mul_of_nonneg_left hharm h0.le
        have hmax : -lam ≤ max 0 (-lam) := le_max_right 0 (-lam)
        linarith
      · have hpos : 0 ≤ lam := not_lt.mp hneg
        have h0 : -lam ≤ 0 := neg_nonpos.mpr hpos
        have hharm : Real.log (n + 1 : ℝ) ≤ (harmonic n : ℝ) := by
          simpa using log_add_one_le_harmonic n
        have hmul : (-lam) * (harmonic n : ℝ) ≤ (-lam) * Real.log (n + 1 : ℝ) :=
          mul_le_mul_of_nonpos_left hharm h0
        have hmax : 0 ≤ max 0 (-lam) := le_max_left 0 (-lam)
        linarith
    have htail := prod_one_sub_tail_bound K hK hn
    have hexp_le :
        Real.exp ((-lam) * ((harmonic n : ℝ) - (harmonic K : ℝ))) ≤
          Real.exp (lam * (harmonic K : ℝ) + max 0 (-lam)) * (n + 1 : ℝ) ^ (-lam) := by
      have harg : (-lam) * ((harmonic n : ℝ) - (harmonic K : ℝ)) ≤
          lam * (harmonic K : ℝ) + max 0 (-lam) + (-lam) * Real.log (n + 1 : ℝ) := by
        linarith
      calc Real.exp ((-lam) * ((harmonic n : ℝ) - (harmonic K : ℝ)))
          ≤ Real.exp (lam * (harmonic K : ℝ) + max 0 (-lam) + (-lam) * Real.log (n + 1 : ℝ)) :=
            Real.exp_le_exp.mpr harg
        _ = Real.exp (lam * (harmonic K : ℝ) + max 0 (-lam)) *
              Real.exp (Real.log (n + 1 : ℝ) * (-lam)) := by
            rw [Real.exp_add, mul_comm (-lam)]
        _ = Real.exp (lam * (harmonic K : ℝ) + max 0 (-lam)) * (n + 1 : ℝ) ^ (-lam) := by
            rw [Real.rpow_def_of_pos (by positivity)]
    have hM : M ≤ max 1 M := le_max_right 1 M
    have h0le : 0 ≤ Real.exp ((-lam) * ((harmonic n : ℝ) - (harmonic K : ℝ))) :=
      (Real.exp_pos _).le
    calc |degenCoeff lam n|
        = M * ∏ j ∈ Finset.Ico K n, |1 - lam / (j + 1 : ℝ)| := hprod
      _ ≤ M * Real.exp ((-lam) * ((harmonic n : ℝ) - (harmonic K : ℝ))) :=
          mul_le_mul_of_nonneg_left htail (Finset.prod_nonneg fun _ _ => abs_nonneg _)
      _ ≤ max 1 M * (Real.exp (lam * (harmonic K : ℝ) + max 0 (-lam)) *
            (n + 1 : ℝ) ^ (-lam)) :=
          mul_le_mul hM hexp_le h0le (by positivity)
      _ = C₀ * (n + 1 : ℝ) ^ (-lam) := by simp only [C₀]; ring
      _ ≤ max C₀ C₁ * (n + 1 : ℝ) ^ (-lam) :=
          mul_le_mul_of_nonneg_right (le_max_left C₀ C₁) (by positivity)
  · have hn_lt : n ∈ Finset.range K := Finset.mem_range.mpr (not_le.mp hn)
    have hle : |degenCoeff lam n| / (n + 1 : ℝ) ^ (-lam) ≤ C₁ := by
      have hnn : ∀ m ∈ Finset.range K, 0 ≤ |degenCoeff lam m| / (m + 1 : ℝ) ^ (-lam) :=
        fun m _ => by positivity
      have hterm : |degenCoeff lam n| / (n + 1 : ℝ) ^ (-lam) ≤
          ∑ m ∈ Finset.range K, |degenCoeff lam m| / (m + 1 : ℝ) ^ (-lam) :=
        Finset.single_le_sum hnn hn_lt
      linarith
    have hrpow : 0 < (n + 1 : ℝ) ^ (-lam) := by positivity
    calc |degenCoeff lam n|
        = (|degenCoeff lam n| / (n + 1 : ℝ) ^ (-lam)) * (n + 1 : ℝ) ^ (-lam) := by
          field_simp [hrpow.ne']
      _ ≤ C₁ * (n + 1 : ℝ) ^ (-lam) := mul_le_mul_of_nonneg_right hle hrpow.le
      _ ≤ max C₀ C₁ * (n + 1 : ℝ) ^ (-lam) :=
          mul_le_mul_of_nonneg_right (le_max_right C₀ C₁) hrpow.le

/-- When `0 < lam`, `|degenCoeff lam n|` is uniformly bounded. -/
theorem degenCoeff_abs_le_const {lam : ℝ} (hlam : 0 < lam) :
    ∃ C > 0, ∀ n : ℕ, |degenCoeff lam n| ≤ C := by
  obtain ⟨C, hC, hbd⟩ := degenCoeff_abs_le hlam.ne'
  refine ⟨C, hC, fun n => ?_⟩
  have h1 : (n + 1 : ℝ) ^ (-lam) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith [Nat.cast_nonneg (α := ℝ) n])
      (neg_nonpos.mpr hlam.le)
  calc |degenCoeff lam n| ≤ C * (n + 1 : ℝ) ^ (-lam) := hbd n
    _ ≤ C * 1 := mul_le_mul_of_nonneg_left h1 hC.le
    _ = C := mul_one C

private lemma sum_rpow_sub_one_le {a : ℝ} (ha0 : 0 < a) (ha1 : a ≤ 1) (n : ℕ) :
    ∑ l ∈ Finset.range n, (l + 1 : ℝ) ^ (a - 1) ≤ a⁻¹ * (n : ℝ) ^ a := by
  induction n with
  | zero =>
    simp [Real.zero_rpow ha0.ne']
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have hstep : (n + 1 : ℝ) ^ (a - 1) ≤ a⁻¹ * ((n + 1 : ℝ) ^ a - (n : ℝ) ^ a) := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp only [Nat.cast_zero, zero_add, Real.one_rpow, Real.zero_rpow ha0.ne', sub_zero,
          mul_one]
        exact le_inv_of_le_inv₀ ha0 (by simpa using ha1)
      · have hlt : (n : ℝ) < (n + 1 : ℝ) := by linarith
        have hcont : ContinuousOn (fun x : ℝ => x ^ a) (Set.Icc (n : ℝ) (n + 1 : ℝ)) :=
          continuousOn_id.rpow_const (fun _ _ => Or.inr ha0.le)
        have hderiv : ∀ x ∈ Set.Ioo (n : ℝ) (n + 1 : ℝ),
            HasDerivAt (fun t : ℝ => t ^ a) (a * x ^ (a - 1)) x := by
          intro x hx
          exact Real.hasDerivAt_rpow_const (Or.inl (lt_trans (by positivity) hx.1).ne')
        obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun t : ℝ => t ^ a)
          (fun x => a * x ^ (a - 1)) hlt hcont hderiv
        have hdiff : (n + 1 : ℝ) ^ a - (n : ℝ) ^ a = a * c ^ (a - 1) := by
          have hsub : (n + 1 : ℝ) - (n : ℝ) = 1 := by ring
          rw [hsub, div_one] at hslope
          exact hslope.symm
        have hc0 : 0 < c := lt_trans (by positivity) hc.1
        have hpow_le : (n + 1 : ℝ) ^ (a - 1) ≤ c ^ (a - 1) :=
          Real.rpow_le_rpow_of_nonpos hc0 hc.2.le (sub_nonpos.mpr ha1)
        have hmul : a * (n + 1 : ℝ) ^ (a - 1) ≤ (n + 1 : ℝ) ^ a - (n : ℝ) ^ a := by
          rw [hdiff]
          exact mul_le_mul_of_nonneg_left hpow_le ha0.le
        rw [← inv_mul_cancel_left₀ ha0.ne' ((n + 1 : ℝ) ^ (a - 1))]
        exact mul_le_mul_of_nonneg_left hmul (inv_nonneg.mpr ha0.le)
    calc ∑ l ∈ Finset.range n, (l + 1 : ℝ) ^ (a - 1) + (n + 1 : ℝ) ^ (a - 1)
        ≤ a⁻¹ * (n : ℝ) ^ a + a⁻¹ * ((n + 1 : ℝ) ^ a - (n : ℝ) ^ a) := add_le_add ih hstep
      _ = a⁻¹ * ((n + 1 : ℕ) : ℝ) ^ a := by push_cast; ring

/-- Sublinear power bound on `|degenHigherHarmonic n p lam|` for `-1 < lam`, `lam ≠ 0`, `1 ≤ p`. -/
theorem degenHigherHarmonic_abs_le_rpow {lam : ℝ} (hlam : lam ≠ 0) (hlam1 : -1 < lam) :
    ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∃ C > 0, ∀ p : ℕ, 1 ≤ p → ∀ n : ℕ,
      |degenHigherHarmonic n p lam| ≤ C * (n : ℝ) ^ a := by
  obtain ⟨C₀, hC₀, hcoeff⟩ := degenCoeff_abs_le hlam
  let a : ℝ := max (1 / 2 : ℝ) (-lam)
  have ha0 : 0 < a := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have ha1 : a < 1 := max_lt (by norm_num) (by linarith)
  refine ⟨a, ha0, ha1, C₀ / a, div_pos hC₀ ha0, fun p hp n => ?_⟩
  rw [degenHigherHarmonic_def]
  calc |∑ l ∈ Finset.range n, degenCoeff lam l / ((l + 1 : ℝ) ^ p)|
      ≤ ∑ l ∈ Finset.range n, |degenCoeff lam l / ((l + 1 : ℝ) ^ p)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ Finset.range n, (C₀ * (l + 1 : ℝ) ^ (-lam)) / (l + 1 : ℝ) ^ p := by
        refine Finset.sum_le_sum fun l _ => ?_
        have hl_pow : 0 < (l + 1 : ℝ) ^ p := pow_pos (by positivity) p
        rw [abs_div, abs_of_pos hl_pow]
        exact div_le_div_of_nonneg_right (hcoeff l) hl_pow.le
    _ ≤ ∑ l ∈ Finset.range n, C₀ * (l + 1 : ℝ) ^ (a - 1) := by
        refine Finset.sum_le_sum fun l _ => ?_
        have hl1 : (1 : ℝ) ≤ (l + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) l]
        have hdiv : (l + 1 : ℝ) ^ (-lam) / (l + 1 : ℝ) ^ p = (l + 1 : ℝ) ^ (-lam - (p : ℝ)) := by
          rw [← Real.rpow_natCast (l + 1 : ℝ) p, ← Real.rpow_sub (by positivity)]
        rw [mul_div_assoc, hdiv]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl1 ?_) hC₀.le
        have hp' : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
        have hla : -lam ≤ a := le_max_right _ _
        linarith
    _ = C₀ * ∑ l ∈ Finset.range n, (l + 1 : ℝ) ^ (a - 1) := by rw [← Finset.mul_sum]
    _ ≤ C₀ * (a⁻¹ * (n : ℝ) ^ a) :=
        mul_le_mul_of_nonneg_left (sum_rpow_sub_one_le ha0 ha1.le n) hC₀.le
    _ = (C₀ / a) * (n : ℝ) ^ a := by ring

/-- When `0 < lam`, `degenHigherHarmonic n p lam` is uniformly bounded for all `n` and `1 ≤ p`. -/
theorem degenHigherHarmonic_abs_le_const {lam : ℝ} (hlam : 0 < lam) :
    ∃ C > 0, ∀ p : ℕ, 1 ≤ p → ∀ n : ℕ, |degenHigherHarmonic n p lam| ≤ C := by
  obtain ⟨C₀, hC₀, hcoeff⟩ := degenCoeff_abs_le hlam.ne'
  have hsum : Summable fun l : ℕ => ((l + 1 : ℝ) ^ (1 + lam))⁻¹ := by
    have h := Real.summable_nat_rpow_inv.mpr (by linarith : 1 < 1 + lam)
    refine (h.comp_injective Nat.succ_injective).congr fun n => ?_
    simp [Nat.succ_eq_add_one]
  let S : ℝ := ∑' l : ℕ, ((l + 1 : ℝ) ^ (1 + lam))⁻¹
  refine ⟨C₀ * (S + 1), by positivity, fun p hp n => ?_⟩
  rw [degenHigherHarmonic_def]
  have hS_le : ∑ l ∈ Finset.range n, ((l + 1 : ℝ) ^ (1 + lam))⁻¹ ≤ S :=
    hsum.sum_le_tsum (Finset.range n) fun l _ =>
      inv_nonneg.mpr (Real.rpow_nonneg (by positivity) _)
  calc |∑ l ∈ Finset.range n, degenCoeff lam l / ((l + 1 : ℝ) ^ p)|
      ≤ ∑ l ∈ Finset.range n, |degenCoeff lam l / ((l + 1 : ℝ) ^ p)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l ∈ Finset.range n, (C₀ * (l + 1 : ℝ) ^ (-lam)) / (l + 1 : ℝ) ^ p := by
        refine Finset.sum_le_sum fun l _ => ?_
        have hl_pow : 0 < (l + 1 : ℝ) ^ p := pow_pos (by positivity) p
        rw [abs_div, abs_of_pos hl_pow]
        exact div_le_div_of_nonneg_right (hcoeff l) hl_pow.le
    _ ≤ ∑ l ∈ Finset.range n, C₀ * ((l + 1 : ℝ) ^ (1 + lam))⁻¹ := by
        refine Finset.sum_le_sum fun l _ => ?_
        have hl1 : (1 : ℝ) ≤ (l + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) l]
        have hdiv : (l + 1 : ℝ) ^ (-lam) / (l + 1 : ℝ) ^ p = (l + 1 : ℝ) ^ (-lam - (p : ℝ)) := by
          rw [← Real.rpow_natCast (l + 1 : ℝ) p, ← Real.rpow_sub (by positivity)]
        have hinv : ((l + 1 : ℝ) ^ (1 + lam))⁻¹ = (l + 1 : ℝ) ^ (-(1 + lam)) :=
          (Real.rpow_neg (by positivity) (1 + lam)).symm
        rw [mul_div_assoc, hdiv, hinv]
        refine mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hl1 ?_) hC₀.le
        have hp' : (1 : ℝ) ≤ (p : ℝ) := Nat.one_le_cast.mpr hp
        linarith
    _ = C₀ * ∑ l ∈ Finset.range n, ((l + 1 : ℝ) ^ (1 + lam))⁻¹ := by rw [← Finset.mul_sum]
    _ ≤ C₀ * (S + 1) := mul_le_mul_of_nonneg_left (by linarith) hC₀.le

/-! ### Power series, degenerate exponentials, and degenerate logarithms (`eqs. (6)-(8)`) -/

/-- Compositional inverse identity $\log_\lambda(e_\lambda(t)) = t$ (`main.tex:98`). -/
theorem degenLog_degenExp {lam t : ℝ} (hlam : lam ≠ 0) (ht : 0 < 1 + lam * t) :
    degenLog lam (Real.degenerateExp lam 1 t) = t := by
  rw [degenLog_def, Real.degenerateExp_of_ne_zero hlam, ← Real.rpow_mul ht.le,
    one_div_mul_cancel hlam, Real.rpow_one]
  field_simp [hlam]
  ring

/-- Compositional inverse identity $e_\lambda(\log_\lambda(u)) = u$ (`main.tex:98`). -/
theorem degenExp_degenLog {lam u : ℝ} (hlam : lam ≠ 0) (hu : 0 < u) :
    Real.degenerateExp lam 1 (degenLog lam u) = u := by
  have harg : 1 + lam * degenLog lam u = u ^ lam := by
    rw [degenLog_def]
    field_simp [hlam]
    ring
  rw [Real.degenerateExp_of_ne_zero hlam, harg, ← Real.rpow_mul hu.le,
    mul_one_div_cancel hlam, Real.rpow_one]

private lemma ringChoose_div_eq_degenCoeff {lam : ℝ} (hlam : lam ≠ 0) (k : ℕ) :
    Ring.choose lam (k + 1) / lam = (-1) ^ k * degenCoeff lam k / (k + 1 : ℝ) := by
  have hk := degenCoeff_eq_neg_one_pow_mul_ringChoose hlam k
  have hsucc : Ring.choose lam (k + 1) =
      Ring.choose (lam - 1) k * (lam / (k + 1 : ℝ)) := by
    simp_rw [← degenBinom_one_eq_ringChoose, degenBinom_def]
    have hshift : degenerateDescFactorial (1 : ℝ) lam (k + 1) =
        lam * degenerateDescFactorial (1 : ℝ) (lam - 1) k := by
      rw [degenerateDescFactorial_def, Finset.prod_range_succ', Nat.cast_zero, zero_mul,
        sub_zero, mul_comm, degenerateDescFactorial_def]
      congr 1
      refine Finset.prod_congr rfl fun i _ => by push_cast; ring
    rw [hshift, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
    have hkf : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hk1, hkf]
  rw [hsucc]
  have hk_neg : Ring.choose (lam - 1) k = (-1) ^ k * degenCoeff lam k := by
    rw [hk, ← mul_assoc, ← mul_pow]
    simp
  rw [hk_neg]
  have hk1 : (k + 1 : ℝ) ≠ 0 := by positivity
  field_simp [hlam, hk1]

private lemma neg_one_pow_mul_degenCoeff_div (lam : ℝ) (k : ℕ) :
    (-1 : ℝ) ^ k * degenCoeff lam k / (k + 1 : ℝ) =
      lam ^ k * degenerateDescFactorial lam⁻¹ 1 (k + 1) / ((k + 1).factorial : ℝ) := by
  rw [degenCoeff_def, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  have hsign : (-1 : ℝ) ^ k * (-lam) ^ k = lam ^ k := by
    rw [← mul_pow]
    simp
  calc (-1 : ℝ) ^ k * ((-lam) ^ k * degenerateDescFactorial lam⁻¹ 1 (k + 1) /
          (k.factorial : ℝ)) / ((k : ℝ) + 1)
      = ((-1 : ℝ) ^ k * (-lam) ^ k) * degenerateDescFactorial lam⁻¹ 1 (k + 1) /
          ((k.factorial : ℝ) * ((k : ℝ) + 1)) := by
        rw [← mul_div_assoc, div_div, mul_assoc]
    _ = lam ^ k * degenerateDescFactorial lam⁻¹ 1 (k + 1) /
          (((k : ℝ) + 1) * (k.factorial : ℝ)) := by
        rw [hsign, mul_comm (k.factorial : ℝ) ((k : ℝ) + 1)]

/-- Power series expansion of $\log_\lambda(1 + t)$ (`eq. (8)`, `main.tex:101`). -/
theorem degenLog_one_add_eq_tsum {lam t : ℝ} (hlam : lam ≠ 0) (ht : |t| < 1) :
    degenLog lam (1 + t) =
      ∑' k : ℕ, lam ^ k * degenerateDescFactorial lam⁻¹ 1 (k + 1) /
        ((k + 1).factorial : ℝ) * t ^ (k + 1) := by
  have hser := Real.one_add_rpow_hasFPowerSeriesOnBall_zero (a := lam)
  have hball : t ∈ Metric.eball (0 : ℝ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_lt_one.mpr ht
  have hsum0 := hser.hasSum_sub hball
  simp only [sub_zero] at hsum0
  have hsum : HasSum (fun k : ℕ => Ring.choose lam k * t ^ k) ((1 + t) ^ lam) := by
    refine hsum0.congr_fun fun k => ?_
    rw [binomialSeries_apply, smul_eq_mul, List.prod_ofFn, Finset.prod_const, Finset.card_fin]
  have hshift :
      HasSum (fun k : ℕ => Ring.choose lam (k + 1) * t ^ (k + 1)) ((1 + t) ^ lam - 1) := by
    have h1 := (hasSum_nat_add_iff' (f := fun k : ℕ => Ring.choose lam k * t ^ k) 1).mpr hsum
    simpa [Finset.sum_range_one] using h1
  have hdiv :
      HasSum (fun k : ℕ => (Ring.choose lam (k + 1) / lam) * t ^ (k + 1))
        (((1 + t) ^ lam - 1) / lam) := by
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hshift.mul_right lam⁻¹
  rw [degenLog_def, ← hdiv.tsum_eq]
  refine tsum_congr fun k => ?_
  rw [ringChoose_div_eq_degenCoeff hlam, neg_one_pow_mul_degenCoeff_div lam]

/-- Degenerate logarithm limit $\lim_{\lambda \to 0} \log_\lambda(t) = \log t$ (`main.tex:103`). -/
theorem degenLog_tendsto_log {t : ℝ} (ht : 0 < t) :
    Tendsto (fun lam : ℝ => degenLog lam t) (𝓝[≠] 0) (𝓝 (Real.log t)) := by
  have hderiv : HasDerivAt (fun lam : ℝ => t ^ lam) (Real.log t * 1 * t ^ (0 : ℝ)) 0 :=
    (hasDerivAt_id (0 : ℝ)).const_rpow ht
  rw [mul_one, Real.rpow_zero, mul_one] at hderiv
  have hslope := hasDerivAt_iff_tendsto_slope.mp hderiv
  refine hslope.congr' (Eventually.of_forall fun lam => ?_)
  simp only [slope_def_field, sub_zero, Real.rpow_zero, degenLog_def]

/-! ### Degenerate polylogarithm convergence, identities, and derivative (`eqs. (9), (24)`) -/

private lemma summable_rpow_mul_abs_pow {lam : ℝ} (hlam : lam ≠ 0) (k : ℤ) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable fun n : ℕ => |degenCoeff lam n / ((n + 1 : ℝ) ^ k)| * r ^ n := by
  obtain ⟨C, hC, hbd⟩ := degenCoeff_abs_le hlam
  obtain ⟨m, hm⟩ := exists_nat_ge (-lam - (k : ℝ))
  have hm_sum : Summable fun n : ℕ => C * (((n + 1 : ℕ) : ℝ) ^ m * r ^ n) := by
    have hpow := summable_pow_mul_geometric_of_norm_lt_one m
      (show ‖r‖ < 1 by simpa [Real.norm_eq_abs, abs_of_nonneg hr0] using hr1)
    have hshift : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ m * r ^ n := by
      rcases eq_or_ne r 0 with rfl | hr0'
      · have hz : Summable fun n : ℕ => ((n + 1 + 1 : ℕ) : ℝ) ^ m * (0 : ℝ) ^ (n + 1) :=
          summable_zero.congr fun n => by simp
        exact (summable_nat_add_iff
          (f := fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ m * (0 : ℝ) ^ n) 1).mp hz
      · have h1 := (hpow.comp_injective Nat.succ_injective).mul_right r⁻¹
        refine h1.congr fun n => ?_
        dsimp only [Function.comp_def]
        rw [Nat.succ_eq_add_one, pow_succ r n]
        field_simp [hr0']
    exact hshift.mul_left C
  refine hm_sum.of_nonneg_of_le (fun n => by positivity) fun n => ?_
  have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hrpow : (n + 1 : ℝ) ^ (-lam - (k : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) ^ m := by
    rw [← Real.rpow_natCast ((n + 1 : ℕ) : ℝ) m]
    push_cast
    exact Real.rpow_le_rpow_of_exponent_le hn1 hm
  have hdiv : |degenCoeff lam n / ((n + 1 : ℝ) ^ k)| ≤ C * ((n + 1 : ℕ) : ℝ) ^ m := by
    have hz : (0 : ℝ) < (n + 1 : ℝ) ^ k := zpow_pos (by positivity) k
    rw [abs_div, abs_of_pos hz]
    calc |degenCoeff lam n| / (n + 1 : ℝ) ^ k
        ≤ (C * (n + 1 : ℝ) ^ (-lam)) / (n + 1 : ℝ) ^ k :=
          div_le_div_of_nonneg_right (hbd n) hz.le
      _ = C * ((n + 1 : ℝ) ^ (-lam) / (n + 1 : ℝ) ^ k) := by ring
      _ = C * (n + 1 : ℝ) ^ (-lam - (k : ℝ)) := by
          rw [← Real.rpow_intCast (n + 1 : ℝ) k, ← Real.rpow_sub (by positivity)]
      _ ≤ C * ((n + 1 : ℕ) : ℝ) ^ m := mul_le_mul_of_nonneg_left hrpow hC.le
  calc |degenCoeff lam n / ((n + 1 : ℝ) ^ k)| * r ^ n
      ≤ (C * ((n + 1 : ℕ) : ℝ) ^ m) * r ^ n := mul_le_mul_of_nonneg_right hdiv (pow_nonneg hr0 n)
    _ = C * (((n + 1 : ℕ) : ℝ) ^ m * r ^ n) := by ring

/-- Norm-summability of the defining series of `degenPolylog k lam t` for `|t| < 1`. -/
theorem summable_norm_degenPolylog {lam : ℝ} (hlam : lam ≠ 0) (k : ℤ) {t : ℝ}
    (ht : |t| < 1) :
    Summable fun n : ℕ => ‖degenCoeff lam n / ((n + 1 : ℝ) ^ k) * t ^ (n + 1)‖ := by
  have h := (summable_rpow_mul_abs_pow hlam k (abs_nonneg t) ht).mul_right |t|
  refine h.congr fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, pow_succ]
  ring

/-- Summability of the defining series of `degenPolylog k lam t` for `|t| < 1`. -/
theorem summable_degenPolylog_of_abs_lt_one {lam : ℝ} (hlam : lam ≠ 0) (k : ℤ) {t : ℝ}
    (ht : |t| < 1) :
    Summable fun n : ℕ => degenCoeff lam n / ((n + 1 : ℝ) ^ k) * t ^ (n + 1) :=
  (summable_norm_degenPolylog hlam k ht).of_norm

/-- Identity $\mathrm{Li}_{1,\lambda}(t) = -\log_\lambda(1 - t)$ for $|t| < 1$ (`main.tex:108`). -/
theorem degenPolylog_one_eq_neg_degenLog {lam t : ℝ} (hlam : lam ≠ 0) (ht : |t| < 1) :
    degenPolylog 1 lam t = -degenLog lam (1 - t) := by
  have hlog := degenLog_one_add_eq_tsum hlam (show |-t| < 1 by simpa [abs_neg] using ht)
  rw [show (1 + (-t) : ℝ) = 1 - t by ring] at hlog
  rw [degenPolylog_def, hlog, ← tsum_neg]
  refine tsum_congr fun n => ?_
  rw [← neg_one_pow_mul_degenCoeff_div lam n]
  have hneg : (-t) ^ (n + 1) = (-1) ^ (n + 1) * t ^ (n + 1) := by
    rw [← mul_pow]
    ring_nf
  rw [zpow_one, hneg]
  have hsign : -((-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + 1)) = 1 := by
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    norm_num
  calc degenCoeff lam n / (n + 1 : ℝ) * t ^ (n + 1)
      = (-((-1 : ℝ) ^ n * (-1 : ℝ) ^ (n + 1))) *
          (degenCoeff lam n / (n + 1 : ℝ) * t ^ (n + 1)) := by rw [hsign, one_mul]
    _ = -((-1) ^ n * degenCoeff lam n / (n + 1 : ℝ) * ((-1) ^ (n + 1) * t ^ (n + 1))) := by ring

/-- Term-by-term derivative of `degenPolylog k lam` for all `|t| < 1` (including `t = 0`). -/
theorem hasDerivAt_degenPolylog {lam : ℝ} (hlam : lam ≠ 0) (k : ℤ) {t : ℝ} (ht : |t| < 1) :
    HasDerivAt (degenPolylog k lam)
      (∑' n : ℕ, degenCoeff lam n / ((n + 1 : ℝ) ^ (k - 1)) * t ^ n) t := by
  let r : ℝ := (|t| + 1) / 2
  have hr0 : 0 < r := by positivity
  have hr1 : r < 1 := by dsimp [r]; linarith
  have htr : |t| < r := by dsimp [r]; linarith
  let f : ℕ → ℝ → ℝ := fun n x => degenCoeff lam n / ((n + 1 : ℝ) ^ k) * x ^ (n + 1)
  let f' : ℕ → ℝ → ℝ := fun n x => degenCoeff lam n / ((n + 1 : ℝ) ^ (k - 1)) * x ^ n
  let u : ℕ → ℝ := fun n => |degenCoeff lam n / ((n + 1 : ℝ) ^ (k - 1))| * r ^ n
  have hu : Summable u := summable_rpow_mul_abs_pow hlam (k - 1) hr0.le hr1
  have hbd : ∀ n : ℕ, ∀ x ∈ Metric.ball (0 : ℝ) r, ‖f' n x‖ ≤ u n := by
    intro n x hx
    have hxr : |x| < r := by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hx
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg x) hxr.le n) (abs_nonneg _)
  have hunif : TendstoUniformlyOn (fun N x => ∑ n ∈ Finset.range N, f' n x)
      (fun x => ∑' n : ℕ, f' n x) atTop (Metric.ball (0 : ℝ) r) :=
    tendstoUniformlyOn_tsum_nat hu hbd
  have hderiv : ∀ N : ℕ, ∀ x ∈ Metric.ball (0 : ℝ) r,
      HasDerivAt (fun y => ∑ n ∈ Finset.range N, f n y) (∑ n ∈ Finset.range N, f' n x) x := by
    intro N x _
    have hitem : ∀ n ∈ Finset.range N, HasDerivAt (f n) (f' n x) x := by
      intro n _
      have hp := (hasDerivAt_pow (n + 1) x).const_mul (degenCoeff lam n / ((n + 1 : ℝ) ^ k))
      refine hp.congr_deriv ?_
      have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
      have hzpow : (n + 1 : ℝ) ^ (k - 1) = (n + 1 : ℝ) ^ k / (n + 1 : ℝ) := by
        rw [zpow_sub_one₀ hn1, div_eq_mul_inv]
      simp only [f', hzpow, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      field_simp [hn1]
    simpa using HasDerivAt.fun_sum hitem
  have hpt : ∀ x ∈ Metric.ball (0 : ℝ) r,
      Tendsto (fun N => ∑ n ∈ Finset.range N, f n x) atTop (𝓝 (degenPolylog k lam x)) := by
    intro x hx
    have hx1 : |x| < 1 := by
      have hxr : |x| < r := by simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using hx
      linarith
    rw [degenPolylog_def]
    exact (summable_degenPolylog_of_abs_lt_one hlam k hx1).hasSum.tendsto_sum_nat
  have ht_mem : t ∈ Metric.ball (0 : ℝ) r := by
    simpa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs] using htr
  exact hasDerivAt_of_tendstoUniformlyOn Metric.isOpen_ball hunif
    (Eventually.of_forall hderiv) hpt ht_mem

/-- Derivative identity $\frac{d}{dx} \mathrm{Li}_{k,\lambda}(x) =
\frac{1}{x} \mathrm{Li}_{k-1,\lambda}(x)$ (`eq. (24)`, `main.tex:193`). -/
theorem hasDerivAt_degenPolylog_of_ne_zero {lam : ℝ} (hlam : lam ≠ 0) (k : ℤ) {t : ℝ}
    (ht : |t| < 1) (ht0 : t ≠ 0) :
    HasDerivAt (degenPolylog k lam) (degenPolylog (k - 1) lam t / t) t := by
  have hd := hasDerivAt_degenPolylog hlam k ht
  refine hd.congr_deriv ?_
  rw [degenPolylog_def, ← tsum_div_const]
  refine tsum_congr fun n => ?_
  rw [pow_succ]
  field_simp [ht0]

/-! ### Generating functions, degenerate zeta convergence, and §1 erratum (`eqs. (10)-(13)`) -/

/-- Convergence of the real degenerate zeta series for `p > 1 - lam`. -/
theorem summable_degenCoeff_div_rpow {lam p : ℝ} (hlam : lam ≠ 0) (hp : 1 - lam < p) :
    Summable fun n : ℕ => degenCoeff lam n / ((n + 1 : ℝ) ^ p) := by
  refine Summable.of_norm ?_
  obtain ⟨C, hC, hbd⟩ := degenCoeff_abs_le hlam
  have hbase : Summable fun n : ℕ => C * ((n + 1 : ℝ) ^ (p + lam))⁻¹ := by
    have h := Real.summable_nat_rpow_inv.mpr (by linarith : 1 < p + lam)
    have h1 : Summable fun n : ℕ => ((n + 1 : ℝ) ^ (p + lam))⁻¹ := by
      refine (h.comp_injective Nat.succ_injective).congr fun n => ?_
      simp [Nat.succ_eq_add_one]
    exact h1.mul_left C
  refine hbase.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  have hrp : 0 < (n + 1 : ℝ) ^ p := Real.rpow_pos_of_pos (by positivity) p
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hrp]
  calc |degenCoeff lam n| / (n + 1 : ℝ) ^ p
      ≤ (C * (n + 1 : ℝ) ^ (-lam)) / (n + 1 : ℝ) ^ p :=
        div_le_div_of_nonneg_right (hbd n) hrp.le
    _ = C * ((n + 1 : ℝ) ^ (-lam) / (n + 1 : ℝ) ^ p) := by ring
    _ = C * ((n + 1 : ℝ) ^ (p + lam))⁻¹ := by
        congr 1
        rw [← Real.rpow_sub (by positivity), ← Real.rpow_neg (by positivity)]
        ring_nf

/-- Convergence of `degenZeta lam s` for `1 - lam < s.re` (`eq. (12)`). -/
theorem summable_degenZeta_of_lt {lam : ℝ} (hlam : lam ≠ 0) {s : ℂ} (hs : 1 - lam < s.re) :
    Summable fun n : ℕ => (degenCoeff lam n : ℂ) / ((n + 1 : ℂ) ^ s) := by
  refine Summable.of_norm ?_
  have hnorm : Summable fun n : ℕ => |degenCoeff lam n| / (n + 1 : ℝ) ^ s.re :=
    (summable_degenCoeff_div_rpow hlam hs).norm.congr fun n => by
      have hrp : (0 : ℝ) < (n + 1 : ℝ) ^ s.re := Real.rpow_pos_of_pos (by positivity) s.re
      rw [Real.norm_eq_abs, abs_div, abs_of_pos hrp]
  refine hnorm.congr fun n => ?_
  have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
  have hcpow : ‖((n + 1 : ℝ) : ℂ) ^ s‖ = (n + 1 : ℝ) ^ s.re := by
    rw [Complex.norm_cpow_eq_rpow_re_of_pos hn s]
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
  simpa [Nat.cast_add, Nat.cast_one] using congrArg (|degenCoeff lam n| / ·) hcpow.symm

/-- For integer `p` with `1 - lam < p` and `lam ≠ 0`, `degenZeta lam p` equals the coerced
real series. -/
theorem degenZeta_natCast {lam : ℝ} (hlam : lam ≠ 0) {p : ℕ} (hp : 1 - lam < (p : ℝ)) :
    degenZeta lam (p : ℂ) = ((∑' n : ℕ, degenCoeff lam n / ((n + 1 : ℝ) ^ p) : ℝ) : ℂ) := by
  have hsum : Summable fun n : ℕ => degenCoeff lam n / ((n + 1 : ℝ) ^ p) :=
    (summable_degenCoeff_div_rpow hlam hp).congr fun n => by rw [Real.rpow_natCast]
  have hreal :
      (∑' n : ℕ, Complex.ofRealCLM (degenCoeff lam n / ((n + 1 : ℝ) ^ p))) =
        ((∑' n : ℕ, degenCoeff lam n / ((n + 1 : ℝ) ^ p) : ℝ) : ℂ) :=
    (Complex.ofRealCLM.hasSum hsum.hasSum).tsum_eq
  rw [degenZeta_def, ← hreal]
  refine tsum_congr fun n => ?_
  simp [Complex.cpow_natCast]

/-- Norm-summability of `degenPolylog (k : ℤ) lam t` uniformly on `|t| ≤ 1` when `1 - lam < k`. -/
theorem summable_degenPolylog_norm_Icc {lam : ℝ} (hlam : lam ≠ 0) {k : ℕ}
    (hk : 1 - lam < (k : ℝ)) :
    Summable fun n : ℕ => |degenCoeff lam n / ((n + 1 : ℝ) ^ (k : ℤ))| := by
  have h := (summable_degenCoeff_div_rpow hlam hk).norm
  refine h.congr fun n => by rw [Real.norm_eq_abs, Real.rpow_natCast, zpow_natCast]

/-- Continuity of `degenPolylog (k : ℤ) lam` on `[-1, 1]` when `1 - lam < k`. -/
theorem continuousOn_degenPolylog_Icc {lam : ℝ} (hlam : lam ≠ 0) {k : ℕ}
    (hk : 1 - lam < (k : ℝ)) :
    ContinuousOn (degenPolylog (k : ℤ) lam) (Set.Icc (-1 : ℝ) 1) := by
  rw [show degenPolylog (k : ℤ) lam =
      fun t => ∑' n : ℕ, degenCoeff lam n / ((n + 1 : ℝ) ^ (k : ℤ)) * t ^ (n + 1) by
    ext t; exact degenPolylog_def (k : ℤ) lam t]
  refine continuousOn_tsum (fun n => (continuous_const.mul (continuous_pow (n + 1))).continuousOn)
    (summable_degenPolylog_norm_Icc hlam hk) fun n t ht => ?_
  have ht_abs : |t| ≤ 1 := abs_le.mpr ⟨ht.1, ht.2⟩
  rw [Real.norm_eq_abs, abs_mul, abs_pow]
  calc |degenCoeff lam n / ((n + 1 : ℝ) ^ (k : ℤ))| * |t| ^ (n + 1)
      ≤ |degenCoeff lam n / ((n + 1 : ℝ) ^ (k : ℤ))| * 1 :=
        mul_le_mul_of_nonneg_left (pow_le_one₀ (abs_nonneg t) ht_abs) (abs_nonneg _)
    _ = |degenCoeff lam n / ((n + 1 : ℝ) ^ (k : ℤ))| := mul_one _

/-- At `t = 1`, `degenPolylog (k : ℤ) lam 1` equals `degenZeta lam k` when `1 - lam < k`. -/
theorem degenPolylog_one_eq_degenZeta {lam : ℝ} (hlam : lam ≠ 0) {k : ℕ}
    (hk : 1 - lam < (k : ℝ)) :
    (degenPolylog (k : ℤ) lam 1 : ℂ) = degenZeta lam (k : ℂ) := by
  rw [degenPolylog_def, degenZeta_natCast hlam hk]
  congr 1
  refine tsum_congr fun n => ?_
  simp [zpow_natCast]

/-- Summability of `degenHigherHarmonic n k lam * t ^ n` for `|t| < 1`. -/
theorem summable_degenHigherHarmonic_mul_pow {lam : ℝ} (hlam : lam ≠ 0) (k : ℕ) {t : ℝ}
    (ht : |t| < 1) :
    Summable fun n : ℕ => degenHigherHarmonic n k lam * t ^ n := by
  obtain ⟨C, hC, hbd⟩ := degenCoeff_abs_le hlam
  obtain ⟨m, hm⟩ := exists_nat_ge (-lam - (k : ℝ))
  have hshift : Summable fun n : ℕ => C * (((n + 1 : ℕ) : ℝ) ^ (m + 1) * |t| ^ n) := by
    have hpow := summable_pow_mul_geometric_of_norm_lt_one (m + 1)
      (show ‖|t|‖ < 1 by simpa [Real.norm_eq_abs, abs_abs] using ht)
    rcases eq_or_ne |t| 0 with ht0 | ht0
    · simp only [ht0]
      have hz : Summable fun n : ℕ =>
          C * (((n + 1 + 1 : ℕ) : ℝ) ^ (m + 1) * (0 : ℝ) ^ (n + 1)) :=
        summable_zero.congr fun n => by simp
      exact (summable_nat_add_iff
        (f := fun n : ℕ => C * (((n + 1 : ℕ) : ℝ) ^ (m + 1) * (0 : ℝ) ^ n)) 1).mp hz
    · have h1 := (hpow.comp_injective Nat.succ_injective).mul_right |t|⁻¹
      refine (h1.mul_left C).congr fun n => ?_
      dsimp only [Function.comp_def]
      rw [Nat.succ_eq_add_one, pow_succ (|t|) n]
      field_simp [ht0]
  refine Summable.of_norm ?_
  refine hshift.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  rw [Real.norm_eq_abs, abs_mul, abs_pow, degenHigherHarmonic_def]
  have hsum_le : |∑ l ∈ Finset.range n, degenCoeff lam l / ((l + 1 : ℝ) ^ k)| ≤
      C * ((n + 1 : ℕ) : ℝ) ^ (m + 1) := by
    calc |∑ l ∈ Finset.range n, degenCoeff lam l / ((l + 1 : ℝ) ^ k)|
        ≤ ∑ l ∈ Finset.range n, |degenCoeff lam l / ((l + 1 : ℝ) ^ k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ l ∈ Finset.range n, C * ((n + 1 : ℕ) : ℝ) ^ m := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hln : l < n := Finset.mem_range.mp hl
          have hl1 : (1 : ℝ) ≤ (l + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) l]
          have hpow1 : (l + 1 : ℝ) ^ (-lam - (k : ℝ)) ≤ ((l + 1 : ℕ) : ℝ) ^ m := by
            rw [← Real.rpow_natCast ((l + 1 : ℕ) : ℝ) m]
            push_cast
            exact Real.rpow_le_rpow_of_exponent_le hl1 hm
          have hpow2 : ((l + 1 : ℕ) : ℝ) ^ m ≤ ((n + 1 : ℕ) : ℝ) ^ m :=
            pow_le_pow_left₀ (by positivity) (by exact_mod_cast Nat.succ_le_succ hln.le) m
          have hlp : 0 < (l + 1 : ℝ) ^ k := pow_pos (by positivity) k
          rw [abs_div, abs_of_pos hlp]
          calc |degenCoeff lam l| / (l + 1 : ℝ) ^ k
              ≤ (C * (l + 1 : ℝ) ^ (-lam)) / (l + 1 : ℝ) ^ k :=
                div_le_div_of_nonneg_right (hbd l) hlp.le
            _ = C * (l + 1 : ℝ) ^ (-lam - (k : ℝ)) := by
                rw [mul_div_assoc, ← Real.rpow_natCast (l + 1 : ℝ) k,
                  ← Real.rpow_sub (by positivity)]
            _ ≤ C * ((n + 1 : ℕ) : ℝ) ^ m :=
                mul_le_mul_of_nonneg_left (hpow1.trans hpow2) hC.le
      _ = (n : ℝ) * (C * ((n + 1 : ℕ) : ℝ) ^ m) := by simp
      _ ≤ ((n + 1 : ℕ) : ℝ) * (C * ((n + 1 : ℕ) : ℝ) ^ m) :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.le_succ n) (by positivity)
      _ = C * ((n + 1 : ℕ) : ℝ) ^ (m + 1) := by rw [pow_succ']; ring
  calc |∑ l ∈ Finset.range n, degenCoeff lam l / ((l + 1 : ℝ) ^ k)| * |t| ^ n
      ≤ (C * ((n + 1 : ℕ) : ℝ) ^ (m + 1)) * |t| ^ n :=
        mul_le_mul_of_nonneg_right hsum_le (pow_nonneg (abs_nonneg t) n)
    _ = C * (((n + 1 : ℕ) : ℝ) ^ (m + 1) * |t| ^ n) := by ring

/-- Generating function for `degenHigherHarmonic n k lam` (`eq. (13)`, `main.tex:127`). -/
theorem degenPolylog_div_one_sub_eq_tsum {lam : ℝ} (hlam : lam ≠ 0) (k : ℕ) {t : ℝ}
    (ht : |t| < 1) :
    degenPolylog (k : ℤ) lam t / (1 - t) = ∑' n : ℕ, degenHigherHarmonic n k lam * t ^ n := by
  let a : ℕ → ℝ := fun n => if n = 0 then 0 else degenCoeff lam (n - 1) / ((n : ℝ) ^ k)
  have ha_norm : Summable fun n : ℕ => ‖a n * t ^ n‖ := by
    refine (summable_nat_add_iff 1).mp ?_
    simpa [a, zpow_natCast, Nat.cast_add, Nat.cast_one] using
      summable_norm_degenPolylog hlam (k : ℤ) ht
  have ha_sum : Summable fun n : ℕ => a n * t ^ n := ha_norm.of_norm
  have ha_poly : degenPolylog (k : ℤ) lam t = ∑' n : ℕ, a n * t ^ n := by
    rw [degenPolylog_def, ha_sum.tsum_eq_zero_add]
    simp [a, Nat.cast_add, Nat.cast_one, zpow_natCast]
  have hb_norm : Summable fun n : ℕ => ‖t ^ n‖ :=
    (summable_geometric_of_abs_lt_one ht).norm
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha_norm hb_norm
  rw [div_eq_mul_inv, ha_poly, ← tsum_geometric_of_abs_lt_one ht, hcauchy]
  refine tsum_congr fun n => ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hpow : ∀ m ∈ Finset.range (n + 1), a m * t ^ m * t ^ (n - m) = a m * t ^ n := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hmn]
  rw [Finset.sum_congr rfl hpow, ← Finset.sum_mul, Finset.sum_range_succ',
    show a 0 = 0 by simp [a], add_zero, degenHigherHarmonic_def]
  simp only [a, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.add_sub_cancel,
    Nat.cast_add, Nat.cast_one]

/-- Generating function for `degenHarmonic n lam` (`eq. (10)`, `main.tex:112`). -/
theorem neg_degenLog_div_one_sub_eq_tsum {lam t : ℝ} (hlam : lam ≠ 0) (ht : |t| < 1) :
    -degenLog lam (1 - t) / (1 - t) = ∑' n : ℕ, degenHarmonic n lam * t ^ n := by
  rw [← degenPolylog_one_eq_neg_degenLog hlam ht]
  simpa [degenHigherHarmonic_one] using degenPolylog_div_one_sub_eq_tsum hlam 1 ht

/-- Classical harmonic generating function $-\frac{\log(1-t)}{1-t} = \sum_{n=1}^\infty H_n t^n$
(`eq. (1)`, `main.tex:74`, with `harmonic 0 = 0`). -/
theorem harmonic_gf {t : ℝ} (ht : |t| < 1) :
    -Real.log (1 - t) / (1 - t) = ∑' n : ℕ, (harmonic n : ℝ) * t ^ n := by
  let a : ℕ → ℝ := fun n => if n = 0 then 0 else (n : ℝ)⁻¹
  have ha_norm : Summable fun n : ℕ => ‖a n * t ^ n‖ := by
    refine (summable_nat_add_iff 1).mp ?_
    have hgeom := (summable_geometric_of_abs_lt_one (abs_abs t ▸ ht)).mul_left |t|
    refine hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    simp only [a, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Real.norm_eq_abs,
      abs_mul, abs_inv, abs_pow, pow_succ']
    have hn1 : (1 : ℝ) ≤ |((n + 1 : ℕ) : ℝ)| := by
      rw [abs_of_pos (by positivity)]
      exact_mod_cast Nat.succ_pos n
    calc |((n + 1 : ℕ) : ℝ)|⁻¹ * (|t| * |t| ^ n)
        ≤ 1 * (|t| * |t| ^ n) :=
          mul_le_mul_of_nonneg_right (inv_le_one_of_one_le₀ hn1) (by positivity)
      _ = |t| * |t| ^ n := one_mul _
  have ha_sum : Summable fun n : ℕ => a n * t ^ n := ha_norm.of_norm
  have hlog : -Real.log (1 - t) = ∑' n : ℕ, a n * t ^ n := by
    have hs := Real.hasSum_pow_div_log_of_abs_lt_one ht
    rw [← hs.tsum_eq, ha_sum.tsum_eq_zero_add]
    simp [a, div_eq_mul_inv, mul_comm, Nat.cast_add, Nat.cast_one]
  have hb_norm : Summable fun n : ℕ => ‖t ^ n‖ :=
    (summable_geometric_of_abs_lt_one ht).norm
  have hcauchy := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm ha_norm hb_norm
  rw [div_eq_mul_inv, hlog, ← tsum_geometric_of_abs_lt_one ht, hcauchy]
  refine tsum_congr fun n => ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hpow : ∀ m ∈ Finset.range (n + 1), a m * t ^ m * t ^ (n - m) = a m * t ^ n := by
    intro m hm
    have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hmn]
  rw [Finset.sum_congr rfl hpow, ← Finset.sum_mul, Finset.sum_range_succ',
    show a 0 = 0 by simp [a], add_zero, ← Harmonic.genHarmonic_one,
    Harmonic.genHarmonic_eq_sum_range]
  simp only [a, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Real.rpow_neg_one,
    Nat.cast_add, Nat.cast_one]

/-! ### Classical $\lambda \to 0$ limits (`main.tex:108, 119, 124, 135`) -/

/-- Limit $\lim_{\lambda \to 0} \frac{(-\lambda)^n (1)_{n+1,1/\lambda}}{n!} = 1$. -/
theorem degenCoeff_tendsto_one (n : ℕ) :
    Tendsto (fun lam : ℝ => degenCoeff lam n) (𝓝[≠] 0) (𝓝 1) := by
  have hprod : Tendsto (fun lam : ℝ => ∏ j ∈ Finset.range n, (1 - lam / (j + 1 : ℝ)))
      (𝓝[≠] 0) (𝓝 1) := by
    have hcont : Continuous (fun lam : ℝ => ∏ j ∈ Finset.range n, (1 - lam / (j + 1 : ℝ))) :=
      continuous_finsetProd _ fun j _ => continuous_const.sub (continuous_id.div_const _)
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with lam hlam
  exact (degenCoeff_eq_prod_one_sub hlam n).symm

/-- Classical limit $\lim_{\lambda \to 0} H_{n,\lambda}^{(k)} = H_n^{(k)}$ (`main.tex:135`). -/
theorem degenHigherHarmonic_tendsto_genHarmonic (n k : ℕ) :
    Tendsto (fun lam : ℝ => degenHigherHarmonic n k lam) (𝓝[≠] 0)
      (𝓝 (Harmonic.genHarmonic n (k : ℝ))) := by
  simp_rw [degenHigherHarmonic_def, Harmonic.genHarmonic_natCast_eq_sum_range]
  refine tendsto_finsetSum _ fun l _ => ?_
  simpa using (degenCoeff_tendsto_one l).div_const ((l + 1 : ℝ) ^ k)

/-- Classical limit $\lim_{\lambda \to 0} H_{n,\lambda} = H_n$ (`main.tex:119`). -/
theorem degenHarmonic_tendsto_harmonic (n : ℕ) :
    Tendsto (fun lam : ℝ => degenHarmonic n lam) (𝓝[≠] 0) (𝓝 (harmonic n : ℝ)) := by
  simpa [degenHigherHarmonic_one, Harmonic.genHarmonic_one] using
    degenHigherHarmonic_tendsto_genHarmonic n 1

/-- Classical limit $\lim_{\lambda \to 0} \mathrm{Li}_{k,\lambda}(t) =
\sum_{n=1}^\infty \frac{t^n}{n^k}$ for $|t| < 1$ (`main.tex:108`). -/
theorem degenPolylog_tendsto (k : ℤ) {t : ℝ} (ht : |t| < 1) :
    Tendsto (fun lam : ℝ => degenPolylog k lam t) (𝓝[≠] 0)
      (𝓝 (∑' n : ℕ, t ^ (n + 1) / ((n + 1 : ℝ) ^ k))) := by
  let f : ℝ → ℕ → ℝ := fun lam n => degenCoeff lam n / ((n + 1 : ℝ) ^ k) * t ^ (n + 1)
  let g : ℕ → ℝ := fun n => t ^ (n + 1) / ((n + 1 : ℝ) ^ k)
  obtain ⟨m, hm⟩ := exists_nat_ge (1 - (k : ℝ))
  let bound : ℕ → ℝ := fun n => ((n + 1 : ℕ) : ℝ) ^ m * |t| ^ (n + 1)
  have h_sum : Summable bound := by
    have hpow := summable_pow_mul_geometric_of_norm_lt_one m
      (show ‖|t|‖ < 1 by simpa [Real.norm_eq_abs, abs_abs] using ht)
    exact (hpow.comp_injective Nat.succ_injective).congr fun n => by
      simp [bound]
  have hab : ∀ n : ℕ, Tendsto (fun lam : ℝ => f lam n) (𝓝[≠] 0) (𝓝 (g n)) := by
    intro n
    have h := ((degenCoeff_tendsto_one n).div_const ((n + 1 : ℝ) ^ k)).mul_const (t ^ (n + 1))
    simpa [f, g, div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using h
  have hprod_bound : ∀ n : ℕ, ∏ j ∈ Finset.range n, ((j + 2 : ℝ) / (j + 1 : ℝ)) =
      (n + 1 : ℝ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      have hn1 : (n + 1 : ℝ) ≠ 0 := by positivity
      push_cast
      field_simp [hn1]
      ring
  have h_bound : ∀ᶠ lam in 𝓝[≠] (0 : ℝ), ∀ n : ℕ, ‖f lam n‖ ≤ bound n := by
    have hball : ∀ᶠ lam in 𝓝 (0 : ℝ), |lam| ≤ 1 := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) zero_lt_one] with lam hlam
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hlam
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with lam hlam1 hlam0 n
    have hcoeff : |degenCoeff lam n| ≤ (n + 1 : ℝ) := by
      rw [degenCoeff_eq_prod_one_sub hlam0, Finset.abs_prod, ← hprod_bound n]
      refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun j _ => ?_
      have hj1 : (0 : ℝ) < j + 1 := by positivity
      calc |1 - lam / (j + 1 : ℝ)|
          ≤ |1| + |lam / (j + 1 : ℝ)| := abs_sub 1 _
        _ = 1 + |lam| / (j + 1 : ℝ) := by rw [abs_one, abs_div, abs_of_pos hj1]
        _ ≤ 1 + 1 / (j + 1 : ℝ) := add_le_add_right (div_le_div_of_nonneg_right hlam1 hj1.le) 1
        _ = (j + 2 : ℝ) / (j + 1 : ℝ) := by field_simp [hj1.ne']; ring
    have hn1 : (1 : ℝ) ≤ (n + 1 : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hz_pos : (0 : ℝ) < (n + 1 : ℝ) ^ k := zpow_pos (by positivity) k
    have hrpow : (n + 1 : ℝ) ^ (1 - (k : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) ^ m := by
      rw [← Real.rpow_natCast ((n + 1 : ℕ) : ℝ) m]
      push_cast
      exact Real.rpow_le_rpow_of_exponent_le hn1 hm
    have hdiv : |degenCoeff lam n / ((n + 1 : ℝ) ^ k)| ≤ ((n + 1 : ℕ) : ℝ) ^ m := by
      rw [abs_div, abs_of_pos hz_pos]
      calc |degenCoeff lam n| / (n + 1 : ℝ) ^ k
          ≤ (n + 1 : ℝ) / (n + 1 : ℝ) ^ k := div_le_div_of_nonneg_right hcoeff hz_pos.le
        _ = (n + 1 : ℝ) ^ (1 - (k : ℝ)) := by
            symm
            rw [Real.rpow_sub (by positivity), Real.rpow_one, Real.rpow_intCast]
        _ ≤ ((n + 1 : ℕ) : ℝ) ^ m := hrpow
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    exact mul_le_mul_of_nonneg_right hdiv (pow_nonneg (abs_nonneg t) (n + 1))
  simpa [degenPolylog_def, f, g] using tendsto_tsum_of_dominated_convergence h_sum hab h_bound

/-- Classical limit $\lim_{\lambda \to 0} \zeta_\lambda(s) = \zeta(s)$ for $\mathrm{Re}(s) > 1$
(`main.tex:124`). -/
theorem degenZeta_tendsto {s : ℂ} (hs : 1 < s.re) :
    Tendsto (fun lam : ℝ => degenZeta lam s) (𝓝[≠] 0) (𝓝 (riemannZeta s)) := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow hs]
  let δ : ℝ := (s.re - 1) / 2
  have hδ0 : 0 < δ := by dsimp [δ]; linarith
  let f : ℝ → ℕ → ℂ := fun lam n => (degenCoeff lam n : ℂ) / ((n + 1 : ℂ) ^ s)
  let g : ℕ → ℂ := fun n => 1 / ((n + 1 : ℂ) ^ s)
  let bound : ℕ → ℝ := fun n => Real.exp δ * ((n + 1 : ℝ) ^ (s.re - δ))⁻¹
  have h_sum : Summable bound := by
    have hgt : 1 < s.re - δ := by dsimp [δ]; linarith
    have h := Real.summable_nat_rpow_inv.mpr hgt
    have h1 : Summable fun n : ℕ => ((n + 1 : ℝ) ^ (s.re - δ))⁻¹ :=
      (h.comp_injective Nat.succ_injective).congr fun n => by simp [Nat.succ_eq_add_one]
    exact h1.mul_left (Real.exp δ)
  have hab : ∀ n : ℕ, Tendsto (fun lam : ℝ => f lam n) (𝓝[≠] 0) (𝓝 (g n)) := by
    intro n
    have hc : Tendsto (fun lam : ℝ => (degenCoeff lam n : ℂ)) (𝓝[≠] 0) (𝓝 (1 : ℂ)) := by
      have h := (Complex.continuous_ofReal.tendsto 1).comp (degenCoeff_tendsto_one n)
      simpa [Function.comp_def] using h
    exact hc.div_const ((n + 1 : ℂ) ^ s)
  have h_bound : ∀ᶠ lam in 𝓝[≠] (0 : ℝ), ∀ n : ℕ, ‖f lam n‖ ≤ bound n := by
    have hball : ∀ᶠ lam in 𝓝 (0 : ℝ), |lam| ≤ δ := by
      filter_upwards [Metric.closedBall_mem_nhds (0 : ℝ) hδ0] with lam hlam
      simpa [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] using hlam
    filter_upwards [nhdsWithin_le_nhds hball, self_mem_nhdsWithin] with lam hlamδ hlam0 n
    have hcoeff : |degenCoeff lam n| ≤ Real.exp δ * (n + 1 : ℝ) ^ δ := by
      have hterm : ∀ j ∈ Finset.range n,
          |1 - lam / (j + 1 : ℝ)| ≤ Real.exp (δ / (j + 1 : ℝ)) := by
        intro j _
        have hj1 : (0 : ℝ) < j + 1 := by positivity
        calc |1 - lam / (j + 1 : ℝ)|
            ≤ |1| + |lam / (j + 1 : ℝ)| := abs_sub 1 _
          _ = 1 + |lam| / (j + 1 : ℝ) := by rw [abs_one, abs_div, abs_of_pos hj1]
          _ ≤ 1 + δ / (j + 1 : ℝ) := add_le_add_right (div_le_div_of_nonneg_right hlamδ hj1.le) 1
          _ ≤ Real.exp (δ / (j + 1 : ℝ)) := by
              rw [add_comm]; exact Real.add_one_le_exp (δ / (j + 1 : ℝ))
      have hharm : (harmonic n : ℝ) ≤ 1 + Real.log (n + 1 : ℝ) := by
        rcases Nat.eq_zero_or_pos n with rfl | hn0
        · simp
        · have hlog : Real.log (n : ℝ) ≤ Real.log (n + 1 : ℝ) :=
            Real.log_le_log (by positivity) (by linarith)
          linarith [harmonic_le_one_add_log n]
      have hsum_harm : ∑ j ∈ Finset.range n, δ / (j + 1 : ℝ) = δ * (harmonic n : ℝ) := by
        have h0 : ∑ j ∈ Finset.range n, (j + 1 : ℝ)⁻¹ = (harmonic n : ℝ) := by
          simpa using sum_inv_succ_Ico 0 n (Nat.zero_le n)
        simp_rw [div_eq_mul_inv, ← Finset.mul_sum, h0]
      calc |degenCoeff lam n|
          = ∏ j ∈ Finset.range n, |1 - lam / (j + 1 : ℝ)| := by
            rw [degenCoeff_eq_prod_one_sub hlam0, Finset.abs_prod]
        _ ≤ ∏ j ∈ Finset.range n, Real.exp (δ / (j + 1 : ℝ)) :=
            Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) hterm
        _ = Real.exp (δ * (harmonic n : ℝ)) := by rw [← Real.exp_sum, hsum_harm]
        _ ≤ Real.exp (δ * (1 + Real.log (n + 1 : ℝ))) :=
            Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hharm hδ0.le)
        _ = Real.exp δ * (n + 1 : ℝ) ^ δ := by
            rw [mul_add, mul_one, Real.exp_add, mul_comm δ, Real.rpow_def_of_pos (by positivity)]
    have hn : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    have hcpow : ‖(n + 1 : ℂ) ^ s‖ = (n + 1 : ℝ) ^ s.re := by
      simpa [Nat.cast_add, Nat.cast_one] using Complex.norm_cpow_eq_rpow_re_of_pos hn s
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, hcpow]
    calc |degenCoeff lam n| / (n + 1 : ℝ) ^ s.re
        ≤ (Real.exp δ * (n + 1 : ℝ) ^ δ) / (n + 1 : ℝ) ^ s.re :=
          div_le_div_of_nonneg_right hcoeff (Real.rpow_pos_of_pos hn _).le
      _ = Real.exp δ * ((n + 1 : ℝ) ^ (s.re - δ))⁻¹ := by
          rw [mul_div_assoc, ← Real.rpow_sub hn, ← Real.rpow_neg hn.le]
          ring_nf
  simpa [degenZeta_def, f, g] using tendsto_tsum_of_dominated_convergence h_sum hab h_bound

/-- Exact closed form of `degenCoeff (-2) n`. -/
theorem degenCoeff_neg_two (n : ℕ) :
    degenCoeff (-2) n = ((n + 1 : ℝ) * (n + 2 : ℝ)) / 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [degenCoeff_succ (by norm_num : (-2 : ℝ) ≠ 0), ih]
    push_cast
    have hn : (n + 1 : ℝ) ≠ 0 := by positivity
    field_simp [hn]
    ring

/-- Convergence erratum counterexample to the unrestricted `eq. (12)` claim (`main.tex:120`):
even with `(-2 : ℝ) ≠ 0` and `(2 : ℂ).re > 1`, the defining series of `degenZeta (-2) 2`
diverges. -/
theorem degenZeta_diverges_at_neg_two :
    (-2 : ℝ) ≠ 0 ∧ (1 : ℝ) < (2 : ℂ).re ∧
      ¬ Summable fun n : ℕ => (degenCoeff (-2) n : ℂ) / ((n + 1 : ℂ) ^ (2 : ℂ)) := by
  refine ⟨by norm_num, by norm_num, fun hsum => ?_⟩
  have hlim := hsum.tendsto_atTop_zero
  have hre : Tendsto
      (fun n : ℕ => (((degenCoeff (-2) n : ℂ) / ((n + 1 : ℂ) ^ (2 : ℂ)))).re)
      atTop (𝓝 (0 : ℝ)) := by
    simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp hlim
  have hhalf : ∀ n : ℕ,
      (1 / 2 : ℝ) ≤ (((degenCoeff (-2) n : ℂ) / ((n + 1 : ℂ) ^ (2 : ℂ)))).re := by
    intro n
    have hcast :
        (((degenCoeff (-2) n : ℂ) / ((n + 1 : ℂ) ^ (2 : ℂ)))).re =
          degenCoeff (-2) n / (n + 1 : ℝ) ^ 2 := by
      have hden : ((n + 1 : ℂ) ^ (2 : ℂ)) = (((n + 1 : ℝ) ^ 2 : ℝ) : ℂ) := by
        norm_cast
      rw [hden]
      norm_cast
    rw [hcast, degenCoeff_neg_two]
    have hn1 : (0 : ℝ) < (n + 1 : ℝ) := by positivity
    rw [le_div_iff₀ (sq_pos_of_pos hn1)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  have hge := ge_of_tendsto hre (Eventually.of_forall hhalf)
  norm_num at hge

/-! ### Interval-integral / series interchange helper -/

/-- Interchange `∫ x in (0 : ℝ)..1, ∑' k, f k x = ∑' k, ∫ x in (0 : ℝ)..1, f k x` via
dominated convergence when each `f k` is integrable on `[0, 1]` and the `L¹` norms are summable. -/
theorem intervalIntegral_tsum_of_summable_integral_norm {f : ℕ → ℝ → ℝ}
    (hf_int : ∀ k : ℕ, IntervalIntegrable (f k) volume 0 1)
    (hf_sum : Summable fun k : ℕ => ∫ x in (0 : ℝ)..1, ‖f k x‖) :
    ∫ x in (0 : ℝ)..1, (∑' k : ℕ, f k x) = ∑' k : ℕ, ∫ x in (0 : ℝ)..1, f k x := by
  have h01 : (0 : ℝ) ≤ 1 := by norm_num
  have hint : ∀ k : ℕ, Integrable (f k) (volume.restrict (Set.Ioc 0 1)) := fun k =>
    (intervalIntegrable_iff_integrableOn_Ioc_of_le h01).mp (hf_int k)
  have hsum : Summable fun k : ℕ => ∫ x in Set.Ioc (0 : ℝ) 1, ‖f k x‖ := by
    refine hf_sum.congr fun k => ?_
    rw [intervalIntegral.integral_of_le h01]
  have heq := (MeasureTheory.integral_tsum_of_summable_integral_norm hint hsum).symm
  rw [intervalIntegral.integral_of_le h01, heq]
  refine tsum_congr fun k => ?_
  rw [intervalIntegral.integral_of_le h01]

end Papers.arxiv_2308_15013
