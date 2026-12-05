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
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Moebius
public import Mathlib.Order.Interval.Finset.Nat
public import Papers.arxiv_2302_12218.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Counterexamples to Compiled Statement Discrepancies in `arXiv:2302.12218v1`

This module formalizes self-contained mathematical counterexamples on genuine carriers
illustrating five statement discrepancies in Junda Pan's paper *"An Elementary Proof of the Prime
Number Theorem based on Möbius Function"* (`arXiv:2302.12218v1`):

1. `eq5_middle_sum_ne_left_sum_at_two`: In Eq. (5), the middle sum
   $\sum_{1 \le n \le x} \mu(n) \lfloor x / n \rfloor \log(x / n)$ fails to equal
   $\sum_{1 \le n \le x} \mathcal{F}(x / n)$ (at $x = 2$, they evaluate to $2 \log 2$ and
   $\log 2$, respectively).
2. `eq6_unweighted_integral_not_implied`: In Eq. (6), changing variables from
   $\int_1^x \mathcal{F}(x / t) \, dt = \mathcal{O}(x)$ to $\mathcal{H}(y)$ omits the Jacobian
   factor $1 / (2 \sqrt{y})$; the bounded model function $h_0(y) = \sin(\sqrt{y})$ satisfies
   both the logarithmic-scale $\mathcal{O}(e^{\sqrt{x}})$ bound and the weighted integral bound
   $\left|\int_{x_1}^{x_2} \frac{h_0(y)}{\sqrt{y}} \, dy\right| \le 4$, while its unweighted
   integral $\int_0^{((2k+1)\pi)^2} \sin(\sqrt{y}) \, dy = 2(2k+1)\pi$ is unbounded.
3. `eq13_pointwise_signedLambdaTwo_not_bigO_log`: In the proof of Lemma 1 (line 165 and Eq. (13),
   line 169), the pointwise claims $\Lambda_2^-(n) - 2\Lambda(n)\log(x/n) = \mathcal{O}(\log n)$
   and $2\Lambda(n)\log(x/n) = |\Lambda_2^-(n)| + \mathcal{O}(\log n)$ fail along primes $n = p$
   at $x = p^2$, where the remainders are $-3(\log p)^2$ and $(\log p)^2$, respectively.
4. `eq14_pointwise_selbergLambdaTwo_not_bigO_one`: In Eq. (14), the pointwise claim
   $2 \log n = \Lambda_2(n) + \mathcal{O}(1)$ fails along prime numbers $p$, where
   $\Lambda_2(p) - 2 \log p = (\log p)^2 - 2 \log p \to \infty$.
5. `line189_theta_add_vonMangoldt_not_bigO_one`: In the proof of Lemma 1 (line 189), the
   pointwise claim $\Theta(n) + \Lambda(n) = \mathcal{O}(1)$ fails along prime numbers $p$, where
   $\Theta(p) + \Lambda(p) = \log p \to \infty$.

All proofs in this file use standard Lean axioms.
-/

public section

open Filter MeasureTheory Set
open scoped ArithmeticFunction ArithmeticFunction.Moebius

namespace Papers.arxiv_2302_12218

/-! ### Discrepancy 1: Equation (5) Middle Sum vs. Left Sum -/

private lemma floor_two_nat : ⌊(2 : ℝ)⌋₊ = 2 := by
  exact_mod_cast Nat.floor_natCast 2

private lemma finset_Ioc_zero_two : Finset.Ioc 0 2 = {1, 2} := by
  decide

/-- In Eq. (5) of `arXiv:2302.12218v1`, the middle sum
$\sum_{1 \le n \le x} \mu(n) \lfloor x / n \rfloor \log(x / n)$ does not equal
$\sum_{1 \le n \le x} \mathcal{F}(x / n)$: at $x = 2$, the left-hand side evaluates to $\log 2$
whereas the middle sum evaluates to $2 \log 2$. -/
theorem eq5_middle_sum_ne_left_sum_at_two :
    (∑ n ∈ Finset.Ioc 0 ⌊(2 : ℝ)⌋₊, mertensLogAvg (2 / n)) = Real.log 2 ∧
      (∑ n ∈ Finset.Ioc 0 ⌊(2 : ℝ)⌋₊,
        (ArithmeticFunction.moebius n : ℝ) * (⌊(2 : ℝ) / n⌋₊ : ℝ) * Real.log (2 / n)) =
        2 * Real.log 2 ∧
      (∑ n ∈ Finset.Ioc 0 ⌊(2 : ℝ)⌋₊, mertensLogAvg (2 / n)) ≠
        ∑ n ∈ Finset.Ioc 0 ⌊(2 : ℝ)⌋₊,
          (ArithmeticFunction.moebius n : ℝ) * (⌊(2 : ℝ) / n⌋₊ : ℝ) * Real.log (2 / n) := by
  have hlhs : (∑ n ∈ Finset.Ioc 0 ⌊(2 : ℝ)⌋₊, mertensLogAvg (2 / n)) = Real.log 2 := by
    rw [floor_two_nat, finset_Ioc_zero_two, Finset.sum_pair (by decide)]
    simp only [Nat.cast_one, Nat.cast_ofNat, div_one, div_self (two_ne_zero : (2 : ℝ) ≠ 0),
      mertensLogAvg_apply, floor_two_nat, finset_Ioc_zero_two]
    rw [Finset.sum_pair (by decide)]
    simp [ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  have hmid : (∑ n ∈ Finset.Ioc 0 ⌊(2 : ℝ)⌋₊,
      (ArithmeticFunction.moebius n : ℝ) * (⌊(2 : ℝ) / n⌋₊ : ℝ) * Real.log (2 / n)) =
      2 * Real.log 2 := by
    rw [floor_two_nat, finset_Ioc_zero_two, Finset.sum_pair (by decide)]
    simp [ArithmeticFunction.moebius_apply_prime Nat.prime_two]
  refine ⟨hlhs, hmid, ?_⟩
  rw [hlhs, hmid]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  linarith

/-! ### Discrepancy 2: Equation (6) Omitted Jacobian Factor -/

private lemma hasDerivAt_neg_two_cos_sqrt {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t ↦ -2 * Real.cos (Real.sqrt t)) (Real.sin (Real.sqrt y) / Real.sqrt y) y := by
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt y)) y := Real.hasDerivAt_sqrt hy.ne'
  have hcos : HasDerivAt (fun t ↦ Real.cos (Real.sqrt t))
      (-Real.sin (Real.sqrt y) * (1 / (2 * Real.sqrt y))) y :=
    (Real.hasDerivAt_cos (Real.sqrt y)).comp y hsqrt
  have hmul := hcos.const_mul (-2)
  have hsy : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  have heq : -2 * (-Real.sin (Real.sqrt y) * (1 / (2 * Real.sqrt y))) =
      Real.sin (Real.sqrt y) / Real.sqrt y := by
    field_simp [hsy]
  exact heq ▸ hmul

private lemma abs_sin_sqrt_div_sqrt_le_one (y : ℝ) :
    |Real.sin (Real.sqrt y) / Real.sqrt y| ≤ 1 := by
  rcases le_or_gt y 0 with hy | hy
  · simp [Real.sqrt_eq_zero_of_nonpos hy]
  · have hsy : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
    rw [abs_div, abs_of_pos hsy, div_le_one hsy]
    have h1 := Real.abs_sin_le_abs (x := Real.sqrt y)
    rwa [abs_of_pos hsy] at h1

private lemma integral_sin_sqrt_div_sqrt_of_le {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    (∫ y in a..b, Real.sin (Real.sqrt y) / Real.sqrt y) =
      -2 * Real.cos (Real.sqrt b) - (-2 * Real.cos (Real.sqrt a)) := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun t ↦ -2 * Real.cos (Real.sqrt t)) hab ?_ ?_ ?_
  · exact ((Real.continuous_cos.comp Real.continuous_sqrt).const_mul (-2)).continuousOn
  · intro y hy
    exact hasDerivAt_neg_two_cos_sqrt (ha.trans_lt hy.1)
  · have hmeas : AEStronglyMeasurable (fun y ↦ Real.sin (Real.sqrt y) / Real.sqrt y)
        (volume.restrict (Set.uIoc a b)) :=
      ((Real.continuous_sin.comp Real.continuous_sqrt).measurable.div
        Real.continuous_sqrt.measurable).aestronglyMeasurable
    refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun' hmeas ?_
    exact Filter.Eventually.of_forall fun y ↦ by
      dsimp only
      rw [Real.norm_eq_abs]
      exact abs_sin_sqrt_div_sqrt_le_one y

private lemma abs_integral_sin_sqrt_div_sqrt_le_four {x₁ x₂ : ℝ} (hx₁ : 0 ≤ x₁) (hx₂ : 0 ≤ x₂) :
    |∫ y in x₁..x₂, Real.sin (Real.sqrt y) / Real.sqrt y| ≤ 4 := by
  wlog hle : x₁ ≤ x₂
  · rw [intervalIntegral.integral_symm, abs_neg]
    exact this hx₂ hx₁ (le_of_not_ge hle)
  rw [integral_sin_sqrt_div_sqrt_of_le hx₁ hle]
  have h1 : |Real.cos (Real.sqrt x₁)| ≤ 1 := Real.abs_cos_le_one _
  have h2 : |Real.cos (Real.sqrt x₂)| ≤ 1 := Real.abs_cos_le_one _
  have hdiff : -2 * Real.cos (Real.sqrt x₂) - (-2 * Real.cos (Real.sqrt x₁)) =
      2 * (Real.cos (Real.sqrt x₁) - Real.cos (Real.sqrt x₂)) := by ring
  rw [hdiff, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    2 * |Real.cos (Real.sqrt x₁) - Real.cos (Real.sqrt x₂)|
        ≤ 2 * (|Real.cos (Real.sqrt x₁)| + |Real.cos (Real.sqrt x₂)|) := by
      gcongr; exact abs_sub _ _
    _ ≤ 2 * (1 + 1) := by linarith
    _ = 4 := by norm_num

private lemma abs_integral_exp_sqrt_sin_le (x : ℝ) :
    |∫ t in (1 : ℝ)..Real.exp (Real.sqrt x),
      (Real.exp (Real.sqrt x) / t) *
        Real.sin (Real.sqrt ((Real.log (Real.exp (Real.sqrt x) / t)) ^ 2))| ≤
      2 * Real.exp (Real.sqrt x) := by
  set X := Real.exp (Real.sqrt x)
  have hX1 : 1 ≤ X := Real.one_le_exp (Real.sqrt_nonneg x)
  have hXpos : 0 < X := zero_lt_one.trans_le hX1
  have hcongr : EqOn
      (fun t ↦ (X / t) * Real.sin (Real.sqrt ((Real.log (X / t)) ^ 2)))
      (fun t ↦ (X / t) * Real.sin (Real.log (X / t)))
      (Set.uIcc 1 X) := by
    intro t ht
    dsimp only
    rw [Set.uIcc_of_le hX1] at ht
    have htpos : 0 < t := zero_lt_one.trans_le ht.1
    have h1le : 1 ≤ X / t := (one_le_div htpos).mpr ht.2
    rw [Real.sqrt_sq (Real.log_nonneg h1le)]
  rw [intervalIntegral.integral_congr hcongr]
  have hint : ∫ t in (1 : ℝ)..X, (X / t) * Real.sin (Real.log (X / t)) =
      X * Real.cos (Real.log (X / X)) - X * Real.cos (Real.log (X / 1)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f := fun t ↦ X * Real.cos (Real.log (X / t))) (fun t ht ↦ ?_) ?_
    · rw [Set.uIcc_of_le hX1] at ht
      have htpos : 0 < t := zero_lt_one.trans_le ht.1
      have hlog : HasDerivAt (fun s ↦ Real.log (X / s)) (-t⁻¹) t := by
        have hdiv : HasDerivAt (fun s ↦ X / s) (-X / t ^ 2) t := by
          have h := (hasDerivAt_inv htpos.ne').const_mul X
          have heq : X * -(t ^ 2)⁻¹ = -X / t ^ 2 := by ring
          exact heq ▸ h
        have hcomp := (Real.hasDerivAt_log (div_pos hXpos htpos).ne').comp t hdiv
        have heq : (X / t)⁻¹ * (-X / t ^ 2) = -t⁻¹ := by
          field_simp [hXpos.ne', htpos.ne']
        exact heq ▸ hcomp
      have hcos := ((Real.hasDerivAt_cos (Real.log (X / t))).comp t hlog).const_mul X
      have heq : X * (-Real.sin (Real.log (X / t)) * -t⁻¹) =
          (X / t) * Real.sin (Real.log (X / t)) := by ring
      exact heq ▸ hcos
    · refine ContinuousOn.intervalIntegrable fun t ht ↦ ?_
      rw [Set.uIcc_of_le hX1] at ht
      have htpos : 0 < t := zero_lt_one.trans_le ht.1
      have hcont_div : ContinuousAt (fun s ↦ X / s) t :=
        continuousAt_const.div continuousAt_id htpos.ne'
      have hcont_log : ContinuousAt (fun s ↦ Real.log (X / s)) t :=
        (Real.differentiableAt_log (div_pos hXpos htpos).ne').continuousAt.comp hcont_div
      exact (hcont_div.mul (Real.continuous_sin.continuousAt.comp hcont_log)).continuousWithinAt
  rw [hint, div_self hXpos.ne', Real.log_one, Real.cos_zero, mul_one, div_one,
    Real.log_exp (Real.sqrt x)]
  have hfac : X - X * Real.cos (Real.sqrt x) = X * (1 - Real.cos (Real.sqrt x)) := by ring
  rw [hfac, abs_mul, abs_of_pos hXpos, mul_comm X]
  refine mul_le_mul_of_nonneg_right ?_ hXpos.le
  calc
    |1 - Real.cos (Real.sqrt x)| ≤ |(1 : ℝ)| + |Real.cos (Real.sqrt x)| := abs_sub _ _
    _ ≤ 1 + 1 := by simp only [abs_one]; linarith [Real.abs_cos_le_one (Real.sqrt x)]
    _ = 2 := by norm_num

private lemma hasDerivAt_sin_sqrt_antideriv {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t ↦ 2 * Real.sin (Real.sqrt t) - 2 * Real.sqrt t * Real.cos (Real.sqrt t))
      (Real.sin (Real.sqrt y)) y := by
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt y)) y := Real.hasDerivAt_sqrt hy.ne'
  have h1 : HasDerivAt (fun t ↦ 2 * Real.sin (Real.sqrt t))
      (2 * (Real.cos (Real.sqrt y) * (1 / (2 * Real.sqrt y)))) y :=
    ((Real.hasDerivAt_sin (Real.sqrt y)).comp y hsqrt).const_mul 2
  have h2a : HasDerivAt (fun t ↦ 2 * Real.sqrt t) (2 * (1 / (2 * Real.sqrt y))) y :=
    hsqrt.const_mul 2
  have h2b : HasDerivAt (fun t ↦ Real.cos (Real.sqrt t))
      (-Real.sin (Real.sqrt y) * (1 / (2 * Real.sqrt y))) y :=
    (Real.hasDerivAt_cos (Real.sqrt y)).comp y hsqrt
  have hsub := h1.sub (h2a.mul h2b)
  have hsy : Real.sqrt y ≠ 0 := (Real.sqrt_pos.mpr hy).ne'
  have hsq : Real.sqrt y * Real.sqrt y = y := Real.mul_self_sqrt hy.le
  have heq : 2 * (Real.cos (Real.sqrt y) * (1 / (2 * Real.sqrt y))) -
      (2 * (1 / (2 * Real.sqrt y)) * Real.cos (Real.sqrt y) +
        2 * Real.sqrt y * (-Real.sin (Real.sqrt y) * (1 / (2 * Real.sqrt y)))) =
      Real.sin (Real.sqrt y) := by
    field_simp [hsy]
    ring
  exact heq ▸ hsub

private lemma integral_sin_sqrt_odd_pi_sq (k : ℕ) :
    (∫ y in (0 : ℝ)..(((2 * (k : ℝ) + 1) * Real.pi) ^ 2), Real.sin (Real.sqrt y)) =
      2 * ((2 * (k : ℝ) + 1) * Real.pi) := by
  set u := (2 * (k : ℝ) + 1) * Real.pi
  have hu : 0 ≤ u := by positivity
  have hu2 : 0 ≤ u ^ 2 := sq_nonneg u
  have hint : (∫ y in (0 : ℝ)..(u ^ 2), Real.sin (Real.sqrt y)) =
      (2 * Real.sin (Real.sqrt (u ^ 2)) - 2 * Real.sqrt (u ^ 2) * Real.cos (Real.sqrt (u ^ 2))) -
        (2 * Real.sin (Real.sqrt 0) - 2 * Real.sqrt 0 * Real.cos (Real.sqrt 0)) := by
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
      (f := fun t ↦ 2 * Real.sin (Real.sqrt t) - 2 * Real.sqrt t * Real.cos (Real.sqrt t))
      hu2 ?_ ?_ ?_
    · have hcont1 : Continuous (fun t ↦ 2 * Real.sin (Real.sqrt t)) :=
        (Real.continuous_sin.comp Real.continuous_sqrt).const_mul 2
      have hcont2 : Continuous (fun t ↦ 2 * Real.sqrt t * Real.cos (Real.sqrt t)) :=
        (Real.continuous_sqrt.const_mul 2).mul (Real.continuous_cos.comp Real.continuous_sqrt)
      exact (hcont1.sub hcont2).continuousOn
    · intro y hy
      exact hasDerivAt_sin_sqrt_antideriv hy.1
    · exact (Real.continuous_sin.comp Real.continuous_sqrt).intervalIntegrable _ _
  rw [hint, Real.sqrt_sq hu, Real.sqrt_zero]
  have hsin : Real.sin u = 0 := by
    have hu' : u = Real.pi + (k : ℝ) * (2 * Real.pi) := by simp only [u]; ring
    rw [hu', Real.sin_add_nat_mul_two_pi, Real.sin_pi]
  have hcos : Real.cos u = -1 := by
    have hu' : u = Real.pi + (k : ℝ) * (2 * Real.pi) := by simp only [u]; ring
    rw [hu', Real.cos_add_nat_mul_two_pi, Real.cos_pi]
  simp [hsin, hcos]

/-- In Eq. (6) of `arXiv:2302.12218v1`, passing from $\int_1^x \mathcal{F}(x / t) \, dt =
\mathcal{O}(x)$ to $\left|\int_{x_1}^{x_2} \mathcal{H}(y) \, dy\right| \le M$ omits the
change-of-variables Jacobian factor $1 / (2 \sqrt{y})$. The model function
$h_0(y) = \sin(\sqrt{y})$ satisfies $|h_0(y)| \le 1$, the logarithmic-scale bound
$\left|\int_1^{e^{\sqrt{x}}} (e^{\sqrt{x}} / t) h_0((\log(e^{\sqrt{x}}/t))^2) \, dt\right| \le
2 e^{\sqrt{x}}$, and the weighted integral bound
$\left|\int_{x_1}^{x_2} \frac{h_0(y)}{\sqrt{y}} \, dy\right| \le 4$ for all $x_1, x_2 \ge 0$,
yet the unweighted integral $\int_0^{x_2} h_0(y) \, dy$ is unbounded as $x_2 \to \infty$. -/
theorem eq6_unweighted_integral_not_implied :
    (∀ y : ℝ, |Real.sin (Real.sqrt y)| ≤ 1) ∧
      (∀ x : ℝ, 0 ≤ x →
        |∫ t in (1 : ℝ)..Real.exp (Real.sqrt x),
          (Real.exp (Real.sqrt x) / t) *
            Real.sin (Real.sqrt ((Real.log (Real.exp (Real.sqrt x) / t)) ^ 2))| ≤
          2 * Real.exp (Real.sqrt x)) ∧
      (∀ x₁ x₂ : ℝ, 0 ≤ x₁ → 0 ≤ x₂ →
        |∫ y in x₁..x₂, Real.sin (Real.sqrt y) / Real.sqrt y| ≤ 4) ∧
      ∀ M : ℝ, ∃ x₂ : ℝ, 0 ≤ x₂ ∧ M < |∫ y in (0 : ℝ)..x₂, Real.sin (Real.sqrt y)| := by
  refine ⟨fun y ↦ Real.abs_sin_le_one _, fun x _ ↦ abs_integral_exp_sqrt_sin_le x,
    fun _ _ hx₁ hx₂ ↦ abs_integral_sin_sqrt_div_sqrt_le_four hx₁ hx₂, fun M ↦ ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (|M| / (4 * Real.pi))
  refine ⟨((2 * (k : ℝ) + 1) * Real.pi) ^ 2, sq_nonneg _, ?_⟩
  rw [integral_sin_sqrt_odd_pi_sq]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hpos : 0 < 2 * ((2 * (k : ℝ) + 1) * Real.pi) := by positivity
  rw [abs_of_pos hpos]
  have hk' : |M| < (k : ℝ) * (4 * Real.pi) := (div_lt_iff₀ (by positivity)).mp hk
  have hM : M ≤ |M| := le_abs_self M
  nlinarith

private lemma vonMangoldt_mul_self_prime {p : ℕ} (hp : p.Prime) : (Λ * Λ) p = 0 := by
  rw [ArithmeticFunction.mul_apply]
  refine Finset.sum_eq_zero fun xy hxy ↦ ?_
  rcases Nat.mem_divisorsAntidiagonal.mp hxy with ⟨hprod, _⟩
  rcases hp.eq_one_or_self_of_dvd xy.1 ⟨xy.2, hprod.symm⟩ with h1 | hp1
  · simp [h1]
  · have h2 : xy.2 = 1 :=
      mul_left_cancel₀ hp.ne_zero ((hp1 ▸ hprod).trans (mul_one p).symm)
    simp [h2]

private lemma selbergLambdaTwo_prime {p : ℕ} (hp : p.Prime) :
    ArithmeticFunction.selbergLambdaTwo p = Real.log p ^ 2 := by
  rw [ArithmeticFunction.selbergLambdaTwo_eq_vonMangoldt_mul_add,
    vonMangoldt_mul_self_prime hp, zero_add, ArithmeticFunction.vonMangoldt_apply_prime hp, sq]

private lemma signedLambdaTwo_prime {p : ℕ} (hp : p.Prime) :
    signedLambdaTwo p = -Real.log p ^ 2 := by
  rw [signedLambdaTwo_apply, vonMangoldt_mul_self_prime hp,
    ArithmeticFunction.vonMangoldt_apply_prime hp, zero_sub, sq]

/-! ### Discrepancy 3: Line 165 & Eq. (13) Pointwise Claims for $\Lambda_2^-$ -/

/-- In the proof of Lemma 1 of `arXiv:2302.12218v1` (line 165 and Eq. (13), line 169), the
pointwise estimates $\Lambda_2^-(n) - 2\Lambda(n)\log(x/n) = \mathcal{O}(\log n)$ and
$2\Lambda(n)\log(x/n) = |\Lambda_2^-(n)| + \mathcal{O}(\log n)$ fail along prime numbers
$n = p$ at $x = p^2$, where the exact remainders are $-3(\log p)^2$ and $(\log p)^2$,
respectively, and neither is $\mathcal{O}(\log p)$. -/
theorem eq13_pointwise_signedLambdaTwo_not_bigO_log :
    (∀ p : ℕ, p.Prime →
      signedLambdaTwo p - 2 * ArithmeticFunction.vonMangoldt p *
          Real.log ((p : ℝ) ^ 2 / p) = -3 * Real.log p ^ 2 ∧
        2 * ArithmeticFunction.vonMangoldt p * Real.log ((p : ℝ) ^ 2 / p) -
          |signedLambdaTwo p| = Real.log p ^ 2) ∧
      ∀ C : ℝ, ∃ p : ℕ, p.Prime ∧
        C * Real.log p < |signedLambdaTwo p - 2 * ArithmeticFunction.vonMangoldt p *
          Real.log ((p : ℝ) ^ 2 / p)| ∧
        C * Real.log p < |2 * ArithmeticFunction.vonMangoldt p * Real.log ((p : ℝ) ^ 2 / p) -
          (|signedLambdaTwo p|)| := by
  have hval : ∀ p : ℕ, p.Prime →
      signedLambdaTwo p - 2 * ArithmeticFunction.vonMangoldt p *
          Real.log ((p : ℝ) ^ 2 / p) = -3 * Real.log p ^ 2 ∧
        2 * ArithmeticFunction.vonMangoldt p * Real.log ((p : ℝ) ^ 2 / p) -
          |signedLambdaTwo p| = Real.log p ^ 2 := by
    intro p hp
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp.pos
    have hdiv : (p : ℝ) ^ 2 / p = (p : ℝ) := by field_simp [hp_pos.ne']
    have hlog_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hp.one_lt.le)
    rw [hdiv, signedLambdaTwo_prime hp, ArithmeticFunction.vonMangoldt_apply_prime hp,
      abs_neg, abs_of_nonneg (sq_nonneg _)]
    constructor <;> ring
  refine ⟨hval, fun C ↦ ?_⟩
  have hev := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (max (|C| + 2) 2)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes N
  refine ⟨p, hp, ?_, ?_⟩
  · have hlog : max (|C| + 2) 2 ≤ Real.log p := hN p hNp
    have hlog_pos : 0 < Real.log p := by linarith [le_max_right (|C| + 2) 2]
    have hC : C ≤ |C| := le_abs_self C
    have h1 : |C| + 2 ≤ Real.log p := (le_max_left _ _).trans hlog
    rw [(hval p hp).1, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 3),
      abs_of_nonneg (sq_nonneg _)]
    nlinarith
  · have hlog : max (|C| + 2) 2 ≤ Real.log p := hN p hNp
    have hlog_pos : 0 < Real.log p := by linarith [le_max_right (|C| + 2) 2]
    have hC : C ≤ |C| := le_abs_self C
    have h1 : |C| + 2 ≤ Real.log p := (le_max_left _ _).trans hlog
    rw [(hval p hp).2, abs_of_nonneg (sq_nonneg _)]
    nlinarith

/-! ### Discrepancy 4: Equation (14) Pointwise Asymptotic for $\Lambda_2$ -/

/-- In Eq. (14) of `arXiv:2302.12218v1`, the pointwise relation
$2 \log n = \Lambda_2(n) + \mathcal{O}(1)$ does not hold: for every prime $p$,
$\Lambda_2(p) - 2 \log p = (\log p)^2 - 2 \log p$, which grows without bound along the
infinite sequence of prime numbers. -/
theorem eq14_pointwise_selbergLambdaTwo_not_bigO_one :
    (∀ p : ℕ, p.Prime →
      ArithmeticFunction.selbergLambdaTwo p - 2 * Real.log p =
        Real.log p ^ 2 - 2 * Real.log p) ∧
      ∀ C : ℝ, ∃ n : ℕ, C < |ArithmeticFunction.selbergLambdaTwo n - 2 * Real.log n| := by
  refine ⟨fun p hp ↦ by rw [selbergLambdaTwo_prime hp], fun C ↦ ?_⟩
  have hev := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (max (|C| + 4) 4)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes N
  refine ⟨p, ?_⟩
  rw [selbergLambdaTwo_prime hp]
  have hlog : max (|C| + 4) 4 ≤ Real.log p := hN p hNp
  have h1 : |C| + 4 ≤ Real.log p := (le_max_left _ _).trans hlog
  have h2 : 4 ≤ Real.log p := (le_max_right _ _).trans hlog
  have hC : C ≤ |C| := le_abs_self C
  have hdiff_pos : 0 < Real.log p ^ 2 - 2 * Real.log p := by nlinarith
  rw [abs_of_pos hdiff_pos]
  nlinarith

/-! ### Discrepancy 5: Line 189 Pointwise Asymptotic for $\Theta + \Lambda$ -/

/-- In the proof of Lemma 1 of `arXiv:2302.12218v1` (line 189), the pointwise claim
$\Theta(n) + \Lambda(n) = \mathcal{O}(1)$ does not hold: at every prime $p$,
$(\Lambda * \Lambda)(p) = 0$ so $\Theta(p) = 0$ and $\Theta(p) + \Lambda(p) = \log p$,
which is unbounded over primes. -/
theorem line189_theta_add_vonMangoldt_not_bigO_one :
    (∀ p : ℕ, p.Prime →
      ArithmeticFunction.selbergTheta p + ArithmeticFunction.vonMangoldt p = Real.log p) ∧
      ∀ C : ℝ, ∃ n : ℕ, C < |ArithmeticFunction.selbergTheta n +
        ArithmeticFunction.vonMangoldt n| := by
  have hval : ∀ p : ℕ, p.Prime →
      ArithmeticFunction.selbergTheta p + ArithmeticFunction.vonMangoldt p = Real.log p := by
    intro p hp
    rw [ArithmeticFunction.selbergTheta_apply, vonMangoldt_mul_self_prime hp, zero_div,
      zero_add, ArithmeticFunction.vonMangoldt_apply_prime hp]
  refine ⟨hval, fun C ↦ ?_⟩
  have hev := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (max (C + 1) 1)
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  obtain ⟨p, hNp, hp⟩ := Nat.exists_infinite_primes N
  refine ⟨p, ?_⟩
  rw [hval p hp]
  have hlog : max (C + 1) 1 ≤ Real.log p := hN p hNp
  have hlog_pos : 0 < Real.log p := by linarith [le_max_right (C + 1) 1]
  rw [abs_of_pos hlog_pos]
  linarith [le_max_left (C + 1) 1]

end Papers.arxiv_2302_12218
