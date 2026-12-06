module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jon T. Butler, Tsutomu Sasao, Shinobu
   Nagayama, "On the distribution of sensitivities of symmetric Boolean functions",
   arXiv:2306.14401, https://arxiv.org/abs/2306.14401. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Analytic.Basic
public import Mathlib.Analysis.Analytic.OfScalars
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.RingTheory.Binomial

import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.DSlope
import Mathlib.Analysis.Calculus.FDeriv.Analytic
import Mathlib.Analysis.Calculus.IteratedDeriv.ConvergenceOnBall
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Complex-Exponent Algebraic Singularities and Bender's Theorem (Section 5 Support)

This module proves **Bender's algebraic singularity theorem** (Bender 1974, Theorem 2;
`TOC_Submitted.tex:315-324`) in full complex-exponent generality under standard Lean axioms:

Let $A(z) = \sum_{n \ge 0} a_n z^n$ have positive radius of convergence $r > 0$ and only finitely
many algebraic singularities $\alpha_k$ ($|\alpha_k| = r$) on its circle of convergence, with local
singular terms $(1 - z / \alpha_k)^{-\omega_k} g_k(z)$ where
$\omega_k \in \mathbb{C} \setminus \{0, -1, -2, \dots\}$ and $g_k$ is analytic at $\alpha_k$.
With weight $\mathrm{Re}(\omega_k)$ and maximum weight
$w = \max_k \mathrm{Re}(\omega_k)$,
retaining the dominant terms $I_{\max} = \{i \in I : \mathrm{Re}(\omega_i) = w\}$ gives
$$
  a_n - \frac{1}{n} \sum_{i \in I_{\max}}
    \frac{g_i(\alpha_i) \, n^{\omega_i}}{\Gamma(\omega_i) \, \alpha_i^n}
  = o\!\left(r^{-n} n^{w - 1}\right) \qquad (n \to \infty).
$$
-/

public section

namespace Papers.arxiv_2306_14401

open Asymptotics Filter Finset Set
open scoped Topology

/-! ### 1. Complex-Exponent Algebraic Singular Terms -/

/-- An algebraic singular term $(1 - z / \alpha)^{-\omega} g(z)$ located at $\alpha \in \mathbb{C}$
on the circle $|\alpha| = r$, with complex exponent
$\omega \in \mathbb{C} \setminus \{0, -1, -2, \dots\}$, weight $\mathrm{Re}(\omega)$, and
factor $g$ analytic at $\alpha$ (Bender 1974, Theorem 2; `TOC_Submitted.tex:315-324`). -/
@[ext]
structure AlgebraicSingularTerm (r : ℝ) where
  /-- Location $\alpha$ of the singularity on the circle $|z| = r$. -/
  loc : ℂ
  /-- `loc` lies on the circle of radius `r`. -/
  norm_loc : ‖loc‖ = r
  /-- Complex algebraic exponent $\omega \in \mathbb{C}$ in $(1 - z / \alpha)^{-\omega} g(z)$. -/
  exponent : ℂ
  /-- Exclusion of nonpositive integer exponents, where $(1 - z / \alpha)^{-\omega}$ is
  polynomial and $\Gamma(\omega)$ has poles. -/
  exponent_ne_neg_nat : ∀ m : ℕ, exponent ≠ -(m : ℂ)
  /-- Analytic factor $g(z)$ multiplying $(1 - z / \alpha)^{-\omega}$. -/
  factor : ℂ → ℂ
  /-- $g$ is complex analytic in a neighborhood of `loc`. -/
  analyticAt_factor : AnalyticAt ℂ factor loc

/-- Weight $\mathrm{Re}(\omega)$ of an algebraic singular term
$(1 - z / \alpha)^{-\omega} g(z)$ (Bender 1974; `TOC_Submitted.tex:315-317`). -/
def AlgebraicSingularTerm.weight {r : ℝ} (t : AlgebraicSingularTerm r) : ℝ :=
  t.exponent.re

/-- The weight of an algebraic singular term equals $\mathrm{Re}(\omega)$. -/
theorem AlgebraicSingularTerm.weight_eq {r : ℝ} (t : AlgebraicSingularTerm r) :
    t.weight = t.exponent.re := by rfl

/-- `HasAlgebraicCircleSingularities A a r I t` states that $A(z) = \sum_{n \ge 0} a_n z^n$ has
positive radius $r > 0$, is analytic at every point of $|z| \le r$ outside the singular loci
$\{(t_i).\mathrm{loc} : i \in I\}$, and near each singular point $\zeta$ on $|z| = r$ equals an
analytic function plus $\sum_{(t_i).\mathrm{loc} = \zeta} (1 - z / \zeta)^{-\omega_i} g_i(z)$
on $|z| < r$. -/
structure HasAlgebraicCircleSingularities (A : ℂ → ℂ) (a : ℕ → ℂ) (r : ℝ) {ι : Type*}
    (I : Finset ι) (t : ι → AlgebraicSingularTerm r) : Prop where
  /-- Positivity of the radius of convergence $r > 0$. -/
  radius_pos : 0 < r
  /-- Power series representation $A(z) = \sum_{n \ge 0} a_n z^n$ on $|z| < r$. -/
  hasFPowerSeriesOnBall : HasFPowerSeriesOnBall A (.ofScalars ℂ a) 0 (ENNReal.ofReal r)
  /-- Analytic continuation of $A$ to every non-singular point of the closed disk $|z| \le r$. -/
  analyticAt_closedBall :
    ∀ z ∈ Metric.closedBall (0 : ℂ) r, (∀ i ∈ I, z ≠ (t i).loc) → AnalyticAt ℂ A z
  /-- Local algebraic expansion on $|z| < r$ near every singular locus $\zeta$. -/
  local_expansion :
    ∀ i₀ ∈ I, ∃ (J : Finset ι) (h : ℂ → ℂ),
      (∀ i, i ∈ J ↔ i ∈ I ∧ (t i).loc = (t i₀).loc) ∧
      AnalyticAt ℂ h (t i₀).loc ∧
      ∀ᶠ z in 𝓝[Metric.ball (0 : ℂ) r] (t i₀).loc,
        A z = h z + ∑ i ∈ J,
          (1 - z / (t i₀).loc) ^ (-(t i).exponent) * (t i).factor z

/-! ### 2. Complex Binomial Coefficient Asymptotics via Euler's Gamma Limit -/

private lemma factorial_mul_choose_add_sub_one (s : ℂ) (n : ℕ) :
    (n.factorial : ℂ) * Ring.choose (s + n - 1) n = ∏ j ∈ Finset.range n, (s + j) := by
  induction n with
  | zero =>
    simp
  | succ n ih =>
    have hstep := Ring.choose_smul_choose (r := s + (n : ℂ)) (n := n + 1) (k := 1) (by omega)
    simp only [Nat.choose_one_right, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
      Ring.choose_one_right, Nat.add_sub_cancel] at hstep
    have h1 : (n.factorial : ℂ) * (((n : ℂ) + 1) * Ring.choose (s + (n : ℂ)) (n + 1)) =
        (s + (n : ℂ)) * ((n.factorial : ℂ) * Ring.choose (s + (n : ℂ) - 1) n) := by
      calc
        (n.factorial : ℂ) * (((n : ℂ) + 1) * Ring.choose (s + (n : ℂ)) (n + 1))
            = (n.factorial : ℂ) * ((s + (n : ℂ)) * Ring.choose (s + (n : ℂ) - 1) n) := by
              rw [hstep]
        _ = (s + (n : ℂ)) * ((n.factorial : ℂ) * Ring.choose (s + (n : ℂ) - 1) n) := by ring
    rw [ih] at h1
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Finset.prod_range_succ]
    have hsub : s + ((n : ℂ) + 1) - 1 = s + (n : ℂ) := by ring
    rw [hsub]
    linear_combination h1

private lemma norm_natCast_cpow (n : ℕ) (hn : n ≠ 0) (s : ℂ) :
    ‖(n : ℂ) ^ s‖ = (n : ℝ) ^ s.re := by
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos hpos]

/-- For any complex exponent $s \in \mathbb{C} \setminus \{0, -1, -2, \dots\}$, the generalized
binomial coefficient $\binom{s + n - 1}{n}$ satisfies
$$
  \binom{s + n - 1}{n} - \frac{1}{n} \frac{n^s}{\Gamma(s)}
  = o\!\left(n^{\mathrm{Re}(s) - 1}\right) \qquad (n \to \infty).
$$ -/
theorem choose_sub_mainTerm_isLittleO_complex {s : ℂ} (hs : ∀ m : ℕ, s ≠ -(m : ℂ)) :
    (fun n : ℕ ↦ Ring.choose (s + n - 1) n - (1 / (n : ℂ)) * ((n : ℂ) ^ s / Complex.Gamma s))
      =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (s.re - 1)) := by
  have hGamma_ne : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero hs
  have hGammaSeq_tendsto : Tendsto (Complex.GammaSeq s) atTop (𝓝 (Complex.Gamma s)) :=
    Complex.GammaSeq_tendsto_Gamma s
  have hGammaSeq_ne : ∀ᶠ n in atTop, Complex.GammaSeq s n ≠ 0 :=
    hGammaSeq_tendsto.eventually_ne hGamma_ne
  have hdiv_tendsto : Tendsto (fun n : ℕ ↦ (n : ℂ) / (s + n)) atTop (𝓝 1) := by
    convert tendsto_natCast_div_add_atTop s using 1
    ext n
    rw [add_comm]
  have hfactor_tendsto :
      Tendsto (fun n : ℕ ↦ (n : ℂ) / (s + n) * (Complex.GammaSeq s n)⁻¹ -
        (Complex.Gamma s)⁻¹) atTop (𝓝 0) := by
    have hmul := hdiv_tendsto.mul (hGammaSeq_tendsto.inv₀ hGamma_ne)
    rw [one_mul] at hmul
    simpa [sub_self] using hmul.sub
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (Complex.Gamma s)⁻¹) atTop (𝓝 (Complex.Gamma s)⁻¹))
  rw [← Asymptotics.isLittleO_norm_left, Asymptotics.isLittleO_iff_tendsto']
  · have hfnorm : Tendsto (fun n : ℕ ↦
        ‖(n : ℂ) / (s + n) * (Complex.GammaSeq s n)⁻¹ - (Complex.Gamma s)⁻¹‖) atTop (𝓝 0) := by
      simpa using hfactor_tendsto.norm
    refine hfnorm.congr' ?_
    filter_upwards [eventually_ne_atTop 0, hGammaSeq_ne] with n hn0 hseq0
    have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
    have hsn : s + n ≠ 0 := by
      intro h0
      exact hs n (eq_neg_of_add_eq_zero_left h0)
    have hprod_ne : (∏ j ∈ Finset.range n, (s + j)) ≠ 0 := by
      rw [Finset.prod_ne_zero_iff]
      intro j _ h0
      exact hs j (eq_neg_of_add_eq_zero_left h0)
    have hpow : (n : ℂ) ^ s = (n : ℂ) ^ (s - 1) * (n : ℂ) := by
      conv_lhs => rw [show s = (s - 1) + 1 by ring]
      rw [Complex.cpow_add _ _ hnC, Complex.cpow_one]
    have hcpow_ne : (n : ℂ) ^ (s - 1) ≠ 0 := Complex.cpow_ne_zero_iff.mpr (Or.inl hnC)
    have hseq_eq : Ring.choose (s + n - 1) n =
        (n : ℂ) ^ (s - 1) * ((n : ℂ) / (s + n) * (Complex.GammaSeq s n)⁻¹) := by
      have hgs : Complex.GammaSeq s n =
          (n : ℂ) ^ s / (Ring.choose (s + n - 1) n * (s + n)) := by
        rw [Complex.GammaSeq, Finset.prod_range_succ, ← factorial_mul_choose_add_sub_one]
        have hfact : (n.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
        field_simp
      have hch_ne : Ring.choose (s + n - 1) n ≠ 0 := by
        intro h0
        have := factorial_mul_choose_add_sub_one s n
        rw [h0, mul_zero] at this
        exact hprod_ne this.symm
      rw [hgs, hpow]
      field_simp
    have hmain_eq : (1 / (n : ℂ)) * ((n : ℂ) ^ s / Complex.Gamma s) =
        (n : ℂ) ^ (s - 1) * (Complex.Gamma s)⁻¹ := by
      rw [hpow]
      field_simp
    have hdiff : Ring.choose (s + n - 1) n - (1 / (n : ℂ)) * ((n : ℂ) ^ s / Complex.Gamma s) =
        (n : ℂ) ^ (s - 1) * ((n : ℂ) / (s + n) * (Complex.GammaSeq s n)⁻¹ -
          (Complex.Gamma s)⁻¹) := by
      rw [hseq_eq, hmain_eq, mul_sub]
    have hnorm_pow : ‖(n : ℂ) ^ (s - 1)‖ = (n : ℝ) ^ (s.re - 1) := by
      rw [norm_natCast_cpow n hn0 (s - 1), Complex.sub_re, Complex.one_re]
    have hrpow_pos : 0 < (n : ℝ) ^ (s.re - 1) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) _
    rw [hdiff, norm_mul, hnorm_pow, mul_div_cancel_left₀ _ hrpow_pos.ne']
  · filter_upwards [eventually_ne_atTop 0] with n hn0 h0
    have hrpow_pos : 0 < (n : ℝ) ^ (s.re - 1) :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) _
    linarith

private lemma rpow_natCast_isLittleO_of_lt {a b : ℝ} (hab : a < b) :
    (fun n : ℕ ↦ (n : ℝ) ^ a) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ b) := by
  rw [Asymptotics.isLittleO_iff_tendsto']
  · have hlim : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(b - a))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (sub_pos.mpr hab)).comp tendsto_natCast_atTop_atTop
    refine hlim.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn0
    have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    rw [← Real.rpow_sub hpos, show a - b = -(b - a) by ring]
  · filter_upwards [eventually_ne_atTop 0] with n hn0 h0
    have hpos : (0 : ℝ) < (n : ℝ) ^ b :=
      Real.rpow_pos_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)) b
    linarith

private lemma choose_isLittleO_of_re_lt {β : ℂ} {w : ℝ} (hβ : β.re < w) :
    (fun n : ℕ ↦ Ring.choose (β + n - 1) n) =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (w - 1)) := by
  by_cases hex : ∃ m : ℕ, β = -(m : ℂ)
  · obtain ⟨m, rfl⟩ := hex
    refine Asymptotics.IsLittleO.of_bound fun ε hε ↦ ?_
    filter_upwards [eventually_gt_atTop m] with n hn
    have hzero : Ring.choose (-(m : ℂ) + n - 1) n = 0 := by
      have hprod := factorial_mul_choose_add_sub_one (-(m : ℂ)) n
      have hp0 : (∏ j ∈ Finset.range n, (-(m : ℂ) + j)) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.mpr hn) (by simp)
      rw [hp0] at hprod
      exact (mul_eq_zero.mp hprod).resolve_left (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
    rw [hzero, norm_zero]
    positivity
  · push Not at hex
    have hsub := choose_sub_mainTerm_isLittleO_complex hex
    have hmain : (fun n : ℕ ↦ (1 / (n : ℂ)) * ((n : ℂ) ^ β / Complex.Gamma β))
        =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (β.re - 1)) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨‖(Complex.Gamma β)⁻¹‖, ?_⟩
      filter_upwards [eventually_ne_atTop 0] with n hn0
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      have hpow : (1 / (n : ℂ)) * ((n : ℂ) ^ β / Complex.Gamma β) =
          (n : ℂ) ^ (β - 1) * (Complex.Gamma β)⁻¹ := by
        have hp : (n : ℂ) ^ β = (n : ℂ) ^ (β - 1) * (n : ℂ) := by
          conv_lhs => rw [show β = (β - 1) + 1 by ring]
          rw [Complex.cpow_add _ _ hnC, Complex.cpow_one]
        rw [hp]
        field_simp
      have hrpow_pos : 0 ≤ (n : ℝ) ^ (β.re - 1) :=
        Real.rpow_nonneg (Nat.cast_nonneg n) _
      rw [hpow, norm_mul, norm_natCast_cpow n hn0 (β - 1), Complex.sub_re, Complex.one_re,
        Real.norm_of_nonneg hrpow_pos, mul_comm]
    have hch_O : (fun n : ℕ ↦ Ring.choose (β + n - 1) n) =O[atTop]
        (fun n : ℕ ↦ (n : ℝ) ^ (β.re - 1)) := by
      simpa using hsub.isBigO.add hmain
    exact hch_O.trans_isLittleO (rpow_natCast_isLittleO_of_lt (by linarith))

private lemma scale_div_pow_isLittleO {f : ℕ → ℂ} {g : ℕ → ℝ} {α : ℂ} {r : ℝ}
    (hr : 0 < r) (hα : ‖α‖ = r) (hf : f =o[atTop] g) :
    (fun n : ℕ ↦ f n / α ^ n) =o[atTop] (fun n : ℕ ↦ r ^ (-(n : ℤ)) * g n) := by
  rw [Asymptotics.isLittleO_iff] at hf ⊢
  intro c hc
  filter_upwards [hf hc] with n hn
  have hrn : 0 ≤ r ^ (-(n : ℤ)) := zpow_nonneg hr.le _
  rw [norm_div, norm_pow, hα, norm_mul, Real.norm_of_nonneg hrn, zpow_neg, zpow_natCast,
    div_eq_inv_mul, mul_left_comm c]
  exact mul_le_mul_of_nonneg_left hn (inv_nonneg.mpr (pow_nonneg hr.le n))

/-! ### 3. Slit-Plane Analyticity, Taylor Expansion, and Derivative Bounds -/

private lemma mem_slitPlane_one_sub_div {r : ℝ} {α z : ℂ} (hr : 0 < r) (hα : ‖α‖ = r)
    (hz : z ∈ Metric.closedBall (0 : ℂ) r) (hne : z ≠ α) :
    1 - z / α ∈ Complex.slitPlane := by
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hα
    linarith
  let w : ℂ := z / α
  have hw_norm : ‖w‖ ≤ 1 := by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    rw [norm_div, hα]
    exact div_le_one_of_le₀ hz hr.le
  have hw_ne : w ≠ 1 := by
    intro hw1
    exact hne ((div_eq_one_iff_eq hα0).mp hw1)
  rw [Complex.mem_slitPlane_iff]
  by_contra! h
  obtain ⟨hre, him⟩ := h
  have hw_im : w.im = 0 := by
    simp only [Complex.sub_im, Complex.one_im, zero_sub, neg_eq_zero] at him
    exact him
  have hw_re_ge : 1 ≤ w.re := by
    simp only [Complex.sub_re, Complex.one_re] at hre
    linarith
  have hw_re_le : w.re ≤ 1 := (le_abs_self w.re).trans ((Complex.abs_re_le_norm w).trans hw_norm)
  have hw_re : w.re = 1 := le_antisymm hw_re_le hw_re_ge
  exact hw_ne (Complex.ext (by simp [hw_re]) (by simp [hw_im]))

private lemma analyticAt_one_sub_div_cpow {r : ℝ} {α z : ℂ} (hr : 0 < r) (hα : ‖α‖ = r)
    (hz : z ∈ Metric.closedBall (0 : ℂ) r) (hne : z ≠ α) (s : ℂ) :
    AnalyticAt ℂ (fun w : ℂ ↦ (1 - w / α) ^ s) z := by
  refine AnalyticAt.cpow ?_ analyticAt_const (mem_slitPlane_one_sub_div hr hα hz hne)
  exact analyticAt_const.sub (analyticAt_id.mul analyticAt_const)

private lemma hasSum_one_sub_div_cpow_neg {r : ℝ} {α z : ℂ} (hr : 0 < r) (hα : ‖α‖ = r)
    (hz : z ∈ Metric.ball (0 : ℂ) r) (s : ℂ) :
    HasSum (fun n : ℕ ↦ z ^ n * (Ring.choose (s + n - 1) n / α ^ n))
      ((1 - z / α) ^ (-s)) := by
  rw [Metric.mem_ball, dist_zero_right] at hz
  have hw : z / α ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, norm_div, hα,
      ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff zero_lt_one).mpr ((div_lt_one hr).mpr hz)
  have hbin := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero s).hasSum hw
  simp only [zero_add, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
    FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul] at hbin
  rw [Complex.cpow_neg, ← one_div]
  refine hbin.congr_fun fun n ↦ ?_
  rw [div_pow]
  ring

private lemma factor_taylor_dslope {α : ℂ} (hα0 : α ≠ 0) {g : ℂ → ℂ} (hg : AnalyticAt ℂ g α)
    (M : ℕ) :
    ∃ (b : ℕ → ℂ) (q : ℂ → ℂ),
      b 0 = g α ∧ AnalyticAt ℂ q α ∧
      ∀ z : ℂ, g z = (∑ ℓ ∈ Finset.range M, b ℓ * (1 - z / α) ^ ℓ) +
        (1 - z / α) ^ M * q z := by
  induction M with
  | zero =>
    exact ⟨fun _ ↦ g α, g, rfl, hg, fun _ ↦ by simp⟩
  | succ M ih =>
    obtain ⟨b, q, hb0, hq, hgz⟩ := ih
    refine ⟨fun ℓ ↦ if ℓ = M then q α else b ℓ, fun z ↦ -α * dslope q α z, ?_, ?_, ?_⟩
    · rcases eq_or_ne M 0 with rfl | hM0
      · simp only [↓reduceIte]
        have h0 := hgz α
        simp [div_self hα0] at h0
        exact h0.symm
      · simp [hM0.symm, hb0]
    · exact analyticAt_const.mul (hq.dslope α)
    · intro z
      have hd := sub_smul_dslope q α z
      rw [smul_eq_mul] at hd
      have hqz : q z = q α + (1 - z / α) * (-α * dslope q α z) := by
        have hlin : (1 - z / α) * (-α) = z - α := by field_simp; ring
        calc
          q z = q α + (z - α) * dslope q α z := by linear_combination -hd
          _ = q α + (1 - z / α) * (-α) * dslope q α z := by rw [hlin]
          _ = q α + (1 - z / α) * (-α * dslope q α z) := by ring
      rw [hgz z, Finset.sum_range_succ, pow_succ, hqz]
      simp only [↓reduceIte]
      have hsum : ∑ x ∈ Finset.range M, (if x = M then q α else b x) * (1 - z / α) ^ x =
          ∑ x ∈ Finset.range M, b x * (1 - z / α) ^ x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hne : x ≠ M := Nat.ne_of_lt (Finset.mem_range.mp hx)
        simp [hne]
      rw [hsum]
      ring

private lemma exists_iteratedDeriv_one_sub_div_cpow {r : ℝ} {α : ℂ} (hr : 0 < r) (hα : ‖α‖ = r)
    (β : ℂ) (k : ℕ) :
    ∃ c : ℂ, ∀ z ∈ Metric.ball (0 : ℂ) r,
      iteratedDeriv k (fun w : ℂ ↦ (1 - w / α) ^ β) z =
        c * (1 - z / α) ^ (β - (k : ℂ)) := by
  have hα0 : α ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hα
    linarith
  induction k with
  | zero =>
    refine ⟨1, fun z _ ↦ ?_⟩
    simp
  | succ k ih =>
    obtain ⟨c, hc⟩ := ih
    refine ⟨c * (β - (k : ℂ)) * (-α⁻¹), fun z hz ↦ ?_⟩
    rw [iteratedDeriv_succ]
    have heq : iteratedDeriv k (fun w : ℂ ↦ (1 - w / α) ^ β) =ᶠ[𝓝 z]
        fun w : ℂ ↦ c * (1 - w / α) ^ (β - (k : ℂ)) := by
      filter_upwards [Metric.isOpen_ball.mem_nhds hz] with w hw
      exact hc w hw
    rw [heq.deriv_eq]
    have hslit : 1 - z / α ∈ Complex.slitPlane := by
      refine mem_slitPlane_one_sub_div hr hα (Metric.ball_subset_closedBall hz) ?_
      intro hza
      rw [Metric.mem_ball, dist_zero_right, hza, hα] at hz
      exact lt_irrefl r hz
    have hdiff : DifferentiableAt ℂ (fun w : ℂ ↦ 1 - w / α) z :=
      (differentiableAt_const _).sub (differentiableAt_id.div_const α)
    rw [deriv_const_mul_field, _root_.deriv_cpow_const hdiff hslit]
    have hd1 : deriv (fun w : ℂ ↦ 1 - w / α) z = -α⁻¹ := by
      have : (fun w : ℂ ↦ 1 - w / α) = fun w : ℂ ↦ 1 + (-α⁻¹) * w := by
        ext w
        field_simp
        ring
      rw [this, deriv_const_add, deriv_const_mul_field, deriv_id'']
      ring
    rw [hd1]
    have hexp : β - (k : ℂ) - 1 = β - ((k + 1 : ℕ) : ℂ) := by push_cast; ring
    rw [hexp]
    ring

private lemma norm_iteratedDeriv_one_sub_div_cpow_mul_bounded {r : ℝ} {α : ℂ}
    (hr : 0 < r) (hα : ‖α‖ = r) {β : ℂ} {m : ℕ} (hβ : (m : ℝ) < β.re)
    {q : ℂ → ℂ} (hq : AnalyticAt ℂ q α) :
    ∃ U ∈ 𝓝 α, IsOpen U ∧ ∃ B : ℝ, ∀ z ∈ U ∩ Metric.ball (0 : ℂ) r,
      ‖iteratedDeriv m (fun w : ℂ ↦ (1 - w / α) ^ β * q w) z‖ ≤ B := by
  obtain ⟨δ, hδ, hq_ball⟩ := hq.exists_ball_analyticOnNhd
  let U := Metric.ball α (δ / 2)
  have hU_open : IsOpen U := Metric.isOpen_ball
  have hU_nhds : U ∈ 𝓝 α := Metric.ball_mem_nhds α (half_pos hδ)
  have hU_sub : Metric.closedBall α (δ / 2) ⊆ Metric.ball α δ :=
    Metric.closedBall_subset_ball (half_lt_self hδ)
  have hq_cont_deriv : ∀ j : ℕ, ContinuousOn (iteratedDeriv j q) (Metric.closedBall α (δ / 2)) := by
    intro j
    have han : AnalyticOnNhd ℂ (iteratedDeriv j q) (Metric.ball α δ) := by
      rw [iteratedDeriv_eq_iterate]
      exact hq_ball.iterated_deriv j
    exact han.continuousOn.mono hU_sub
  have hq_bdd : ∀ j : ℕ, ∃ Q : ℝ, 0 ≤ Q ∧ ∀ z ∈ U, ‖iteratedDeriv j q z‖ ≤ Q := by
    intro j
    obtain ⟨Q, hQ⟩ := (isCompact_closedBall α (δ / 2)).exists_bound_of_continuousOn
      (hq_cont_deriv j)
    refine ⟨max Q 0, le_max_right _ _, fun z hz ↦ ?_⟩
    exact (hQ z (Metric.ball_subset_closedBall hz)).trans (le_max_left _ _)
  choose Q hQ0 hQbdd using hq_bdd
  choose c hc using fun k ↦ exists_iteratedDeriv_one_sub_div_cpow hr hα β k
  refine ⟨U, hU_nhds, hU_open,
    ∑ k ∈ Finset.range (m + 1),
      (m.choose k : ℝ) * ‖c k‖ *
        ((2 : ℝ) ^ (β.re - k) * Real.exp (|β.im| * Real.pi)) * Q (m - k),
    fun z ⟨hzU, hzB⟩ ↦ ?_⟩
  have hz_ne : z ≠ α := by
    intro hza
    rw [Metric.mem_ball, dist_zero_right, hza, hα] at hzB
    exact lt_irrefl r hzB
  have hf_an : AnalyticAt ℂ (fun w : ℂ ↦ (1 - w / α) ^ β) z :=
    analyticAt_one_sub_div_cpow hr hα (Metric.ball_subset_closedBall hzB) hz_ne β
  have hq_an : AnalyticAt ℂ q z := hq_ball z (hU_sub (Metric.ball_subset_closedBall hzU))
  rw [iteratedDeriv_fun_mul hf_an.contDiffAt hq_an.contDiffAt]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk_le : k ≤ m := Nat.le_of_lt_succ (Finset.mem_range.mp hk)
  have hβk_pos : 0 < β.re - k := by
    have : (k : ℝ) ≤ m := Nat.cast_le.mpr hk_le
    linarith
  rw [norm_mul, norm_mul, RCLike.norm_natCast, hc k z hzB, norm_mul]
  have hslit : 1 - z / α ∈ Complex.slitPlane :=
    mem_slitPlane_one_sub_div hr hα (Metric.ball_subset_closedBall hzB) hz_ne
  have h1z_ne : 1 - z / α ≠ 0 := Complex.slitPlane_ne_zero hslit
  have h1z_pos : 0 < ‖1 - z / α‖ := norm_pos_iff.mpr h1z_ne
  have hnorm_cpow :
      ‖(1 - z / α) ^ (β - (k : ℂ))‖ ≤
        (2 : ℝ) ^ (β.re - k) * Real.exp (|β.im| * Real.pi) := by
    have hnorm_eq :
        ‖(1 - z / α) ^ (β - (k : ℂ))‖ =
          ‖1 - z / α‖ ^ (β.re - k) *
            Real.exp (-(β.im * Complex.arg (1 - z / α))) := by
      rw [Complex.cpow_def_of_ne_zero h1z_ne, Complex.norm_exp,
        Real.rpow_def_of_pos h1z_pos, ← Real.exp_add]
      congr 1
      simp only [Complex.mul_re, Complex.sub_re, Complex.natCast_re, Complex.sub_im,
        Complex.natCast_im, sub_zero, Complex.log_re, Complex.log_im]
      ring
    have hle2 : ‖1 - z / α‖ ≤ 2 := by
      rw [Metric.mem_ball, dist_zero_right] at hzB
      calc
        ‖1 - z / α‖ ≤ ‖(1 : ℂ)‖ + ‖z / α‖ := norm_sub_le _ _
        _ = 1 + ‖z‖ / r := by rw [norm_one, norm_div, hα]
        _ ≤ 1 + 1 := by linarith [(div_lt_one hr).mpr hzB]
        _ = 2 := by norm_num
    have hrpow_le : ‖1 - z / α‖ ^ (β.re - k) ≤ (2 : ℝ) ^ (β.re - k) :=
      Real.rpow_le_rpow h1z_pos.le hle2 hβk_pos.le
    have harg_le : -(β.im * Complex.arg (1 - z / α)) ≤ |β.im| * Real.pi := by
      have h1 : -(β.im * Complex.arg (1 - z / α)) ≤ |β.im * Complex.arg (1 - z / α)| :=
        neg_le_abs _
      have h2 : |β.im * Complex.arg (1 - z / α)| = |β.im| * |Complex.arg (1 - z / α)| :=
        abs_mul _ _
      have h3 : |Complex.arg (1 - z / α)| ≤ Real.pi := Complex.abs_arg_le_pi _
      exact h1.trans (h2 ▸ mul_le_mul_of_nonneg_left h3 (abs_nonneg _))
    have hexp_le : Real.exp (-(β.im * Complex.arg (1 - z / α))) ≤
        Real.exp (|β.im| * Real.pi) :=
      Real.exp_le_exp.mpr harg_le
    rw [hnorm_eq]
    exact mul_le_mul hrpow_le hexp_le (Real.exp_pos _).le (by positivity)
  rw [← mul_assoc (m.choose k : ℝ) ‖c k‖]
  refine mul_le_mul (mul_le_mul_of_nonneg_left hnorm_cpow (by positivity))
    (hQbdd (m - k) z hzU) (norm_nonneg _) (by positivity)

private lemma local_analytic_iteratedDeriv_bounded {f : ℂ → ℂ} {z₀ : ℂ} (hf : AnalyticAt ℂ f z₀)
    (m : ℕ) :
    ∃ U ∈ 𝓝 z₀, IsOpen U ∧ ∃ B : ℝ, ∀ z ∈ U, ‖iteratedDeriv m f z‖ ≤ B := by
  obtain ⟨δ, hδ, hball⟩ := hf.exists_ball_analyticOnNhd
  have han : AnalyticOnNhd ℂ (iteratedDeriv m f) (Metric.ball z₀ δ) := by
    rw [iteratedDeriv_eq_iterate]
    exact hball.iterated_deriv m
  have hcont : ContinuousOn (iteratedDeriv m f) (Metric.closedBall z₀ (δ / 2)) :=
    han.continuousOn.mono (Metric.closedBall_subset_ball (half_lt_self hδ))
  obtain ⟨B, hB⟩ := (isCompact_closedBall z₀ (δ / 2)).exists_bound_of_continuousOn hcont
  exact ⟨Metric.ball z₀ (δ / 2), Metric.ball_mem_nhds z₀ (half_pos hδ), Metric.isOpen_ball, B,
    fun z hz ↦ hB z (Metric.ball_subset_closedBall hz)⟩

private lemma ratio_factorial_le_pow_mul_rpow (m n : ℕ) (hn : 2 * m + 1 ≤ n) :
    ((n - m).factorial : ℝ) / (n.factorial : ℝ) ≤ (2 : ℝ) ^ m * (n : ℝ) ^ (-(m : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
  have haux : ∀ k ≤ m,
      (n : ℝ) ^ k * ((n - k).factorial : ℝ) ≤ (2 : ℝ) ^ k * (n.factorial : ℝ) := by
    intro k hk
    induction k with
    | zero => simp
    | succ j ih =>
      have hj : j ≤ m := Nat.le_of_succ_le hk
      have hstep := ih hj
      have hsub_pos : 0 < n - j := by omega
      have hfact : (n - j).factorial = (n - j) * (n - (j + 1)).factorial := by
        have h1 : n - j = (n - (j + 1)) + 1 := by omega
        rw [h1, Nat.factorial_succ]
      have hn_le : (n : ℝ) ≤ 2 * ((n - j : ℕ) : ℝ) := by
        have hnj : n ≤ 2 * (n - j) := by omega
        exact_mod_cast hnj
      have hmul : (n : ℝ) * ((n - (j + 1)).factorial : ℝ) ≤ 2 * ((n - j).factorial : ℝ) := by
        rw [hfact, Nat.cast_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right hn_le (Nat.cast_nonneg _)
      calc
        (n : ℝ) ^ (j + 1) * ((n - (j + 1)).factorial : ℝ)
            = (n : ℝ) ^ j * ((n : ℝ) * ((n - (j + 1)).factorial : ℝ)) := by ring
        _ ≤ (n : ℝ) ^ j * (2 * ((n - j).factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hmul (pow_nonneg (Nat.cast_nonneg _) _)
        _ = 2 * ((n : ℝ) ^ j * ((n - j).factorial : ℝ)) := by ring
        _ ≤ 2 * ((2 : ℝ) ^ j * (n.factorial : ℝ)) :=
            mul_le_mul_of_nonneg_left hstep (by positivity)
        _ = (2 : ℝ) ^ (j + 1) * (n.factorial : ℝ) := by ring
  have hm := haux m le_rfl
  have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ m := pow_pos hn_pos m
  rw [Real.rpow_neg hn_pos.le, Real.rpow_natCast, div_le_iff₀ hfact_pos]
  calc
    ((n - m).factorial : ℝ)
        = ((n : ℝ) ^ m)⁻¹ * ((n : ℝ) ^ m * ((n - m).factorial : ℝ)) := by field_simp
    _ ≤ ((n : ℝ) ^ m)⁻¹ * ((2 : ℝ) ^ m * (n.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left hm (inv_nonneg.mpr hpow_pos.le)
    _ = (2 : ℝ) ^ m * ((n : ℝ) ^ m)⁻¹ * (n.factorial : ℝ) := by ring

private lemma analyticAt_fun_sum {ι' : Type*} (s : Finset ι') {f : ι' → ℂ → ℂ} {z : ℂ}
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) z) :
    AnalyticAt ℂ (fun w ↦ ∑ i ∈ s, f i w) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using (analyticAt_const : AnalyticAt ℂ (fun _ : ℂ ↦ (0 : ℂ)) z)
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma isLittleO_fun_sum {ι' : Type*} {E : Type*} [NormedAddCommGroup E]
    (s : Finset ι') {f : ι' → ℕ → E} {g : ℕ → ℝ}
    (hf : ∀ i ∈ s, f i =o[atTop] g) :
    (fun n ↦ ∑ i ∈ s, f i n) =o[atTop] g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Asymptotics.isLittleO_iff]
    intro c _
    filter_upwards with n
    simp only [Finset.sum_empty, norm_zero]
    positivity
  | insert a t ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a t)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

/-! ### 4. Bender's Algebraic Singularity Theorem (Complex Exponents) -/

/-- **Bender's Algebraic Singularity Theorem (all terms form, complex exponents)** (Bender 1974,
Theorem 2): if $A(z) = \sum_{n \ge 0} a_n z^n$ has only algebraic singularities
$\{(t_i)_{i \in I}\}$ on its circle of convergence $|z| = r$ with complex exponents
$\omega_i \in \mathbb{C} \setminus \mathbb{Z}_{\le 0}$ and maximum weight
$w = \max_{i \in I} \mathrm{Re}(\omega_i)$, then
$$
  a_n - \frac{1}{n} \sum_{i \in I}
    \frac{g_i(\alpha_i) \, n^{\omega_i}}{\Gamma(\omega_i) \, \alpha_i^n}
  = o\!\left(r^{-n} n^{w - 1}\right) \qquad (n \to \infty).
$$ -/
theorem HasAlgebraicCircleSingularities.coeff_sub_sum_isLittleO
    {A : ℂ → ℂ} {a : ℕ → ℂ} {r : ℝ} {ι : Type*} {I : Finset ι}
    {t : ι → AlgebraicSingularTerm r}
    (hA : HasAlgebraicCircleSingularities A a r I t) (hI : I.Nonempty) :
    (fun n : ℕ ↦ a n - (1 / (n : ℂ)) * ∑ i ∈ I,
        (t i).factor (t i).loc * (n : ℂ) ^ (t i).exponent /
          (Complex.Gamma (t i).exponent * (t i).loc ^ n))
      =o[atTop]
      (fun n : ℕ ↦ r ^ (-(n : ℤ)) * (n : ℝ) ^ (I.sup' hI (fun j ↦ (t j).weight) - 1)) := by
  classical
  let w : ℝ := I.sup' hI (fun j ↦ (t j).weight)
  have hr : 0 < r := hA.radius_pos
  let m : ℕ := ⌊max (0 : ℝ) (2 - w)⌋₊ + 1
  have hm_lt : -(m : ℝ) < w - 1 := by
    have h1 : max (0 : ℝ) (2 - w) < (m : ℝ) := by
      dsimp [m]
      push_cast
      exact Nat.lt_floor_add_one _
    have h2 : 2 - w ≤ max (0 : ℝ) (2 - w) := le_max_right _ _
    linarith
  let M : ℕ := ⌊max (0 : ℝ) w⌋₊ + m + 2
  have hM_gt : ∀ i ∈ I, (m : ℝ) < ((M : ℂ) - (t i).exponent).re := by
    intro i hi
    have hwi : (t i).weight ≤ w := Finset.le_sup' (fun j ↦ (t j).weight) hi
    have hw_max : w ≤ max (0 : ℝ) w := le_max_right _ _
    have hfl : max (0 : ℝ) w < (⌊max (0 : ℝ) w⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
    have hM_cast : (M : ℝ) = (⌊max (0 : ℝ) w⌋₊ : ℝ) + (m : ℝ) + 2 := by
      dsimp [M]
      push_cast
      ring
    have hre : ((M : ℂ) - (t i).exponent).re = (M : ℝ) - (t i).weight := by
      simp [AlgebraicSingularTerm.weight]
    rw [hre]
    linarith
  have hloc_ne : ∀ x : {i // i ∈ I}, (t x.1).loc ≠ 0 := by
    intro x h0
    have hn := (t x.1).norm_loc
    rw [h0, norm_zero] at hn
    linarith
  choose b q hb0 hq_an hfactor_eq using fun x : {i // i ∈ I} ↦
    factor_taylor_dslope (hloc_ne x) (t x.1).analyticAt_factor M
  let P : ℂ → ℂ := fun z ↦
    ∑ x ∈ I.attach, ∑ ℓ ∈ Finset.range M,
      b x ℓ * (1 - z / (t x.1).loc) ^ (-((t x.1).exponent - (ℓ : ℂ)))
  let H : ℂ → ℂ := fun z ↦ A z - P z
  let p_coeff : ℕ → ℂ := fun n ↦
    ∑ x ∈ I.attach, ∑ ℓ ∈ Finset.range M,
      b x ℓ * (Ring.choose (((t x.1).exponent - (ℓ : ℂ)) + n - 1) n / (t x.1).loc ^ n)
  let h_coeff : ℕ → ℂ := fun n ↦ a n - p_coeff n
  -- Step 1: Power series of H on ball 0 r and relation to iteratedDeriv n H 0.
  have hA_sum : ∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun n : ℕ ↦ z ^ n * a n) (A z) := by
    intro z hz
    rw [Metric.mem_ball, dist_zero_right] at hz
    have he : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal r) := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
      exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hz
    have hs := hA.hasFPowerSeriesOnBall.hasSum he
    simp only [zero_add, FormalMultilinearSeries.apply_eq_pow_smul_coeff,
      FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul] at hs
    exact hs
  have hP_sum : ∀ z ∈ Metric.ball (0 : ℂ) r, HasSum (fun n : ℕ ↦ z ^ n * p_coeff n) (P z) := by
    intro z hz
    dsimp only [P, p_coeff]
    simp_rw [mul_sum]
    refine hasSum_sum fun x _ ↦ hasSum_sum fun ℓ _ ↦ ?_
    have hs := hasSum_one_sub_div_cpow_neg hr (t x.1).norm_loc hz ((t x.1).exponent - (ℓ : ℂ))
    refine (hs.mul_left (b x ℓ)).congr_fun fun n ↦ ?_
    ring
  have hH_fpower : HasFPowerSeriesAt H (.ofScalars ℂ h_coeff) 0 := by
    rw [hasFPowerSeriesAt_iff]
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) hr] with z hz
    simp only [zero_add, FormalMultilinearSeries.coeff_ofScalars, smul_eq_mul]
    refine ((hA_sum z hz).sub (hP_sum z hz)).congr_fun fun n ↦ ?_
    dsimp [h_coeff]
    ring
  have hh_coeff_eq : ∀ n : ℕ, h_coeff n = iteratedDeriv n H 0 / (n.factorial : ℂ) := by
    intro n
    have hsub0 : HasFPowerSeriesAt 0
        (FormalMultilinearSeries.ofScalars ℂ h_coeff -
          FormalMultilinearSeries.ofScalars ℂ fun k ↦ iteratedDeriv k H 0 / (k.factorial : ℂ))
        0 := by
      simpa [sub_self] using hH_fpower.sub hH_fpower.analyticAt.hasFPowerSeriesAt
    have hdiff := hsub0.apply_eq_zero n (1 : ℂ)
    simp only [FormalMultilinearSeries.sub_apply, sub_apply,
      FormalMultilinearSeries.apply_eq_pow_smul_coeff, FormalMultilinearSeries.coeff_ofScalars,
      one_pow, smul_eq_mul, one_mul, sub_eq_zero] at hdiff
    exact hdiff
  have hH_an_ball : AnalyticOnNhd ℂ H (Metric.ball (0 : ℂ) r) := by
    intro z hz
    have hA_an : AnalyticAt ℂ A z := by
      rw [Metric.mem_ball, dist_zero_right] at hz
      have he : z ∈ Metric.eball (0 : ℂ) (ENNReal.ofReal r) := by
        rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm]
        exact (ENNReal.ofReal_lt_ofReal_iff hr).mpr hz
      simpa using hA.hasFPowerSeriesOnBall.analyticAt_of_mem he
    have hP_an : AnalyticAt ℂ P z := by
      dsimp only [P]
      refine analyticAt_fun_sum _ fun x _ ↦ analyticAt_fun_sum _ fun ℓ _ ↦ ?_
      refine analyticAt_const.mul (analyticAt_one_sub_div_cpow hr (t x.1).norm_loc
        (Metric.ball_subset_closedBall hz) ?_ _)
      intro hza
      rw [Metric.mem_ball, dist_zero_right, hza, (t x.1).norm_loc] at hz
      exact lt_irrefl r hz
    exact hA_an.sub hP_an
  -- Step 2: Local boundedness of iteratedDeriv m H around every point of closedBall 0 r.
  have hlocal_bdd : ∀ z₀ ∈ Metric.closedBall (0 : ℂ) r,
      ∃ U ∈ 𝓝 z₀, IsOpen U ∧ ∃ B : ℝ, ∀ z ∈ U ∩ Metric.ball (0 : ℂ) r,
        ‖iteratedDeriv m H z‖ ≤ B := by
    intro z₀ hz₀
    by_cases hex : ∃ i ∈ I, z₀ = (t i).loc
    · obtain ⟨i₀, hi₀, rfl⟩ := hex
      let ζ : ℂ := (t i₀).loc
      obtain ⟨J, h_bg, hJ_iff, hh_bg_an, hA_loc⟩ := hA.local_expansion i₀ hi₀
      rw [eventually_nhdsWithin_iff] at hA_loc
      obtain ⟨V, hV_eq, hV_open, hζV⟩ := eventually_nhds_iff.mp hA_loc
      let S_eq : Finset {i // i ∈ I} := I.attach.filter fun x ↦ (t x.1).loc = ζ
      let S_ne : Finset {i // i ∈ I} := I.attach.filter fun x ↦ (t x.1).loc ≠ ζ
      let G_an : ℂ → ℂ := fun z ↦ h_bg z - ∑ x ∈ S_ne, ∑ ℓ ∈ Finset.range M,
        b x ℓ * (1 - z / (t x.1).loc) ^ (-((t x.1).exponent - (ℓ : ℂ)))
      let G_sing : {i // i ∈ I} → ℂ → ℂ := fun x z ↦
        (1 - z / ζ) ^ ((M : ℂ) - (t x.1).exponent) * q x z
      let G : ℂ → ℂ := fun z ↦ G_an z + ∑ x ∈ S_eq, G_sing x z
      have hHG_eqOn : Set.EqOn H G (V ∩ Metric.ball (0 : ℂ) r) := by
        intro z ⟨hzV, hzB⟩
        have hAz := hV_eq z hzV hzB
        have hJ_sum : (∑ i ∈ J, (1 - z / ζ) ^ (-(t i).exponent) * (t i).factor z) =
            ∑ x ∈ S_eq, (1 - z / (t x.1).loc) ^ (-(t x.1).exponent) * (t x.1).factor z := by
          refine Finset.sum_bij (fun i hi ↦ ⟨i, (hJ_iff i).mp hi |>.1⟩) ?_ ?_ ?_ ?_
          · intro i hi
            exact Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, (hJ_iff i).mp hi |>.2⟩
          · intro i₁ _ i₂ _ h12
            exact congrArg Subtype.val h12
          · intro x hx
            obtain ⟨_, hx_loc⟩ := Finset.mem_filter.mp hx
            exact ⟨x.1, (hJ_iff x.1).mpr ⟨x.2, hx_loc⟩, Subtype.ext rfl⟩
          · intro i hi
            dsimp only
            rw [(hJ_iff i).mp hi |>.2]
        have hP_split : P z =
            (∑ x ∈ S_eq, ∑ ℓ ∈ Finset.range M,
              b x ℓ * (1 - z / (t x.1).loc) ^ (-((t x.1).exponent - (ℓ : ℂ)))) +
            (∑ x ∈ S_ne, ∑ ℓ ∈ Finset.range M,
              b x ℓ * (1 - z / (t x.1).loc) ^ (-((t x.1).exponent - (ℓ : ℂ)))) := by
          dsimp only [P, S_eq, S_ne]
          exact (Finset.sum_filter_add_sum_filter_not I.attach (fun x ↦ (t x.1).loc = ζ) _).symm
        have hsing_cancel : ∀ x ∈ S_eq,
            (1 - z / (t x.1).loc) ^ (-(t x.1).exponent) * (t x.1).factor z -
              (∑ ℓ ∈ Finset.range M,
                b x ℓ * (1 - z / (t x.1).loc) ^ (-((t x.1).exponent - (ℓ : ℂ)))) =
              G_sing x z := by
          intro x hx
          have hx_loc : (t x.1).loc = ζ := (Finset.mem_filter.mp hx).2
          have hz_ne : z ≠ ζ := by
            intro hzζ
            rw [Metric.mem_ball, dist_zero_right, hzζ, (t i₀).norm_loc] at hzB
            exact lt_irrefl r hzB
          have hslit : 1 - z / ζ ∈ Complex.slitPlane :=
            mem_slitPlane_one_sub_div hr (t i₀).norm_loc (Metric.ball_subset_closedBall hzB) hz_ne
          have h1z_ne : 1 - z / ζ ≠ 0 := Complex.slitPlane_ne_zero hslit
          rw [hfactor_eq x z, hx_loc, mul_add, mul_sum]
          have hsum_eq : (∑ ℓ ∈ Finset.range M,
              (1 - z / ζ) ^ (-(t x.1).exponent) * (b x ℓ * (1 - z / ζ) ^ ℓ)) =
              ∑ ℓ ∈ Finset.range M,
                b x ℓ * (1 - z / ζ) ^ (-((t x.1).exponent - (ℓ : ℂ))) := by
            refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
            have hexp : (1 - z / ζ) ^ (-(t x.1).exponent) * (1 - z / ζ) ^ ℓ =
                (1 - z / ζ) ^ (-((t x.1).exponent - (ℓ : ℂ))) := by
              rw [← Complex.cpow_natCast, ← Complex.cpow_add _ _ h1z_ne]
              congr 1
              ring
            calc
              (1 - z / ζ) ^ (-(t x.1).exponent) * (b x ℓ * (1 - z / ζ) ^ ℓ)
                  = b x ℓ * ((1 - z / ζ) ^ (-(t x.1).exponent) * (1 - z / ζ) ^ ℓ) := by ring
              _ = b x ℓ * (1 - z / ζ) ^ (-((t x.1).exponent - (ℓ : ℂ))) := by rw [hexp]
          have hrem_eq : (1 - z / ζ) ^ (-(t x.1).exponent) * ((1 - z / ζ) ^ M * q x z) =
              G_sing x z := by
            dsimp [G_sing]
            rw [← mul_assoc, ← Complex.cpow_natCast, ← Complex.cpow_add _ _ h1z_ne]
            congr 2
            ring
          rw [hsum_eq, hrem_eq]
          ring
        dsimp only [H, G, G_an]
        rw [hAz, hJ_sum, hP_split]
        have hdiff_sum :
            (∑ x ∈ S_eq, (1 - z / (t x.1).loc) ^ (-(t x.1).exponent) * (t x.1).factor z) -
              (∑ x ∈ S_eq, ∑ ℓ ∈ Finset.range M,
                b x ℓ * (1 - z / (t x.1).loc) ^ (-((t x.1).exponent - (ℓ : ℂ)))) =
              ∑ x ∈ S_eq, G_sing x z := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl hsing_cancel
        linear_combination hdiff_sum
      have hG_an_at : AnalyticAt ℂ G_an ζ := by
        refine hh_bg_an.sub
          (analyticAt_fun_sum _ fun x hx ↦ analyticAt_fun_sum _ fun ℓ _ ↦ ?_)
        have hx_ne : ζ ≠ (t x.1).loc := fun h ↦ (Finset.mem_filter.mp hx).2 h.symm
        exact analyticAt_const.mul
          (analyticAt_one_sub_div_cpow hr (t x.1).norm_loc hz₀ hx_ne _)
      obtain ⟨U₀, hU₀_nhds, hU₀_open, B₀, hB₀⟩ := local_analytic_iteratedDeriv_bounded hG_an_at m
      obtain ⟨δ₀, hδ₀, hG_an_ball⟩ := hG_an_at.exists_ball_analyticOnNhd
      have hsing_bdd : ∀ x : {x // x ∈ S_eq},
          ∃ Ux ∈ 𝓝 ζ, IsOpen Ux ∧ (∀ z ∈ Ux, AnalyticAt ℂ (q x.1) z) ∧
            ∃ Bx : ℝ, ∀ z ∈ Ux ∩ Metric.ball (0 : ℂ) r,
              ‖iteratedDeriv m (G_sing x.1) z‖ ≤ Bx := by
        intro x
        have hx_loc : (t x.1.1).loc = ζ := (Finset.mem_filter.mp x.2).2
        have hq_ζ : AnalyticAt ℂ (q x.1) ζ := hx_loc ▸ hq_an x.1
        obtain ⟨δq, hδq, hq_ball⟩ := hq_ζ.exists_ball_analyticOnNhd
        obtain ⟨Ux', hUx'_nhds, hUx'_open, Bx, hBx⟩ :=
          norm_iteratedDeriv_one_sub_div_cpow_mul_bounded hr (t i₀).norm_loc
            (hM_gt x.1.1 x.1.2) hq_ζ
        refine ⟨Ux' ∩ Metric.ball ζ δq,
          Filter.inter_mem hUx'_nhds (Metric.ball_mem_nhds ζ hδq),
          hUx'_open.inter Metric.isOpen_ball, fun z hz ↦ hq_ball z hz.2, Bx,
          fun z ⟨hzU, hzB⟩ ↦ hBx z ⟨hzU.1, hzB⟩⟩
      choose Ux hUx_nhds hUx_open hUx_qan Bx hBx using hsing_bdd
      let U : Set ℂ := V ∩ (U₀ ∩ Metric.ball ζ δ₀) ∩ ⋂ x : {x // x ∈ S_eq}, Ux x
      have hU_open : IsOpen U :=
        (hV_open.inter (hU₀_open.inter Metric.isOpen_ball)).inter
          (isOpen_iInter_of_finite fun x ↦ hUx_open x)
      have hU_nhds : U ∈ 𝓝 ζ := by
        refine Filter.inter_mem (Filter.inter_mem (hV_open.mem_nhds hζV) ?_) ?_
        · exact Filter.inter_mem hU₀_nhds (Metric.ball_mem_nhds ζ hδ₀)
        · exact Filter.iInter_mem.mpr fun x ↦ hUx_nhds x
      refine ⟨U, hU_nhds, hU_open, B₀ + ∑ x : {x // x ∈ S_eq}, Bx x, fun z ⟨hzU, hzB⟩ ↦ ?_⟩
      have hzV : z ∈ V := hzU.1.1
      have hzU0 : z ∈ U₀ := hzU.1.2.1
      have hzδ0 : z ∈ Metric.ball ζ δ₀ := hzU.1.2.2
      have hUz : ∀ x : {x // x ∈ S_eq}, z ∈ Ux x := Set.mem_iInter.mp hzU.2
      have hopen_UB : IsOpen (U ∩ Metric.ball (0 : ℂ) r) := hU_open.inter Metric.isOpen_ball
      have heq_on_UB : Set.EqOn H G (U ∩ Metric.ball (0 : ℂ) r) :=
        fun w ⟨hwU, hwB⟩ ↦ hHG_eqOn ⟨hwU.1.1, hwB⟩
      rw [heq_on_UB.iteratedDeriv_of_isOpen hopen_UB m ⟨hzU, hzB⟩]
      have hz_ne : z ≠ ζ := by
        intro hzζ
        rw [Metric.mem_ball, dist_zero_right, hzζ, (t i₀).norm_loc] at hzB
        exact lt_irrefl r hzB
      have hsing_cd : ∀ x ∈ S_eq, ContDiffAt ℂ m (G_sing x) z := by
        intro x hx
        have hf1 : AnalyticAt ℂ (fun w : ℂ ↦ (1 - w / ζ) ^ ((M : ℂ) - (t x.1).exponent)) z :=
          analyticAt_one_sub_div_cpow hr (t i₀).norm_loc (Metric.ball_subset_closedBall hzB)
            hz_ne _
        have hf2 : AnalyticAt ℂ (q x) z := hUx_qan ⟨x, hx⟩ z (hUz ⟨x, hx⟩)
        exact (hf1.mul hf2).contDiffAt
      have hGan_cd : ContDiffAt ℂ m G_an z := (hG_an_ball z hzδ0).contDiffAt
      have hsum_cd : ContDiffAt ℂ m (fun w ↦ ∑ x ∈ S_eq, G_sing x w) z :=
        ContDiffAt.sum fun x hx ↦ hsing_cd x hx
      dsimp only [G]
      rw [iteratedDeriv_fun_add hGan_cd hsum_cd, iteratedDeriv_fun_sum hsing_cd]
      refine (norm_add_le _ _).trans (add_le_add (hB₀ z hzU0) ?_)
      refine (norm_sum_le _ _).trans ?_
      rw [← Finset.sum_coe_sort S_eq]
      exact Finset.sum_le_sum fun x _ ↦ hBx x z ⟨hUz x, hzB⟩
    · push Not at hex
      have hA_z0 : AnalyticAt ℂ A z₀ := hA.analyticAt_closedBall z₀ hz₀ hex
      have hP_z0 : AnalyticAt ℂ P z₀ := by
        dsimp only [P]
        refine analyticAt_fun_sum _ fun x _ ↦ analyticAt_fun_sum _ fun ℓ _ ↦ ?_
        exact analyticAt_const.mul
          (analyticAt_one_sub_div_cpow hr (t x.1).norm_loc hz₀ (hex x.1 x.2) _)
      obtain ⟨U, hU_nhds, hU_open, B, hB⟩ :=
        local_analytic_iteratedDeriv_bounded (hA_z0.sub hP_z0) m
      exact ⟨U, hU_nhds, hU_open, B, fun z ⟨hzU, _⟩ ↦ hB z hzU⟩
  -- Step 3: Compactness of closedBall 0 r gives a global bound C on ball 0 r.
  choose U hU_nhds hU_open B hB using fun z : {z // z ∈ Metric.closedBall (0 : ℂ) r} ↦
    hlocal_bdd z.1 z.2
  have hcover : Metric.closedBall (0 : ℂ) r ⊆ ⋃ z : {z // z ∈ Metric.closedBall (0 : ℂ) r},
    U z := by
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, mem_of_mem_nhds (hU_nhds ⟨z, hz⟩)⟩
  obtain ⟨F, hF_cover⟩ :=
    (isCompact_closedBall (0 : ℂ) r).elim_finite_subcover U (fun z ↦ hU_open z) hcover
  let C : ℝ := ∑ z ∈ F, max (B z) 0
  have hglobal_bdd : ∀ z ∈ Metric.ball (0 : ℂ) r, ‖iteratedDeriv m H z‖ ≤ C := by
    intro z hzB
    have hz_cl : z ∈ Metric.closedBall (0 : ℂ) r := Metric.ball_subset_closedBall hzB
    obtain ⟨z₀, hz₀F, hzU⟩ := Set.mem_iUnion₂.mp (hF_cover hz_cl)
    calc
      ‖iteratedDeriv m H z‖ ≤ B z₀ := hB z₀ z ⟨hzU, hzB⟩
      _ ≤ max (B z₀) 0 := le_max_left _ _
      _ ≤ ∑ x ∈ F, max (B x) 0 :=
          Finset.single_le_sum (fun x _ ↦ le_max_right (B x) 0) hz₀F
  -- Step 4: Cauchy estimate on concentric spheres ρ < r, letting ρ → r.
  have hderiv_bound : ∀ n : ℕ, m ≤ n →
      ‖iteratedDeriv n H 0‖ ≤ ((n - m).factorial : ℝ) * C / r ^ (n - m) := by
    intro n hmn
    have hfor_rho : ∀ ρ : ℝ, 0 < ρ → ρ < r →
        ‖iteratedDeriv n H 0‖ ≤ ((n - m).factorial : ℝ) * C / ρ ^ (n - m) := by
      intro ρ hρ0 hρr
      have hm_an : AnalyticOnNhd ℂ (iteratedDeriv m H) (Metric.ball (0 : ℂ) r) := by
        rw [iteratedDeriv_eq_iterate]
        exact hH_an_ball.iterated_deriv m
      have hdiff_cl : DiffContOnCl ℂ (iteratedDeriv m H) (Metric.ball (0 : ℂ) ρ) := by
        refine ⟨(hm_an.mono (Metric.ball_subset_ball hρr.le)).differentiableOn, ?_⟩
        rw [closure_ball (0 : ℂ) hρ0.ne']
        exact hm_an.continuousOn.mono (Metric.closedBall_subset_ball hρr)
      have hsphere : ∀ z ∈ Metric.sphere (0 : ℂ) ρ, ‖iteratedDeriv m H z‖ ≤ C := by
        intro z hz
        apply hglobal_bdd z
        rw [Metric.mem_sphere, dist_zero_right] at hz
        rw [Metric.mem_ball, dist_zero_right, hz]
        exact hρr
      have hcauchy := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le (n - m) hρ0
        hdiff_cl hsphere
      have hiter_add : iteratedDeriv (n - m) (iteratedDeriv m H) 0 = iteratedDeriv n H 0 := by
        rw [iteratedDeriv_eq_iterate, iteratedDeriv_eq_iterate,
          ← Function.iterate_add_apply, Nat.sub_add_cancel hmn, ← iteratedDeriv_eq_iterate]
      rwa [hiter_add] at hcauchy
    let ρ_seq : ℕ → ℝ := fun k ↦ r * (1 - 1 / ((k : ℝ) + 2))
    have hρ_tendsto : Tendsto ρ_seq atTop (𝓝 r) := by
      have h1 : Tendsto (fun k : ℕ ↦ 1 / ((k : ℝ) + 2)) atTop (𝓝 0) := by
        refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
          fun k ↦ ?_
        dsimp only [Function.comp_apply]
        push_cast
        ring
      have h2 : Tendsto (fun k : ℕ ↦ 1 - 1 / ((k : ℝ) + 2)) atTop (𝓝 (1 - 0)) :=
        tendsto_const_nhds.sub h1
      have h3 : Tendsto (fun k : ℕ ↦ r * (1 - 1 / ((k : ℝ) + 2))) atTop (𝓝 (r * (1 - 0))) :=
        tendsto_const_nhds.mul h2
      simpa [ρ_seq] using h3
    have hlim_rhs : Tendsto (fun k : ℕ ↦ ((n - m).factorial : ℝ) * C / (ρ_seq k) ^ (n - m))
        atTop (𝓝 (((n - m).factorial : ℝ) * C / r ^ (n - m))) :=
      tendsto_const_nhds.div (hρ_tendsto.pow (n - m)) (pow_ne_zero _ hr.ne')
    refine ge_of_tendsto hlim_rhs ?_
    filter_upwards with k
    have hk2 : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have hfrac_lt : 1 / ((k : ℝ) + 2) < 1 := by
      rw [div_lt_one hk2]
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hρ_pos : 0 < ρ_seq k := mul_pos hr (sub_pos.mpr hfrac_lt)
    have hρ_lt : ρ_seq k < r := by
      dsimp [ρ_seq]
      nlinarith [div_pos zero_lt_one hk2]
    exact hfor_rho (ρ_seq k) hρ_pos hρ_lt
  -- Step 5: Deduce h_coeff = o(r ^ (-n) * n ^ (w - 1)).
  have hh_coeff_littleO :
      h_coeff =o[atTop] (fun n : ℕ ↦ r ^ (-(n : ℤ)) * (n : ℝ) ^ (w - 1)) := by
    have hh_bigO : h_coeff =O[atTop]
        (fun n : ℕ ↦ r ^ (-(n : ℤ)) * (n : ℝ) ^ (-(m : ℝ))) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨C * r ^ m * (2 : ℝ) ^ m, ?_⟩
      filter_upwards [eventually_ge_atTop (2 * m + 1)] with n hn
      have hmn : m ≤ n := by omega
      have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have hdb := hderiv_bound n hmn
      have hrf := ratio_factorial_le_pow_mul_rpow m n hn
      have hrn_eq : 1 / r ^ (n - m) = r ^ m * r ^ (-(n : ℤ)) := by
        rw [one_div, ← zpow_natCast r (n - m), ← zpow_neg, ← zpow_natCast r m,
          ← zpow_add₀ hr.ne']
        congr 1
        zify [hmn]
        ring
      have hr_nonneg : 0 ≤ r ^ (-(n : ℤ)) * (n : ℝ) ^ (-(m : ℝ)) :=
        mul_nonneg (zpow_nonneg hr.le _) (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      rw [hh_coeff_eq n, norm_div, RCLike.norm_natCast, Real.norm_of_nonneg hr_nonneg]
      calc
        ‖iteratedDeriv n H 0‖ / (n.factorial : ℝ)
            ≤ (((n - m).factorial : ℝ) * C / r ^ (n - m)) / (n.factorial : ℝ) :=
              div_le_div_of_nonneg_right hdb hfact_pos.le
        _ = C * (1 / r ^ (n - m)) * (((n - m).factorial : ℝ) / (n.factorial : ℝ)) := by ring
        _ ≤ C * (1 / r ^ (n - m)) * ((2 : ℝ) ^ m * (n : ℝ) ^ (-(m : ℝ))) :=
              mul_le_mul_of_nonneg_left hrf (by positivity)
        _ = C * r ^ m * (2 : ℝ) ^ m * (r ^ (-(n : ℤ)) * (n : ℝ) ^ (-(m : ℝ))) := by
              rw [hrn_eq]
              ring
    have hrpow_littleO :
        (fun n : ℕ ↦ r ^ (-(n : ℤ)) * (n : ℝ) ^ (-(m : ℝ))) =o[atTop]
          (fun n : ℕ ↦ r ^ (-(n : ℤ)) * (n : ℝ) ^ (w - 1)) := by
      have h0 := rpow_natCast_isLittleO_of_lt hm_lt
      rw [Asymptotics.isLittleO_iff] at h0 ⊢
      intro c hc
      filter_upwards [h0 hc] with n hn
      have hrn : 0 ≤ r ^ (-(n : ℤ)) := zpow_nonneg hr.le _
      rw [norm_mul, norm_mul, Real.norm_of_nonneg hrn, mul_left_comm c]
      exact mul_le_mul_of_nonneg_left hn hrn
    exact hh_bigO.trans_isLittleO hrpow_littleO
  -- Step 6: Compare p_coeff n with the Bender main sum over I.
  have hp_diff_littleO :
      (fun n : ℕ ↦ p_coeff n - (1 / (n : ℂ)) * ∑ i ∈ I,
          (t i).factor (t i).loc * (n : ℂ) ^ (t i).exponent /
            (Complex.Gamma (t i).exponent * (t i).loc ^ n))
        =o[atTop] (fun n : ℕ ↦ r ^ (-(n : ℤ)) * (n : ℝ) ^ (w - 1)) := by
    have hM_pos : 0 < M := by omega
    have hrewrite : ∀ n : ℕ,
        p_coeff n - (1 / (n : ℂ)) * ∑ i ∈ I,
          (t i).factor (t i).loc * (n : ℂ) ^ (t i).exponent /
            (Complex.Gamma (t i).exponent * (t i).loc ^ n) =
        ∑ x ∈ I.attach,
          ((b x 0 * (Ring.choose ((t x.1).exponent + n - 1) n -
              (1 / (n : ℂ)) * ((n : ℂ) ^ (t x.1).exponent /
                Complex.Gamma (t x.1).exponent)) / (t x.1).loc ^ n) +
           ∑ ℓ ∈ Finset.Ico 1 M,
             b x ℓ * (Ring.choose (((t x.1).exponent - (ℓ : ℂ)) + n - 1) n /
               (t x.1).loc ^ n)) := by
      intro n
      have hsum_attach : (∑ i ∈ I,
          (t i).factor (t i).loc * (n : ℂ) ^ (t i).exponent /
            (Complex.Gamma (t i).exponent * (t i).loc ^ n)) =
          ∑ x ∈ I.attach,
            b x 0 * ((n : ℂ) ^ (t x.1).exponent /
              (Complex.Gamma (t x.1).exponent * (t x.1).loc ^ n)) := by
        rw [← Finset.sum_attach I]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        rw [hb0 x, mul_div_assoc]
      rw [hsum_attach, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      have hsplit_M : (∑ ℓ ∈ Finset.range M,
          b x ℓ * (Ring.choose (((t x.1).exponent - (ℓ : ℂ)) + n - 1) n /
            (t x.1).loc ^ n)) =
          b x 0 * (Ring.choose ((t x.1).exponent + n - 1) n / (t x.1).loc ^ n) +
          ∑ ℓ ∈ Finset.Ico 1 M,
            b x ℓ * (Ring.choose (((t x.1).exponent - (ℓ : ℂ)) + n - 1) n /
              (t x.1).loc ^ n) := by
        rw [← Finset.sum_range_add_sum_Ico _ hM_pos, Finset.sum_range_one]
        simp
      rw [hsplit_M]
      ring
    simp_rw [hrewrite]
    refine isLittleO_fun_sum _ fun x _ ↦ Asymptotics.IsLittleO.add ?_ ?_
    · have h0 := choose_sub_mainTerm_isLittleO_complex (t x.1).exponent_ne_neg_nat
      have h0_w : (fun n : ℕ ↦ Ring.choose ((t x.1).exponent + n - 1) n -
          (1 / (n : ℂ)) * ((n : ℂ) ^ (t x.1).exponent / Complex.Gamma (t x.1).exponent))
          =o[atTop] (fun n : ℕ ↦ (n : ℝ) ^ (w - 1)) := by
        have hle : (t x.1).weight ≤ w := Finset.le_sup' (fun j ↦ (t j).weight) x.2
        rcases eq_or_lt_of_le hle with heq | hlt
        · have hre : (t x.1).exponent.re = w := heq
          simpa [hre] using h0
        · exact h0.trans_isBigO (rpow_natCast_isLittleO_of_lt (by
            simpa [AlgebraicSingularTerm.weight] using sub_lt_sub_right hlt 1)).isBigO
      have hsc := scale_div_pow_isLittleO hr (t x.1).norm_loc (h0_w.const_mul_left (b x 0))
      simpa [mul_div_assoc] using hsc
    · refine isLittleO_fun_sum _ fun ℓ hℓ ↦ ?_
      have hℓ_pos : 1 ≤ ℓ := (Finset.mem_Ico.mp hℓ).1
      have hlt : ((t x.1).exponent - (ℓ : ℂ)).re < w := by
        have hle : (t x.1).weight ≤ w := Finset.le_sup' (fun j ↦ (t j).weight) x.2
        have h1 : (1 : ℝ) ≤ ℓ := Nat.one_le_cast.mpr hℓ_pos
        have hre : ((t x.1).exponent - (ℓ : ℂ)).re = (t x.1).weight - (ℓ : ℝ) := by
          simp [AlgebraicSingularTerm.weight]
        linarith
      have hch := choose_isLittleO_of_re_lt hlt
      have hsc := scale_div_pow_isLittleO hr (t x.1).norm_loc hch
      exact hsc.const_mul_left (b x ℓ)
  have htotal := hh_coeff_littleO.add hp_diff_littleO
  refine htotal.congr' ?_ EventuallyEq.rfl
  filter_upwards with n
  dsimp [h_coeff]
  ring

/-- **Bender's Algebraic Singularity Theorem (dominant-weight form, complex exponents)**
(Bender 1974, Theorem 2; `TOC_Submitted.tex:315-324`): retaining only the singular terms
$I_{\max} = \{i \in I : \mathrm{Re}(\omega_i) = w\}$ of maximum weight
$w = \max_{i \in I} \mathrm{Re}(\omega_i)$,
$$
  a_n - \frac{1}{n} \sum_{i \in I_{\max}}
    \frac{g_i(\alpha_i) \, n^{\omega_i}}{\Gamma(\omega_i) \, \alpha_i^n}
  = o\!\left(r^{-n} n^{w - 1}\right) \qquad (n \to \infty).
$$ -/
theorem HasAlgebraicCircleSingularities.coeff_sub_dominant_sum_isLittleO
    {A : ℂ → ℂ} {a : ℕ → ℂ} {r : ℝ} {ι : Type*} {I I_max : Finset ι}
    {t : ι → AlgebraicSingularTerm r}
    (hA : HasAlgebraicCircleSingularities A a r I t) (hI : I.Nonempty)
    (hI_max : ∀ i, i ∈ I_max ↔ i ∈ I ∧ (t i).weight = I.sup' hI (fun j ↦ (t j).weight)) :
    (fun n : ℕ ↦ a n - (1 / (n : ℂ)) * ∑ i ∈ I_max,
        (t i).factor (t i).loc * (n : ℂ) ^ (t i).exponent /
          (Complex.Gamma (t i).exponent * (t i).loc ^ n))
      =o[atTop]
      (fun n : ℕ ↦ r ^ (-(n : ℤ)) * (n : ℝ) ^ (I.sup' hI (fun j ↦ (t j).weight) - 1)) := by
  classical
  let w : ℝ := I.sup' hI (fun j ↦ (t j).weight)
  have hr : 0 < r := hA.radius_pos
  have hI_max_eq : I_max = I.filter (fun i ↦ (t i).weight = w) := by
    ext i
    simp [hI_max, w]
  have hall := hA.coeff_sub_sum_isLittleO hI
  have hsubdom :
      (fun n : ℕ ↦ (1 / (n : ℂ)) * ∑ i ∈ I.filter (fun i ↦ (t i).weight ≠ w),
          (t i).factor (t i).loc * (n : ℂ) ^ (t i).exponent /
            (Complex.Gamma (t i).exponent * (t i).loc ^ n))
        =o[atTop] (fun n : ℕ ↦ r ^ (-(n : ℤ)) * (n : ℝ) ^ (w - 1)) := by
    simp_rw [Finset.mul_sum]
    refine isLittleO_fun_sum _ fun i hi ↦ ?_
    obtain ⟨hiI, hne⟩ := Finset.mem_filter.mp hi
    have hlt : (t i).weight < w :=
      lt_of_le_of_ne (Finset.le_sup' (fun j ↦ (t j).weight) hiI) hne
    have hterm_O :
        (fun n : ℕ ↦ (t i).factor (t i).loc * (n : ℂ) ^ (t i).exponent /
            Complex.Gamma (t i).exponent * (1 / (n : ℂ)))
          =O[atTop] (fun n : ℕ ↦ (n : ℝ) ^ ((t i).weight - 1)) := by
      rw [Asymptotics.isBigO_iff]
      refine ⟨‖(t i).factor (t i).loc / Complex.Gamma (t i).exponent‖, ?_⟩
      filter_upwards [eventually_ne_atTop 0] with n hn0
      have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn0
      have hpow : (n : ℂ) ^ (t i).exponent * (1 / (n : ℂ)) =
          (n : ℂ) ^ ((t i).exponent - 1) := by
        have hp : (n : ℂ) ^ (t i).exponent = (n : ℂ) ^ ((t i).exponent - 1) * (n : ℂ) := by
          conv_lhs => rw [show (t i).exponent = ((t i).exponent - 1) + 1 by ring]
          rw [Complex.cpow_add _ _ hnC, Complex.cpow_one]
        rw [hp]
        field_simp
      have heq : (t i).factor (t i).loc * (n : ℂ) ^ (t i).exponent /
            Complex.Gamma (t i).exponent * (1 / (n : ℂ)) =
          ((t i).factor (t i).loc / Complex.Gamma (t i).exponent) *
            ((n : ℂ) ^ (t i).exponent * (1 / (n : ℂ))) := by ring
      rw [heq, hpow, norm_mul, norm_natCast_cpow n hn0 ((t i).exponent - 1),
        Complex.sub_re, Complex.one_re,
        Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
      rfl
    have hterm_o :=
      hterm_O.trans_isLittleO (rpow_natCast_isLittleO_of_lt (b := w - 1) (by linarith))
    have hsc := scale_div_pow_isLittleO hr (t i).norm_loc hterm_o
    refine hsc.congr' ?_ EventuallyEq.rfl
    filter_upwards with n
    ring
  have hsum := hall.add hsubdom
  rw [hI_max_eq]
  refine hsum.congr' ?_ EventuallyEq.rfl
  filter_upwards with n
  have hfilt : I.filter (fun i ↦ (t i).weight ≠ w) =
      I.filter (fun i ↦ ¬(t i).weight = w) := by
    ext i
    simp
  rw [hfilt]
  have hsplit := Finset.sum_filter_add_sum_filter_not I (fun i ↦ (t i).weight = w)
    (fun i ↦ (t i).factor (t i).loc * (n : ℂ) ^ (t i).exponent /
      (Complex.Gamma (t i).exponent * (t i).loc ^ n))
  linear_combination (1 / (n : ℂ)) * hsplit

attribute [nolint defsWithUnderscore]
  AlgebraicSingularTerm.loc AlgebraicSingularTerm.exponent AlgebraicSingularTerm.factor
  AlgebraicSingularTerm.weight

end Papers.arxiv_2306_14401
