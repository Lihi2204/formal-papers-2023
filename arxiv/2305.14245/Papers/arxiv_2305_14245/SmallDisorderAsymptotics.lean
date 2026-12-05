module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gregorio García-Valladares, Carlos A.
   Plata, Antonio Prados, Alessandro Manacorda, "Optimal resetting strategies for search
   processes in heterogeneous environments", arXiv:2305.14245 (v2),
   https://arxiv.org/abs/2305.14245v2, DOI: https://doi.org/10.1088/1367-2630/ad06da. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_14245.Defs

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Small-Disorder Asymptotics and Variance Divergence

Asymptotic analysis of the optimal resetting strategy in the small-disorder regime $p \to 0^+$
(minimum uncertainty about the target location) and divergence of the first passage time
variance at minimum mean first passage time.

## Main declarations

- `tendsto_mfptPlus_ratio_atTop`: leading asymptotic $F_1(\alpha_+, \alpha_-) \sim
  e^{\alpha_+} / (2 \alpha_+ \alpha_-)$ as $\alpha_+ \to +\infty$ with $\alpha_- / \alpha_+ \to 0$.
- `smallDisorderAlphaPlus_pos`, `smallDisorderAlphaMinus_pos`, `mul_exp_smallDisorderAlphaPlus`,
  `smallDisorder_stationarity_eqs`: positivity and exact leading-order stationarity identities for
  $(\alpha_+^{\mathrm{asy}}(p), \alpha_-^{\mathrm{asy}}(p))$.
- `tendsto_smallDisorderAlphaPlus_atTop`, `tendsto_smallDisorderAlphaMinus_zero`,
  `tendsto_smallDisorderAlphaPlus_div_log`, `tendsto_smallDisorderAlphaMinus_mul_log`,
  `tendsto_mfptEnsemble_smallDisorder_zero`: scaling limits as $p \to 0^+$.
- `pole_balance_scale_eq`, `tendsto_pole_balance_scale_div`: dominant-balance pole scale
  $4\sqrt{3} e^{-\alpha_+^{\mathrm{asy}}(p)} = 4 p W_0(3^{1/4}/\sqrt{p})^2 \sim p (\ln p)^2$.
- `tendsto_secondMomentEnsemble_smallDisorder_atTop`, `tendsto_stdEnsemble_smallDisorder_atTop`:
  divergence of the second moment and standard deviation at minimum MFPT as $p \to 0^+$.

## Source correspondence

- `draft-njp-3.tex` (`arXiv:2305.14245v2`), Section 4.3
  and Appendix E (`ap:asymp-MFPT`, lines 674–710).

## Formalization Notes

- In Appendix E (`ap:asymp-MFPT`, line 700), substituting $\widetilde{\alpha}_+ \sim
  2 W_0(3^{1/4}/\sqrt{p})$ into $-4\sqrt{3} e^{-\widetilde{\alpha}_+}$ yields
  $s_+^* \sim -p (\ln p)^2$ rather than $-4\sqrt{3} p (\ln p)^2$ (`tendsto_pole_balance_scale_div`).
-/

public section

namespace Papers.arxiv_2305_14245

open Filter Topology

/-! ### Auxiliary real-analytic and moment bounds -/

private lemma three_rpow_quarter_pos : (0 : ℝ) < (3 : ℝ) ^ ((1 : ℝ) / 4) :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- Square identity $(3^{1/4})^2 = \sqrt{3}$. -/
theorem three_rpow_quarter_sq :
    ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 2 = Real.sqrt 3 := by
  rw [sq, ← Real.rpow_add (by norm_num), show (1 : ℝ) / 4 + 1 / 4 = 1 / 2 by norm_num,
    ← Real.sqrt_eq_rpow]

/-- Positivity of the Lambert-$W$ small-disorder argument $3^{1/4} / \sqrt{p}$ for $p > 0$. -/
theorem lambertW_arg_pos {p : ℝ} (hp : 0 < p) :
    0 < (3 : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt p :=
  div_pos three_rpow_quarter_pos (Real.sqrt_pos.mpr hp)

/-- Divergence $3^{1/4} / \sqrt{p} \to +\infty$ as $p \to 0^+$. -/
theorem tendsto_three_rpow_div_sqrt_atTop :
    Tendsto (fun p : ℝ ↦ (3 : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt p) (𝓝[>] 0) atTop := by
  have hsqrt : Tendsto Real.sqrt (𝓝[>] (0 : ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (tendsto_nhdsWithin_of_tendsto_nhds (by simpa using Real.continuous_sqrt.tendsto 0)) ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    exact Real.sqrt_pos.mpr hp
  exact Tendsto.const_mul_atTop three_rpow_quarter_pos (tendsto_inv_nhdsGT_zero.comp hsqrt)

/-- Elementary inequality $x \le \sinh x$ for $x \ge 0$. -/
theorem sinh_ge_self {x : ℝ} (hx : 0 ≤ x) : x ≤ Real.sinh x := by
  have hmono : MonotoneOn (fun t ↦ Real.sinh t - t) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (Real.continuous_sinh.sub continuous_id).continuousOn
      ((Real.differentiable_sinh.sub differentiable_id).differentiableOn) fun t _ ↦ ?_
    have hd : HasDerivAt (fun u ↦ Real.sinh u - u) (Real.cosh t - 1) t :=
      (Real.hasDerivAt_sinh t).sub (hasDerivAt_id t)
    rw [hd.deriv]
    linarith [Real.one_le_cosh t]
  have hle := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
  simp only [Real.sinh_zero, sub_zero] at hle
  linarith

private lemma cosh_sub_one_ge_half_sq_nonneg {x : ℝ} (hx : 0 ≤ x) :
    x ^ 2 / 2 ≤ Real.cosh x - 1 := by
  have hmono : MonotoneOn (fun t ↦ Real.cosh t - 1 - t ^ 2 / 2) (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Ici] at ht
    have hd : HasDerivAt (fun u ↦ Real.cosh u - 1 - u ^ 2 / 2) (Real.sinh t - t) t := by
      convert ((Real.hasDerivAt_cosh t).sub_const 1).sub
        ((hasDerivAt_pow 2 t).div_const 2) using 1
      ring
    rw [hd.deriv]
    linarith [sinh_ge_self (Set.mem_Ioi.mp ht).le]
  have hle := hmono (show (0 : ℝ) ∈ Set.Ici 0 from le_rfl) hx hx
  simp at hle
  linarith

/-- Quadratic lower bound $x^2 / 2 \le \cosh x - 1$ for all $x \in \mathbb{R}$. -/
theorem cosh_sub_one_ge_half_sq (x : ℝ) : x ^ 2 / 2 ≤ Real.cosh x - 1 := by
  rcases le_total 0 x with hx | hx
  · exact cosh_sub_one_ge_half_sq_nonneg hx
  · have h := cosh_sub_one_ge_half_sq_nonneg (neg_nonneg.mpr hx)
    rw [Real.cosh_neg, neg_sq] at h
    exact h

/-- Cubic upper bound $\sinh x \le x + x^3$ for $0 \le x \le 1$. -/
theorem sinh_le_cubic_of_le_one {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.sinh x ≤ x + x ^ 3 := by
  have hcosh : ∀ t ∈ Set.Icc (0 : ℝ) 1, Real.cosh t ≤ 1 + 3 * t ^ 2 := by
    intro t ht
    rw [Real.cosh_eq]
    have habs : |t| ≤ 1 := by rw [abs_of_nonneg ht.1]; exact ht.2
    have hexp1 : Real.exp t ≤ 1 + t + t ^ 2 := by
      have hb := Real.exp_bound (n := 3) habs (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_succ,
        Nat.factorial_zero, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hb
      rw [abs_le, abs_of_nonneg ht.1] at hb
      nlinarith [ht.1, ht.2]
    have habsn : |-t| ≤ 1 := by rw [abs_neg]; exact habs
    have hexp2 : Real.exp (-t) ≤ 1 - t + t ^ 2 := by
      have hb := Real.exp_bound (n := 3) habsn (by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_succ,
        Nat.factorial_zero, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] at hb
      rw [abs_le, abs_neg, abs_of_nonneg ht.1] at hb
      nlinarith [ht.1, ht.2]
    linarith [sq_nonneg t]
  have hmono : MonotoneOn (fun t ↦ t + t ^ 3 - Real.sinh t) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hd : HasDerivAt (fun u : ℝ ↦ u + u ^ 3 - Real.sinh u)
        (1 + 3 * t ^ 2 - Real.cosh t) t := by
      convert ((hasDerivAt_id' t).add (hasDerivAt_pow 3 t)).sub (Real.hasDerivAt_sinh t) using 1
    rw [hd.deriv]
    linarith [hcosh t ⟨ht.1.le, ht.2.le⟩]
  have hle := hmono ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hx0
  simp at hle
  linarith

private lemma cosh_sub_one_le_quartic {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.cosh x - 1 ≤ x ^ 2 / 2 + x ^ 4 / 4 := by
  have hmono : MonotoneOn (fun t ↦ t ^ 2 / 2 + t ^ 4 / 4 - (Real.cosh t - 1)) (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (by fun_prop) (by fun_prop) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    have hd : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2 + u ^ 4 / 4 - (Real.cosh u - 1))
        (t + t ^ 3 - Real.sinh t) t := by
      have h1 : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2 + u ^ 4 / 4) (t + t ^ 3) t := by
        convert ((hasDerivAt_pow 2 t).div_const 2).add
          ((hasDerivAt_pow 4 t).div_const 4) using 1
        ring
      exact h1.sub ((Real.hasDerivAt_cosh t).sub_const 1)
    rw [hd.deriv]
    linarith [sinh_le_cubic_of_le_one ht.1.le ht.2.le]
  have hle := hmono ⟨le_rfl, zero_le_one⟩ ⟨hx0, hx1⟩ hx0
  simp at hle
  linarith

/-- Nonnegativity of `secondMomentPlus a b` for $a > 0$ and $b \ge 10$. -/
theorem secondMomentPlus_nonneg_of_small_large {a b : ℝ}
    (ha0 : 0 < a) (hb : 10 ≤ b) :
    0 ≤ secondMomentPlus a b := by
  rw [secondMomentPlus_def]
  refine mul_nonneg (by positivity) ?_
  have hc2 : Real.cosh (2 * a) = 1 + 2 * Real.sinh a ^ 2 := by
    rw [two_mul, Real.cosh_add, ← sq, ← sq, Real.cosh_sq']
    ring
  have hcosh_sub : 2 * (Real.cosh a - 1) ≤ Real.sinh a ^ 2 := by
    have hid : Real.cosh a ^ 2 - Real.sinh a ^ 2 = 1 := Real.cosh_sq_sub_sinh_sq a
    have hc1 : 1 ≤ Real.cosh a := Real.one_le_cosh a
    nlinarith
  have hsinh_ge : a ≤ Real.sinh a := sinh_ge_self ha0.le
  have hb3_coeff : 0 ≤ Real.cosh (2 * a) - 2 * Real.cosh a + 1 - a * Real.sinh a := by
    rw [hc2]
    nlinarith [Real.sinh_pos_iff.mpr ha0]
  have h_rearr : (b ^ 2 - a ^ 2) * b +
      (a ^ 2 - b ^ 2 * (b + 3)) * a * Real.sinh a -
      (a ^ 2 + 2 * b - 4 * a * Real.sinh a) * b ^ 2 * Real.cosh a +
      (b ^ 2 + a ^ 2) * b * Real.cosh (2 * a) =
      b ^ 3 * (Real.cosh (2 * a) - 2 * Real.cosh a + 1 - a * Real.sinh a) +
        a * b ^ 2 * Real.sinh a * (4 * Real.cosh a - 3 - a * Real.cosh a / Real.sinh a) +
        a ^ 2 * b * (Real.cosh (2 * a) - 1) + a ^ 3 * Real.sinh a := by
    have hs_ne : Real.sinh a ≠ 0 := (Real.sinh_pos_iff.mpr ha0).ne'
    field_simp
    ring
  rw [h_rearr]
  have ht1 : 0 ≤ b ^ 3 * (Real.cosh (2 * a) - 2 * Real.cosh a + 1 - a * Real.sinh a) :=
    mul_nonneg (by positivity) hb3_coeff
  have ht2 : 0 ≤ a * b ^ 2 * Real.sinh a *
      (4 * Real.cosh a - 3 - a * Real.cosh a / Real.sinh a) := by
    refine mul_nonneg (by positivity) ?_
    have hdiv : a * Real.cosh a / Real.sinh a ≤ Real.cosh a := by
      rw [div_le_iff₀ (Real.sinh_pos_iff.mpr ha0), mul_comm (Real.cosh a)]
      exact mul_le_mul_of_nonneg_right hsinh_ge (Real.cosh_pos a).le
    linarith [Real.one_le_cosh a]
  have ht3 : 0 ≤ a ^ 2 * b * (Real.cosh (2 * a) - 1) := by
    rw [hc2, add_sub_cancel_left]
    positivity
  have ht4 : 0 ≤ a ^ 3 * Real.sinh a := by
    have : 0 < Real.sinh a := Real.sinh_pos_iff.mpr ha0
    positivity
  linarith

/-- Exponential lower bound on `secondMomentPlus αPlus αMinus`:
$e^{2\alpha_+}/(4\alpha_-^2\alpha_+^2) \le F_2(\alpha_+, \alpha_-)$ for $\alpha_+ \ge 10$ and
$0 < \alpha_- \le 5$. -/
theorem secondMomentPlus_lower_bound {αPlus αMinus : ℝ}
    (h1 : 10 ≤ αPlus) (h2 : 0 < αMinus) (h2_le : αMinus ≤ 5) :
    Real.exp (2 * αPlus) / (4 * αMinus ^ 2 * αPlus ^ 2) ≤
      secondMomentPlus αPlus αMinus := by
  have h1pos : 0 < αPlus := by linarith
  have hexp_ge : αPlus ^ 4 / 24 ≤ Real.exp αPlus := by
    have h := Real.sum_le_exp_of_nonneg h1pos.le 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial_succ,
      Nat.factorial_zero, Nat.cast_one, Nat.cast_mul] at h
    have h0 : (0 : ℝ) ≤ 0 + 1 / 1 + αPlus ^ 1 / 1 + αPlus ^ 2 / 2 + αPlus ^ 3 / 6 := by
      positivity
    linarith [show αPlus ^ 4 / (4 * (3 * (2 * (1 * 1)))) = αPlus ^ 4 / 24 by ring]
  have hcosh1_le : Real.cosh αPlus ≤ Real.exp αPlus := by
    rw [Real.cosh_eq]
    have : Real.exp (-αPlus) ≤ Real.exp αPlus := Real.exp_le_exp.mpr (by linarith)
    linarith
  have hsinh_le : Real.sinh αPlus ≤ Real.exp αPlus := by
    rw [Real.sinh_eq]
    linarith [Real.exp_pos αPlus, Real.exp_pos (-αPlus)]
  have hcosh2_ge : Real.exp (2 * αPlus) / 2 ≤ Real.cosh (2 * αPlus) := by
    rw [Real.cosh_eq]
    have : 0 < Real.exp (-(2 * αPlus)) := Real.exp_pos _
    linarith
  have h_e2 : Real.exp (2 * αPlus) = Real.exp αPlus * Real.exp αPlus := by
    rw [two_mul, Real.exp_add]
  have h_e_big : 100 ≤ Real.exp αPlus := by
    have : (10 : ℝ) ^ 4 ≤ αPlus ^ 4 := pow_le_pow_left₀ (by norm_num) h1 4
    linarith
  have h_num : (1 / 4 : ℝ) * αPlus ^ 2 * αMinus * Real.exp (2 * αPlus) ≤
      (αMinus ^ 2 - αPlus ^ 2) * αMinus +
        (αPlus ^ 2 - αMinus ^ 2 * (αMinus + 3)) * αPlus * Real.sinh αPlus -
        (αPlus ^ 2 + 2 * αMinus - 4 * αPlus * Real.sinh αPlus) * αMinus ^ 2 * Real.cosh αPlus +
        (αMinus ^ 2 + αPlus ^ 2) * αMinus * Real.cosh (2 * αPlus) := by
    have hdom : (1 / 2 : ℝ) * αPlus ^ 2 * αMinus * Real.exp (2 * αPlus) ≤
        (αMinus ^ 2 + αPlus ^ 2) * αMinus * Real.cosh (2 * αPlus) := by
      have hpos_fac : 0 ≤ (αMinus ^ 2 + αPlus ^ 2) * αMinus := by positivity
      have hstep : (1 / 2 : ℝ) * αPlus ^ 2 * αMinus * Real.exp (2 * αPlus) ≤
          (αMinus ^ 2 + αPlus ^ 2) * αMinus * (Real.exp (2 * αPlus) / 2) := by
        have : 0 ≤ αMinus ^ 3 * (Real.exp (2 * αPlus) / 2) := by positivity
        linarith [show (αMinus ^ 2 + αPlus ^ 2) * αMinus * (Real.exp (2 * αPlus) / 2) =
          (1 / 2 : ℝ) * αPlus ^ 2 * αMinus * Real.exp (2 * αPlus) +
            αMinus ^ 3 * (Real.exp (2 * αPlus) / 2) by ring]
      exact hstep.trans (mul_le_mul_of_nonneg_left hcosh2_ge hpos_fac)
    have hpos_terms : 0 ≤ αMinus ^ 3 + αPlus ^ 3 * Real.sinh αPlus +
        4 * αPlus * Real.sinh αPlus * αMinus ^ 2 * Real.cosh αPlus := by
      have : 0 < Real.sinh αPlus := Real.sinh_pos_iff.mpr h1pos
      have : 0 < Real.cosh αPlus := Real.cosh_pos αPlus
      positivity
    have hneg_bound : αPlus ^ 2 * αMinus + αMinus ^ 2 * (αMinus + 3) * αPlus * Real.sinh αPlus +
        (αPlus ^ 2 + 2 * αMinus) * αMinus ^ 2 * Real.cosh αPlus ≤
        (1 / 4 : ℝ) * αPlus ^ 2 * αMinus * Real.exp (2 * αPlus) := by
      have hb_a : αPlus ^ 2 * αMinus ≤ αPlus ^ 2 * αMinus * Real.exp αPlus := by
        nlinarith [mul_pos (sq_pos_of_pos h1pos) h2]
      have hb_b : αMinus ^ 2 * (αMinus + 3) * αPlus * Real.sinh αPlus ≤
          4 * αPlus ^ 2 * αMinus * Real.exp αPlus := by
        have h1b : αMinus ^ 2 * (αMinus + 3) ≤ 4 * αPlus * αMinus := by
          calc αMinus ^ 2 * (αMinus + 3) ≤ (5 * αMinus) * 8 :=
                mul_le_mul (by nlinarith) (by linarith) (by positivity) (by positivity)
            _ = 40 * αMinus := by ring
            _ ≤ 4 * αPlus * αMinus := mul_le_mul_of_nonneg_right (by linarith) h2.le
        calc αMinus ^ 2 * (αMinus + 3) * αPlus * Real.sinh αPlus
            = (αMinus ^ 2 * (αMinus + 3)) * (αPlus * Real.sinh αPlus) := by ring
          _ ≤ (4 * αPlus * αMinus) * (αPlus * Real.exp αPlus) :=
              mul_le_mul h1b (mul_le_mul_of_nonneg_left hsinh_le h1pos.le)
                (by positivity) (by positivity)
          _ = 4 * αPlus ^ 2 * αMinus * Real.exp αPlus := by ring
      have hb_c : (αPlus ^ 2 + 2 * αMinus) * αMinus ^ 2 * Real.cosh αPlus ≤
          10 * αPlus ^ 2 * αMinus * Real.exp αPlus := by
        have h1c : (αPlus ^ 2 + 2 * αMinus) * αMinus ^ 2 ≤ 10 * αPlus ^ 2 * αMinus := by
          calc (αPlus ^ 2 + 2 * αMinus) * αMinus ^ 2
              ≤ (2 * αPlus ^ 2) * (5 * αMinus) :=
                mul_le_mul (by nlinarith) (by nlinarith) (by positivity) (by positivity)
            _ = 10 * αPlus ^ 2 * αMinus := by ring
        exact mul_le_mul h1c hcosh1_le (Real.cosh_pos αPlus).le (by positivity)
      have hb_tot : 15 * αPlus ^ 2 * αMinus * Real.exp αPlus ≤
          (1 / 4 : ℝ) * αPlus ^ 2 * αMinus * Real.exp (2 * αPlus) := by
        rw [h_e2]
        have : 15 * Real.exp αPlus ≤ (1 / 4 : ℝ) * (Real.exp αPlus * Real.exp αPlus) := by
          nlinarith [Real.exp_pos αPlus]
        calc 15 * αPlus ^ 2 * αMinus * Real.exp αPlus
            = (αPlus ^ 2 * αMinus) * (15 * Real.exp αPlus) := by ring
          _ ≤ (αPlus ^ 2 * αMinus) * ((1 / 4 : ℝ) * (Real.exp αPlus * Real.exp αPlus)) :=
              mul_le_mul_of_nonneg_left this (by positivity)
          _ = (1 / 4 : ℝ) * αPlus ^ 2 * αMinus * (Real.exp αPlus * Real.exp αPlus) := by ring
      linarith
    linarith [show (αMinus ^ 2 - αPlus ^ 2) * αMinus +
        (αPlus ^ 2 - αMinus ^ 2 * (αMinus + 3)) * αPlus * Real.sinh αPlus -
        (αPlus ^ 2 + 2 * αMinus - 4 * αPlus * Real.sinh αPlus) * αMinus ^ 2 * Real.cosh αPlus +
        (αMinus ^ 2 + αPlus ^ 2) * αMinus * Real.cosh (2 * αPlus) =
      (αMinus ^ 2 + αPlus ^ 2) * αMinus * Real.cosh (2 * αPlus) +
        (αMinus ^ 3 + αPlus ^ 3 * Real.sinh αPlus +
          4 * αPlus * Real.sinh αPlus * αMinus ^ 2 * Real.cosh αPlus) -
        (αPlus ^ 2 * αMinus + αMinus ^ 2 * (αMinus + 3) * αPlus * Real.sinh αPlus +
          (αPlus ^ 2 + 2 * αMinus) * αMinus ^ 2 * Real.cosh αPlus) by ring]
  rw [secondMomentPlus_def]
  calc Real.exp (2 * αPlus) / (4 * αMinus ^ 2 * αPlus ^ 2)
      = (1 / (αMinus ^ 3 * αPlus ^ 4)) *
          ((1 / 4 : ℝ) * αPlus ^ 2 * αMinus * Real.exp (2 * αPlus)) := by field_simp
    _ ≤ (1 / (αMinus ^ 3 * αPlus ^ 4)) *
          ((αMinus ^ 2 - αPlus ^ 2) * αMinus +
            (αPlus ^ 2 - αMinus ^ 2 * (αMinus + 3)) * αPlus * Real.sinh αPlus -
            (αPlus ^ 2 + 2 * αMinus - 4 * αPlus * Real.sinh αPlus) *
              αMinus ^ 2 * Real.cosh αPlus +
            (αMinus ^ 2 + αPlus ^ 2) * αMinus * Real.cosh (2 * αPlus)) :=
        mul_le_mul_of_nonneg_left h_num (by positivity)

/-! ### Leading asymptotics of $F_1$ and small-disorder rates -/

/-- Leading asymptotic equivalence $F_1(\alpha_+, \alpha_-) / (e^{\alpha_+} / (2\alpha_+\alpha_-))
\to 1$ as $\alpha_+ \to +\infty$ with $\alpha_- / \alpha_+ \to 0$. -/
theorem tendsto_mfptPlus_ratio_atTop {ι : Type*} {l : Filter ι}
    {αPlus αMinus : ι → ℝ} (hpos1 : ∀ᶠ i in l, 0 < αPlus i)
    (hpos2 : ∀ᶠ i in l, 0 < αMinus i)
    (htop : Tendsto αPlus l atTop)
    (hratio : Tendsto (fun i ↦ αMinus i / αPlus i) l (𝓝 0)) :
    Tendsto (fun i ↦ mfptPlus (αPlus i) (αMinus i) /
      (Real.exp (αPlus i) / (2 * αPlus i * αMinus i))) l (𝓝 1) := by
  have heq : ∀ᶠ i in l,
      mfptPlus (αPlus i) (αMinus i) / (Real.exp (αPlus i) / (2 * αPlus i * αMinus i)) =
        (αMinus i / αPlus i) * (1 + Real.exp (-2 * αPlus i) - 2 * Real.exp (-αPlus i)) +
          (1 - Real.exp (-2 * αPlus i)) := by
    filter_upwards [hpos1, hpos2] with i h1 h2
    rw [mfptPlus_def, Real.cosh_eq, Real.sinh_eq]
    have hexp : Real.exp (αPlus i) ≠ 0 := Real.exp_ne_zero _
    have hneg1 : Real.exp (-αPlus i) = (Real.exp (αPlus i))⁻¹ := Real.exp_neg _
    have hneg2 : Real.exp (-2 * αPlus i) = (Real.exp (αPlus i))⁻¹ ^ 2 := by
      rw [show -2 * αPlus i = (-αPlus i) + (-αPlus i) by ring, Real.exp_add, hneg1, sq]
    rw [hneg1, hneg2]
    field_simp
    ring
  rw [tendsto_congr' heq]
  have hexp1 : Tendsto (fun i ↦ Real.exp (-αPlus i)) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp htop)
  have hexp2 : Tendsto (fun i ↦ Real.exp (-2 * αPlus i)) l (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Tendsto.const_mul_atTop_of_neg (by norm_num) htop)
  have h1 : Tendsto (fun i ↦ 1 + Real.exp (-2 * αPlus i) - 2 * Real.exp (-αPlus i)) l (𝓝 1) := by
    simpa using (tendsto_const_nhds.add hexp2).sub (hexp1.const_mul 2)
  have h2 : Tendsto (fun i ↦ 1 - Real.exp (-2 * αPlus i)) l (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hexp2
  simpa using (hratio.mul h1).add h2

/-- Positivity of the small-disorder leading optimal rate $\alpha_+^{\mathrm{asy}}(p)$ for
$p > 0$. -/
theorem smallDisorderAlphaPlus_pos {p : ℝ} (hp : 0 < p) :
    0 < smallDisorderAlphaPlus p := by
  rw [smallDisorderAlphaPlus_def]
  exact mul_pos (by norm_num) (Real.lambertW_pos (lambertW_arg_pos hp))

/-- Positivity of the small-disorder leading optimal rate $\alpha_-^{\mathrm{asy}}(p)$ for
$p > 0$. -/
theorem smallDisorderAlphaMinus_pos {p : ℝ} (hp : 0 < p) :
    0 < smallDisorderAlphaMinus p := by
  rw [smallDisorderAlphaMinus_def]
  exact div_pos (mul_pos (by norm_num) (Real.sqrt_pos.mpr (by norm_num)))
    (smallDisorderAlphaPlus_pos hp)

/-- Exact exponential identity $p e^{\alpha_+^{\mathrm{asy}}(p)} =
4\sqrt{3} / (\alpha_+^{\mathrm{asy}}(p))^2$ for $p > 0$. -/
theorem mul_exp_smallDisorderAlphaPlus {p : ℝ} (hp : 0 < p) :
    p * Real.exp (smallDisorderAlphaPlus p) =
      4 * Real.sqrt 3 / smallDisorderAlphaPlus p ^ 2 := by
  set z : ℝ := (3 : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt p
  have hz : 0 < z := lambertW_arg_pos hp
  have hw_pos : 0 < Real.lambertW z := Real.lambertW_pos hz
  have hge : -Real.exp (-1) ≤ z := by
    have : -Real.exp (-1) < 0 := neg_lt_zero.mpr (Real.exp_pos (-1))
    linarith
  have hmul : Real.lambertW z * Real.exp (Real.lambertW z) = z := Real.lambertW_mul_exp hge
  have hap : smallDisorderAlphaPlus p = 2 * Real.lambertW z := by
    rw [smallDisorderAlphaPlus_def]
  rw [hap]
  have hexp2 : Real.exp (2 * Real.lambertW z) = Real.exp (Real.lambertW z) ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  have hsq_eq : (Real.lambertW z * Real.exp (Real.lambertW z)) ^ 2 = z ^ 2 := by rw [hmul]
  have hz_sq : z ^ 2 = Real.sqrt 3 / p := by
    dsimp [z]
    rw [div_pow, three_rpow_quarter_sq, Real.sq_sqrt hp.le]
  rw [hexp2]
  have hw_ne : Real.lambertW z ≠ 0 := hw_pos.ne'
  have hp_ne : p ≠ 0 := hp.ne'
  field_simp at hsq_eq hz_sq ⊢
  nlinarith [mul_pos hp (sq_pos_of_pos hw_pos)]

/-- Exact satisfaction of the leading-order small-disorder stationarity system
(Appendix E, `ap:asymp-MFPT`, lines 686–689) by
$(\alpha_+^{\mathrm{asy}}(p), \alpha_-^{\mathrm{asy}}(p))$ for every $p > 0$. -/
theorem smallDisorder_stationarity_eqs {p : ℝ} (hp : 0 < p) :
    p * (Real.exp (smallDisorderAlphaPlus p) /
      (2 * smallDisorderAlphaPlus p * smallDisorderAlphaMinus p)) =
        1 / smallDisorderAlphaPlus p ^ 2 ∧
    p * (Real.exp (smallDisorderAlphaPlus p) /
      (2 * smallDisorderAlphaPlus p * smallDisorderAlphaMinus p ^ 2)) =
        smallDisorderAlphaMinus p / 12 := by
  have hap_ne : smallDisorderAlphaPlus p ≠ 0 := (smallDisorderAlphaPlus_pos hp).ne'
  have ham_ne : smallDisorderAlphaMinus p ≠ 0 := (smallDisorderAlphaMinus_pos hp).ne'
  have hmul := mul_exp_smallDisorderAlphaPlus hp
  have hsqrt3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  constructor
  · calc p * (Real.exp (smallDisorderAlphaPlus p) /
            (2 * smallDisorderAlphaPlus p * smallDisorderAlphaMinus p))
        = (p * Real.exp (smallDisorderAlphaPlus p)) /
            (2 * smallDisorderAlphaPlus p * smallDisorderAlphaMinus p) := by ring
      _ = (4 * Real.sqrt 3 / smallDisorderAlphaPlus p ^ 2) /
            (2 * smallDisorderAlphaPlus p *
              (2 * Real.sqrt 3 / smallDisorderAlphaPlus p)) := by
          rw [hmul, smallDisorderAlphaMinus_def]
      _ = 1 / smallDisorderAlphaPlus p ^ 2 := by
          field_simp
          norm_num
  · calc p * (Real.exp (smallDisorderAlphaPlus p) /
            (2 * smallDisorderAlphaPlus p * smallDisorderAlphaMinus p ^ 2))
        = (p * Real.exp (smallDisorderAlphaPlus p)) /
            (2 * smallDisorderAlphaPlus p * smallDisorderAlphaMinus p ^ 2) := by ring
      _ = (4 * Real.sqrt 3 / smallDisorderAlphaPlus p ^ 2) /
            (2 * smallDisorderAlphaPlus p *
              (2 * Real.sqrt 3 / smallDisorderAlphaPlus p) ^ 2) := by
          rw [hmul, smallDisorderAlphaMinus_def]
      _ = (2 * Real.sqrt 3 / smallDisorderAlphaPlus p) / 12 := by
          field_simp
          norm_num [hsqrt3]
      _ = smallDisorderAlphaMinus p / 12 := by rw [smallDisorderAlphaMinus_def]

/-- Divergence $\alpha_+^{\mathrm{asy}}(p) \to +\infty$ as $p \to 0^+$. -/
theorem tendsto_smallDisorderAlphaPlus_atTop :
    Tendsto smallDisorderAlphaPlus (𝓝[>] 0) atTop := by
  have hw := Real.tendsto_lambertW_atTop.comp tendsto_three_rpow_div_sqrt_atTop
  have heq : smallDisorderAlphaPlus =
      fun p ↦ 2 * Real.lambertW ((3 : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt p) := by
    ext p; exact smallDisorderAlphaPlus_def p
  rw [heq]
  exact Tendsto.const_mul_atTop (by norm_num) hw

/-- Vanishing $\alpha_-^{\mathrm{asy}}(p) \to 0$ as $p \to 0^+$. -/
theorem tendsto_smallDisorderAlphaMinus_zero :
    Tendsto smallDisorderAlphaMinus (𝓝[>] 0) (𝓝 0) := by
  have heq : smallDisorderAlphaMinus =
      fun p ↦ (2 * Real.sqrt 3) * (smallDisorderAlphaPlus p)⁻¹ := by
    ext p; rw [smallDisorderAlphaMinus_def, div_eq_mul_inv]
  rw [heq]
  simpa using tendsto_const_nhds.mul
    (tendsto_inv_atTop_zero.comp tendsto_smallDisorderAlphaPlus_atTop)

/-- Logarithmic asymptotic $\alpha_+^{\mathrm{asy}}(p) / \ln(p^{-1}) \to 1$ as $p \to 0^+$. -/
theorem tendsto_smallDisorderAlphaPlus_div_log :
    Tendsto (fun p : ℝ ↦ smallDisorderAlphaPlus p / Real.log p⁻¹) (𝓝[>] 0) (𝓝 1) := by
  have hw := Real.tendsto_lambertW_div_log_atTop.comp tendsto_three_rpow_div_sqrt_atTop
  have hlog : Tendsto (fun p : ℝ ↦
      2 * Real.log ((3 : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt p) / Real.log p⁻¹) (𝓝[>] 0) (𝓝 1) := by
    have hev : ∀ᶠ p in 𝓝[>] (0 : ℝ),
        2 * Real.log ((3 : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt p) / Real.log p⁻¹ =
          1 - (2 * Real.log ((3 : ℝ) ^ ((1 : ℝ) / 4))) / Real.log p := by
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
      have hp0 : 0 < p := hp.1
      have hp1 : p < 1 := hp.2
      have hlog_ne : Real.log p ≠ 0 := (Real.log_neg hp0 hp1).ne
      rw [Real.log_div three_rpow_quarter_pos.ne' (Real.sqrt_pos.mpr hp0).ne',
        Real.log_sqrt hp0.le, Real.log_inv]
      field_simp
      ring
    rw [tendsto_congr' hev]
    have hlog_bot : Tendsto Real.log (𝓝[>] (0 : ℝ)) atBot := Real.tendsto_log_nhdsGT_zero
    have h0 : Tendsto (fun p : ℝ ↦ (2 * Real.log ((3 : ℝ) ^ ((1 : ℝ) / 4))) / Real.log p)
        (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atBot hlog_bot
    simpa using tendsto_const_nhds.sub h0
  have hprod : Tendsto (fun p : ℝ ↦
      (Real.lambertW ((3 : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt p) /
        Real.log ((3 : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt p)) *
      (2 * Real.log ((3 : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt p) / Real.log p⁻¹)) (𝓝[>] 0) (𝓝 1) := by
    simpa using hw.mul hlog
  refine hprod.congr' ?_
  filter_upwards [tendsto_three_rpow_div_sqrt_atTop.eventually_gt_atTop 1] with p hp
  have hlog_ne : Real.log ((3 : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt p) ≠ 0 :=
    (Real.log_pos hp).ne'
  rw [smallDisorderAlphaPlus_def]
  field_simp

/-- Logarithmic asymptotic $\alpha_-^{\mathrm{asy}}(p) \ln(p^{-1}) \to 2\sqrt{3}$ as
$p \to 0^+$. -/
theorem tendsto_smallDisorderAlphaMinus_mul_log :
    Tendsto (fun p : ℝ ↦ smallDisorderAlphaMinus p * Real.log p⁻¹)
      (𝓝[>] 0) (𝓝 (2 * Real.sqrt 3)) := by
  have hev : ∀ᶠ p in 𝓝[>] (0 : ℝ),
      smallDisorderAlphaMinus p * Real.log p⁻¹ =
        (2 * Real.sqrt 3) * (smallDisorderAlphaPlus p / Real.log p⁻¹)⁻¹ := by
    filter_upwards [self_mem_nhdsWithin] with p _
    rw [smallDisorderAlphaMinus_def]
    field_simp
  rw [tendsto_congr' hev]
  simpa using tendsto_const_nhds.mul
    (tendsto_smallDisorderAlphaPlus_div_log.inv₀ (by norm_num))

/-- Convergence of the ensemble MFPT along $(\alpha_+^{\mathrm{asy}}(p),
\alpha_-^{\mathrm{asy}}(p))$ to the deterministic infimum $1/2$ as $p \to 0^+$. -/
theorem tendsto_mfptEnsemble_smallDisorder_zero :
    Tendsto (fun p : ℝ ↦ mfptEnsemble p (smallDisorderAlphaPlus p) (smallDisorderAlphaMinus p))
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
  have hratio : Tendsto (fun p : ℝ ↦ smallDisorderAlphaMinus p / smallDisorderAlphaPlus p)
      (𝓝[>] 0) (𝓝 0) :=
    tendsto_smallDisorderAlphaMinus_zero.div_atTop tendsto_smallDisorderAlphaPlus_atTop
  have hF1_ratio := tendsto_mfptPlus_ratio_atTop
    (eventually_nhdsWithin_of_forall fun _ hp ↦ smallDisorderAlphaPlus_pos hp)
    (eventually_nhdsWithin_of_forall fun _ hp ↦ smallDisorderAlphaMinus_pos hp)
    tendsto_smallDisorderAlphaPlus_atTop hratio
  have hterm1 : Tendsto (fun p : ℝ ↦
      p * mfptPlus (smallDisorderAlphaPlus p) (smallDisorderAlphaMinus p))
      (𝓝[>] 0) (𝓝 0) := by
    have hev : ∀ᶠ p in 𝓝[>] (0 : ℝ),
        p * mfptPlus (smallDisorderAlphaPlus p) (smallDisorderAlphaMinus p) =
          (1 / smallDisorderAlphaPlus p ^ 2) *
            (mfptPlus (smallDisorderAlphaPlus p) (smallDisorderAlphaMinus p) /
              (Real.exp (smallDisorderAlphaPlus p) /
                (2 * smallDisorderAlphaPlus p * smallDisorderAlphaMinus p))) := by
      filter_upwards [self_mem_nhdsWithin] with p hp
      have hstat := (smallDisorder_stationarity_eqs hp).1
      calc p * mfptPlus (smallDisorderAlphaPlus p) (smallDisorderAlphaMinus p)
          = (p * (Real.exp (smallDisorderAlphaPlus p) /
              (2 * smallDisorderAlphaPlus p * smallDisorderAlphaMinus p))) *
              (mfptPlus (smallDisorderAlphaPlus p) (smallDisorderAlphaMinus p) /
                (Real.exp (smallDisorderAlphaPlus p) /
                  (2 * smallDisorderAlphaPlus p * smallDisorderAlphaMinus p))) := by
            have hap := (smallDisorderAlphaPlus_pos hp).ne'
            have ham := (smallDisorderAlphaMinus_pos hp).ne'
            have hexp := Real.exp_ne_zero (smallDisorderAlphaPlus p)
            field_simp
        _ = (1 / smallDisorderAlphaPlus p ^ 2) * _ := by rw [hstat]
    rw [tendsto_congr' hev]
    have hinv2 : Tendsto (fun p : ℝ ↦ 1 / smallDisorderAlphaPlus p ^ 2) (𝓝[>] 0) (𝓝 0) :=
      tendsto_const_nhds.div_atTop
        (tendsto_pow_atTop (by norm_num) |>.comp tendsto_smallDisorderAlphaPlus_atTop)
    simpa using hinv2.mul hF1_ratio
  have hF1_minus : Tendsto (fun p : ℝ ↦
      mfptPlus (smallDisorderAlphaMinus p) (smallDisorderAlphaPlus p))
      (𝓝[>] 0) (𝓝 (1 / 2)) := by
    have hsq0 : Tendsto (fun x : ℝ ↦ x ^ 2) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds (by simpa using (continuous_pow 2).tendsto (0 : ℝ))
    have hcosh_lim : Tendsto (fun x : ℝ ↦ (Real.cosh x - 1) / x ^ 2) (𝓝[>] 0) (𝓝 (1 / 2)) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add (hsq0.div_const 4)) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with x hx
        rw [le_div_iff₀ (sq_pos_of_pos hx)]
        linarith [cosh_sub_one_ge_half_sq x]
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
        rw [div_le_iff₀ (sq_pos_of_pos hx.1)]
        have hb := cosh_sub_one_le_quartic hx.1.le hx.2.le
        linarith [show (1 / 2 + x ^ 2 / 4) * x ^ 2 = x ^ 2 / 2 + x ^ 4 / 4 by ring]
    have hsinh_lim : Tendsto (fun x : ℝ ↦ Real.sinh x / x) (𝓝[>] 0) (𝓝 1) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (by simpa using tendsto_const_nhds.add hsq0) ?_ ?_
      · filter_upwards [self_mem_nhdsWithin] with x hx
        rw [le_div_iff₀ hx, one_mul]
        exact sinh_ge_self hx.le
      · filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with x hx
        rw [div_le_iff₀ hx.1]
        linarith [sinh_le_cubic_of_le_one hx.1.le hx.2.le,
          show (1 + x ^ 2) * x = x + x ^ 3 by ring]
    have ham_pos : Tendsto smallDisorderAlphaMinus (𝓝[>] 0) (𝓝[>] 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
        tendsto_smallDisorderAlphaMinus_zero
        (eventually_nhdsWithin_of_forall fun _ hp ↦ smallDisorderAlphaMinus_pos hp)
    have hc := hcosh_lim.comp ham_pos
    have hs := (hsinh_lim.comp ham_pos).mul
      (tendsto_inv_atTop_zero.comp tendsto_smallDisorderAlphaPlus_atTop)
    have hsum : Tendsto (fun p : ℝ ↦
        (Real.cosh (smallDisorderAlphaMinus p) - 1) / smallDisorderAlphaMinus p ^ 2 +
          (Real.sinh (smallDisorderAlphaMinus p) / smallDisorderAlphaMinus p) *
            (smallDisorderAlphaPlus p)⁻¹) (𝓝[>] 0) (𝓝 (1 / 2 + 1 * 0)) :=
      hc.add hs
    rw [show (1 : ℝ) / 2 + 1 * 0 = 1 / 2 by ring] at hsum
    refine hsum.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with p hp
    have ham_ne : smallDisorderAlphaMinus p ≠ 0 := (smallDisorderAlphaMinus_pos hp).ne'
    rw [mfptPlus_def]
    field_simp
    ring
  have hp_lim : Tendsto (fun p : ℝ ↦ 1 - p) (𝓝[>] 0) (𝓝 1) := by
    have hid : Tendsto (fun p : ℝ ↦ p) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa using tendsto_const_nhds.sub hid
  have htot := hterm1.add (hp_lim.mul hF1_minus)
  rw [show (0 : ℝ) + 1 * (1 / 2) = 1 / 2 by ring] at htot
  refine htot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with p _
  simp [mfptEnsemble_apply]

/-! ### Dominant-balance pole scaling and variance divergence -/

/-- Exact identity $4\sqrt{3}\,e^{-\alpha_+^{\mathrm{asy}}(p)} =
4 p \, W_0(3^{1/4}/\sqrt{p})^2$ for $p > 0$. -/
theorem pole_balance_scale_eq {p : ℝ} (hp : 0 < p) :
    4 * Real.sqrt 3 * Real.exp (-smallDisorderAlphaPlus p) =
      4 * p * Real.lambertW ((3 : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt p) ^ 2 := by
  have hmul := mul_exp_smallDisorderAlphaPlus hp
  have hexp_ne : Real.exp (smallDisorderAlphaPlus p) ≠ 0 := Real.exp_ne_zero _
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [Real.exp_neg]
  have hinv : (Real.exp (smallDisorderAlphaPlus p))⁻¹ =
      p * smallDisorderAlphaPlus p ^ 2 / (4 * Real.sqrt 3) := by
    rw [eq_div_iff (mul_ne_zero (by norm_num) hsqrt3_ne)]
    calc (Real.exp (smallDisorderAlphaPlus p))⁻¹ * (4 * Real.sqrt 3)
        = (Real.exp (smallDisorderAlphaPlus p))⁻¹ *
            ((p * Real.exp (smallDisorderAlphaPlus p)) * smallDisorderAlphaPlus p ^ 2) := by
          rw [hmul, div_mul_cancel₀ _ (sq_pos_of_pos (smallDisorderAlphaPlus_pos hp)).ne']
      _ = p * smallDisorderAlphaPlus p ^ 2 := by field_simp
  rw [hinv, smallDisorderAlphaPlus_def]
  field_simp
  ring

/-- Asymptotic scaling $4\sqrt{3}\,e^{-\alpha_+^{\mathrm{asy}}(p)} / (p (\ln p)^2) \to 1$ as
$p \to 0^+$. -/
theorem tendsto_pole_balance_scale_div :
    Tendsto (fun p : ℝ ↦
      (4 * Real.sqrt 3 * Real.exp (-smallDisorderAlphaPlus p)) / (p * Real.log p ^ 2))
      (𝓝[>] 0) (𝓝 1) := by
  have hsq : Tendsto (fun p : ℝ ↦ (smallDisorderAlphaPlus p / Real.log p⁻¹) ^ 2)
      (𝓝[>] 0) (𝓝 1) := by
    simpa using tendsto_smallDisorderAlphaPlus_div_log.pow 2
  refine hsq.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with p hp
  have hp0 : 0 < p := hp.1
  have hp_ne : p ≠ 0 := hp0.ne'
  have hlog_ne : Real.log p ≠ 0 := (Real.log_neg hp0 hp.2).ne
  rw [pole_balance_scale_eq hp0, smallDisorderAlphaPlus_def, Real.log_inv, div_neg, neg_sq]
  field_simp
  ring

/-- Divergence of the ensemble second moment $\tau^{(2)} \to +\infty$ along
$(\alpha_+^{\mathrm{asy}}(p), \alpha_-^{\mathrm{asy}}(p))$ as $p \to 0^+$. -/
theorem tendsto_secondMomentEnsemble_smallDisorder_atTop :
    Tendsto (fun p : ℝ ↦
      secondMomentEnsemble p (smallDisorderAlphaPlus p) (smallDisorderAlphaMinus p))
      (𝓝[>] 0) atTop := by
  have hratio_top : Tendsto (fun p : ℝ ↦
      Real.exp (smallDisorderAlphaPlus p) / (4 * Real.sqrt 3 * smallDisorderAlphaPlus p ^ 2))
      (𝓝[>] 0) atTop := by
    have h1 := (Real.tendsto_exp_div_pow_atTop 2).comp tendsto_smallDisorderAlphaPlus_atTop
    have h2 : Tendsto (fun p : ℝ ↦
        (Real.exp (smallDisorderAlphaPlus p) / smallDisorderAlphaPlus p ^ 2) / (4 * Real.sqrt 3))
        (𝓝[>] 0) atTop :=
      Tendsto.atTop_div_const (by positivity) h1
    refine h2.congr fun p ↦ ?_
    ring
  refine tendsto_atTop_mono' _ ?_ hratio_top
  filter_upwards [tendsto_smallDisorderAlphaPlus_atTop.eventually_ge_atTop 10,
    tendsto_smallDisorderAlphaMinus_zero.eventually_le_const (show (0 : ℝ) < 1 by norm_num),
    self_mem_nhdsWithin] with p hap10 ham1 hp0
  have ham0 : 0 < smallDisorderAlphaMinus p := smallDisorderAlphaMinus_pos hp0
  have hap0 : 0 < smallDisorderAlphaPlus p := smallDisorderAlphaPlus_pos hp0
  have ham5 : smallDisorderAlphaMinus p ≤ 5 := by linarith
  have hlb := secondMomentPlus_lower_bound hap10 ham0 ham5
  have hmul := mul_exp_smallDisorderAlphaPlus hp0
  have hnonneg2 : 0 ≤ (1 - p) * secondMomentPlus (smallDisorderAlphaMinus p)
      (smallDisorderAlphaPlus p) := by
    have hp1 : p ≤ 1 := by
      have : smallDisorderAlphaPlus p ≤ 2 * ((3 : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt p) := by
        rw [smallDisorderAlphaPlus_def]
        exact mul_le_mul_of_nonneg_left
          (Real.lambertW_le_self (lambertW_arg_pos hp0).le) (by norm_num)
      by_contra hgt
      push Not at hgt
      have hsqrt1 : 1 < Real.sqrt p := by
        rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) hgt
      have h3lt : (3 : ℝ) ^ ((1 : ℝ) / 4) < 2 := by
        by_contra h3ge
        push Not at h3ge
        have h4a : (2 : ℝ) ^ (4 : ℕ) ≤ ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) :=
          pow_le_pow_left₀ (by norm_num) h3ge 4
        have h4b : ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ (4 : ℕ) = 3 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        linarith
      have : (3 : ℝ) ^ ((1 : ℝ) / 4) / Real.sqrt p < 2 := by
        rw [div_lt_iff₀ (by positivity)]
        linarith
      linarith
    exact mul_nonneg (sub_nonneg.mpr hp1) (secondMomentPlus_nonneg_of_small_large ham0 hap10)
  have hcalc : Real.exp (smallDisorderAlphaPlus p) /
      (4 * Real.sqrt 3 * smallDisorderAlphaPlus p ^ 2) ≤
      p * secondMomentPlus (smallDisorderAlphaPlus p) (smallDisorderAlphaMinus p) := by
    calc Real.exp (smallDisorderAlphaPlus p) /
          (4 * Real.sqrt 3 * smallDisorderAlphaPlus p ^ 2)
        = (p * Real.exp (smallDisorderAlphaPlus p)) * Real.exp (smallDisorderAlphaPlus p) /
            (4 * (2 * Real.sqrt 3 / smallDisorderAlphaPlus p) ^ 2 *
              smallDisorderAlphaPlus p ^ 2) := by
          rw [hmul]
          have : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
          have : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
          field_simp
          linarith
      _ = p * ((Real.exp (smallDisorderAlphaPlus p) * Real.exp (smallDisorderAlphaPlus p)) /
            (4 * smallDisorderAlphaMinus p ^ 2 * smallDisorderAlphaPlus p ^ 2)) := by
          rw [smallDisorderAlphaMinus_def]
          ring
      _ = p * (Real.exp (2 * smallDisorderAlphaPlus p) /
            (4 * smallDisorderAlphaMinus p ^ 2 * smallDisorderAlphaPlus p ^ 2)) := by
          rw [two_mul, Real.exp_add]
      _ ≤ p * secondMomentPlus (smallDisorderAlphaPlus p) (smallDisorderAlphaMinus p) :=
          mul_le_mul_of_nonneg_left hlb hp0.le
  rw [secondMomentEnsemble_apply]
  linarith

/-- Divergence of the standard deviation $\sigma_\tau \to +\infty$ at small-disorder optimal
rates $(\alpha_+^{\mathrm{asy}}(p), \alpha_-^{\mathrm{asy}}(p))$ as $p \to 0^+$. -/
theorem tendsto_stdEnsemble_smallDisorder_atTop :
    Tendsto (fun p : ℝ ↦
      stdEnsemble p (smallDisorderAlphaPlus p) (smallDisorderAlphaMinus p))
      (𝓝[>] 0) atTop := by
  have hvar : Tendsto (fun p : ℝ ↦
      varianceEnsemble p (smallDisorderAlphaPlus p) (smallDisorderAlphaMinus p))
      (𝓝[>] 0) atTop := by
    refine tendsto_atTop_mono' _ ?_
      (Filter.Tendsto.atTop_add tendsto_secondMomentEnsemble_smallDisorder_atTop
        (tendsto_const_nhds (x := (-1 : ℝ))))
    filter_upwards [tendsto_mfptEnsemble_smallDisorder_zero.eventually
      (Metric.ball_mem_nhds (1 / 2 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))] with p hp
    rw [Real.dist_eq, abs_lt] at hp
    rw [varianceEnsemble_def]
    nlinarith [hp.1, hp.2]
  have hsqrt : Tendsto Real.sqrt atTop atTop :=
    tendsto_atTop_atTop_of_monotone Real.sqrt_monotone fun b ↦
      ⟨max 0 b ^ 2, by rw [Real.sqrt_sq (le_max_left 0 b)]; exact le_max_right 0 b⟩
  refine (hsqrt.comp hvar).congr fun p ↦ ?_
  rw [Function.comp_apply, stdEnsemble_def]

end Papers.arxiv_2305_14245
