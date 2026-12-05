module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Prakirt Raj Jhunjhunwala, Daniela Hurtado-Lange,
Siva Theja Maguluri, "Exponential Tail Bounds on Queues: A Confluence of Non-Asymptotic Heavy
Traffic and Large Deviations", arXiv:2306.10187 (v1), https://arxiv.org/abs/2306.10187. Original
paper copyright (c) 2023 Prakirt Raj Jhunjhunwala, Daniela Hurtado-Lange, Siva Theja Maguluri,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2306_10187.MMnSteadyState

import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Many-Server Heavy-Traffic Regimes and Idle-Server Tail Bounds of the $M/M/n$ Queue

This module formalizes the steady-state idle-server probabilities, non-asymptotic Gaussian tail
bounds, and regime-specific heavy-traffic limits of the continuous-time $M/M/n$ (Erlang-C) queue
across the Super-Halfin–Whitt ($\alpha > 1 / 2$), Halfin–Whitt ($\alpha = 1 / 2$), and
Sub-Halfin–Whitt ($\alpha \in (0, 1 / 2)$) scaling regimes from `arXiv:2306.10187v1`:
1. Closed-form finite-interval and positive-half-line Gaussian integral identities in terms of
   `cdf (gaussianReal 0 1)` and the truncated-normal upper bound on
   `(n : ℝ) * ε * ∫ t in Set.Iic 0, mmnG n ε t`.
2. Universal non-asymptotic two-sided sub-Gaussian tail bounds for
   `mmnEta n ε * mmnCenteredIdle n ε` valid for all `ε ∈ (0, 1)` and `x ≥ 0`, plus a uniform
   conditional upper tail bound given `{r_n > 0}` for `ε ∈ (0, 1 / 2]`.
3. Super-Halfin–Whitt ($\varepsilon_n = c n^{-\alpha}$, $\alpha > 1 / 2$): polynomial bound
   $\mathbb{P}(r_n > 0) \le 4 e \pi c n^{-\alpha + 1 / 2} \to 0$ and pre-multiplied Gaussian tail
   bound $\mathbb{P}(\eta_n \tilde{r}_n > x) \le (\kappa_1 c / n^{\alpha - 1 / 2}) e^{-x^2 / 2}$.
4. Halfin–Whitt ($\varepsilon_n = c n^{-1 / 2}$): convergence of $\mathbb{P}(r_n > 0)$ to
   $\frac{\sqrt{2\pi}\,c\,e^{c^2 / 2}\Phi(c)}{1 + \sqrt{2\pi}\,c\,e^{c^2 / 2}\Phi(c)}$ and uniform
   Gaussian upper tail bound $\mathbb{P}(\eta_n \tilde{r}_n > x) \le \kappa_2 e^{-x^2 / 2}$.
5. Sub-Halfin–Whitt ($\varepsilon_n = c n^{-\alpha}$, $\alpha \in (0, 1 / 2)$) and conventional
   heavy traffic (fixed $n \ge 1$, $\varepsilon \to 0^+$): exponential bound
   $\mathbb{P}(r_n > 0) \ge 1 - (\kappa_3 / c) n^{\alpha - 1 / 2} e^{-c n^{1 / 2 - \alpha}} \to 1$,
   waiting-probability decay $\mathbb{P}(w_n > 0) \le 1 - \mathbb{P}(r_n > 0) \to 0$ (Remark 3),
   fixed-$n$ conventional heavy-traffic idle-server bound $\mathbb{P}(r_n > 0) = O(\varepsilon)$ and
   conditional waiting-customer convergence to $\mathrm{Exp}(1)$ (Remark 4), two-sided Gaussian
   tail bounds, and explicit non-vacuity witnesses across all three regimes (Theorem 8).

## Main declarations

- Gaussian integrals and `mmnG` bound: `integral_exp_linear_sub_half_sq`,
  `integral_Ioi_exp_linear_sub_half_sq`, `mmn_mul_integral_Iic_zero_mmnG_le`.
- Universal and conditional Gaussian tail bounds: `mmn_centeredIdle_upper_tail`,
  `mmn_centeredIdle_lower_tail`, `mmn_cond_centeredIdle_upper_tail`.
- Super-Halfin–Whitt ($\alpha > 1 / 2$): `mmn_idle_prob_le_superHW`,
  `mmn_idle_prob_tendsto_zero_superHW`, `mmn_centeredIdle_tail_superHW`, `mmn_idleservers_superHW`.
- Halfin–Whitt ($\alpha = 1 / 2$): `mmn_idle_prob_tendsto_HW`,
  `mmn_centeredIdle_tail_HW`, `mmn_idleservers_HW`.
- Sub-Halfin–Whitt ($\alpha \in (0, 1 / 2)$), waiting decay (Remark 3), conventional heavy traffic
  (Remark 4), and witnesses:
  `mmn_idle_prob_ge_subHW`, `mmn_waiting_prob_le_subHW`, `mmn_idle_prob_tendsto_one_subHW`,
  `mmn_waiting_prob_tendsto_zero_subHW`, `mmn_idleservers_subHW`,
  `mmn_idle_prob_le_mul_eps_conventionalHT`, `mmn_idle_prob_isBigO_conventionalHT`,
  `mmn_idle_prob_tendsto_zero_conventionalHT`, `mmn_waiting_cond_mgf_tendsto_conventionalHT`,
  `mmn_waiting_cond_tendstoInDistribution_conventionalHT`, `exists_mmn_regimes_witness`.

## Source correspondence

In `arXiv:2306.10187v1`:
- `MMn_appendix.tex`: `integral_exp_linear_sub_half_sq`,
  `integral_Ioi_exp_linear_sub_half_sq`, `mmn_mul_integral_Iic_zero_mmnG_le`.
- `MMn_appendix.tex` and `MMn.tex`:
  `mmn_centeredIdle_upper_tail`, `mmn_centeredIdle_lower_tail`,
  `mmn_cond_centeredIdle_upper_tail`.
- `MMn.tex` and `MMn_appendix.tex`: `mmn_idle_prob_le_superHW`,
  `mmn_idle_prob_tendsto_zero_superHW`, `mmn_centeredIdle_tail_superHW`, `mmn_idleservers_superHW`.
- `MMn.tex`:
  `mmn_idle_prob_tendsto_HW`, `mmn_centeredIdle_tail_HW`, `mmn_idleservers_HW`.
- `MMn.tex` (`\label{thm: mmn_idleservers_subHW}`, and Remark 4,
  lines 148–150):
  `mmn_idle_prob_ge_subHW`, `mmn_waiting_prob_le_subHW`, `mmn_idle_prob_tendsto_one_subHW`,
  `mmn_waiting_prob_tendsto_zero_subHW`, `mmn_idleservers_subHW`,
  `mmn_idle_prob_le_mul_eps_conventionalHT`, `mmn_idle_prob_isBigO_conventionalHT`,
  `mmn_idle_prob_tendsto_zero_conventionalHT`, `mmn_waiting_cond_mgf_tendsto_conventionalHT`,
  `mmn_waiting_cond_tendstoInDistribution_conventionalHT`, `exists_mmn_regimes_witness`.

## Formalization Notes

None.
-/

public section
noncomputable section

namespace Papers.arxiv_2306_10187

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Elementary Exponential Taylor Remainder Inequalities -/

private lemma nonneg_of_deriv_nonneg {g g' : ℝ → ℝ} (hg0 : g 0 = 0)
    (hd : ∀ u : ℝ, HasDerivAt g (g' u) u) (hnn : ∀ u : ℝ, 0 ≤ u → 0 ≤ g' u)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ g t := by
  have hdiff : Differentiable ℝ g := fun u ↦ (hd u).differentiableAt
  have hmono := monotoneOn_of_deriv_nonneg (convex_Ici (0 : ℝ)) hdiff.continuous.continuousOn
    hdiff.differentiableOn fun u hu ↦ (hd u).deriv ▸ hnn u (Set.mem_Ici.mp (interior_subset hu))
  simpa only [hg0] using hmono (Set.mem_Ici.mpr le_rfl) ht ht

private lemma exp_neg_add_sub_one_le_half_sq {t : ℝ} (ht : 0 ≤ t) :
    Real.exp (-t) + t - 1 ≤ (1 / 2) * t ^ 2 := by
  linarith [nonneg_of_deriv_nonneg (g := fun u ↦ (1 / 2) * u ^ 2 - (Real.exp (-u) + u - 1))
    (g' := fun u ↦ u + Real.exp (-u) - 1) (by simp)
    (fun u ↦ ((((hasDerivAt_id' u).pow 2).const_mul (1 / 2)).sub
      ((((hasDerivAt_id' u).neg.exp).add (hasDerivAt_id' u)).sub_const 1)).congr_deriv
        (by dsimp; ring)) (fun u _ ↦ by linarith [Real.add_one_le_exp (-u)]) ht]

private lemma neg_sixth_cube_le_exp_neg_add_sub_one_sub_half_sq {t : ℝ} (ht : 0 ≤ t) :
    -(1 / 6) * t ^ 3 ≤ Real.exp (-t) + t - 1 - (1 / 2) * t ^ 2 := by
  linarith [nonneg_of_deriv_nonneg
    (g := fun u ↦ Real.exp (-u) + u - 1 - (1 / 2) * u ^ 2 + (1 / 6) * u ^ 3)
    (g' := fun u ↦ (1 / 2) * u ^ 2 - (Real.exp (-u) + u - 1)) (by simp)
    (fun u ↦ ((((((hasDerivAt_id' u).neg.exp).add (hasDerivAt_id' u)).sub_const 1).sub
      (((hasDerivAt_id' u).pow 2).const_mul (1 / 2))).add
      (((hasDerivAt_id' u).pow 3).const_mul (1 / 6))).congr_deriv (by dsimp; ring))
    (fun _ hu ↦ by linarith [exp_neg_add_sub_one_le_half_sq hu]) ht]

private lemma half_sq_le_exp_sub_sub_one {t : ℝ} (ht : 0 ≤ t) :
    (1 / 2) * t ^ 2 ≤ Real.exp t - t - 1 := by
  have h := Real.sum_le_exp_of_nonneg ht 3
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one] at h
  rw [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num] at h; linarith

private lemma exp_sub_sub_one_sub_half_sq_le_sixth_cube_mul_exp {t : ℝ} (ht : 0 ≤ t) :
    Real.exp t - t - 1 - (1 / 2) * t ^ 2 ≤ (1 / 6) * t ^ 3 * Real.exp t := by
  have h1 (u : ℝ) : Real.exp u - 1 ≤ u * Real.exp u := by
    have hm := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-u)) (Real.exp_pos u).le
    rw [add_mul, one_mul, ← Real.exp_add, neg_add_cancel, Real.exp_zero] at hm; linarith
  have h2 (u : ℝ) (hu : 0 ≤ u) : 0 ≤ (1 / 2) * u ^ 2 * Real.exp u - (Real.exp u - u - 1) :=
    nonneg_of_deriv_nonneg (g := fun v ↦ (1 / 2) * v ^ 2 * Real.exp v - (Real.exp v - v - 1))
      (g' := fun v ↦ (v * Real.exp v - (Real.exp v - 1)) + (1 / 2) * v ^ 2 * Real.exp v) (by simp)
      (fun v ↦ (((((hasDerivAt_id' v).pow 2).const_mul (1 / 2)).mul (Real.hasDerivAt_exp v)).sub
        (((Real.hasDerivAt_exp v).sub (hasDerivAt_id' v)).sub_const 1)).congr_deriv
          (by dsimp; ring))
      (fun v _ ↦ by linarith [h1 v, (by positivity : 0 ≤ (1 / 2) * v ^ 2 * Real.exp v)]) hu
  linarith [nonneg_of_deriv_nonneg
    (g := fun u ↦ (1 / 6) * u ^ 3 * Real.exp u - (Real.exp u - u - 1 - (1 / 2) * u ^ 2))
    (g' := fun u ↦ ((1 / 2) * u ^ 2 * Real.exp u - (Real.exp u - u - 1)) +
      (1 / 6) * u ^ 3 * Real.exp u) (by simp)
    (fun v ↦ (((((hasDerivAt_id' v).pow 3).const_mul (1 / 6)).mul (Real.hasDerivAt_exp v)).sub
      ((((Real.hasDerivAt_exp v).sub (hasDerivAt_id' v)).sub_const 1).sub
        (((hasDerivAt_id' v).pow 2).const_mul (1 / 2)))).congr_deriv (by dsimp; ring))
    (fun v hv ↦ add_nonneg (h2 v hv) (by positivity)) ht]

private lemma cube_le_six_mul_exp {u : ℝ} (hu : 0 ≤ u) : u ^ 3 ≤ 6 * Real.exp u := by
  have h := Real.sum_le_exp_of_nonneg hu 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, Nat.factorial_zero,
    Nat.cast_one, div_one, zero_add, pow_one, Nat.factorial_one] at h
  rw [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num,
    show ((Nat.factorial 3 : ℕ) : ℝ) = 6 by norm_num] at h
  linarith [show 0 ≤ u ^ 2 / 2 by positivity]

/-! ### 2. Gaussian Integral Identities and Normal Upper Bound on `mmnG` -/

private lemma exp_linear_sub_half_sq_eq_gaussianPDFReal {b : ℝ} (hb : 0 < b) (a t : ℝ) :
    Real.exp (a * t - (1 / 2) * b * t ^ 2) = Real.sqrt (2 * Real.pi / b) *
      Real.exp (a ^ 2 / (2 * b)) * gaussianPDFReal (a / b) (1 / b).toNNReal t := by
  rw [gaussianPDFReal, Real.coe_toNNReal (1 / b) (one_div_pos.mpr hb).le]
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi / b) := Real.sqrt_pos.mpr (by positivity)
  rw [show 2 * Real.pi * (1 / b) = 2 * Real.pi / b by ring,
    mul_right_comm _ (Real.exp _), mul_inv_cancel_left₀ hsqrt_pos.ne', ← Real.exp_add]
  congr 1; field_simp [hb.ne']; ring

private lemma integrable_exp_linear_sub_half_sq {b : ℝ} (hb : 0 < b) (a : ℝ) :
    Integrable (fun t : ℝ ↦ Real.exp (a * t - (1 / 2) * b * t ^ 2)) :=
  ((integrable_gaussianPDFReal (a / b) (1 / b).toNNReal).const_mul
    (Real.sqrt (2 * Real.pi / b) * Real.exp (a ^ 2 / (2 * b)))).congr
    (ae_of_all _ fun t ↦ (exp_linear_sub_half_sq_eq_gaussianPDFReal hb a t).symm)

/-- Closed-form interval integral of `exp (a * t - (1 / 2) * b * t ^ 2)` for `b > 0` in terms of
the standard normal cumulative distribution function `cdf (gaussianReal 0 1)`. -/
theorem integral_exp_linear_sub_half_sq {b : ℝ} (hb : 0 < b) (a s₁ s₂ : ℝ) :
    (∫ t in s₁..s₂, Real.exp (a * t - (1 / 2) * b * t ^ 2)) =
      Real.sqrt (2 * Real.pi / b) * Real.exp (a ^ 2 / (2 * b)) *
        (cdf (gaussianReal 0 1) (Real.sqrt b * s₂ - a / Real.sqrt b) -
          cdf (gaussianReal 0 1) (Real.sqrt b * s₁ - a / Real.sqrt b)) := by
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  have harg (s : ℝ) : (s - a / b) / Real.sqrt (2 * ↑(1 / b).toNNReal) =
      (Real.sqrt b * s - a / Real.sqrt b) / Real.sqrt 2 := by
    rw [Real.coe_toNNReal (1 / b) (one_div_pos.mpr hb).le,
      show 2 * (1 / b) = 2 / b by ring, Real.sqrt_div zero_le_two]
    calc (s - a / b) / (Real.sqrt 2 / Real.sqrt b)
        = (Real.sqrt b * s - a * Real.sqrt b / b) / Real.sqrt 2 := by
          field_simp [hsb.ne', (Real.sqrt_pos.mpr zero_lt_two).ne']
      _ = (Real.sqrt b * s - a * Real.sqrt b / (Real.sqrt b * Real.sqrt b)) / Real.sqrt 2 := by
          nth_rw 3 [← Real.mul_self_sqrt hb.le]
      _ = (Real.sqrt b * s - a / Real.sqrt b) / Real.sqrt 2 := by field_simp [hsb.ne']
  simp_rw [exp_linear_sub_half_sq_eq_gaussianPDFReal hb a]
  rw [intervalIntegral.integral_const_mul, intervalIntegral_gaussianPDFReal,
    harg s₂, harg s₁, cdf_gaussianReal_zero_one, cdf_gaussianReal_zero_one]; ring

/-- Closed-form positive-half-line integral of `exp (a * t - (1 / 2) * b * t ^ 2)` for `b > 0` in
terms of the standard normal cumulative distribution function `cdf (gaussianReal 0 1)`. -/
theorem integral_Ioi_exp_linear_sub_half_sq {b : ℝ} (hb : 0 < b) (a : ℝ) :
    (∫ t in Set.Ioi (0 : ℝ), Real.exp (a * t - (1 / 2) * b * t ^ 2)) =
      Real.sqrt (2 * Real.pi / b) * Real.exp (a ^ 2 / (2 * b)) *
        cdf (gaussianReal 0 1) (a / Real.sqrt b) := by
  have hv : (1 / b).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (one_div_pos.mpr hb)).ne'
  have hsb : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb
  simp_rw [exp_linear_sub_half_sq_eq_gaussianPDFReal hb a]
  rw [integral_const_mul, integral_Ioi_gaussianPDFReal_eq_cdf (a / b) hv 0,
    Real.coe_toNNReal (1 / b) (one_div_pos.mpr hb).le, sub_zero, Real.sqrt_div zero_le_one b,
    Real.sqrt_one]; congr 2
  calc (a / b) / (1 / Real.sqrt b)
      = a * Real.sqrt b / (Real.sqrt b * Real.sqrt b) := by
        rw [Real.mul_self_sqrt hb.le]; field_simp [hsb.ne']
    _ = a / Real.sqrt b := by field_simp [hsb.ne']

private lemma integral_Iic_zero_mmnG_eq_Ioi_neg (n : ℕ) (ε : ℝ) :
    (∫ t in Set.Iic (0 : ℝ), mmnG n ε t) = ∫ t in Set.Ioi (0 : ℝ), mmnG n ε (-t) := by simp

private lemma integrableOn_mmnG_neg_Ioi {n : ℕ} [NeZero n] {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    IntegrableOn (fun t : ℝ ↦ mmnG n ε (-t)) (Set.Ioi 0) := by
  have hb : 0 < (n : ℝ) * (1 - ε) := mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) (sub_pos.mpr hε.2)
  refine (integrable_exp_linear_sub_half_sq hb ((n : ℝ) * ε)).integrableOn.mono'
    ((continuous_mmnG n ε).comp continuous_neg).aestronglyMeasurable ?_
  rw [ae_restrict_iff' measurableSet_Ioi]
  exact Eventually.of_forall fun t (ht : 0 < t) ↦ by
    rw [Real.norm_of_nonneg (mmnG_pos n ε (-t)).le, mmnG_def, neg_neg]
    exact Real.exp_le_exp.mpr
      (by linarith [mul_le_mul_of_nonneg_left (half_sq_le_exp_sub_sub_one ht.le) hb.le])

private lemma zeta_identities {n : ℕ} [NeZero n] {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    ((n : ℝ) * ε) / Real.sqrt ((n : ℝ) * (1 - ε)) = Real.sqrt ((n : ℝ) * ε ^ 2 / (1 - ε)) ∧
      ((n : ℝ) * ε) ^ 2 / (2 * ((n : ℝ) * (1 - ε))) =
        (1 / 2) * (Real.sqrt ((n : ℝ) * ε ^ 2 / (1 - ε))) ^ 2 ∧
      (n : ℝ) * ε * Real.sqrt (2 * Real.pi / ((n : ℝ) * (1 - ε))) =
        Real.sqrt (2 * Real.pi) * Real.sqrt ((n : ℝ) * ε ^ 2 / (1 - ε)) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hε_pos : 0 < ε := hε.1
  have h1e : 0 < 1 - ε := sub_pos.mpr hε.2
  have hζ_ratio : ((n : ℝ) * ε) / Real.sqrt ((n : ℝ) * (1 - ε)) =
      Real.sqrt ((n : ℝ) * ε ^ 2 / (1 - ε)) := by
    rw [← Real.sqrt_sq (mul_pos hn hε_pos).le, ← Real.sqrt_div (sq_nonneg _)]
    congr 1; field_simp [hn.ne', h1e.ne']
  exact ⟨hζ_ratio, by rw [Real.sq_sqrt (by positivity)]; field_simp [hn.ne', h1e.ne'],
    by rw [Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi), ← hζ_ratio]; ring⟩

/-- Upper bound on `(n : ℝ) * ε * ∫ t in Set.Iic 0, mmnG n ε t` in terms of the standardized drift
parameter `ζ = √(n * ε ^ 2 / (1 - ε))` and the standard normal cumulative distribution function. -/
theorem mmn_mul_integral_Iic_zero_mmnG_le {n : ℕ} [NeZero n] {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    let ζ := Real.sqrt ((n : ℝ) * ε ^ 2 / (1 - ε))
    (n : ℝ) * ε * (∫ t in Set.Iic (0 : ℝ), mmnG n ε t) ≤
      Real.sqrt (2 * Real.pi) * ζ * Real.exp ((1 / 2) * ζ ^ 2) * cdf (gaussianReal 0 1) ζ := by
  intro ζ
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hb : 0 < (n : ℝ) * (1 - ε) := mul_pos hn (sub_pos.mpr hε.2)
  obtain ⟨hζ_ratio, hζ_exp, hζ_pref⟩ := zeta_identities (n := n) hε
  have hmono : (∫ t in Set.Ioi (0 : ℝ), mmnG n ε (-t)) ≤
      ∫ t in Set.Ioi (0 : ℝ),
        Real.exp ((n : ℝ) * ε * t - (1 / 2) * ((n : ℝ) * (1 - ε)) * t ^ 2) :=
    setIntegral_mono_on (integrableOn_mmnG_neg_Ioi hε)
      (integrable_exp_linear_sub_half_sq hb ((n : ℝ) * ε)).integrableOn measurableSet_Ioi
      fun t (ht : 0 < t) ↦ by
        rw [mmnG_def, neg_neg]
        exact Real.exp_le_exp.mpr
          (by linarith [mul_le_mul_of_nonneg_left (half_sq_le_exp_sub_sub_one ht.le) hb.le])
  rw [integral_Iic_zero_mmnG_eq_Ioi_neg]
  refine (mul_le_mul_of_nonneg_left hmono (mul_pos hn hε.1).le).trans_eq ?_
  rw [integral_Ioi_exp_linear_sub_half_sq hb ((n : ℝ) * ε), hζ_ratio, hζ_exp,
    ← mul_assoc ((n : ℝ) * ε), ← mul_assoc ((n : ℝ) * ε), hζ_pref]

/-! ### 3. Universal Non-Asymptotic Two-Sided and Conditional Gaussian Tail Bounds -/

private lemma measureReal_gt_le_of_mgf_le {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Y : Ω → ℝ} {θ x B : ℝ} (hθ : 0 < θ)
    (hint : Integrable (fun ω ↦ Real.exp (θ * Y ω)) P) (hmgf : ∫ ω, Real.exp (θ * Y ω) ∂P ≤ B) :
    P.real {ω | x < Y ω} ≤ Real.exp (-(θ * x)) * B := by
  have hsub : {ω | x < Y ω} ⊆ {ω | Real.exp (θ * x) ≤ Real.exp (θ * Y ω)} := fun _ (hω : x < _) ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hω.le hθ.le)
  have hmarkov : Real.exp (θ * x) * P.real {ω | x < Y ω} ≤ B :=
    (mul_le_mul_of_nonneg_left (measureReal_mono hsub (measure_ne_top P _))
      (Real.exp_pos _).le).trans ((mul_meas_ge_le_integral_of_nonneg
        (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hint (Real.exp (θ * x))).trans hmgf)
  calc P.real {ω | x < Y ω}
      = Real.exp (-(θ * x)) * (Real.exp (θ * x) * P.real {ω | x < Y ω}) := by
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul]
    _ ≤ Real.exp (-(θ * x)) * B := mul_le_mul_of_nonneg_left hmarkov (Real.exp_pos _).le

/-- Universal non-asymptotic Gaussian upper tail bound for the scaled centered idle-server count:
for `n ≥ 1`, `0 < mu`, `ε ∈ (0, 1)`, `lam = n * mu * (1 - ε)`, and all `x ≥ 0`,
`ℙ(η_n \tilde r_n > x) ≤ exp (-(1 / 2) * x ^ 2)`. -/
theorem mmn_centeredIdle_upper_tail {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε))
    {x : ℝ} (hx : 0 ≤ x) :
    (mmnStationaryMeasure n lam mu).real
      {q : ℕ | x < mmnEta n ε * mmnCenteredIdle n ε q} ≤ Real.exp (-(1 / 2) * x ^ 2) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simp [measureReal_le_one]
  · have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    have h1e : 0 < 1 - ε := sub_pos.mpr hε.2
    set θ : ℝ := mmnEta n ε * x
    have hθ_pos : 0 < θ := mul_pos (mmnEta_pos n hε.2) hx_pos
    have hfn : (fun q : ℕ ↦ Real.exp (x * (mmnEta n ε * mmnCenteredIdle n ε q))) =
        fun q : ℕ ↦ Real.exp (θ * mmnCenteredIdle n ε q) :=
      funext fun q ↦ by dsimp only [θ]; ring_nf
    have hθ_sq : (n : ℝ) * (1 - ε) * ((1 / 2) * θ ^ 2) = (1 / 2) * x ^ 2 := by
      dsimp only [θ]; rw [mul_pow, mmnEta_sq n hε.2.le]; field_simp [hn.ne', h1e.ne']
    have hmgf : ∫ q, Real.exp (x * (mmnEta n ε * mmnCenteredIdle n ε q))
        ∂(mmnStationaryMeasure n lam mu) ≤ Real.exp ((1 / 2) * x ^ 2) := by
      rw [hfn]; exact (mmn_mgf_centeredIdle_le hmu hε hlam θ).trans <| Real.exp_le_exp.mpr <|
        (mul_le_mul_of_nonneg_left (exp_neg_add_sub_one_le_half_sq hθ_pos.le)
          (mul_pos hn h1e).le).trans_eq hθ_sq
    refine (measureReal_gt_le_of_mgf_le (mmnStationaryMeasure n lam mu) hx_pos
      (hfn ▸ integrable_exp_mul_mmnCenteredIdle n lam mu ε θ) hmgf).trans_eq ?_
    rw [← Real.exp_add]; congr 1; ring

/-- Universal non-asymptotic perturbed-Gaussian lower tail bound for the scaled centered idle-server
count: for `n ≥ 1`, `0 < mu`, `ε ∈ (0, 1)`, `lam = n * mu * (1 - ε)`, and all `x ≥ 0`,
`ℙ(η_n \tilde r_n < -x) ≤ exp (-(1 / 2) * x ^ 2 + 2 * exp 1 * ε * x ^ 2)`. -/
theorem mmn_centeredIdle_lower_tail {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε))
    {x : ℝ} (hx : 0 ≤ x) :
    (mmnStationaryMeasure n lam mu).real {q : ℕ | mmnEta n ε * mmnCenteredIdle n ε q < -x} ≤
      Real.exp (-(1 / 2) * x ^ 2 + 2 * Real.exp 1 * ε * x ^ 2) := by
  by_cases hε_large : 1 / (4 * Real.exp 1) ≤ ε
  · have h1 := (div_le_iff₀ (by positivity : 0 < 4 * Real.exp 1)).mp hε_large
    refine measureReal_le_one.trans ?_
    rw [show -(1 / 2) * x ^ 2 + 2 * Real.exp 1 * ε * x ^ 2 =
      (-(1 / 2) + 2 * Real.exp 1 * ε) * x ^ 2 by ring]
    exact Real.one_le_exp (mul_nonneg (by linarith) (sq_nonneg x))
  · push Not at hε_large
    rcases eq_or_lt_of_le hx with rfl | hx_pos
    · simp [measureReal_le_one]
    have hε_lt_quarter : ε < 1 / 4 := hε_large.trans_le
      (one_div_le_one_div_of_le (by norm_num) (by linarith [Real.one_le_exp zero_le_one]))
    have h1e_gt_half : 1 / 2 < 1 - ε := by linarith
    by_cases hx_cut : mmnEta n ε * ((n : ℝ) * ε) ≤ x
    · have hempty : {q : ℕ | mmnEta n ε * mmnCenteredIdle n ε q < -x} = ∅ := by
        ext q; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        linarith [mul_le_mul_of_nonneg_left (neg_mul_le_mmnCenteredIdle n ε q) (mmnEta_nonneg n ε)]
      rw [hempty, measureReal_empty]; exact (Real.exp_pos _).le
    · push Not at hx_cut
      have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
      have h1e : 0 < 1 - ε := sub_pos.mpr hε.2
      have hη_pos : 0 < mmnEta n ε := mmnEta_pos n hε.2
      set s : ℝ := mmnEta n ε * x
      have hs_pos : 0 < s := mul_pos hη_pos hx_pos
      have hs_lt_two_eps : s < 2 * ε := by
        calc s < mmnEta n ε ^ 2 * ((n : ℝ) * ε) := by
              dsimp only [s]; nlinarith [mul_lt_mul_of_pos_left hx_cut hη_pos]
          _ = ε / (1 - ε) := by rw [mmnEta_sq n hε.2.le]; field_simp [hn.ne', h1e.ne']
          _ < ε / (1 / 2) := div_lt_div_of_pos_left hε.1 (by norm_num) h1e_gt_half
          _ = 2 * ε := by ring
      have hset : {q : ℕ | mmnEta n ε * mmnCenteredIdle n ε q < -x} =
          {q : ℕ | x < -(mmnEta n ε * mmnCenteredIdle n ε q)} := by
        ext q; simp only [Set.mem_ofPred_eq]; constructor <;> intro h <;> linarith
      have hfn : (fun q : ℕ ↦ Real.exp (x * -(mmnEta n ε * mmnCenteredIdle n ε q))) =
          fun q : ℕ ↦ Real.exp ((-s) * mmnCenteredIdle n ε q) :=
        funext fun q ↦ by dsimp only [s]; ring_nf
      have hs_taylor : Real.exp s - s - 1 ≤ (1 / 2) * s ^ 2 + Real.exp 1 * s ^ 3 := by
        have ht := exp_sub_sub_one_sub_half_sq_le_sixth_cube_mul_exp hs_pos.le
        have hcube_nn : 0 ≤ s ^ 3 := by positivity
        linarith [(by nlinarith [mul_nonneg hcube_nn (Real.exp_pos s).le] :
          (1 / 6) * s ^ 3 * Real.exp s ≤ s ^ 3 * Real.exp s).trans
          (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by linarith : s ≤ 1)) hcube_nn)]
      have hbs_sq : (n : ℝ) * (1 - ε) * s ^ 2 = x ^ 2 := by
        dsimp only [s]; rw [mul_pow, mmnEta_sq n hε.2.le]; field_simp [hn.ne', h1e.ne']
      have hmgf_bound : (n : ℝ) * (1 - ε) * (Real.exp (-(-s)) + (-s) - 1) ≤
          (1 / 2) * x ^ 2 + 2 * Real.exp 1 * ε * x ^ 2 := by
        rw [neg_neg, show Real.exp s + -s - 1 = Real.exp s - s - 1 by ring]
        refine (mul_le_mul_of_nonneg_left hs_taylor (mul_pos hn h1e).le).trans ?_
        rw [show (n : ℝ) * (1 - ε) * ((1 / 2) * s ^ 2 + Real.exp 1 * s ^ 3) =
          (1 / 2) * ((n : ℝ) * (1 - ε) * s ^ 2) + Real.exp 1 * s * ((n : ℝ) * (1 - ε) * s ^ 2) by
          ring, hbs_sq]
        exact add_le_add_right
          (mul_le_mul_of_nonneg_right (by nlinarith [Real.exp_pos 1]) (sq_nonneg x)) _
      have hmgf : ∫ q, Real.exp (x * -(mmnEta n ε * mmnCenteredIdle n ε q))
          ∂(mmnStationaryMeasure n lam mu) ≤
          Real.exp ((1 / 2) * x ^ 2 + 2 * Real.exp 1 * ε * x ^ 2) :=
        hfn ▸ (mmn_mgf_centeredIdle_le hmu hε hlam (-s)).trans (Real.exp_le_exp.mpr hmgf_bound)
      rw [hset]
      refine (measureReal_gt_le_of_mgf_le (mmnStationaryMeasure n lam mu) hx_pos
        (hfn ▸ integrable_exp_mul_mmnCenteredIdle n lam mu ε (-s)) hmgf).trans_eq ?_
      rw [← Real.exp_add]; congr 1; ring

private def mmnLowerIntConst : ℝ := Real.exp (2 + (8 / 3) * Real.exp 4)
private lemma mmnLowerIntConst_pos : 0 < mmnLowerIntConst := Real.exp_pos _
private def mmnIdleTailConst : ℝ := 1 + mmnLowerIntConst * (Real.sqrt (3 * Real.pi) / 2)

private lemma one_lt_mmnIdleTailConst : 1 < mmnIdleTailConst := by
  dsimp only [mmnIdleTailConst]
  linarith [mul_pos mmnLowerIntConst_pos (by positivity : 0 < Real.sqrt (3 * Real.pi) / 2)]

private lemma mmnG_integral_Iic_zero_ge_of_Ioc {n : ℕ} [NeZero n] {ε a₁ a₂ c : ℝ}
    (hε : ε ∈ Set.Ioo 0 1) (ha₁ : 0 < a₁) (ha : a₁ ≤ a₂)
    (hpt : ∀ t ∈ Set.Ioc a₁ a₂, c ≤ mmnG n ε (-t)) :
    (a₂ - a₁) * c ≤ ∫ t in Set.Iic (0 : ℝ), mmnG n ε t := by
  have hsub : Set.Ioc a₁ a₂ ⊆ Set.Ioi (0 : ℝ) := fun _ ht ↦ ha₁.trans ht.1
  rw [integral_Iic_zero_mmnG_eq_Ioi_neg, mul_comm, ← Real.volume_real_Ioc_of_le ha]
  exact (setIntegral_ge_of_const_le_real measurableSet_Ioc measure_Ioc_lt_top.ne hpt
    ((integrableOn_mmnG_neg_Ioi hε).mono_set hsub)).trans
    (setIntegral_mono_set (integrableOn_mmnG_neg_Ioi hε)
      (ae_of_all _ fun t ↦ (mmnG_pos n ε (-t)).le) hsub.eventuallySubset)

private lemma mmnG_integral_Iic_zero_ge_of_le_three_quarters {n : ℕ} [NeZero n] {ε : ℝ}
    (hε : ε ∈ Set.Ioc 0 (3 / 4)) :
    (1 / mmnLowerIntConst) * (1 / Real.sqrt ((n : ℝ) * (1 - ε))) *
        Real.exp (Real.sqrt ((n : ℝ) * ε ^ 2 / (1 - ε))) ≤
      ∫ t in Set.Iic (0 : ℝ), mmnG n ε t := by
  have hε_pos : 0 < ε := hε.1
  have hε_oo : ε ∈ Set.Ioo 0 1 := ⟨hε_pos, by linarith [hε.2]⟩
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (NeZero.pos n)
  set b : ℝ := (n : ℝ) * (1 - ε)
  have hb_ge : 1 / 4 ≤ b := by nlinarith [hε.2]
  have hb_pos : 0 < b := by positivity
  set σ : ℝ := Real.sqrt b
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hb_pos
  have hσ_ge_half : 1 / 2 ≤ σ := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
      Real.sqrt_le_sqrt (show (1 / 2 : ℝ) ^ 2 ≤ b by linarith)
  have ha_le : 1 / σ ≤ 2 / σ := div_le_div_of_nonneg_right (by norm_num) hσ_pos.le
  have h2σ_le_four : 2 / σ ≤ 4 := by rw [div_le_iff₀ hσ_pos]; linarith
  set ζ : ℝ := Real.sqrt ((n : ℝ) * ε ^ 2 / (1 - ε))
  obtain ⟨hζ_ratio, _, _⟩ := zeta_identities (n := n) hε_oo
  refine (le_of_eq (show (1 / mmnLowerIntConst) * (1 / σ) * Real.exp ζ =
      (2 / σ - 1 / σ) * ((1 / mmnLowerIntConst) * Real.exp ζ) by ring)).trans
    (mmnG_integral_Iic_zero_ge_of_Ioc hε_oo (div_pos zero_lt_one hσ_pos) ha_le fun t ht ↦ ?_)
  have ht_pos : 0 ≤ t := (div_pos zero_lt_one hσ_pos).le.trans ht.1.le
  have ht_le_four : t ≤ 4 := ht.2.trans h2σ_le_four
  have h1 : (1 / 6) * t * Real.exp t ≤ (2 / 3) * Real.exp 4 := by
    calc (1 / 6) * t * Real.exp t ≤ (1 / 6) * 4 * Real.exp t :=
          mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos t).le
      _ ≤ (2 / 3) * Real.exp 4 := by linarith [Real.exp_le_exp.mpr ht_le_four]
  have hexp_rem : Real.exp t - t - 1 ≤ (1 / 2 + (2 / 3) * Real.exp 4) * t ^ 2 := by
    have hcube : (1 / 6) * t ^ 3 * Real.exp t ≤ (2 / 3) * Real.exp 4 * t ^ 2 := by
      rw [show (1 / 6 : ℝ) * t ^ 3 * Real.exp t = ((1 / 6) * t * Real.exp t) * t ^ 2 by ring]
      exact mul_le_mul_of_nonneg_right h1 (sq_nonneg t)
    linarith [exp_sub_sub_one_sub_half_sq_le_sixth_cube_mul_exp ht_pos]
  have hbt2 : b * t ^ 2 ≤ 4 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht_pos ht.2 2) hb_pos.le).trans_eq
      (by rw [div_pow, Real.sq_sqrt hb_pos.le]; field_simp [hb_pos.ne']; ring)
  have hb_rem : b * (Real.exp t - t - 1) ≤ 2 + (8 / 3) * Real.exp 4 :=
    (mul_le_mul_of_nonneg_left hexp_rem hb_pos.le).trans <| by
      rw [show b * ((1 / 2 + (2 / 3) * Real.exp 4) * t ^ 2) =
        (1 / 2 + (2 / 3) * Real.exp 4) * (b * t ^ 2) by ring]
      exact (mul_le_mul_of_nonneg_left hbt2 (by positivity)).trans_eq (by ring)
  have hlin : ζ ≤ (n : ℝ) * ε * t := by
    have hζ1 : ζ = (n : ℝ) * ε * (1 / σ) := by dsimp only [ζ, σ, b]; rw [← hζ_ratio]; ring
    exact hζ1 ▸ mul_le_mul_of_nonneg_left ht.1.le (by positivity)
  rw [mmnLowerIntConst, one_div, ← Real.exp_neg, ← Real.exp_add, mmnG_def, neg_neg]
  exact Real.exp_le_exp.mpr (by dsimp only [b] at hb_rem; linarith)

private lemma mmnG_integral_Ioc_le {n : ℕ} [NeZero n] {ε t₀ : ℝ} (hε : ε ∈ Set.Ioo 0 1)
    (ht₀_le : t₀ ≤ 1) :
    (∫ t in Set.Ioc 0 t₀, mmnG n ε t) ≤
      Real.sqrt (3 * Real.pi) / (2 * Real.sqrt ((n : ℝ) * (1 - ε))) := by
  have hε_pos : 0 < ε := hε.1
  set b : ℝ := (n : ℝ) * (1 - ε)
  have hb_pos : 0 < b := mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) (sub_pos.mpr hε.2)
  have hb3_pos : 0 < (2 / 3) * b := by positivity
  have hdom_int := (integrable_exp_linear_sub_half_sq hb3_pos 0).integrableOn (s := Set.Ioi 0)
  have hpt : ∀ t ∈ Set.Ioc (0 : ℝ) t₀,
      mmnG n ε t ≤ Real.exp (0 * t - (1 / 2) * ((2 / 3) * b) * t ^ 2) := fun t ht ↦ by
    have ht_nn : 0 ≤ t := ht.1.le
    rw [mmnG_def]; refine Real.exp_le_exp.mpr ?_
    have hrem := neg_sixth_cube_le_exp_neg_add_sub_one_sub_half_sq ht_nn
    have hcube_le_sq : t ^ 3 ≤ t ^ 2 := by
      simpa [show t ^ 3 = t * t ^ 2 by ring] using
        mul_le_mul_of_nonneg_right (ht.2.trans ht₀_le) (sq_nonneg t)
    have hb_third := mul_le_mul_of_nonneg_left
      (show (1 / 3) * t ^ 2 ≤ Real.exp (-t) + t - 1 by linarith) hb_pos.le
    have hlin_nn : 0 ≤ (n : ℝ) * ε * t := by positivity
    dsimp only [b] at hb_third ⊢; linarith
  refine (setIntegral_mono_on ((integrableOn_mmnG_Iic hε t₀).mono_set Set.Ioc_subset_Iic_self)
    (hdom_int.mono_set Set.Ioc_subset_Ioi_self) measurableSet_Ioc hpt).trans
    ((setIntegral_mono_set hdom_int (ae_of_all _ fun _ ↦ (Real.exp_pos _).le)
      Set.Ioc_subset_Ioi_self.eventuallySubset).trans_eq ?_)
  rw [integral_Ioi_exp_linear_sub_half_sq hb3_pos 0]
  simp only [sq, zero_mul, zero_div, Real.exp_zero, mul_one, cdf_gaussianReal_self 0 one_ne_zero]
  rw [show 2 * Real.pi / ((2 / 3) * b) = (3 * Real.pi) / b by field_simp [hb_pos.ne'],
    Real.sqrt_div (by positivity : 0 ≤ 3 * Real.pi)]; ring

private lemma mmn_cond_centeredIdle_upper_tail_explicit {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioc 0 (1 / 2)) (hlam : lam = (n : ℝ) * mu * (1 - ε))
    {x : ℝ} (hx : 0 ≤ x) :
    ((mmnStationaryMeasure n lam mu)[|{q : ℕ | 0 < mmnIdle n q}]).real
      {q : ℕ | x < mmnEta n ε * mmnCenteredIdle n ε q} ≤
      mmnIdleTailConst * Real.exp (-(1 / 2) * x ^ 2) := by
  have hε_oo : ε ∈ Set.Ioo 0 1 := ⟨hε.1, by linarith [hε.2]⟩
  set μc := (mmnStationaryMeasure n lam mu)[|{q : ℕ | 0 < mmnIdle n q}]
  have : IsProbabilityMeasure μc :=
    cond_isProbabilityMeasure (mmn_measure_idle_ne_zero hmu hε_oo hlam)
  have hC_pos : 0 < mmnIdleTailConst := zero_lt_one.trans one_lt_mmnIdleTailConst
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · simpa using (measureReal_le_one (μ := μc)).trans one_lt_mmnIdleTailConst.le
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have h1e : 0 < 1 - ε := sub_pos.mpr hε_oo.2
  set b : ℝ := (n : ℝ) * (1 - ε)
  have hb_pos : 0 < b := mul_pos hn h1e
  have hσ_pos : 0 < Real.sqrt b := Real.sqrt_pos.mpr hb_pos
  have hupp_q (q : ℕ) : mmnEta n ε * mmnCenteredIdle n ε q ≤ Real.sqrt b := by
    refine (mul_le_mul_of_nonneg_left (mmnCenteredIdle_le n ε q) (mmnEta_nonneg n ε)).trans ?_
    rw [mmnEta_def, one_div_mul_eq_div, div_le_iff₀ hσ_pos]
    dsimp only [b] at hσ_pos ⊢; nlinarith [Real.mul_self_sqrt hb_pos.le]
  by_cases hx_cut : Real.sqrt b ≤ x
  · have hempty : {q : ℕ | x < mmnEta n ε * mmnCenteredIdle n ε q} = ∅ := by
      ext q; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (hupp_q q).trans hx_cut
    rw [hempty, measureReal_empty]; positivity
  · push Not at hx_cut
    set t₀ : ℝ := x * mmnEta n ε
    have ht₀_pos : 0 < t₀ := mul_pos hx_pos (mmnEta_pos n hε_oo.2)
    have ht₀_le : t₀ ≤ 1 := by
      dsimp only [t₀]; rw [mmnEta_def, mul_one_div, div_le_one hσ_pos]; exact hx_cut.le
    have hfn : (fun q : ℕ ↦ Real.exp (x * (mmnEta n ε * mmnCenteredIdle n ε q))) =
        fun q : ℕ ↦ Real.exp (-(n : ℝ) * ε * t₀) * Real.exp (t₀ * (mmnIdle n q : ℝ)) :=
      funext fun q ↦ by rw [← Real.exp_add, mmnCenteredIdle_def]; dsimp only [t₀]; congr 1; ring
    have hint : Integrable (fun q : ℕ ↦ Real.exp (x * (mmnEta n ε * mmnCenteredIdle n ε q))) μc :=
      Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (Real.exp (x * Real.sqrt b))
        (ae_of_all _ fun q ↦ by
          rw [Real.norm_of_nonneg (Real.exp_pos _).le]
          exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (hupp_q q) hx_pos.le))
    set I₀ : ℝ := ∫ t in Set.Iic (0 : ℝ), mmnG n ε t
    have hI₀_pos : 0 < I₀ := mmnG_integral_Iic_pos hε_oo 0
    have hsplit : (∫ t in Set.Iic t₀, mmnG n ε t) = I₀ + ∫ t in Set.Ioc 0 t₀, mmnG n ε t := by
      rw [← Set.Iic_union_Ioc_eq_Iic ht₀_pos.le,
        setIntegral_union (Set.Iic_disjoint_Ioc le_rfl) measurableSet_Ioc
          (integrableOn_mmnG_Iic hε_oo 0)
          ((integrableOn_mmnG_Iic hε_oo t₀).mono_set Set.Ioc_subset_Iic_self)]
    have hI₀_lo : (1 / mmnLowerIntConst) * (1 / Real.sqrt b) ≤ I₀ :=
      (le_mul_of_one_le_right (mul_nonneg (one_div_pos.mpr mmnLowerIntConst_pos).le
        (by positivity)) (Real.one_le_exp (Real.sqrt_nonneg _))).trans
        (mmnG_integral_Iic_zero_ge_of_le_three_quarters (n := n) ⟨hε.1, by linarith [hε.2]⟩)
    have hratio : (∫ t in Set.Ioc 0 t₀, mmnG n ε t) / I₀ ≤
        mmnLowerIntConst * (Real.sqrt (3 * Real.pi) / 2) :=
      (div_le_div₀ (by positivity) (mmnG_integral_Ioc_le hε_oo ht₀_le)
        (mul_pos (one_div_pos.mpr mmnLowerIntConst_pos) (by positivity)) hI₀_lo).trans_eq
        (by dsimp only [b] at hσ_pos ⊢; field_simp [mmnLowerIntConst_pos.ne', hσ_pos.ne'])
    have hexp_part : Real.exp (-(n : ℝ) * ε * t₀) * (mmnG n ε t₀)⁻¹ ≤
        Real.exp ((1 / 2) * x ^ 2) := by
      rw [mmnG_def, ← Real.exp_neg, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      have h2 : b * ((1 / 2) * t₀ ^ 2) = (1 / 2) * x ^ 2 := by
        dsimp only [t₀, b]; rw [mul_pow, mmnEta_sq n hε_oo.2.le]; field_simp [hn.ne', h1e.ne']
      rw [show -(n : ℝ) * ε * t₀ + -(-(n : ℝ) * ε * t₀ - b * (Real.exp (-t₀) + t₀ - 1)) =
        b * (Real.exp (-t₀) + t₀ - 1) by ring]
      exact (mul_le_mul_of_nonneg_left (exp_neg_add_sub_one_le_half_sq ht₀_pos.le)
        hb_pos.le).trans_eq h2
    have hI_part : I₀⁻¹ * (I₀ + ∫ t in Set.Ioc 0 t₀, mmnG n ε t) ≤ mmnIdleTailConst := by
      rw [mul_add, inv_mul_cancel₀ hI₀_pos.ne', inv_mul_eq_div]
      dsimp only [mmnIdleTailConst]; linarith
    have hmgf : ∫ q, Real.exp (x * (mmnEta n ε * mmnCenteredIdle n ε q)) ∂μc ≤
        mmnIdleTailConst * Real.exp ((1 / 2) * x ^ 2) := by
      rw [hfn, integral_const_mul, mmn_cond_mgf_idle hmu hε_oo hlam t₀, hsplit,
        show Real.exp (-(n : ℝ) * ε * t₀) *
          ((mmnG n ε t₀)⁻¹ * I₀⁻¹ * (I₀ + ∫ t in Set.Ioc 0 t₀, mmnG n ε t)) =
          (Real.exp (-(n : ℝ) * ε * t₀) * (mmnG n ε t₀)⁻¹) *
            (I₀⁻¹ * (I₀ + ∫ t in Set.Ioc 0 t₀, mmnG n ε t)) by ring, mul_comm mmnIdleTailConst]
      exact mul_le_mul hexp_part hI_part (mul_nonneg (inv_nonneg.mpr hI₀_pos.le) (add_nonneg
        hI₀_pos.le (setIntegral_nonneg measurableSet_Ioc fun t _ ↦ (mmnG_pos n ε t).le)))
        (Real.exp_pos _).le
    refine (measureReal_gt_le_of_mgf_le μc hx_pos hint hmgf).trans_eq ?_
    rw [mul_left_comm, ← Real.exp_add]; congr 2; ring

/-- Uniform conditional Gaussian upper tail bound for the scaled centered idle-server count given
`{r_n > 0}`: there exists a universal constant `C_idle > 0` such that for all `n ≥ 1`, `0 < mu`,
`ε ∈ (0, 1 / 2]`, `lam = n * mu * (1 - ε)`, and `x ≥ 0`,
`ℙ(η_n \tilde r_n > x | r_n > 0) ≤ C_idle * exp (-(1 / 2) * x ^ 2)`. -/
theorem mmn_cond_centeredIdle_upper_tail :
    ∃ C_idle : ℝ, 0 < C_idle ∧ ∀ {n : ℕ} [NeZero n] {lam mu ε x : ℝ},
      0 < mu → ε ∈ Set.Ioc 0 (1 / 2) → lam = (n : ℝ) * mu * (1 - ε) → 0 ≤ x →
      ((mmnStationaryMeasure n lam mu)[|{q : ℕ | 0 < mmnIdle n q}]).real
        {q : ℕ | x < mmnEta n ε * mmnCenteredIdle n ε q} ≤ C_idle * Real.exp (-(1 / 2) * x ^ 2) :=
  ⟨mmnIdleTailConst, zero_lt_one.trans one_lt_mmnIdleTailConst,
    fun hmu hε hlam hx ↦ mmn_cond_centeredIdle_upper_tail_explicit hmu hε hlam hx⟩

private lemma mmn_centeredIdle_gt_eq_prob_idle_mul_cond {n : ℕ} [NeZero n] (lam mu : ℝ)
    {ε x : ℝ} (hε : 0 < ε) (hx : 0 ≤ x) :
    (mmnStationaryMeasure n lam mu).real {q : ℕ | x < mmnEta n ε * mmnCenteredIdle n ε q} =
      (mmnStationaryMeasure n lam mu).real {q : ℕ | 0 < mmnIdle n q} *
        ((mmnStationaryMeasure n lam mu)[|{q : ℕ | 0 < mmnIdle n q}]).real
          {q : ℕ | x < mmnEta n ε * mmnCenteredIdle n ε q} := by
  set ν := mmnStationaryMeasure n lam mu
  set s : Set ℕ := {q : ℕ | 0 < mmnIdle n q}
  set A : Set ℕ := {q : ℕ | x < mmnEta n ε * mmnCenteredIdle n ε q}
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hsub : A ⊆ s := fun q (hq : x < mmnEta n ε * mmnCenteredIdle n ε q) ↦ by
    simp only [Set.mem_ofPred_eq, mmnIdle_pos_iff, s]; by_contra hge
    rw [mmnCenteredIdle_of_le (Nat.le_of_not_lt hge)] at hq
    linarith [mul_nonpos_of_nonneg_of_nonpos (mmnEta_nonneg n ε)
      (by nlinarith : -(n : ℝ) * ε ≤ 0)]
  by_cases hs0 : ν s = 0
  · rw [measureReal_def, measure_mono_null hsub hs0, ENNReal.toReal_zero,
      measureReal_def, hs0, ENNReal.toReal_zero, zero_mul]
  · have hs_ne : ν.real s ≠ 0 := (ENNReal.toReal_pos hs0 (measure_ne_top ν s)).ne'
    have hcond : (ν[|s]).real A = (ν.real s)⁻¹ * ν.real A := by
      rw [measureReal_def, cond_apply MeasurableSet.of_discrete, Set.inter_eq_right.mpr hsub,
        ENNReal.toReal_mul, ENNReal.toReal_inv, ← measureReal_def, ← measureReal_def]
    rw [hcond, mul_inv_cancel_left₀ hs_ne]

/-! ### 4. Super-Halfin–Whitt Regime (`α > 1 / 2`) -/

private lemma superHW_eps_bounds {n : ℕ} [NeZero n] {c α : ℝ}
    (hc : 0 < c) (hα : 1 / 2 < α) (hn : 4 * c ^ 2 < (n : ℝ) ^ (2 * α - 1)) :
    (c * (n : ℝ) ^ (-α)) ∈ Set.Ioo 0 (1 / 2) ∧
      Real.sqrt ((n : ℝ) * (c * (n : ℝ) ^ (-α)) ^ 2 / (1 - c * (n : ℝ) ^ (-α))) ≤ 1 ∧
      Real.sqrt ((n : ℝ) * (c * (n : ℝ) ^ (-α)) ^ 2 / (1 - c * (n : ℝ) ^ (-α))) ≤
        2 * c * (n : ℝ) ^ (-α + 1 / 2) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (NeZero.pos n)
  set ε : ℝ := c * (n : ℝ) ^ (-α)
  have hε_pos : 0 < ε := mul_pos hc (Real.rpow_pos_of_pos hn_pos (-α))
  have hε_lt_half : ε < 1 / 2 := by
    rcases lt_or_ge c (1 / 2) with hc_lt | hc_ge
    · exact (mul_le_of_le_one_right hc.le
        (Real.rpow_le_one_of_one_le_of_nonpos hn_ge_one (by linarith))).trans_lt hc_lt
    · have hn2α : 4 * c ^ 2 < ((n : ℝ) ^ α) ^ 2 := by
        have h1 := hn.trans_le
          (Real.rpow_le_rpow_of_exponent_le hn_ge_one (by linarith : 2 * α - 1 ≤ 2 * α))
        rwa [mul_comm 2 α, Real.rpow_mul hn_pos.le, Real.rpow_two] at h1
      dsimp only [ε]
      rw [Real.rpow_neg hn_pos.le, ← div_eq_mul_inv, div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos α)]
      nlinarith [Real.rpow_pos_of_pos hn_pos α]
  have h1e_gt_half : 1 / 2 < 1 - ε := by linarith
  have hn_eps_sq : (n : ℝ) * ε ^ 2 = c ^ 2 * (n : ℝ) ^ (1 - 2 * α) := by
    dsimp only [ε]; rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-α)) 2, ← Real.rpow_mul hn_pos.le]
    calc (n : ℝ) * (c ^ 2 * (n : ℝ) ^ (-α * (2 : ℕ)))
        = c ^ 2 * ((n : ℝ) ^ (1 : ℝ) * (n : ℝ) ^ (-2 * α)) := by
          rw [Real.rpow_one]; push_cast; ring_nf
      _ = c ^ 2 * (n : ℝ) ^ (1 - 2 * α) := by rw [← Real.rpow_add hn_pos]; congr 2; ring
  have hn_eps_sq_lt : (n : ℝ) * ε ^ 2 < 1 / 4 := by
    rw [hn_eps_sq, show (1 : ℝ) - 2 * α = -(2 * α - 1) by ring, Real.rpow_neg hn_pos.le,
      ← div_eq_mul_inv, div_lt_iff₀ (Real.rpow_pos_of_pos hn_pos (2 * α - 1))]; linarith
  refine ⟨⟨hε_pos, hε_lt_half⟩,
    Real.sqrt_le_one.mpr ((div_le_one (by linarith)).mpr (by linarith)), ?_⟩
  rw [← Real.sqrt_sq (mul_nonneg (by positivity) (Real.rpow_nonneg hn_pos.le _))]
  refine Real.sqrt_le_sqrt ?_
  have hdiv_le : (n : ℝ) * ε ^ 2 / (1 - ε) ≤ 2 * (c ^ 2 * (n : ℝ) ^ (1 - 2 * α)) := by
    rw [← hn_eps_sq]
    linarith [div_le_div_of_nonneg_left (by positivity : 0 ≤ (n : ℝ) * ε ^ 2)
      (by norm_num : (0 : ℝ) < 1 / 2) h1e_gt_half.le]
  have hsq_rhs : (2 * c * (n : ℝ) ^ (-α + 1 / 2)) ^ 2 = 4 * c ^ 2 * (n : ℝ) ^ (1 - 2 * α) := by
    rw [mul_pow, mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-α + 1 / 2)) 2,
      ← Real.rpow_mul hn_pos.le]; push_cast; ring_nf
  rw [hsq_rhs]
  nlinarith [mul_nonneg (sq_nonneg c) (Real.rpow_nonneg hn_pos.le (1 - 2 * α))]

/-- Super-Halfin–Whitt upper bound on the steady-state probability of having at least one idle
server: for `n ≥ 1`, `0 < mu`, `0 < c`, `1 / 2 < α`, `4 * c ^ 2 < n ^ (2 * α - 1)`, and
`lam = n * mu * (1 - c * n ^ (-α))`,
`ℙ(r_n > 0) ≤ 4 * exp 1 * π * c * n ^ (-α + 1 / 2)`. -/
theorem mmn_idle_prob_le_superHW {n : ℕ} [NeZero n] {lam mu c α : ℝ}
    (hmu : 0 < mu) (hc : 0 < c) (hα : 1 / 2 < α) (hn : 4 * c ^ 2 < (n : ℝ) ^ (2 * α - 1))
    (hlam : lam = (n : ℝ) * mu * (1 - c * (n : ℝ) ^ (-α))) :
    (mmnStationaryMeasure n lam mu).real {q : ℕ | 0 < mmnIdle n q} ≤
      4 * Real.exp 1 * Real.pi * c * (n : ℝ) ^ (-α + 1 / 2) := by
  set ε : ℝ := c * (n : ℝ) ^ (-α)
  obtain ⟨hε_half, hζ_le_one, hζ_le_rate⟩ := superHW_eps_bounds (n := n) hc hα hn
  have hε_oo : ε ∈ Set.Ioo 0 1 := ⟨hε_half.1, by linarith [hε_half.2]⟩
  set ζ : ℝ := Real.sqrt ((n : ℝ) * ε ^ 2 / (1 - ε))
  set I : ℝ := (n : ℝ) * ε * ∫ t in Set.Iic (0 : ℝ), mmnG n ε t
  have hI_pos : 0 < I :=
    mul_pos (mul_pos (Nat.cast_pos.mpr (NeZero.pos n)) hε_oo.1) (mmnG_integral_Iic_pos hε_oo 0)
  have hprob_le_I : (mmnStationaryMeasure n lam mu).real {q : ℕ | 0 < mmnIdle n q} ≤ I := by
    rw [mmn_prob_idle_eq_div hmu hε_oo hlam]; exact div_le_self hI_pos.le (by linarith)
  have hsqrt_le : Real.sqrt (2 * Real.pi) ≤ 2 * Real.pi := by
    have h2pi : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
    exact (Real.sqrt_le_sqrt (by nlinarith : 2 * Real.pi ≤ (2 * Real.pi) ^ 2)).trans_eq
      (Real.sqrt_sq (by positivity))
  have hexp_le : Real.exp ((1 / 2) * ζ ^ 2) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (by nlinarith [Real.sqrt_nonneg ((n : ℝ) * ε ^ 2 / (1 - ε))])
  refine hprob_le_I.trans ((mmn_mul_integral_Iic_zero_mmnG_le (n := n) hε_oo).trans ?_)
  refine (mul_le_of_le_one_right (by positivity) (cdf_le_one _ _)).trans ?_
  exact (mul_le_mul (mul_le_mul hsqrt_le hζ_le_rate (Real.sqrt_nonneg _) (by positivity))
    hexp_le (Real.exp_pos _).le (by positivity)).trans_eq (by ring)

/-- In the Super-Halfin–Whitt regime (`0 < c`, `1 / 2 < α`), the steady-state probability of having
at least one idle server converges to `0` as `n → ∞`. -/
theorem mmn_idle_prob_tendsto_zero_superHW {mu c α : ℝ}
    (hmu : 0 < mu) (hc : 0 < c) (hα : 1 / 2 < α) :
    Tendsto (fun n : ℕ ↦ (mmnStationaryMeasure n ((n : ℝ) * mu * (1 - c * (n : ℝ) ^ (-α))) mu).real
      {q : ℕ | 0 < mmnIdle n q}) atTop (𝓝 0) := by
  have hev_n : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 4 * c ^ 2 < (n : ℝ) ^ (2 * α - 1) :=
    (eventually_ge_atTop 1).and (((tendsto_rpow_atTop (by linarith : 0 < 2 * α - 1)).comp
      tendsto_natCast_atTop_atTop).eventually_gt_atTop (4 * c ^ 2))
  have hrpow_zero : Tendsto (fun n : ℕ ↦
      4 * Real.exp 1 * Real.pi * c * (n : ℝ) ^ (-α + 1 / 2)) atTop (𝓝 0) := by
    have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(α - 1 / 2))) atTop (𝓝 0) :=
      (tendsto_rpow_neg_atTop (by linarith : 0 < α - 1 / 2)).comp tendsto_natCast_atTop_atTop
    simpa only [mul_zero] using ((h0.const_mul (4 * Real.exp 1 * Real.pi * c)).congr fun n ↦ by
      congr 2; ring)
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (hev_n.mono fun n ⟨hn1, hn_cut⟩ ↦ ?_) hrpow_zero
  have : NeZero n := ⟨by omega⟩
  exact mmn_idle_prob_le_superHW hmu hc hα hn_cut rfl

private lemma mmn_centeredIdle_tail_superHW_explicit {n : ℕ} [NeZero n] {lam mu c α x : ℝ}
    (hmu : 0 < mu) (hc : 0 < c) (hα : 1 / 2 < α) (hn : 4 * c ^ 2 < (n : ℝ) ^ (2 * α - 1))
    (hlam : lam = (n : ℝ) * mu * (1 - c * (n : ℝ) ^ (-α))) (hx : 0 ≤ x) :
    (mmnStationaryMeasure n lam mu).real
      {q : ℕ | x < mmnEta n (c * (n : ℝ) ^ (-α)) * mmnCenteredIdle n (c * (n : ℝ) ^ (-α)) q} ≤
      ((4 * Real.exp 1 * Real.pi * mmnIdleTailConst) * c / (n : ℝ) ^ (α - 1 / 2)) *
        Real.exp (-(1 / 2) * x ^ 2) := by
  obtain ⟨hε_half, _, _⟩ := superHW_eps_bounds (n := n) hc hα hn
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hC_pos : 0 < mmnIdleTailConst := zero_lt_one.trans one_lt_mmnIdleTailConst
  rw [mmn_centeredIdle_gt_eq_prob_idle_mul_cond lam mu hε_half.1 hx]
  refine (mul_le_mul (mmn_idle_prob_le_superHW hmu hc hα hn hlam)
    (mmn_cond_centeredIdle_upper_tail_explicit hmu ⟨hε_half.1, hε_half.2.le⟩ hlam hx)
    measureReal_nonneg (by positivity)).trans_eq ?_
  rw [show -α + 1 / 2 = -(α - 1 / 2) by ring, Real.rpow_neg hn_pos.le]; ring

/-- Super-Halfin–Whitt Gaussian upper tail bound for the scaled centered idle-server count: there
exists a positive constant `κ₁` (independent of `n`, `mu`, `c`, `α`, and `x`) such that whenever
`n ≥ 1`, `0 < mu`, `0 < c`, `1 / 2 < α`, `4 * c ^ 2 < n ^ (2 * α - 1)`,
`lam = n * mu * (1 - c * n ^ (-α))`, and `0 ≤ x`,
`ℙ(η_n \tilde r_n > x) ≤ (κ₁ * c / n ^ (α - 1 / 2)) * exp (-(1 / 2) * x ^ 2)`. -/
theorem mmn_centeredIdle_tail_superHW :
    ∃ κ₁ : ℝ, 0 < κ₁ ∧ ∀ {n : ℕ} [NeZero n] {lam mu c α x : ℝ},
      0 < mu → 0 < c → 1 / 2 < α → 4 * c ^ 2 < (n : ℝ) ^ (2 * α - 1) →
      lam = (n : ℝ) * mu * (1 - c * (n : ℝ) ^ (-α)) → 0 ≤ x →
      (mmnStationaryMeasure n lam mu).real
        {q : ℕ | x < mmnEta n (c * (n : ℝ) ^ (-α)) * mmnCenteredIdle n (c * (n : ℝ) ^ (-α)) q} ≤
        (κ₁ * c / (n : ℝ) ^ (α - 1 / 2)) * Real.exp (-(1 / 2) * x ^ 2) :=
  ⟨4 * Real.exp 1 * Real.pi * mmnIdleTailConst,
    mul_pos (by positivity) (zero_lt_one.trans one_lt_mmnIdleTailConst),
    fun hmu hc hα hn hlam hx ↦ mmn_centeredIdle_tail_superHW_explicit hmu hc hα hn hlam hx⟩

/-- Complete Super-Halfin–Whitt characterization of idle servers (`α > 1 / 2`), combining the
pre-limit idle-server probability bound, the heavy-traffic limit `ℙ(r_n > 0) → 0`, and the
`O(n ^ (-(α - 1 / 2)))` Gaussian upper tail bound. -/
theorem mmn_idleservers_superHW :
    ∃ κ₁ : ℝ, 0 < κ₁ ∧
      (∀ {n : ℕ} [NeZero n] {lam mu c α : ℝ},
        0 < mu → 0 < c → 1 / 2 < α → 4 * c ^ 2 < (n : ℝ) ^ (2 * α - 1) →
        lam = (n : ℝ) * mu * (1 - c * (n : ℝ) ^ (-α)) →
        (mmnStationaryMeasure n lam mu).real {q : ℕ | 0 < mmnIdle n q} ≤
          4 * Real.exp 1 * Real.pi * c * (n : ℝ) ^ (-α + 1 / 2)) ∧
      (∀ {mu c α : ℝ}, 0 < mu → 0 < c → 1 / 2 < α →
        Tendsto (fun n : ℕ ↦
          (mmnStationaryMeasure n ((n : ℝ) * mu * (1 - c * (n : ℝ) ^ (-α))) mu).real
            {q : ℕ | 0 < mmnIdle n q}) atTop (𝓝 0)) ∧
      (∀ {n : ℕ} [NeZero n] {lam mu c α x : ℝ},
        0 < mu → 0 < c → 1 / 2 < α → 4 * c ^ 2 < (n : ℝ) ^ (2 * α - 1) →
        lam = (n : ℝ) * mu * (1 - c * (n : ℝ) ^ (-α)) → 0 ≤ x →
        (mmnStationaryMeasure n lam mu).real
          {q : ℕ | x < mmnEta n (c * (n : ℝ) ^ (-α)) * mmnCenteredIdle n (c * (n : ℝ) ^ (-α)) q} ≤
          (κ₁ * c / (n : ℝ) ^ (α - 1 / 2)) * Real.exp (-(1 / 2) * x ^ 2)) :=
  ⟨4 * Real.exp 1 * Real.pi * mmnIdleTailConst,
    mul_pos (by positivity) (zero_lt_one.trans one_lt_mmnIdleTailConst),
    fun hmu hc hα hn hlam ↦ mmn_idle_prob_le_superHW hmu hc hα hn hlam,
    fun hmu hc hα ↦ mmn_idle_prob_tendsto_zero_superHW hmu hc hα,
    fun hmu hc hα hn hlam hx ↦ mmn_centeredIdle_tail_superHW_explicit hmu hc hα hn hlam hx⟩

/-! ### 5. Halfin–Whitt Regime (`α = 1 / 2`) -/

private lemma hw_eps_bounds {n : ℕ} [NeZero n] {c : ℝ} (hc : 0 < c) (hn : 4 * c ^ 2 < (n : ℝ)) :
    c * (n : ℝ) ^ (-(1 / 2 : ℝ)) = c / Real.sqrt (n : ℝ) ∧
      (c * (n : ℝ) ^ (-(1 / 2 : ℝ))) ∈ Set.Ioo 0 (1 / 2) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have heq : c * (n : ℝ) ^ (-(1 / 2 : ℝ)) = c / Real.sqrt (n : ℝ) := by
    rw [Real.rpow_neg hn_pos.le, ← Real.sqrt_eq_rpow, div_eq_mul_inv]
  have h2c : 2 * c < Real.sqrt (n : ℝ) := by
    have hsq : (2 * c) ^ 2 < (Real.sqrt (n : ℝ)) ^ 2 := by rw [Real.sq_sqrt hn_pos.le]; linarith
    nlinarith [Real.sqrt_pos.mpr hn_pos]
  refine ⟨heq, by rw [heq]; positivity, ?_⟩
  rw [heq, div_lt_iff₀ (Real.sqrt_pos.mpr hn_pos)]; linarith

private lemma mmn_mul_integral_Iic_zero_mmnG_ge_HW {n : ℕ} [NeZero n] {c : ℝ}
    (hc : 0 < c) (hn : 4 * c ^ 2 < (n : ℝ)) :
    let ε := c * (n : ℝ) ^ (-(1 / 2 : ℝ))
    let ζ := Real.sqrt ((n : ℝ) * ε ^ 2 / (1 - ε))
    Real.sqrt (2 * Real.pi) * ζ * Real.exp ((1 / 2) * ζ ^ 2) * cdf (gaussianReal 0 1) ζ -
        (6 * Real.sqrt (2 * Real.pi) * Real.exp ((3 + 2 * c) ^ 2 / 2)) * (ε / (1 - ε)) ≤
      (n : ℝ) * ε * ∫ t in Set.Iic (0 : ℝ), mmnG n ε t := by
  intro ε ζ
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (NeZero.pos n)
  obtain ⟨hε_eq_div, hε_pos, hε_lt_half⟩ := hw_eps_bounds (n := n) hc hn
  have hε_oo : ε ∈ Set.Ioo 0 1 := ⟨hε_pos, by linarith⟩
  have hρ_gt_half : 1 / 2 < 1 - ε := by linarith
  set b : ℝ := (n : ℝ) * (1 - ε)
  have hb_gt_half : 1 / 2 < b := by nlinarith
  have hb_pos : 0 < b := by positivity
  set σ : ℝ := Real.sqrt b
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hb_pos
  have hσ_gt_half : 1 / 2 < σ := by
    simpa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)] using
      Real.sqrt_lt_sqrt (by norm_num) (show (1 / 2 : ℝ) ^ 2 < b by linarith)
  have hinv_σ : 1 / σ ≤ 2 := by rw [div_le_iff₀ hσ_pos]; linarith
  obtain ⟨hζ_ratio, hζ_exp, hζ_pref⟩ := zeta_identities (n := n) hε_oo
  have hζ_le_2c : ζ ≤ 2 * c := by
    dsimp only [ζ]
    have hn_eps2 : (n : ℝ) * ε ^ 2 = c ^ 2 := by
      dsimp only [ε]; rw [hε_eq_div, div_pow, Real.sq_sqrt hn_pos.le]; field_simp [hn_pos.ne']
    rw [hn_eps2, ← Real.sqrt_sq (by positivity : 0 ≤ 2 * c)]
    refine Real.sqrt_le_sqrt ?_
    have h := div_le_div_of_nonneg_left (sq_nonneg c) (by norm_num : (0 : ℝ) < 1 / 2) hρ_gt_half.le
    nlinarith [sq_nonneg c]
  set a : ℝ := σ + 1 + (n : ℝ) * ε
  have ha_pos : 0 < a := by positivity
  have ha_div_σ : a / σ ≤ 3 + 2 * c := by
    have hsplit : a / σ = 1 + 1 / σ + ((n : ℝ) * ε) / σ := by
      dsimp only [a]; field_simp [hσ_pos.ne']
    rw [hsplit, hζ_ratio]; linarith
  have hgauss_int : (∫ t in Set.Ioi (0 : ℝ), Real.exp ((n : ℝ) * ε * t - (1 / 2) * b * t ^ 2)) =
      Real.sqrt (2 * Real.pi / b) * Real.exp ((1 / 2) * ζ ^ 2) * cdf (gaussianReal 0 1) ζ := by
    rw [integral_Ioi_exp_linear_sub_half_sq hb_pos ((n : ℝ) * ε), hζ_ratio, hζ_exp]
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      Real.exp ((n : ℝ) * ε * t - (1 / 2) * b * t ^ 2) - mmnG n ε (-t) ≤
        (6 * b / σ ^ 3) * Real.exp (a * t - (1 / 2) * b * t ^ 2) := fun t (ht : 0 < t) ↦ by
    have hrem_le : Real.exp t - t - 1 - (1 / 2) * t ^ 2 ≤ t ^ 3 * Real.exp t := by
      linarith [exp_sub_sub_one_sub_half_sq_le_sixth_cube_mul_exp ht.le,
        (by positivity : 0 ≤ t ^ 3 * Real.exp t)]
    have h1_sub_exp : 1 - Real.exp (-b * (Real.exp t - t - 1 - (1 / 2) * t ^ 2)) ≤
        b * (t ^ 3 * Real.exp t) := by
      linarith [Real.add_one_le_exp (-b * (Real.exp t - t - 1 - (1 / 2) * t ^ 2)),
        mul_le_mul_of_nonneg_left hrem_le hb_pos.le]
    have hcube : t ^ 3 ≤ (6 / σ ^ 3) * Real.exp (σ * t) := by
      have hc6 := cube_le_six_mul_exp (mul_nonneg hσ_pos.le ht.le)
      rw [mul_pow] at hc6
      exact ((le_div_iff₀' (pow_pos hσ_pos 3)).mpr hc6).trans_eq (by ring)
    have hdiff_eq : Real.exp ((n : ℝ) * ε * t - (1 / 2) * b * t ^ 2) - mmnG n ε (-t) =
        Real.exp ((n : ℝ) * ε * t - (1 / 2) * b * t ^ 2) *
          (1 - Real.exp (-b * (Real.exp t - t - 1 - (1 / 2) * t ^ 2))) := by
      symm; rw [mul_sub, mul_one, ← Real.exp_add, mmnG_def, neg_neg]
      congr 2; dsimp only [b]; ring
    rw [hdiff_eq]
    refine (mul_le_mul_of_nonneg_left (h1_sub_exp.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hcube (Real.exp_pos t).le) hb_pos.le))
      (Real.exp_pos _).le).trans_eq ?_
    rw [show Real.exp ((n : ℝ) * ε * t - (1 / 2) * b * t ^ 2) *
        (b * (6 / σ ^ 3 * Real.exp (σ * t) * Real.exp t)) =
        (6 * b / σ ^ 3) * (Real.exp ((n : ℝ) * ε * t - (1 / 2) * b * t ^ 2) *
          (Real.exp (σ * t) * Real.exp t)) by ring, ← Real.exp_add, ← Real.exp_add]
    congr 2; dsimp only [a]; ring
  have hdiff_int : (∫ t in Set.Ioi (0 : ℝ), Real.exp ((n : ℝ) * ε * t - (1 / 2) * b * t ^ 2)) -
      (∫ t in Set.Ioi (0 : ℝ), mmnG n ε (-t)) ≤
      (6 * Real.sqrt (2 * Real.pi) * Real.exp ((3 + 2 * c) ^ 2 / 2)) / b := by
    rw [← integral_sub (integrable_exp_linear_sub_half_sq hb_pos ((n : ℝ) * ε)).integrableOn
      (integrableOn_mmnG_neg_Ioi hε_oo)]
    refine (setIntegral_mono_on
      ((integrable_exp_linear_sub_half_sq hb_pos ((n : ℝ) * ε)).integrableOn.sub
        (integrableOn_mmnG_neg_Ioi hε_oo))
      ((integrable_exp_linear_sub_half_sq hb_pos a).const_mul (6 * b / σ ^ 3)).integrableOn
      measurableSet_Ioi hpt).trans ?_
    rw [integral_const_mul, integral_Ioi_exp_linear_sub_half_sq hb_pos a]
    have hpref_simp : (6 * b / σ ^ 3) * Real.sqrt (2 * Real.pi / b) =
        6 * Real.sqrt (2 * Real.pi) / b := by
      rw [Real.sqrt_div (by positivity : 0 ≤ 2 * Real.pi)]; dsimp only [σ]
      have hb_sq : b = (Real.sqrt b) ^ 2 := (Real.sq_sqrt hb_pos.le).symm
      calc (6 * b / (Real.sqrt b) ^ 3) * (Real.sqrt (2 * Real.pi) / Real.sqrt b)
          = (6 * (Real.sqrt b) ^ 2 / (Real.sqrt b) ^ 3) *
              (Real.sqrt (2 * Real.pi) / Real.sqrt b) := by nth_rw 1 [hb_sq]
        _ = 6 * Real.sqrt (2 * Real.pi) / (Real.sqrt b) ^ 2 := by
              field_simp [(Real.sqrt_pos.mpr hb_pos).ne']
        _ = 6 * Real.sqrt (2 * Real.pi) / b := by rw [← hb_sq]
    have hexp_a : Real.exp (a ^ 2 / (2 * b)) ≤ Real.exp ((3 + 2 * c) ^ 2 / 2) := by
      refine Real.exp_le_exp.mpr ?_
      rw [show a ^ 2 / (2 * b) = (a / σ) ^ 2 / 2 by
        rw [div_pow, Real.sq_sqrt hb_pos.le]; field_simp [hb_pos.ne']]
      exact div_le_div_of_nonneg_right
        (sq_le_sq' (by linarith [div_pos ha_pos hσ_pos]) ha_div_σ) zero_le_two
    rw [← mul_assoc, ← mul_assoc, hpref_simp]
    exact (mul_le_of_le_one_right (by positivity) (cdf_le_one _ _)).trans
      ((mul_le_mul_of_nonneg_left hexp_a (by positivity)).trans_eq (by ring))
  have hmul := mul_le_mul_of_nonneg_left hdiff_int (mul_pos hn_pos hε_pos).le
  rw [mul_sub, hgauss_int, ← mul_assoc ((n : ℝ) * ε), ← mul_assoc ((n : ℝ) * ε), hζ_pref,
    ← integral_Iic_zero_mmnG_eq_Ioi_neg,
    show (n : ℝ) * ε * ((6 * Real.sqrt (2 * Real.pi) * Real.exp ((3 + 2 * c) ^ 2 / 2)) / b) =
      (6 * Real.sqrt (2 * Real.pi) * Real.exp ((3 + 2 * c) ^ 2 / 2)) * (ε / (1 - ε)) by
      dsimp only [b]; field_simp [hn_pos.ne', (sub_pos.mpr hε_oo.2).ne']] at hmul
  linarith

/-- In the Halfin–Whitt regime (`ε_n = c * n ^ (-1 / 2)`, `c > 0`), the steady-state probability of
having at least one idle server converges as `n → ∞` to
`(√(2 * π) * c * exp (c ^ 2 / 2) * Φ(c)) / (1 + √(2 * π) * c * exp (c ^ 2 / 2) * Φ(c))`, where
`Φ = cdf (gaussianReal 0 1)`. -/
theorem mmn_idle_prob_tendsto_HW {mu c : ℝ} (hmu : 0 < mu) (hc : 0 < c) :
    Tendsto (fun n : ℕ ↦
      (mmnStationaryMeasure n ((n : ℝ) * mu * (1 - c * (n : ℝ) ^ (-(1 / 2 : ℝ)))) mu).real
        {q : ℕ | 0 < mmnIdle n q}) atTop
      (𝓝 ((Real.sqrt (2 * Real.pi) * c * Real.exp (c ^ 2 / 2) * cdf (gaussianReal 0 1) c) /
        (1 + Real.sqrt (2 * Real.pi) * c * Real.exp (c ^ 2 / 2) * cdf (gaussianReal 0 1) c))) := by
  let ε : ℕ → ℝ := fun n ↦ c * (n : ℝ) ^ (-(1 / 2 : ℝ))
  let ζ : ℕ → ℝ := fun n ↦ Real.sqrt ((n : ℝ) * (ε n) ^ 2 / (1 - ε n))
  let Gfun : ℝ → ℝ := fun z ↦
    Real.sqrt (2 * Real.pi) * z * Real.exp ((1 / 2) * z ^ 2) * cdf (gaussianReal 0 1) z
  let K : ℝ := 6 * Real.sqrt (2 * Real.pi) * Real.exp ((3 + 2 * c) ^ 2 / 2)
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    simpa [ε] using ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
      tendsto_natCast_atTop_atTop).const_mul c
  have h1e_lim : Tendsto (fun n : ℕ ↦ 1 - ε n) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hε_lim
  have hζ_lim : Tendsto ζ atTop (𝓝 c) := by
    have hinner : Tendsto (fun n : ℕ ↦ c ^ 2 / (1 - ε n)) atTop (𝓝 (c ^ 2)) := by
      simpa [Pi.div_def] using Tendsto.div (tendsto_const_nhds (x := c ^ 2)) h1e_lim one_ne_zero
    have hsqrt_lim : Tendsto (fun n : ℕ ↦ Real.sqrt (c ^ 2 / (1 - ε n))) atTop (𝓝 c) := by
      have hc0 := (Real.continuous_sqrt.tendsto (c ^ 2)).comp hinner
      rwa [Real.sqrt_sq hc.le] at hc0
    refine hsqrt_lim.congr' ((eventually_ge_atTop 1).mono fun n hn1 ↦ ?_)
    have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    dsimp only [ζ, ε]; congr 1
    rw [mul_pow, ← Real.rpow_natCast ((n : ℝ) ^ (-(1 / 2 : ℝ))) 2, ← Real.rpow_mul hn_pos.le,
      show -(1 / 2 : ℝ) * (2 : ℕ) = -1 by norm_num, Real.rpow_neg_one]
    field_simp [hn_pos.ne']
  have hG_cont : Continuous Gfun := by
    have : Continuous (cdf (gaussianReal 0 1)) :=
      (contDiff_cdf_gaussianReal 0 one_ne_zero (n := 0)).continuous
    dsimp only [Gfun]; fun_prop
  have hG_lim : Tendsto (fun n : ℕ ↦ Gfun (ζ n)) atTop (𝓝 (Gfun c)) :=
    (hG_cont.tendsto c).comp hζ_lim
  have herr_lim : Tendsto (fun n : ℕ ↦ K * (ε n / (1 - ε n))) atTop (𝓝 0) := by
    simpa [Pi.div_def] using (Tendsto.div hε_lim h1e_lim one_ne_zero).const_mul K
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ 4 * c ^ 2 < (n : ℝ) :=
    (eventually_ge_atTop 1).and (tendsto_natCast_atTop_atTop.eventually_gt_atTop (4 * c ^ 2))
  let I : ℕ → ℝ := fun n ↦ (n : ℝ) * ε n * ∫ t in Set.Iic (0 : ℝ), mmnG n (ε n) t
  have hI_lim : Tendsto I atTop (𝓝 (Gfun c)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' (by simpa using hG_lim.sub herr_lim) hG_lim
      (hev.mono fun n ⟨hn1, hn_cut⟩ ↦ by
        have : NeZero n := ⟨by omega⟩
        exact mmn_mul_integral_Iic_zero_mmnG_ge_HW hc hn_cut)
      (hev.mono fun n ⟨hn1, hn_cut⟩ ↦ by
        have : NeZero n := ⟨by omega⟩
        obtain ⟨_, hε_pos, hε_half⟩ := hw_eps_bounds (n := n) hc hn_cut
        exact mmn_mul_integral_Iic_zero_mmnG_le ⟨hε_pos, by linarith⟩)
  have hGc_pos : 0 < Gfun c := by
    dsimp only [Gfun]
    exact mul_pos (mul_pos (mul_pos (Real.sqrt_pos.mpr (by positivity)) hc) (Real.exp_pos _))
      (cdf_gaussianReal_pos 0 one_ne_zero c)
  rw [show Real.sqrt (2 * Real.pi) * c * Real.exp (c ^ 2 / 2) * cdf (gaussianReal 0 1) c =
    Gfun c by dsimp only [Gfun]; rw [show (1 / 2 : ℝ) * c ^ 2 = c ^ 2 / 2 by ring]]
  refine (Tendsto.div hI_lim ((tendsto_const_nhds (x := (1 : ℝ))).add hI_lim)
    (by linarith)).congr' (hev.mono fun n ⟨hn1, hn_cut⟩ ↦ ?_)
  have : NeZero n := ⟨by omega⟩
  obtain ⟨_, hε_pos, hε_half⟩ := hw_eps_bounds (n := n) hc hn_cut
  exact (mmn_prob_idle_eq_div hmu ⟨hε_pos, by linarith⟩ rfl).symm

/-- Halfin–Whitt Gaussian upper tail bound for the scaled centered idle-server count: there exists
a positive constant `κ₂` such that for all `n ≥ 1`, `0 < mu`, `0 < c`, `c * n ^ (-1 / 2) < 1`,
`lam = n * mu * (1 - c * n ^ (-1 / 2))`, and `0 ≤ x`,
`ℙ(η_n \tilde r_n > x) ≤ κ₂ * exp (-(1 / 2) * x ^ 2)`. -/
theorem mmn_centeredIdle_tail_HW :
    ∃ κ₂ : ℝ, 0 < κ₂ ∧ ∀ {n : ℕ} [NeZero n] {lam mu c x : ℝ},
      0 < mu → 0 < c → c * (n : ℝ) ^ (-(1 / 2 : ℝ)) < 1 →
      lam = (n : ℝ) * mu * (1 - c * (n : ℝ) ^ (-(1 / 2 : ℝ))) → 0 ≤ x →
      (mmnStationaryMeasure n lam mu).real
        {q : ℕ | x < mmnEta n (c * (n : ℝ) ^ (-(1 / 2 : ℝ))) *
          mmnCenteredIdle n (c * (n : ℝ) ^ (-(1 / 2 : ℝ))) q} ≤
        κ₂ * Real.exp (-(1 / 2) * x ^ 2) :=
  ⟨1, zero_lt_one, fun {n} _ {_ _ c _} hmu hc hε1 hlam hx ↦ by
    rw [one_mul]
    exact mmn_centeredIdle_upper_tail hmu
      ⟨mul_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos n)) _), hε1⟩ hlam hx⟩

/-- Complete Halfin–Whitt characterization of idle servers (`ε_n = c * n ^ (-1 / 2)`), combining
the heavy-traffic limit of `ℙ(r_n > 0)` and the non-asymptotic Gaussian upper tail bound. -/
theorem mmn_idleservers_HW :
    ∃ κ₂ : ℝ, 0 < κ₂ ∧
      (∀ {mu c : ℝ}, 0 < mu → 0 < c →
        Tendsto (fun n : ℕ ↦
          (mmnStationaryMeasure n
            ((n : ℝ) * mu * (1 - c * (n : ℝ) ^ (-(1 / 2 : ℝ)))) mu).real
            {q : ℕ | 0 < mmnIdle n q}) atTop
          (𝓝 ((Real.sqrt (2 * Real.pi) * c * Real.exp (c ^ 2 / 2) * cdf (gaussianReal 0 1) c) /
            (1 + Real.sqrt (2 * Real.pi) * c * Real.exp (c ^ 2 / 2) *
              cdf (gaussianReal 0 1) c)))) ∧
      (∀ {n : ℕ} [NeZero n] {lam mu c x : ℝ},
        0 < mu → 0 < c → c * (n : ℝ) ^ (-(1 / 2 : ℝ)) < 1 →
        lam = (n : ℝ) * mu * (1 - c * (n : ℝ) ^ (-(1 / 2 : ℝ))) → 0 ≤ x →
        (mmnStationaryMeasure n lam mu).real
          {q : ℕ | x < mmnEta n (c * (n : ℝ) ^ (-(1 / 2 : ℝ))) *
            mmnCenteredIdle n (c * (n : ℝ) ^ (-(1 / 2 : ℝ))) q} ≤
          κ₂ * Real.exp (-(1 / 2) * x ^ 2)) :=
  ⟨1, zero_lt_one, fun hmu hc ↦ mmn_idle_prob_tendsto_HW hmu hc,
    fun {n} _ {_ _ c _} hmu hc hε1 hlam hx ↦ by
      rw [one_mul]
      exact mmn_centeredIdle_upper_tail hmu
        ⟨mul_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos n)) _), hε1⟩ hlam hx⟩

/-! ### 6. Sub-Halfin–Whitt Regime (`α ∈ (0, 1 / 2)`), Waiting Decay, and Regime Witnesses -/

private def mmnSubHWConst : ℝ := max mmnLowerIntConst ((8 / 3) * Real.exp 4)
private lemma mmnSubHWConst_pos : 0 < mmnSubHWConst := lt_max_of_lt_left mmnLowerIntConst_pos

private lemma mmnG_integral_Iic_zero_ge_of_gt_three_quarters {n : ℕ} [NeZero n] {ε : ℝ}
    (hε : ε ∈ Set.Ioo (3 / 4) 1) :
    (1 / 2) * Real.exp ((n : ℝ) / 16) ≤ ∫ t in Set.Iic (0 : ℝ), mmnG n ε t := by
  have hε_pos : 0 < ε := by linarith [hε.1]
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hρ_lt : 1 - ε < 1 / 4 := by linarith [hε.1]
  have he1 : Real.exp 1 < 11 / 4 := Real.exp_one_lt_d9.trans (by norm_num)
  refine (le_of_eq (show (1 / 2 : ℝ) * Real.exp ((n : ℝ) / 16) =
      (1 - 1 / 2) * Real.exp ((n : ℝ) / 16) by norm_num)).trans
    (mmnG_integral_Iic_zero_ge_of_Ioc ⟨hε_pos, hε.2⟩ (by norm_num) (by norm_num) fun t ht ↦ ?_)
  have hexp_t : Real.exp t ≤ Real.exp 1 := Real.exp_le_exp.mpr ht.2
  have hrem_nn : 0 ≤ Real.exp t - t - 1 := by linarith [Real.add_one_le_exp t]
  have hlin_ge : (6 / 16) * (n : ℝ) ≤ (n : ℝ) * ε * t :=
    (by ring : (6 / 16 : ℝ) * (n : ℝ) = (n : ℝ) * (3 / 4) * (1 / 2)).trans_le <|
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hε.1.le hn_pos.le)
        (by norm_num)).trans (mul_le_mul_of_nonneg_left ht.1.le (by positivity))
  have hpen_le : (n : ℝ) * (1 - ε) * (Real.exp t - t - 1) ≤ (5 / 16) * (n : ℝ) :=
    ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hρ_lt.le hn_pos.le) hrem_nn).trans
      (mul_le_mul_of_nonneg_left (by linarith [ht.1] : Real.exp t - t - 1 ≤ 5 / 4)
        (by positivity))).trans_eq (by ring)
  rw [mmnG_def, neg_neg]; exact Real.exp_le_exp.mpr (by linarith)

private lemma mmn_one_sub_idle_prob_le_subHW_explicit {n : ℕ} [NeZero n] {lam mu c α : ℝ}
    (hmu : 0 < mu) (hc : 0 < c) (hε1 : c * (n : ℝ) ^ (-α) < 1)
    (hlam : lam = (n : ℝ) * mu * (1 - c * (n : ℝ) ^ (-α))) :
    1 - (mmnStationaryMeasure n lam mu).real {q : ℕ | 0 < mmnIdle n q} ≤
      (mmnSubHWConst / c) * (n : ℝ) ^ (α - 1 / 2) * Real.exp (-c * (n : ℝ) ^ (1 / 2 - α)) := by
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ge_one : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (NeZero.pos n)
  set ε : ℝ := c * (n : ℝ) ^ (-α)
  have hε_pos : 0 < ε := mul_pos hc (Real.rpow_pos_of_pos hn_pos (-α))
  have hε_oo : ε ∈ Set.Ioo 0 1 := ⟨hε_pos, hε1⟩
  set w : ℝ := c * (n : ℝ) ^ (1 / 2 - α)
  have hw_pos : 0 < w := mul_pos hc (Real.rpow_pos_of_pos hn_pos (1 / 2 - α))
  have hw_eq : w = ε * Real.sqrt (n : ℝ) := by
    dsimp only [w, ε]; rw [Real.sqrt_eq_rpow, mul_assoc, ← Real.rpow_add hn_pos]; congr 2; ring
  have hrhs_eq : (mmnSubHWConst / c) * (n : ℝ) ^ (α - 1 / 2) * Real.exp (-w) =
      mmnSubHWConst / (w * Real.exp w) := by
    rw [show α - 1 / 2 = -(1 / 2 - α) by ring, Real.rpow_neg hn_pos.le, Real.exp_neg]
    dsimp only [w]
    field_simp [hc.ne', (Real.rpow_pos_of_pos hn_pos (1 / 2 - α)).ne', (Real.exp_pos _).ne']
  set I : ℝ := (n : ℝ) * ε * ∫ t in Set.Iic (0 : ℝ), mmnG n ε t
  have hI_pos : 0 < I := mul_pos (mul_pos hn_pos hε_pos) (mmnG_integral_Iic_pos hε_oo 0)
  rw [mmn_one_sub_prob_idle hmu hε_oo hlam,
    show -c * (n : ℝ) ^ (1 / 2 - α) = -w by dsimp only [w]; ring, hrhs_eq]
  refine (one_div_le_one_div_of_le hI_pos (by linarith)).trans
    ((div_le_div_iff₀ hI_pos (mul_pos hw_pos (Real.exp_pos w))).mpr ?_)
  rw [one_mul]
  rcases le_or_gt ε (3 / 4) with hε_le | hε_gt
  · set ζ : ℝ := Real.sqrt ((n : ℝ) * ε ^ 2 / (1 - ε))
    obtain ⟨hζ_ratio, _, _⟩ := zeta_identities (n := n) hε_oo
    have hw_le_ζ : w ≤ ζ := by
      have h1e_pos : 0 < Real.sqrt (1 - ε) := Real.sqrt_pos.mpr (sub_pos.mpr hε1)
      have hζ_eq : ζ = (ε * Real.sqrt (n : ℝ)) / Real.sqrt (1 - ε) := by
        calc ζ = ((n : ℝ) * ε) / Real.sqrt ((n : ℝ) * (1 - ε)) := hζ_ratio.symm
          _ = ((Real.sqrt (n : ℝ) * Real.sqrt (n : ℝ)) * ε) /
                (Real.sqrt (n : ℝ) * Real.sqrt (1 - ε)) := by
              rw [Real.mul_self_sqrt hn_pos.le, Real.sqrt_mul hn_pos.le]
          _ = (ε * Real.sqrt (n : ℝ)) / Real.sqrt (1 - ε) := by
              field_simp [(Real.sqrt_pos.mpr hn_pos).ne', h1e_pos.ne']
      rw [hw_eq, hζ_eq, le_div_iff₀ h1e_pos]
      exact mul_le_of_le_one_right (by positivity) (Real.sqrt_le_one.mpr (by linarith))
    have hI0 := mmnG_integral_Iic_zero_ge_of_le_three_quarters (n := n) ⟨hε_pos, hε_le⟩
    have hI_ge : (1 / mmnLowerIntConst) * (ζ * Real.exp ζ) ≤ I := by
      have h1 : ζ = ((n : ℝ) * ε) / Real.sqrt ((n : ℝ) * (1 - ε)) := hζ_ratio.symm
      refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hI0 (by positivity))
      nth_rw 1 [h1]; ring
    have hw_exp_le : w * Real.exp w ≤ ζ * Real.exp ζ :=
      mul_le_mul hw_le_ζ (Real.exp_le_exp.mpr hw_le_ζ) (Real.exp_pos w).le (hw_pos.le.trans hw_le_ζ)
    calc w * Real.exp w
        ≤ mmnLowerIntConst * ((1 / mmnLowerIntConst) * (ζ * Real.exp ζ)) := by
          rw [← mul_assoc, mul_one_div_cancel mmnLowerIntConst_pos.ne', one_mul]; exact hw_exp_le
      _ ≤ mmnLowerIntConst * I := mul_le_mul_of_nonneg_left hI_ge mmnLowerIntConst_pos.le
      _ ≤ mmnSubHWConst * I := mul_le_mul_of_nonneg_right (le_max_left _ _) hI_pos.le
  · have hI0 := mmnG_integral_Iic_zero_ge_of_gt_three_quarters (n := n) ⟨hε_gt, hε1⟩
    have hI_ge : (3 / 8) * (n : ℝ) * Real.exp ((n : ℝ) / 16) ≤ I := by
      calc (3 / 8) * (n : ℝ) * Real.exp ((n : ℝ) / 16)
          ≤ ((n : ℝ) * ε) * ((1 / 2) * Real.exp ((n : ℝ) / 16)) := by
            rw [show (3 / 8 : ℝ) * (n : ℝ) * Real.exp ((n : ℝ) / 16) =
              ((n : ℝ) * (3 / 4)) * ((1 / 2) * Real.exp ((n : ℝ) / 16)) by ring]
            exact mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hε_gt.le hn_pos.le) (by positivity)
        _ ≤ I := mul_le_mul_of_nonneg_left hI0 (by positivity)
    have hw_le_sqrt : w ≤ Real.sqrt (n : ℝ) :=
      hw_eq ▸ mul_le_of_le_one_left (Real.sqrt_nonneg _) hε1.le
    have hw_le_n : w ≤ (n : ℝ) := hw_le_sqrt.trans <|
      (Real.sqrt_le_sqrt (by nlinarith : (n : ℝ) ≤ (n : ℝ) ^ 2)).trans_eq (Real.sqrt_sq hn_pos.le)
    have hexp_w : Real.exp w ≤ Real.exp 4 * Real.exp ((n : ℝ) / 16) := by
      rw [← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
      nlinarith [sq_nonneg (Real.sqrt (n : ℝ) - 8), Real.sq_sqrt hn_pos.le]
    calc w * Real.exp w ≤ (n : ℝ) * (Real.exp 4 * Real.exp ((n : ℝ) / 16)) :=
          mul_le_mul hw_le_n hexp_w (Real.exp_pos w).le hn_pos.le
      _ = ((8 / 3) * Real.exp 4) * ((3 / 8) * (n : ℝ) * Real.exp ((n : ℝ) / 16)) := by ring
      _ ≤ ((8 / 3) * Real.exp 4) * I := mul_le_mul_of_nonneg_left hI_ge (by positivity)
      _ ≤ mmnSubHWConst * I := mul_le_mul_of_nonneg_right (le_max_right _ _) hI_pos.le

/-- Sub-Halfin–Whitt lower bound on the steady-state probability of having at least one idle
server: there exists a positive constant `κ₃` such that for all `n ≥ 1`, `0 < mu`, `0 < c`,
`α ∈ (0, 1 / 2)`, `c * n ^ (-α) < 1`, and `lam = n * mu * (1 - c * n ^ (-α))`,
`1 - (κ₃ / c) * n ^ (α - 1 / 2) * exp (-c * n ^ (1 / 2 - α)) ≤ ℙ(r_n > 0)`. -/
theorem mmn_idle_prob_ge_subHW :
    ∃ κ₃ : ℝ, 0 < κ₃ ∧ ∀ {n : ℕ} [NeZero n] {lam mu c α : ℝ},
      0 < mu → 0 < c → α ∈ Set.Ioo 0 (1 / 2) → c * (n : ℝ) ^ (-α) < 1 →
      lam = (n : ℝ) * mu * (1 - c * (n : ℝ) ^ (-α)) →
      1 - (κ₃ / c) * (n : ℝ) ^ (α - 1 / 2) * Real.exp (-c * (n : ℝ) ^ (1 / 2 - α)) ≤
        (mmnStationaryMeasure n lam mu).real {q : ℕ | 0 < mmnIdle n q} :=
  ⟨mmnSubHWConst, mmnSubHWConst_pos, fun hmu hc _ hε1 hlam ↦ by
    linarith [mmn_one_sub_idle_prob_le_subHW_explicit hmu hc hε1 hlam]⟩

/-- Sub-Halfin–Whitt exponential decay bound on the steady-state probability of waiting customers:
there exists a positive constant `κ₃` such that for all `n ≥ 1`, `0 < mu`, `0 < c`,
`α ∈ (0, 1 / 2)`, `c * n ^ (-α) < 1`, and `lam = n * mu * (1 - c * n ^ (-α))`,
`ℙ(w_n > 0) ≤ 1 - ℙ(r_n > 0) ≤ (κ₃ / c) * n ^ (α - 1 / 2) * exp (-c * n ^ (1 / 2 - α))`. -/
theorem mmn_waiting_prob_le_subHW :
    ∃ κ₃ : ℝ, 0 < κ₃ ∧ ∀ {n : ℕ} [NeZero n] {lam mu c α : ℝ},
      0 < mu → 0 < c → α ∈ Set.Ioo 0 (1 / 2) → c * (n : ℝ) ^ (-α) < 1 →
      lam = (n : ℝ) * mu * (1 - c * (n : ℝ) ^ (-α)) →
      (mmnStationaryMeasure n lam mu).real {q : ℕ | 0 < mmnWaiting n q} ≤
        1 - (mmnStationaryMeasure n lam mu).real {q : ℕ | 0 < mmnIdle n q} ∧
      1 - (mmnStationaryMeasure n lam mu).real {q : ℕ | 0 < mmnIdle n q} ≤
        (κ₃ / c) * (n : ℝ) ^ (α - 1 / 2) * Real.exp (-c * (n : ℝ) ^ (1 / 2 - α)) :=
  ⟨mmnSubHWConst, mmnSubHWConst_pos, fun {n} _ {lam mu _ _} hmu hc _ hε1 hlam ↦
    ⟨mmn_prob_waiting_le_one_sub_prob_idle n lam mu,
      mmn_one_sub_idle_prob_le_subHW_explicit hmu hc hε1 hlam⟩⟩

private lemma subHW_error_tendsto_zero {c α : ℝ} (hc : 0 < c) (hα : α ∈ Set.Ioo 0 (1 / 2)) :
    Tendsto (fun n : ℕ ↦ (mmnSubHWConst / c) * (n : ℝ) ^ (α - 1 / 2) *
      Real.exp (-c * (n : ℝ) ^ (1 / 2 - α))) atTop (𝓝 0) := by
  have h0 : Tendsto (fun n : ℕ ↦ (n : ℝ) ^ (-(1 / 2 - α))) atTop (𝓝 0) :=
    (tendsto_rpow_neg_atTop (by linarith [hα.2] : 0 < 1 / 2 - α)).comp tendsto_natCast_atTop_atTop
  have hrpow_zero : Tendsto (fun n : ℕ ↦ (mmnSubHWConst / c) * (n : ℝ) ^ (α - 1 / 2))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using ((h0.const_mul (mmnSubHWConst / c)).congr fun n ↦ by congr 2; ring)
  exact squeeze_zero
    (fun n ↦ mul_nonneg (mul_nonneg (div_nonneg mmnSubHWConst_pos.le hc.le)
      (Real.rpow_nonneg (Nat.cast_nonneg n) _)) (Real.exp_pos _).le)
    (fun n ↦ mul_le_of_le_one_right
      (mul_nonneg (div_nonneg mmnSubHWConst_pos.le hc.le) (Real.rpow_nonneg (Nat.cast_nonneg n) _))
      (Real.exp_le_one_iff.mpr (by nlinarith [Real.rpow_nonneg (Nat.cast_nonneg n) (1 / 2 - α)])))
    hrpow_zero

/-- In the Sub-Halfin–Whitt regime (`0 < c`, `α ∈ (0, 1 / 2)`), the steady-state probability of
having at least one idle server converges to `1` as `n → ∞`. -/
theorem mmn_idle_prob_tendsto_one_subHW {mu c α : ℝ}
    (hmu : 0 < mu) (hc : 0 < c) (hα : α ∈ Set.Ioo 0 (1 / 2)) :
    Tendsto (fun n : ℕ ↦ (mmnStationaryMeasure n ((n : ℝ) * mu * (1 - c * (n : ℝ) ^ (-α))) mu).real
      {q : ℕ | 0 < mmnIdle n q}) atTop (𝓝 1) := by
  have hε_lim : Tendsto (fun n : ℕ ↦ c * (n : ℝ) ^ (-α)) atTop (𝓝 0) := by
    simpa using ((tendsto_rpow_neg_atTop hα.1).comp tendsto_natCast_atTop_atTop).const_mul c
  have hev : ∀ᶠ n : ℕ in atTop, 1 ≤ n ∧ c * (n : ℝ) ^ (-α) < 1 :=
    (eventually_ge_atTop 1).and (hε_lim.eventually (gt_mem_nhds zero_lt_one))
  have hlo_lim : Tendsto (fun n : ℕ ↦ 1 - (mmnSubHWConst / c) * (n : ℝ) ^ (α - 1 / 2) *
      Real.exp (-c * (n : ℝ) ^ (1 / 2 - α))) atTop (𝓝 1) := by
    simpa only [sub_zero] using (tendsto_const_nhds (x := (1 : ℝ))).sub
      (subHW_error_tendsto_zero hc hα)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim tendsto_const_nhds
    (hev.mono fun n ⟨hn1, hε1⟩ ↦ ?_) (Eventually.of_forall fun _ ↦ measureReal_le_one)
  have : NeZero n := ⟨by omega⟩
  linarith [mmn_one_sub_idle_prob_le_subHW_explicit hmu hc hε1 rfl]

/-- In the Sub-Halfin–Whitt regime (`0 < c`, `α ∈ (0, 1 / 2)`), the steady-state probability of
having waiting customers converges to `0` as `n → ∞`. -/
theorem mmn_waiting_prob_tendsto_zero_subHW {mu c α : ℝ}
    (hmu : 0 < mu) (hc : 0 < c) (hα : α ∈ Set.Ioo 0 (1 / 2)) :
    Tendsto (fun n : ℕ ↦ (mmnStationaryMeasure n ((n : ℝ) * mu * (1 - c * (n : ℝ) ^ (-α))) mu).real
      {q : ℕ | 0 < mmnWaiting n q}) atTop (𝓝 0) :=
  squeeze_zero (fun _ ↦ measureReal_nonneg) (fun n ↦ mmn_prob_waiting_le_one_sub_prob_idle n _ mu)
    (by simpa only [sub_self] using
      (tendsto_const_nhds (x := (1 : ℝ))).sub (mmn_idle_prob_tendsto_one_subHW hmu hc hα))

/-- Complete Sub-Halfin–Whitt characterization of idle servers (`α ∈ (0, 1 / 2)`), combining the
exponential lower bound on `ℙ(r_n > 0)`, the heavy-traffic limit `ℙ(r_n > 0) → 1`, and the
two-sided non-asymptotic Gaussian tail bounds on `η_n \tilde r_n`. -/
theorem mmn_idleservers_subHW :
    ∃ κ₃ : ℝ, 0 < κ₃ ∧
      (∀ {n : ℕ} [NeZero n] {lam mu c α : ℝ},
        0 < mu → 0 < c → α ∈ Set.Ioo 0 (1 / 2) → c * (n : ℝ) ^ (-α) < 1 →
        lam = (n : ℝ) * mu * (1 - c * (n : ℝ) ^ (-α)) →
        1 - (κ₃ / c) * (n : ℝ) ^ (α - 1 / 2) * Real.exp (-c * (n : ℝ) ^ (1 / 2 - α)) ≤
          (mmnStationaryMeasure n lam mu).real {q : ℕ | 0 < mmnIdle n q}) ∧
      (∀ {mu c α : ℝ}, 0 < mu → 0 < c → α ∈ Set.Ioo 0 (1 / 2) →
        Tendsto (fun n : ℕ ↦
          (mmnStationaryMeasure n ((n : ℝ) * mu * (1 - c * (n : ℝ) ^ (-α))) mu).real
            {q : ℕ | 0 < mmnIdle n q}) atTop (𝓝 1)) ∧
      (∀ {n : ℕ} [NeZero n] {lam mu c α x : ℝ},
        0 < mu → 0 < c → α ∈ Set.Ioo 0 (1 / 2) → c * (n : ℝ) ^ (-α) < 1 →
        lam = (n : ℝ) * mu * (1 - c * (n : ℝ) ^ (-α)) → 0 ≤ x →
        (mmnStationaryMeasure n lam mu).real
          {q : ℕ | x < mmnEta n (c * (n : ℝ) ^ (-α)) * mmnCenteredIdle n (c * (n : ℝ) ^ (-α)) q} ≤
          Real.exp (-(1 / 2) * x ^ 2) ∧
        (mmnStationaryMeasure n lam mu).real
          {q : ℕ | mmnEta n (c * (n : ℝ) ^ (-α)) * mmnCenteredIdle n (c * (n : ℝ) ^ (-α)) q < -x} ≤
          Real.exp (-(1 / 2) * x ^ 2 + 2 * Real.exp 1 * (c * (n : ℝ) ^ (-α)) * x ^ 2)) :=
  ⟨mmnSubHWConst, mmnSubHWConst_pos,
    fun hmu hc _ hε1 hlam ↦ by linarith [mmn_one_sub_idle_prob_le_subHW_explicit hmu hc hε1 hlam],
    fun hmu hc hα ↦ mmn_idle_prob_tendsto_one_subHW hmu hc hα,
    fun {n} _ {_ _ c α _} hmu hc _ hε1 hlam hx ↦
      have hε_oo : c * (n : ℝ) ^ (-α) ∈ Set.Ioo 0 1 :=
        ⟨mul_pos hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr (NeZero.pos n)) (-α)), hε1⟩
      ⟨mmn_centeredIdle_upper_tail hmu hε_oo hlam hx,
        mmn_centeredIdle_lower_tail hmu hε_oo hlam hx⟩⟩

/-! ### 7. Conventional Heavy-Traffic Regime for Fixed Server Count (Remark 4) -/

private lemma eps_lt_log_inv_one_sub {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    ε < Real.log (1 / (1 - ε)) := by
  have hlt_exp : 1 - ε < Real.exp (-ε) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_lt_exp (neg_ne_zero.mpr hε.1.ne')
  have hdiv : Real.exp ε < 1 / (1 - ε) := by
    have h1 := one_div_lt_one_div_of_lt (sub_pos.mpr hε.2) hlt_exp
    rwa [one_div, ← Real.exp_neg, neg_neg] at h1
  simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos ε) hdiv

/-- Conventional heavy-traffic linear upper bound on the steady-state probability of having at
least one idle server for fixed `n ≥ 1`: for all `0 < mu`, `ε ∈ (0, 1)`, and
`lam = n * mu * (1 - ε)`,
`ℙ(r_n > 0) ≤ (2 * π * √(2 * n) * exp n) * ε`. -/
theorem mmn_idle_prob_le_mul_eps_conventionalHT {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε)) :
    (mmnStationaryMeasure n lam mu).real {q : ℕ | 0 < mmnIdle n q} ≤
      (2 * Real.pi * Real.sqrt (2 * (n : ℝ)) * Real.exp (n : ℝ)) * ε := by
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr (Nat.succ_le_of_lt (NeZero.pos n))
  have hn_pos : 0 < (n : ℝ) := zero_lt_one.trans_le hn1
  set C : ℝ := 2 * Real.pi * Real.sqrt (2 * (n : ℝ)) * Real.exp (n : ℝ)
  rcases le_or_gt ε (1 / 2) with hε_half | hε_gt_half
  · have h1e_pos : 0 < 1 - ε := by linarith
    set ζ : ℝ := Real.sqrt ((n : ℝ) * ε ^ 2 / (1 - ε))
    set I : ℝ := (n : ℝ) * ε * ∫ t in Set.Iic (0 : ℝ), mmnG n ε t
    have hI_pos : 0 < I := mul_pos (mul_pos hn_pos hε.1) (mmnG_integral_Iic_pos hε 0)
    have hprob_le_I : (mmnStationaryMeasure n lam mu).real {q : ℕ | 0 < mmnIdle n q} ≤ I := by
      rw [mmn_prob_idle_eq_div hmu hε hlam]; exact div_le_self hI_pos.le (by linarith)
    have hquot_le : (n : ℝ) * ε ^ 2 / (1 - ε) ≤ 2 * (n : ℝ) * ε ^ 2 := by
      rw [div_le_iff₀ h1e_pos]; nlinarith [mul_nonneg hn_pos.le (sq_nonneg ε)]
    have hζ_le : ζ ≤ Real.sqrt (2 * (n : ℝ)) * ε :=
      (Real.sqrt_le_sqrt hquot_le).trans_eq <| by
        rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hε.1.le]
    have hexp_le : Real.exp ((1 / 2) * ζ ^ 2) ≤ Real.exp (n : ℝ) := by
      have hε_sq : ε ^ 2 ≤ 1 := by nlinarith [hε_half, hε.1]
      have hn_eps_le : (n : ℝ) * ε ^ 2 ≤ (n : ℝ) := mul_le_of_le_one_right hn_pos.le hε_sq
      rw [Real.sq_sqrt (div_nonneg (mul_nonneg hn_pos.le (sq_nonneg ε)) h1e_pos.le)]
      exact Real.exp_le_exp.mpr (by linarith)
    have hsqrt_pi : Real.sqrt (2 * Real.pi) ≤ 2 * Real.pi := by
      have h2pi : 1 ≤ 2 * Real.pi := by linarith [Real.two_le_pi]
      exact (Real.sqrt_le_sqrt (by nlinarith : 2 * Real.pi ≤ (2 * Real.pi) ^ 2)).trans_eq
        (Real.sqrt_sq (by positivity))
    have hRHS_nonneg : 0 ≤ (2 * Real.pi) * (Real.sqrt (2 * (n : ℝ)) * ε) :=
      mul_nonneg (by positivity) (mul_nonneg (Real.sqrt_nonneg _) hε.1.le)
    refine hprob_le_I.trans ((mmn_mul_integral_Iic_zero_mmnG_le (n := n) hε).trans ?_)
    refine (mul_le_of_le_one_right (by positivity) (cdf_le_one _ _)).trans ?_
    exact (mul_le_mul (mul_le_mul hsqrt_pi hζ_le (Real.sqrt_nonneg _) (by positivity))
      hexp_le (Real.exp_pos _).le hRHS_nonneg).trans_eq (by dsimp [C]; ring)
  · have hsqrt_ge1 : 1 ≤ Real.sqrt (2 * (n : ℝ)) := by
      rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (by linarith)
    have hexp_ge1 : 1 ≤ Real.exp (n : ℝ) := Real.one_le_exp hn_pos.le
    have hC_ge2 : 2 ≤ C := by
      have hp : 1 ≤ Real.sqrt (2 * (n : ℝ)) * Real.exp (n : ℝ) :=
        one_le_mul_of_one_le_of_one_le hsqrt_ge1 hexp_ge1
      dsimp only [C]
      nlinarith [Real.two_le_pi]
    calc (mmnStationaryMeasure n lam mu).real {q : ℕ | 0 < mmnIdle n q}
        ≤ 1 := measureReal_le_one
      _ ≤ 2 * ε := by linarith
      _ ≤ C * ε := mul_le_mul_of_nonneg_right hC_ge2 hε.1.le

/-- In the conventional heavy-traffic regime with fixed server count `n ≥ 1` and `ε → 0⁺`, the
steady-state idle-server probability satisfies `ℙ(r_n > 0) = O(ε)` along `𝓝[>] 0`. -/
theorem mmn_idle_prob_isBigO_conventionalHT {n : ℕ} [NeZero n] {mu : ℝ} (hmu : 0 < mu) :
    (fun ε : ℝ ↦
      (mmnStationaryMeasure n ((n : ℝ) * mu * (1 - ε)) mu).real {q : ℕ | 0 < mmnIdle n q})
      =O[𝓝[>] (0 : ℝ)] id := by
  refine Asymptotics.IsBigO.of_bound
    (2 * Real.pi * Real.sqrt (2 * (n : ℝ)) * Real.exp (n : ℝ)) ?_
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with ε hε
  rw [Real.norm_of_nonneg measureReal_nonneg, id_eq, Real.norm_of_nonneg hε.1.le]
  exact mmn_idle_prob_le_mul_eps_conventionalHT hmu hε rfl

/-- In the conventional heavy-traffic regime with fixed server count `n ≥ 1`, the steady-state
probability of having at least one idle server converges to `0` as `ε → 0⁺`. -/
theorem mmn_idle_prob_tendsto_zero_conventionalHT {n : ℕ} [NeZero n] {mu : ℝ} (hmu : 0 < mu) :
    Tendsto (fun ε : ℝ ↦
      (mmnStationaryMeasure n ((n : ℝ) * mu * (1 - ε)) mu).real {q : ℕ | 0 < mmnIdle n q})
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_id.mono_left nhdsWithin_le_nhds
  have hlim : Tendsto
      (fun ε : ℝ ↦ (2 * Real.pi * Real.sqrt (2 * (n : ℝ)) * Real.exp (n : ℝ)) * ε)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa only [mul_zero] using
      hid.const_mul (2 * Real.pi * Real.sqrt (2 * (n : ℝ)) * Real.exp (n : ℝ))
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg)
    (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦
      mmn_idle_prob_le_mul_eps_conventionalHT hmu hε rfl) hlim

/-- Conventional heavy-traffic conditional MGF convergence of waiting customers for fixed server
count `n ≥ 1`: as `ε → 0⁺`, for every `θ < 1`,
`𝔼[exp(θ ε w_n) | w_n > 0] → 1 / (1 - θ)`. -/
theorem mmn_waiting_cond_mgf_tendsto_conventionalHT {n : ℕ} [NeZero n] {mu : ℝ} (hmu : 0 < mu)
    {θ : ℝ} (hθ : θ < 1) :
    Tendsto (fun ε : ℝ ↦ ∫ q, Real.exp (θ * ε * (mmnWaiting n q : ℝ))
      ∂((mmnStationaryMeasure n ((n : ℝ) * mu * (1 - ε)) mu)[|{q | 0 < mmnWaiting n q}]))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / (1 - θ))) := by
  have hlin : HasDerivAt (fun u : ℝ ↦ -θ * u) (-θ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-θ)
  have hd : HasDerivAt (fun u : ℝ ↦ 1 - Real.exp (-θ * u)) θ 0 := by
    simpa using hlin.exp.const_sub 1
  have hslope0 : Tendsto (fun u : ℝ ↦ (1 / u) * (1 - Real.exp (-θ * u)))
      (𝓝[≠] (0 : ℝ)) (𝓝 θ) := by
    simpa [one_div, smul_eq_mul] using hd.tendsto_slope_zero
  have hslope : Tendsto (fun u : ℝ ↦ (1 / u) * (1 - Real.exp (-θ * u)))
      (𝓝[>] (0 : ℝ)) (𝓝 θ) :=
    hslope0.mono_left (nhdsWithin_mono 0 fun _ (hu : 0 < _) ↦ hu.ne')
  have hfrac : Tendsto (fun ε : ℝ ↦ 1 / (1 - (1 / ε) * (1 - Real.exp (-(θ * ε)))))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 / (1 - θ))) :=
    tendsto_const_nhds.div (tendsto_const_nhds.sub
      (hslope.congr fun _ ↦ by simp [neg_mul])) (sub_ne_zero.mpr hθ.ne')
  refine hfrac.congr' (Filter.eventually_of_mem (Ioo_mem_nhdsGT zero_lt_one) fun ε hε ↦ ?_)
  exact ((mmn_cond_mgf_waiting hmu hε rfl
    ((mul_lt_of_lt_one_left hε.1 hθ).trans (eps_lt_log_inv_one_sub hε))).2).symm

/-- Conventional heavy-traffic conditional distributional convergence of `[ε_k w_n | w_n > 0]`
to `expMeasure 1` for fixed server count `n ≥ 1` along any sequence `ε_k ∈ (0, 1)` with
`ε_k → 0`. -/
theorem mmn_waiting_cond_tendstoInDistribution_conventionalHT {n : ℕ} [NeZero n] {mu : ℝ}
    (hmu : 0 < mu) {ε : ℕ → ℝ} (hε_mem : ∀ k, ε k ∈ Set.Ioo 0 1)
    (hε_lim : Tendsto ε atTop (𝓝 0)) :
    have : ∀ k, IsProbabilityMeasure
      ((mmnStationaryMeasure n ((n : ℝ) * mu * (1 - ε k)) mu)[|{q : ℕ |
        0 < mmnWaiting n q}]) := fun k ↦
      cond_isProbabilityMeasure (mmn_measure_waiting_ne_zero hmu (hε_mem k) rfl)
    have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
    TendstoInDistribution
      (fun (k : ℕ) (q : ℕ) ↦ ε k * (mmnWaiting n q : ℝ)) atTop id
      (fun k ↦ (mmnStationaryMeasure n
        ((n : ℝ) * mu * (1 - ε k)) mu)[|{q : ℕ | 0 < mmnWaiting n q}])
      (expMeasure 1) := by
  have : ∀ k, IsProbabilityMeasure
    ((mmnStationaryMeasure n ((n : ℝ) * mu * (1 - ε k)) mu)[|{q : ℕ |
      0 < mmnWaiting n q}]) := fun k ↦
    cond_isProbabilityMeasure (mmn_measure_waiting_ne_zero hmu (hε_mem k) rfl)
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have hε_gt : Tendsto ε atTop (𝓝[>] (0 : ℝ)) :=
    tendsto_nhdsWithin_iff.mpr ⟨hε_lim, Eventually.of_forall fun k ↦ (hε_mem k).1⟩
  refine tendstoInDistribution_of_tendsto_mgf (δ := 1 / 2)
    (fun _ ↦ Measurable.of_discrete.aemeasurable) aemeasurable_id (by norm_num)
    (fun t ht ↦ (TauCeti.Probability.integrable_exp_mul_expMeasure_iff zero_lt_one).mpr
      (by linarith [ht.2]))
    (fun t ht ↦ Eventually.of_forall fun k ↦ ?_) (fun t ht ↦ ?_)
  · simpa only [mul_assoc] using (mmn_cond_mgf_waiting hmu (hε_mem k) rfl
      ((mul_lt_of_lt_one_left (hε_mem k).1 (by linarith [ht.2])).trans
        (eps_lt_log_inv_one_sub (hε_mem k)))).1
  · have ht1 : t < 1 := by linarith [ht.2]
    rw [TauCeti.Probability.mgf_id_expMeasure zero_lt_one ht1]
    exact ((mmn_waiting_cond_mgf_tendsto_conventionalHT (n := n) hmu ht1).comp hε_gt).congr
      fun k ↦ by simp only [Function.comp_apply, mgf, mul_assoc]

/-- Concrete joint non-vacuity witness inhabiting all three many-server heavy-traffic regimes on
genuine positive-recurrent $M/M/n$ queues (`n = 8, c = 1, α = 1` for Super-Halfin–Whitt;
`n = 4, c = 1` for Halfin–Whitt; and `n = 16, c = 1, α = 1 / 4` for Sub-Halfin–Whitt). -/
theorem exists_mmn_regimes_witness :
    (∃ (n : ℕ) (_ : NeZero n) (lam mu c α : ℝ),
      0 < mu ∧ 0 < c ∧ 1 / 2 < α ∧ 4 * c ^ 2 < (n : ℝ) ^ (2 * α - 1) ∧
      lam = (n : ℝ) * mu * (1 - c * (n : ℝ) ^ (-α)) ∧
      0 < (mmnStationaryMeasure n lam mu).real {q : ℕ | 0 < mmnIdle n q} ∧
      (mmnStationaryMeasure n lam mu).real {q : ℕ | 0 < mmnIdle n q} ≤
        4 * Real.exp 1 * Real.pi * c * (n : ℝ) ^ (-α + 1 / 2)) ∧
    (∃ (n : ℕ) (_ : NeZero n) (lam mu c : ℝ),
      0 < mu ∧ 0 < c ∧ c * (n : ℝ) ^ (-(1 / 2 : ℝ)) < 1 ∧
      lam = (n : ℝ) * mu * (1 - c * (n : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      0 < (mmnStationaryMeasure n lam mu).real {q : ℕ | 0 < mmnIdle n q} ∧
      (mmnStationaryMeasure n lam mu).real
        {q : ℕ | (1 : ℝ) < mmnEta n (c * (n : ℝ) ^ (-(1 / 2 : ℝ))) *
          mmnCenteredIdle n (c * (n : ℝ) ^ (-(1 / 2 : ℝ))) q} ≤ Real.exp (-(1 / 2))) ∧
    (∃ (n : ℕ) (_ : NeZero n) (lam mu c α : ℝ),
      0 < mu ∧ 0 < c ∧ α ∈ Set.Ioo 0 (1 / 2) ∧ c * (n : ℝ) ^ (-α) < 1 ∧
      lam = (n : ℝ) * mu * (1 - c * (n : ℝ) ^ (-α)) ∧
      0 < (mmnStationaryMeasure n lam mu).real {q : ℕ | 0 < mmnIdle n q} ∧
      0 < (mmnStationaryMeasure n lam mu).real {q : ℕ | 0 < mmnWaiting n q}) := by
  refine ⟨?_, ?_, ?_⟩
  · have hcut : (4 : ℝ) * 1 ^ 2 < (8 : ℝ) ^ ((2 : ℝ) * 1 - 1) := by
      rw [show (2 : ℝ) * 1 - 1 = 1 by ring, Real.rpow_one]; norm_num
    have hε : (1 : ℝ) * (8 : ℝ) ^ (-1 : ℝ) ∈ Set.Ioo 0 1 := by
      rw [Real.rpow_neg_one]; constructor <;> norm_num
    exact ⟨8, inferInstance, (8 : ℝ) * 1 * (1 - 1 * (8 : ℝ) ^ (-1 : ℝ)), 1, 1, 1,
      by norm_num, by norm_num, by norm_num, hcut, rfl,
      mmn_measureReal_idle_pos (n := 8) (mu := 1) (by norm_num) hε rfl,
      mmn_idle_prob_le_superHW (n := 8) (mu := 1) (c := 1) (α := 1)
        (by norm_num) (by norm_num) (by norm_num) hcut rfl⟩
  · have hε_eq : (1 : ℝ) * (4 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 2 := by
      rw [one_mul, Real.rpow_neg (by norm_num), ← Real.sqrt_eq_rpow,
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num), one_div]
    have hε : (1 : ℝ) * (4 : ℝ) ^ (-(1 / 2 : ℝ)) ∈ Set.Ioo 0 1 := by
      rw [hε_eq]; constructor <;> norm_num
    refine ⟨4, inferInstance, (4 : ℝ) * 1 * (1 - 1 * (4 : ℝ) ^ (-(1 / 2 : ℝ))), 1, 1,
      by norm_num, by norm_num, hε.2, rfl,
      mmn_measureReal_idle_pos (n := 4) (mu := 1) (by norm_num) hε rfl, ?_⟩
    simpa using mmn_centeredIdle_upper_tail (n := 4) (mu := 1) (by norm_num) hε rfl zero_le_one
  · have h16_gt : (1 : ℝ) < (16 : ℝ) ^ (1 / 4 : ℝ) := Real.one_lt_rpow (by norm_num) (by norm_num)
    have hε : (1 : ℝ) * (16 : ℝ) ^ (-(1 / 4 : ℝ)) ∈ Set.Ioo 0 1 := by
      rw [one_mul, Real.rpow_neg (by norm_num)]
      exact ⟨inv_pos.mpr (zero_lt_one.trans h16_gt), inv_lt_one_of_one_lt₀ h16_gt⟩
    exact ⟨16, inferInstance, (16 : ℝ) * 1 * (1 - 1 * (16 : ℝ) ^ (-(1 / 4 : ℝ))), 1, 1, 1 / 4,
      by norm_num, by norm_num, ⟨by norm_num, by norm_num⟩, hε.2, rfl,
      mmn_measureReal_idle_pos (n := 16) (mu := 1) (by norm_num) hε rfl,
      mmn_measureReal_waiting_pos (n := 16) (mu := 1) (by norm_num) hε rfl⟩

end Papers.arxiv_2306_10187

end
end
