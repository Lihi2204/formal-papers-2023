module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mumtaz Hussain, Junjie Shi, "An
   exponentially shrinking problem", arXiv:2302.10379, https://arxiv.org/abs/2302.10379v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.HausdorffDimension
public import Papers.arxiv_2302_10379.Defs

import Papers.arxiv_2302_10379.AdditiveShrinking

/-!
# Critical-Threshold Phenomenon at $h = \tau + 1$ for Exponentially Shrinking Sets

This module formalizes the two contrasting regimes at the critical logarithmic denominator-growth
threshold $h = \mathrm{logGrowthLiminf}(q) = \tau + 1$ for the homogeneous exponentially shrinking
Diophantine set $\Lambda_d^{\mathbf{0}}(\tau)$ in *An exponentially shrinking problem* by Mumtaz
Hussain and Junjie Shi (`arXiv:2302.10379v1`):

1. **Critical-threshold finiteness under uniform step bounds**: when $\tau > 0$, $8 < q_1^\tau$,
   and every step satisfies $\frac{1}{8} q_j^{\tau + 1} \le q_{j+1} \le \frac{1}{4} q_j^{\tau + 1}$
   for $j \ge 1$, the consecutive logarithmic ratio $\frac{\log q_{j+1}}{\log q_j}$ converges to
   $\tau + 1$ (so $\mathrm{logGrowthLiminf}(q) = \tau + 1$), yet adjacent approximation intervals at
   stage $j + 1$ separate so widely that each stage-$1$ interval determines at most one surviving
   coordinate in $[0, 1)$. Consequently $\Lambda_d^{\mathbf{0}}(\tau)$ is finite of cardinality at
   most $q_1^d$ and has Hausdorff dimension $0$.
2. **Positive Hausdorff dimension at the critical threshold via alternating growth**: when
   $\tau > 0$, $\eta > \tau + 1$, $q_j \ge 1$ for $j \ge 1$, even steps satisfy
   $\liminf_{k \to \infty} \frac{\log q_{2k+1}}{\log q_{2k}} = \tau + 1$,
   $q_{2k+1} \le \frac{1}{4} q_{2k}^{\tau + 1}$, and $q_{2k} \mid q_{2k+1}$, while odd steps
   satisfy $\liminf_{k \to \infty} \frac{\log q_{2k+2}}{\log q_{2k+1}} = \eta$, the full sequence
   still has critical exponent $\mathrm{logGrowthLiminf}(q) = \tau + 1$, whereas passing to the
   even-indexed subsequence $\bar{q}_k = q_{2k}$ at exponent $\hat{\tau} = \tau(2 + \tau)$ crosses
   above criticality ($\mathrm{logGrowthLiminf}(\bar{q}) \ge \eta(\tau + 1) > (\tau + 1)^2 =
   \hat{\tau} + 1$) and forces $\dim_H(\Lambda_d^{\mathbf{0}}(\tau)) > 0$ for every $d \ge 1$.
3. **Unconditional integer-sequence realizations**: for every $\tau > 0$ (and every
   $\eta > \tau + 1$), genuine integer sequences $(q_j)_{j \ge 1}$ satisfying all hypotheses of
   each regime exist under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2302_10379.tendsto_log_div_of_critical_bounds`,
  `Papers.arxiv_2302_10379.logGrowthLiminf_eq_of_critical_bounds`: limit and `logGrowthLiminf`
  evaluation $h = \tau + 1$ under $\frac{1}{8} q_j^{\tau + 1} \le q_{j+1} \le
  \frac{1}{4} q_j^{\tau + 1}$ and $8 < q_1^\tau$.
- `Papers.arxiv_2302_10379.finite_expShrinkingSet_zero_of_critical_bounds`,
  `Papers.arxiv_2302_10379.ncard_expShrinkingSet_zero_le_pow_of_critical_bounds`,
  `Papers.arxiv_2302_10379.dimH_expShrinkingSet_zero_eq_zero_of_critical_bounds`,
  `Papers.arxiv_2302_10379.finite_expShrinkingSet_one_zero_of_critical_bounds`: finiteness,
  sharp cardinality bound $\#\Lambda_d^{\mathbf{0}}(\tau) \le q_1^d$, and vanishing Hausdorff
  dimension under the critical-threshold step bounds.
- `Papers.arxiv_2302_10379.exists_seq_critical_finite`: existence of an integer sequence
  realizing the finite critical-threshold regime for every $\tau > 0$.
- `Papers.arxiv_2302_10379.logGrowthLiminf_eq_of_even_odd_growth`,
  `Papers.arxiv_2302_10379.le_dimH_expShrinkingSet_zero_of_even_odd_growth`,
  `Papers.arxiv_2302_10379.pos_dimH_expShrinkingSet_zero_of_even_odd_growth`,
  `Papers.arxiv_2302_10379.pos_dimH_expShrinkingSet_one_zero_of_even_odd_growth`: critical
  exponent $h = \tau + 1$, explicit Hausdorff-dimension lower bound via $\bar{q}_k = q_{2k}$, and
  strict positivity of $\dim_H(\Lambda_d^{\mathbf{0}}(\tau))$ under alternating even/odd growth.
- `Papers.arxiv_2302_10379.exists_seq_critical_pos_dimH`: existence of an integer sequence
  realizing the positive-dimension critical-threshold regime for every $\tau > 0$ and
  $\eta > \tau + 1$.

## Source correspondence

- `main.tex` (, item (1), lines 554--565):
  `Papers.arxiv_2302_10379.tendsto_log_div_of_critical_bounds`,
  `Papers.arxiv_2302_10379.logGrowthLiminf_eq_of_critical_bounds`,
  `Papers.arxiv_2302_10379.finite_expShrinkingSet_zero_of_critical_bounds`,
  `Papers.arxiv_2302_10379.ncard_expShrinkingSet_zero_le_pow_of_critical_bounds`,
  `Papers.arxiv_2302_10379.dimH_expShrinkingSet_zero_eq_zero_of_critical_bounds`,
  `Papers.arxiv_2302_10379.finite_expShrinkingSet_one_zero_of_critical_bounds`,
  `Papers.arxiv_2302_10379.exists_seq_critical_finite`.
- `main.tex` (, item (2), lines 566--594, and
  ): `Papers.arxiv_2302_10379.logGrowthLiminf_eq_of_even_odd_growth`,
  `Papers.arxiv_2302_10379.le_dimH_expShrinkingSet_zero_of_even_odd_growth`,
  `Papers.arxiv_2302_10379.pos_dimH_expShrinkingSet_zero_of_even_odd_growth`,
  `Papers.arxiv_2302_10379.pos_dimH_expShrinkingSet_one_zero_of_even_odd_growth`,
  `Papers.arxiv_2302_10379.exists_seq_critical_pos_dimH`.

## Formalization Notes

1. **Sharp initial threshold $8 < q_1^\tau$ in (1)**: line 555 states only
   $\frac{1}{8} q_j^{\tau + 1} \le q_{j+1} \le \frac{1}{4} q_j^{\tau + 1}$ before noting at line
   560 "if $q_1$ is large enough". At the boundary $q_1^\tau = 8$ (for instance $\tau = 1$ and
   $q_j \equiv 8$), the constant sequence satisfies $\frac{1}{8} q_j^2 = 8 \le q_{j+1} \le 16$, so
   $h = 1 \ne \tau + 1$ and $\Lambda_1^{\mathbf{0}}(1)$ contains non-degenerate open intervals
   (uncountable, $\dim_H = 1$). Requiring $8 < q_1^\tau$ strictly breaks stationarity, forces
   $q_j < q_{j+1}$ and $8 < q_j^\tau$ for all $j \ge 1$, and suffices for both $h = \tau + 1$ and
   $\#\Lambda_d^{\mathbf{0}}(\tau) \le q_1^d$.
2. **Stage-$1$ restriction in (2)**: line 591 writes an equality between
   $\Lambda_1^{\mathbf{0}}(\tau)$ and the $\bar{q}_k = q_{2k}$ shrinking set at exponent
   $\hat{\tau} = \tau(2 + \tau)$, omitting the initial $j = 1$ condition $\|q_1 x\| < q_1^{-\tau}$
   and treating the two-sided heuristic at line 588 as exact. Intersecting the $\bar{q}$-shrinking
   set with $(-\infty, q_1^{-(\tau + 1)})^d$ satisfies the $j = 1$ condition unconditionally while
   preserving full Hausdorff dimension via
   `Papers.arxiv_2302_10379.dimH_expShrinkingSet_zero_inter_Iio`.
-/

@[expose] public section

namespace Papers.arxiv_2302_10379

section LogSandwichHelpers

private lemma tendsto_log_div_of_rpow_sandwich {u v : ℕ → ℕ} {c₁ c₂ α : ℝ}
    (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hlog : Filter.Tendsto (fun k : ℕ ↦ Real.log (u k)) Filter.atTop Filter.atTop)
    (hstep : ∀ᶠ k : ℕ in Filter.atTop,
      2 ≤ u k ∧ c₁ * (u k : ℝ) ^ α ≤ (v k : ℝ) ∧ (v k : ℝ) ≤ c₂ * (u k : ℝ) ^ α) :
    Filter.Tendsto (fun k : ℕ ↦ Real.log (v k) / Real.log (u k)) Filter.atTop (nhds α) := by
  have hlo_tend : Filter.Tendsto
      (fun k : ℕ ↦ Real.log c₁ / Real.log (u k) + α) Filter.atTop (nhds α) := by
    simpa only [zero_add] using
      (tendsto_const_nhds.div_atTop hlog).add (tendsto_const_nhds (x := α))
  have hhi_tend : Filter.Tendsto
      (fun k : ℕ ↦ Real.log c₂ / Real.log (u k) + α) Filter.atTop (nhds α) := by
    simpa only [zero_add] using
      (tendsto_const_nhds.div_atTop hlog).add (tendsto_const_nhds (x := α))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_tend hhi_tend ?_ ?_
  · filter_upwards [hstep] with k ⟨hu2, hlo, _⟩
    have hu_pos : (0 : ℝ) < u k := by positivity
    have hpow_pos : 0 < (u k : ℝ) ^ α := Real.rpow_pos_of_pos hu_pos α
    have hlog_pos : 0 < Real.log (u k) :=
      Real.log_pos (by exact_mod_cast (show 1 < u k by omega))
    have hlog_le : Real.log c₁ + α * Real.log (u k) ≤ Real.log (v k) := by
      rw [← Real.log_rpow hu_pos, ← Real.log_mul hc₁.ne' hpow_pos.ne']
      exact Real.log_le_log (mul_pos hc₁ hpow_pos) hlo
    calc Real.log c₁ / Real.log (u k) + α
        = (Real.log c₁ + α * Real.log (u k)) / Real.log (u k) := by
          rw [add_div, mul_div_cancel_right₀ α hlog_pos.ne']
      _ ≤ Real.log (v k) / Real.log (u k) := div_le_div_of_nonneg_right hlog_le hlog_pos.le
  · filter_upwards [hstep] with k ⟨hu2, hlo, hhi⟩
    have hu_pos : (0 : ℝ) < u k := by positivity
    have hpow_pos : 0 < (u k : ℝ) ^ α := Real.rpow_pos_of_pos hu_pos α
    have hv_pos : (0 : ℝ) < v k := (mul_pos hc₁ hpow_pos).trans_le hlo
    have hlog_pos : 0 < Real.log (u k) :=
      Real.log_pos (by exact_mod_cast (show 1 < u k by omega))
    have hlog_le : Real.log (v k) ≤ Real.log c₂ + α * Real.log (u k) := by
      rw [← Real.log_rpow hu_pos, ← Real.log_mul hc₂.ne' hpow_pos.ne']
      exact Real.log_le_log hv_pos hhi
    calc Real.log (v k) / Real.log (u k)
        ≤ (Real.log c₂ + α * Real.log (u k)) / Real.log (u k) :=
          div_le_div_of_nonneg_right hlog_le hlog_pos.le
      _ = Real.log c₂ / Real.log (u k) + α := by
          rw [add_div, mul_div_cancel_right₀ α hlog_pos.ne']

private lemma liminf_ereal_eq_of_tendsto {f : ℕ → ℝ} {α : ℝ}
    (h : Filter.Tendsto f Filter.atTop (nhds α)) :
    Filter.liminf (fun k : ℕ ↦ ((f k : ℝ) : EReal)) Filter.atTop = (α : EReal) :=
  ((EReal.continuous_coe_iff.mpr continuous_id).tendsto α).comp h |>.liminf_eq

private lemma two_le_of_eight_lt_rpow {m : ℕ} {τ : ℝ} (hτ : 0 < τ) (hm : 8 < (m : ℝ) ^ τ) :
    2 ≤ m := by
  by_contra hlt
  interval_cases m
  · rw [Nat.cast_zero, Real.zero_rpow hτ.ne'] at hm
    linarith
  · rw [Nat.cast_one, Real.one_rpow] at hm
    linarith

end LogSandwichHelpers

/-! ### Part (1): Critical-threshold finiteness under uniform step bounds -/

section CriticalFinitenessHelpers

private lemma lt_of_eight_lt_rpow_of_eighth_le {a b : ℕ} {τ : ℝ}
    (ha2 : 2 ≤ a) (haτ : 8 < (a : ℝ) ^ τ)
    (hlo : (1 / 8 : ℝ) * (a : ℝ) ^ (τ + 1) ≤ (b : ℝ)) : a < b := by
  have ha_pos : (0 : ℝ) < a := by positivity
  have hltR : (a : ℝ) < b := by
    calc (a : ℝ)
        = (1 / 8 : ℝ) * 8 * (a : ℝ) := by ring
      _ < (1 / 8 : ℝ) * (a : ℝ) ^ τ * (a : ℝ) :=
          mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left haτ (by positivity)) ha_pos
      _ = (1 / 8 : ℝ) * (a : ℝ) ^ (τ + 1) := by
          rw [mul_assoc, ← Real.rpow_add_one ha_pos.ne' τ]
      _ ≤ (b : ℝ) := hlo
  exact_mod_cast hltR

private lemma step_growth_of_critical_bounds {q : ℕ → ℕ} {τ : ℝ}
    (hτ : 0 < τ) (hq1τ : 8 < (q 1 : ℝ) ^ τ)
    (hbounds : ∀ j : ℕ, 1 ≤ j →
      (1 / 8 : ℝ) * (q j : ℝ) ^ (τ + 1) ≤ (q (j + 1) : ℝ) ∧
        (q (j + 1) : ℝ) ≤ (1 / 4 : ℝ) * (q j : ℝ) ^ (τ + 1)) :
    ∀ j : ℕ, 1 ≤ j →
      j + 1 ≤ q j ∧ 2 ≤ q j ∧ 8 < (q j : ℝ) ^ τ ∧ q j < q (j + 1) := by
  have hmain : ∀ j : ℕ, 1 ≤ j → j + 1 ≤ q j ∧ 8 < (q j : ℝ) ^ τ := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact ⟨two_le_of_eight_lt_rpow hτ hq1τ, hq1τ⟩
    | succ j hj ih =>
      have hltN : q j < q (j + 1) :=
        lt_of_eight_lt_rpow_of_eighth_le (by omega) ih.2 (hbounds j hj).1
      have hqj_pos : (0 : ℝ) < q j := Nat.cast_pos.mpr (by omega)
      have hleR : (q j : ℝ) ≤ q (j + 1) := by exact_mod_cast hltN.le
      exact ⟨by omega, ih.2.trans_le (Real.rpow_le_rpow hqj_pos.le hleR hτ.le)⟩
  intro j hj
  obtain ⟨hj_le, hjτ⟩ := hmain j hj
  exact ⟨hj_le, by omega, hjτ,
    lt_of_eight_lt_rpow_of_eighth_le (by omega) hjτ (hbounds j hj).1⟩

private lemma tendsto_log_atTop_of_critical_bounds {q : ℕ → ℕ} {τ : ℝ}
    (hτ : 0 < τ) (hq1τ : 8 < (q 1 : ℝ) ^ τ)
    (hbounds : ∀ j : ℕ, 1 ≤ j →
      (1 / 8 : ℝ) * (q j : ℝ) ^ (τ + 1) ≤ (q (j + 1) : ℝ) ∧
        (q (j + 1) : ℝ) ≤ (1 / 4 : ℝ) * (q j : ℝ) ^ (τ + 1)) :
    Filter.Tendsto (fun j : ℕ ↦ Real.log (q j)) Filter.atTop Filter.atTop := by
  have hstep := step_growth_of_critical_bounds hτ hq1τ hbounds
  have hq_tend : Filter.Tendsto q Filter.atTop Filter.atTop := by
    refine Filter.tendsto_atTop_mono' Filter.atTop ?_ (Filter.tendsto_add_atTop_nat 1)
    filter_upwards [Filter.eventually_ge_atTop 1] with j hj
    exact (hstep j hj).1
  exact Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hq_tend)

private def critCoordSet (q : ℕ → ℕ) (τ : ℝ) : Set ℝ :=
  {y : ℝ | y ∈ Set.Ico (0 : ℝ) 1 ∧
    ∀ j : ℕ, 1 ≤ j → Real.distInt ((q j : ℝ) * y) < (q j : ℝ) ^ (-τ)}

private lemma exists_approx_seq_of_mem_critCoordSet {q : ℕ → ℕ} {τ y : ℝ}
    (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j) (hy : y ∈ critCoordSet q τ) :
    ∃ p : ℕ → ℤ, ∀ j : ℕ, 1 ≤ j →
      |(q j : ℝ) * y - (p j : ℝ)| < (q j : ℝ) ^ (-τ) ∧
        |y - (p j : ℝ) / (q j : ℝ)| < (q j : ℝ) ^ (-(τ + 1)) := by
  have hex : ∀ j : ℕ, ∃ p : ℤ,
      1 ≤ j → |(q j : ℝ) * y - (p : ℝ)| < (q j : ℝ) ^ (-τ) ∧
        |y - (p : ℝ) / (q j : ℝ)| < (q j : ℝ) ^ (-(τ + 1)) := by
    intro j
    by_cases hj : 1 ≤ j
    · obtain ⟨p, hp⟩ := distInt_lt_iff.mp (hy.2 j hj)
      have hqj_pos : (0 : ℝ) < q j := Nat.cast_pos.mpr (hq j hj)
      refine ⟨p, fun _ ↦ ⟨hp, ?_⟩⟩
      have hsub : y - (p : ℝ) / (q j : ℝ) = ((q j : ℝ) * y - (p : ℝ)) / (q j : ℝ) := by
        field_simp [hqj_pos.ne']
      have hrpow : (q j : ℝ) ^ (-τ) / (q j : ℝ) = (q j : ℝ) ^ (-(τ + 1)) := by
        rw [div_eq_iff hqj_pos.ne', ← Real.rpow_add_one hqj_pos.ne']
        congr 1
        ring
      rw [hsub, abs_div, abs_of_pos hqj_pos, ← hrpow]
      exact div_lt_div_of_pos_right hp hqj_pos
    · exact ⟨0, fun h ↦ absurd h hj⟩
  choose p hp using hex
  exact ⟨p, hp⟩

private lemma eq_of_forall_abs_sub_div_lt_of_critical_bounds {q : ℕ → ℕ} {τ y z : ℝ}
    {p r : ℕ → ℤ} (hτ : 0 < τ) (hq1τ : 8 < (q 1 : ℝ) ^ τ)
    (hbounds : ∀ j : ℕ, 1 ≤ j →
      (1 / 8 : ℝ) * (q j : ℝ) ^ (τ + 1) ≤ (q (j + 1) : ℝ) ∧
        (q (j + 1) : ℝ) ≤ (1 / 4 : ℝ) * (q j : ℝ) ^ (τ + 1))
    (hy : ∀ j : ℕ, 1 ≤ j → |y - (p j : ℝ) / (q j : ℝ)| < (q j : ℝ) ^ (-(τ + 1)))
    (hz : ∀ j : ℕ, 1 ≤ j → |z - (r j : ℝ) / (q j : ℝ)| < (q j : ℝ) ^ (-(τ + 1)))
    (hp1 : p 1 = r 1) : y = z := by
  have hstep := step_growth_of_critical_bounds hτ hq1τ hbounds
  have hpr : ∀ j : ℕ, 1 ≤ j → p j = r j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => exact hp1
    | succ j hj ih =>
      have hqj_pos : (0 : ℝ) < q j := Nat.cast_pos.mpr (by have := (hstep j hj).2.1; omega)
      have hqj1_pos : (0 : ℝ) < q (j + 1) :=
        Nat.cast_pos.mpr (by have := (hstep (j + 1) (by omega)).2.1; omega)
      have hyz : |y - z| < 2 * (q j : ℝ) ^ (-(τ + 1)) := by
        have htri := abs_sub_le y ((p j : ℝ) / (q j : ℝ)) z
        have hyj := hy j hj
        rw [abs_sub_comm ((p j : ℝ) / (q j : ℝ)) z, ih] at htri
        rw [ih] at hyj
        linarith [hz j hj]
      have hdiv_diff :
          |(p (j + 1) : ℝ) / (q (j + 1) : ℝ) - (r (j + 1) : ℝ) / (q (j + 1) : ℝ)| <
            2 * (q j : ℝ) ^ (-(τ + 1)) + 2 * (q (j + 1) : ℝ) ^ (-(τ + 1)) := by
        have htri1 := abs_sub_le ((p (j + 1) : ℝ) / (q (j + 1) : ℝ)) y
          ((r (j + 1) : ℝ) / (q (j + 1) : ℝ))
        have htri2 := abs_sub_le y z ((r (j + 1) : ℝ) / (q (j + 1) : ℝ))
        rw [abs_sub_comm ((p (j + 1) : ℝ) / (q (j + 1) : ℝ)) y] at htri1
        linarith [hy (j + 1) (by omega), hz (j + 1) (by omega)]
      have hterm1 : (q (j + 1) : ℝ) * (2 * (q j : ℝ) ^ (-(τ + 1))) ≤ 1 / 2 := by
        calc (q (j + 1) : ℝ) * (2 * (q j : ℝ) ^ (-(τ + 1)))
            ≤ ((1 / 4 : ℝ) * (q j : ℝ) ^ (τ + 1)) * (2 * (q j : ℝ) ^ (-(τ + 1))) :=
              mul_le_mul_of_nonneg_right (hbounds j hj).2 (by positivity)
          _ = (1 / 2 : ℝ) * ((q j : ℝ) ^ (τ + 1) * (q j : ℝ) ^ (-(τ + 1))) := by ring
          _ = 1 / 2 := by rw [← Real.rpow_add hqj_pos, add_neg_cancel, Real.rpow_zero, mul_one]
      have hterm2 : (q (j + 1) : ℝ) * (2 * (q (j + 1) : ℝ) ^ (-(τ + 1))) < 1 / 4 := by
        have hrpow :
            (q (j + 1) : ℝ) ^ (-(τ + 1)) * (q (j + 1) : ℝ) = (q (j + 1) : ℝ) ^ (-τ) := by
          rw [← Real.rpow_add_one hqj1_pos.ne']
          congr 1
          ring
        have hmul_eq :
            (q (j + 1) : ℝ) * (2 * (q (j + 1) : ℝ) ^ (-(τ + 1))) =
              2 * (q (j + 1) : ℝ) ^ (-τ) := by
          calc (q (j + 1) : ℝ) * (2 * (q (j + 1) : ℝ) ^ (-(τ + 1)))
              = 2 * ((q (j + 1) : ℝ) ^ (-(τ + 1)) * (q (j + 1) : ℝ)) := by ring
            _ = 2 * (q (j + 1) : ℝ) ^ (-τ) := by rw [hrpow]
        have hqj1τ : 8 < (q (j + 1) : ℝ) ^ τ := (hstep (j + 1) (by omega)).2.2.1
        have hinv : (q (j + 1) : ℝ) ^ (-τ) < 1 / 8 := by
          rw [Real.rpow_neg hqj1_pos.le, one_div]
          exact inv_strictAnti₀ (by positivity) hqj1τ
        linarith
      have hint_lt : |(p (j + 1) : ℝ) - (r (j + 1) : ℝ)| < 1 := by
        have hsub_eq :
            (p (j + 1) : ℝ) - (r (j + 1) : ℝ) =
              (q (j + 1) : ℝ) *
                ((p (j + 1) : ℝ) / (q (j + 1) : ℝ) - (r (j + 1) : ℝ) / (q (j + 1) : ℝ)) := by
          field_simp [hqj1_pos.ne']
        rw [hsub_eq, abs_mul, abs_of_pos hqj1_pos]
        have hmul_lt := mul_lt_mul_of_pos_left hdiv_diff hqj1_pos
        rw [mul_add] at hmul_lt
        linarith
      obtain ⟨hlo, hhi⟩ := abs_lt.mp hint_lt
      have hloZ : (-1 : ℤ) < p (j + 1) - r (j + 1) := by exact_mod_cast hlo
      have hhiZ : p (j + 1) - r (j + 1) < 1 := by exact_mod_cast hhi
      omega
  have hqR_tend : Filter.Tendsto (fun j : ℕ ↦ (q j : ℝ)) Filter.atTop Filter.atTop := by
    have hq_tend : Filter.Tendsto q Filter.atTop Filter.atTop := by
      refine Filter.tendsto_atTop_mono' Filter.atTop ?_ (Filter.tendsto_add_atTop_nat 1)
      filter_upwards [Filter.eventually_ge_atTop 1] with j hj
      exact (hstep j hj).1
    exact tendsto_natCast_atTop_atTop.comp hq_tend
  have hrhs_tend :
      Filter.Tendsto (fun j : ℕ ↦ 2 * (q j : ℝ) ^ (-(τ + 1))) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      ((tendsto_rpow_neg_atTop (by linarith : 0 < τ + 1)).comp hqR_tend).const_mul 2
  have habs_le : |y - z| ≤ 0 := by
    refine ge_of_tendsto hrhs_tend ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with j hj
    have htri := abs_sub_le y ((p j : ℝ) / (q j : ℝ)) z
    have hyj := hy j hj
    rw [abs_sub_comm ((p j : ℝ) / (q j : ℝ)) z, hpr j hj] at htri
    rw [hpr j hj] at hyj
    linarith [hz j hj]
  exact sub_eq_zero.mp (abs_nonpos_iff.mp habs_le)

private lemma exists_injective_critCoordSet_fin {q : ℕ → ℕ} {τ : ℝ}
    (hτ : 0 < τ) (hq1τ : 8 < (q 1 : ℝ) ^ τ)
    (hbounds : ∀ j : ℕ, 1 ≤ j →
      (1 / 8 : ℝ) * (q j : ℝ) ^ (τ + 1) ≤ (q (j + 1) : ℝ) ∧
        (q (j + 1) : ℝ) ≤ (1 / 4 : ℝ) * (q j : ℝ) ^ (τ + 1)) :
    ∃ f : critCoordSet q τ → Fin (q 1), Function.Injective f := by
  have hstep := step_growth_of_critical_bounds hτ hq1τ hbounds
  have hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j := fun j hj ↦ by have := (hstep j hj).2.1; omega
  have hex : ∀ y : critCoordSet q τ, ∃ p : ℕ → ℤ, ∀ j : ℕ, 1 ≤ j →
      |(q j : ℝ) * (y : ℝ) - (p j : ℝ)| < (q j : ℝ) ^ (-τ) ∧
        |(y : ℝ) - (p j : ℝ) / (q j : ℝ)| < (q j : ℝ) ^ (-(τ + 1)) :=
    fun y ↦ exists_approx_seq_of_mem_critCoordSet hq y.2
  choose p hp using hex
  have hp1_bounds : ∀ y : critCoordSet q τ, 0 ≤ p y 1 ∧ p y 1 < (q 1 : ℤ) := by
    intro y
    have hq1_pos : (0 : ℝ) < q 1 := Nat.cast_pos.mpr (hq 1 le_rfl)
    have hpow_lt_one : (q 1 : ℝ) ^ (-τ) < 1 := by
      rw [Real.rpow_neg hq1_pos.le]
      exact (inv_strictAnti₀ (by positivity) hq1τ).trans (by norm_num)
    have habs1 : |(q 1 : ℝ) * (y : ℝ) - (p y 1 : ℝ)| < 1 :=
      ((hp y 1 le_rfl).1).trans hpow_lt_one
    have hy_nonneg : 0 ≤ (y : ℝ) := y.2.1.1
    have hy_lt_one : (y : ℝ) < 1 := y.2.1.2
    have hmul_nonneg : 0 ≤ (q 1 : ℝ) * (y : ℝ) := mul_nonneg hq1_pos.le hy_nonneg
    have hmul_lt : (q 1 : ℝ) * (y : ℝ) < (q 1 : ℝ) := by nlinarith
    obtain ⟨hlo, hhi⟩ := abs_lt.mp habs1
    have hp1_gt : (-1 : ℝ) < (p y 1 : ℝ) := by linarith
    have hp1_lt_succ : (p y 1 : ℝ) < (q 1 : ℝ) + 1 := by linarith
    have hp1_nonneg : 0 ≤ p y 1 := by
      have : (-1 : ℤ) < p y 1 := by exact_mod_cast hp1_gt
      omega
    have hp1_le : p y 1 ≤ (q 1 : ℤ) := by
      have : p y 1 < (q 1 : ℤ) + 1 := by exact_mod_cast hp1_lt_succ
      omega
    have hp1_ne : p y 1 ≠ (q 1 : ℤ) := by
      intro heq
      have hone : ∀ j : ℕ, 1 ≤ j →
          |(1 : ℝ) - ((q j : ℤ) : ℝ) / (q j : ℝ)| < (q j : ℝ) ^ (-(τ + 1)) := by
        intro j hj
        have hqj_pos : (0 : ℝ) < q j := Nat.cast_pos.mpr (hq j hj)
        rw [Int.cast_natCast, div_self hqj_pos.ne', sub_self, abs_zero]
        exact Real.rpow_pos_of_pos hqj_pos _
      have hy_eq_one : (y : ℝ) = 1 :=
        eq_of_forall_abs_sub_div_lt_of_critical_bounds hτ hq1τ hbounds
          (fun j hj ↦ (hp y j hj).2) hone heq
      linarith
    exact ⟨hp1_nonneg, lt_of_le_of_ne hp1_le hp1_ne⟩
  refine ⟨fun y ↦ ⟨(p y 1).toNat, ?_⟩, ?_⟩
  · have ⟨h0, hlt⟩ := hp1_bounds y
    omega
  · intro y z hyz
    have htoNat : (p y 1).toNat = (p z 1).toNat := Fin.ext_iff.mp hyz
    have hp1_eq : p y 1 = p z 1 := by
      have hy0 := (hp1_bounds y).1
      have hz0 := (hp1_bounds z).1
      omega
    exact Subtype.ext <|
      eq_of_forall_abs_sub_div_lt_of_critical_bounds hτ hq1τ hbounds
        (fun j hj ↦ (hp y j hj).2) (fun j hj ↦ (hp z j hj).2) hp1_eq

private lemma exists_injective_expShrinkingSet_zero_fun (d : ℕ) {q : ℕ → ℕ} {τ : ℝ}
    (hτ : 0 < τ) (hq1τ : 8 < (q 1 : ℝ) ^ τ)
    (hbounds : ∀ j : ℕ, 1 ≤ j →
      (1 / 8 : ℝ) * (q j : ℝ) ^ (τ + 1) ≤ (q (j + 1) : ℝ) ∧
        (q (j + 1) : ℝ) ≤ (1 / 4 : ℝ) * (q j : ℝ) ^ (τ + 1)) :
    ∃ F : expShrinkingSet d q 0 τ → (Fin d → Fin (q 1)), Function.Injective F := by
  obtain ⟨f, hf⟩ := exists_injective_critCoordSet_fin hτ hq1τ hbounds
  have hcoord : ∀ x ∈ expShrinkingSet d q 0 τ, ∀ i : Fin d, x i ∈ critCoordSet q τ := by
    intro x hx i
    rw [mem_expShrinkingSet, mem_unitHalfOpenCube] at hx
    refine ⟨hx.1 i, fun j hj ↦ ?_⟩
    simpa only [PiLp.zero_apply, sub_zero] using hx.2 j hj i
  refine ⟨fun x i ↦ f ⟨(x : EuclideanSpace ℝ (Fin d)) i, hcoord x.1 x.2 i⟩, ?_⟩
  intro x z hxz
  apply Subtype.ext
  ext i
  exact Subtype.ext_iff.mp (hf (congr_fun hxz i))

end CriticalFinitenessHelpers

/-- If $\tau > 0$, $8 < q_1^\tau$, and
$\frac{1}{8} q_j^{\tau + 1} \le q_{j+1} \le \frac{1}{4} q_j^{\tau + 1}$ for every $j \ge 1$, then
the consecutive logarithmic denominator ratios $\frac{\log q_{j+1}}{\log q_j}$ converge to
$\tau + 1$ as $j \to \infty$. -/
theorem tendsto_log_div_of_critical_bounds {q : ℕ → ℕ} {τ : ℝ}
    (hτ : 0 < τ) (hq1τ : 8 < (q 1 : ℝ) ^ τ)
    (hbounds : ∀ j : ℕ, 1 ≤ j →
      (1 / 8 : ℝ) * (q j : ℝ) ^ (τ + 1) ≤ (q (j + 1) : ℝ) ∧
        (q (j + 1) : ℝ) ≤ (1 / 4 : ℝ) * (q j : ℝ) ^ (τ + 1)) :
    Filter.Tendsto (fun j : ℕ ↦ Real.log (q (j + 1)) / Real.log (q j))
      Filter.atTop (nhds (τ + 1)) := by
  have hstep := step_growth_of_critical_bounds hτ hq1τ hbounds
  refine tendsto_log_div_of_rpow_sandwich (c₁ := 1 / 8) (c₂ := 1 / 4) (by norm_num) (by norm_num)
    (tendsto_log_atTop_of_critical_bounds hτ hq1τ hbounds) ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with j hj
  exact ⟨(hstep j hj).2.1, (hbounds j hj).1, (hbounds j hj).2⟩

/-- If $\tau > 0$, $8 < q_1^\tau$, and
$\frac{1}{8} q_j^{\tau + 1} \le q_{j+1} \le \frac{1}{4} q_j^{\tau + 1}$ for every $j \ge 1$, then
`Papers.arxiv_2302_10379.logGrowthLiminf` evaluates to the critical threshold $\tau + 1$. -/
theorem logGrowthLiminf_eq_of_critical_bounds {q : ℕ → ℕ} {τ : ℝ}
    (hτ : 0 < τ) (hq1τ : 8 < (q 1 : ℝ) ^ τ)
    (hbounds : ∀ j : ℕ, 1 ≤ j →
      (1 / 8 : ℝ) * (q j : ℝ) ^ (τ + 1) ≤ (q (j + 1) : ℝ) ∧
        (q (j + 1) : ℝ) ≤ (1 / 4 : ℝ) * (q j : ℝ) ^ (τ + 1)) :
    logGrowthLiminf q = ((τ + 1 : ℝ) : EReal) := by
  rw [logGrowthLiminf_def]
  exact liminf_ereal_eq_of_tendsto (tendsto_log_div_of_critical_bounds hτ hq1τ hbounds)

/-- For every dimension $d \in \mathbb{N}$, if $\tau > 0$, $8 < q_1^\tau$, and
$\frac{1}{8} q_j^{\tau + 1} \le q_{j+1} \le \frac{1}{4} q_j^{\tau + 1}$ for all $j \ge 1$, then the
homogeneous exponentially shrinking set $\Lambda_d^{\mathbf{0}}(\tau)$ is finite. -/
theorem finite_expShrinkingSet_zero_of_critical_bounds (d : ℕ) {q : ℕ → ℕ} {τ : ℝ}
    (hτ : 0 < τ) (hq1τ : 8 < (q 1 : ℝ) ^ τ)
    (hbounds : ∀ j : ℕ, 1 ≤ j →
      (1 / 8 : ℝ) * (q j : ℝ) ^ (τ + 1) ≤ (q (j + 1) : ℝ) ∧
        (q (j + 1) : ℝ) ≤ (1 / 4 : ℝ) * (q j : ℝ) ^ (τ + 1)) :
    (expShrinkingSet d q 0 τ).Finite := by
  obtain ⟨F, hF⟩ := exists_injective_expShrinkingSet_zero_fun d hτ hq1τ hbounds
  have : Finite (expShrinkingSet d q 0 τ) := Finite.of_injective F hF
  exact Set.toFinite _

/-- For every dimension $d \in \mathbb{N}$, if $\tau > 0$, $8 < q_1^\tau$, and
$\frac{1}{8} q_j^{\tau + 1} \le q_{j+1} \le \frac{1}{4} q_j^{\tau + 1}$ for all $j \ge 1$, then the
homogeneous exponentially shrinking set $\Lambda_d^{\mathbf{0}}(\tau)$ contains at most $q_1^d$
points. -/
theorem ncard_expShrinkingSet_zero_le_pow_of_critical_bounds (d : ℕ) {q : ℕ → ℕ} {τ : ℝ}
    (hτ : 0 < τ) (hq1τ : 8 < (q 1 : ℝ) ^ τ)
    (hbounds : ∀ j : ℕ, 1 ≤ j →
      (1 / 8 : ℝ) * (q j : ℝ) ^ (τ + 1) ≤ (q (j + 1) : ℝ) ∧
        (q (j + 1) : ℝ) ≤ (1 / 4 : ℝ) * (q j : ℝ) ^ (τ + 1)) :
    (expShrinkingSet d q 0 τ).ncard ≤ q 1 ^ d := by
  obtain ⟨F, hF⟩ := exists_injective_expShrinkingSet_zero_fun d hτ hq1τ hbounds
  calc (expShrinkingSet d q 0 τ).ncard
      = Nat.card (expShrinkingSet d q 0 τ) := Set.ncard_def _
    _ ≤ Nat.card (Fin d → Fin (q 1)) := Nat.card_le_card_of_injective F hF
    _ = q 1 ^ d := by simp [Nat.card_eq_fintype_card]

/-- For every dimension $d \in \mathbb{N}$, if $\tau > 0$, $8 < q_1^\tau$, and
$\frac{1}{8} q_j^{\tau + 1} \le q_{j+1} \le \frac{1}{4} q_j^{\tau + 1}$ for all $j \ge 1$, then the
homogeneous exponentially shrinking set $\Lambda_d^{\mathbf{0}}(\tau)$ has Hausdorff dimension $0$.
-/
theorem dimH_expShrinkingSet_zero_eq_zero_of_critical_bounds (d : ℕ) {q : ℕ → ℕ} {τ : ℝ}
    (hτ : 0 < τ) (hq1τ : 8 < (q 1 : ℝ) ^ τ)
    (hbounds : ∀ j : ℕ, 1 ≤ j →
      (1 / 8 : ℝ) * (q j : ℝ) ^ (τ + 1) ≤ (q (j + 1) : ℝ) ∧
        (q (j + 1) : ℝ) ≤ (1 / 4 : ℝ) * (q j : ℝ) ^ (τ + 1)) :
    dimH (expShrinkingSet d q 0 τ) = 0 :=
  (finite_expShrinkingSet_zero_of_critical_bounds d hτ hq1τ hbounds).countable.dimH_zero

/-- One-dimensional specialization under $\tau > 0$, $8 < q_1^\tau$, and
$\frac{1}{8} q_j^{\tau + 1} \le q_{j+1} \le \frac{1}{4} q_j^{\tau + 1}$ ($j \ge 1$): the
homogeneous shrinking set $\Lambda_1^{\mathbf{0}}(\tau)$ is finite and has cardinality at most
$q_1$. -/
theorem finite_expShrinkingSet_one_zero_of_critical_bounds {q : ℕ → ℕ} {τ : ℝ}
    (hτ : 0 < τ) (hq1τ : 8 < (q 1 : ℝ) ^ τ)
    (hbounds : ∀ j : ℕ, 1 ≤ j →
      (1 / 8 : ℝ) * (q j : ℝ) ^ (τ + 1) ≤ (q (j + 1) : ℝ) ∧
        (q (j + 1) : ℝ) ≤ (1 / 4 : ℝ) * (q j : ℝ) ^ (τ + 1)) :
    (expShrinkingSet 1 q 0 τ).Finite ∧ (expShrinkingSet 1 q 0 τ).ncard ≤ q 1 :=
  ⟨finite_expShrinkingSet_zero_of_critical_bounds 1 hτ hq1τ hbounds,
    by simpa only [pow_one] using
      ncard_expShrinkingSet_zero_le_pow_of_critical_bounds 1 hτ hq1τ hbounds⟩

/-- For every $\tau > 0$, there exists an integer sequence $(q_j)_{j \ge 1}$ satisfying
$8 < q_1^\tau$ and $\frac{1}{8} q_j^{\tau + 1} \le q_{j+1} \le \frac{1}{4} q_j^{\tau + 1}$ for all
$j \ge 1$, so that $\mathrm{logGrowthLiminf}(q) = \tau + 1$ and $\Lambda_1^{\mathbf{0}}(\tau)$ is
finite. -/
theorem exists_seq_critical_finite {τ : ℝ} (hτ : 0 < τ) :
    ∃ q : ℕ → ℕ,
      8 < (q 1 : ℝ) ^ τ ∧
      (∀ j : ℕ, 1 ≤ j →
        (1 / 8 : ℝ) * (q j : ℝ) ^ (τ + 1) ≤ (q (j + 1) : ℝ) ∧
          (q (j + 1) : ℝ) ≤ (1 / 4 : ℝ) * (q j : ℝ) ^ (τ + 1)) ∧
      logGrowthLiminf q = ((τ + 1 : ℝ) : EReal) ∧
      (expShrinkingSet 1 q 0 τ).Finite := by
  obtain ⟨q₀, hq₀τ⟩ :=
    (((tendsto_rpow_atTop hτ).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 8).exists
  let q : ℕ → ℕ := fun j ↦
    Nat.rec (motive := fun _ ↦ ℕ) q₀ (fun _ m ↦ ⌊(1 / 4 : ℝ) * (m : ℝ) ^ (τ + 1)⌋₊) j
  have hfl : ∀ m : ℕ, 8 < (m : ℝ) ^ τ →
      (1 / 8 : ℝ) * (m : ℝ) ^ (τ + 1) ≤ (⌊(1 / 4 : ℝ) * (m : ℝ) ^ (τ + 1)⌋₊ : ℝ) ∧
        (⌊(1 / 4 : ℝ) * (m : ℝ) ^ (τ + 1)⌋₊ : ℝ) ≤ (1 / 4 : ℝ) * (m : ℝ) ^ (τ + 1) := by
    intro m hmτ
    have hm2 : 2 ≤ m := two_le_of_eight_lt_rpow hτ hmτ
    have hm_pos : (0 : ℝ) < m := by positivity
    have hmR : (2 : ℝ) ≤ m := by exact_mod_cast hm2
    have hx_gt : 16 < (m : ℝ) ^ (τ + 1) := by
      rw [Real.rpow_add_one hm_pos.ne' τ]
      nlinarith [hmτ]
    have hhi : (⌊(1 / 4 : ℝ) * (m : ℝ) ^ (τ + 1)⌋₊ : ℝ) ≤ (1 / 4 : ℝ) * (m : ℝ) ^ (τ + 1) :=
      Nat.floor_le (by positivity)
    have hgt : (1 / 4 : ℝ) * (m : ℝ) ^ (τ + 1) - 1 < (⌊(1 / 4 : ℝ) * (m : ℝ) ^ (τ + 1)⌋₊ : ℝ) :=
      Nat.sub_one_lt_floor _
    exact ⟨by linarith, hhi⟩
  have hqτ : ∀ j : ℕ, 8 < (q j : ℝ) ^ τ := by
    intro j
    induction j with
    | zero => exact hq₀τ
    | succ j ih =>
      have hqj2 : 2 ≤ q j := two_le_of_eight_lt_rpow hτ ih
      have hqj_pos : (0 : ℝ) < q j := by positivity
      have hlt : q j < q (j + 1) := lt_of_eight_lt_rpow_of_eighth_le hqj2 ih (hfl (q j) ih).1
      have hleR : (q j : ℝ) ≤ q (j + 1) := by exact_mod_cast hlt.le
      exact ih.trans_le (Real.rpow_le_rpow hqj_pos.le hleR hτ.le)
  have hq1τ : 8 < (q 1 : ℝ) ^ τ := hqτ 1
  have hbounds : ∀ j : ℕ, 1 ≤ j →
      (1 / 8 : ℝ) * (q j : ℝ) ^ (τ + 1) ≤ (q (j + 1) : ℝ) ∧
        (q (j + 1) : ℝ) ≤ (1 / 4 : ℝ) * (q j : ℝ) ^ (τ + 1) :=
    fun j _ ↦ hfl (q j) (hqτ j)
  exact ⟨q, hq1τ, hbounds, logGrowthLiminf_eq_of_critical_bounds hτ hq1τ hbounds,
    finite_expShrinkingSet_zero_of_critical_bounds 1 hτ hq1τ hbounds⟩

/-! ### Part (2): Positive Hausdorff dimension at $h = \tau + 1$ via alternating growth -/

section AlternatingGrowthHelpers

private lemma eventually_nat_iff_even_and_odd {P : ℕ → Prop} :
    (∀ᶠ j : ℕ in Filter.atTop, P j) ↔
      (∀ᶠ k : ℕ in Filter.atTop, P (2 * k)) ∧ (∀ᶠ k : ℕ in Filter.atTop, P (2 * k + 1)) := by
  simp only [Filter.eventually_atTop]
  constructor
  · rintro ⟨N, hN⟩
    exact ⟨⟨N, fun k hk ↦ hN (2 * k) (by omega)⟩, ⟨N, fun k hk ↦ hN (2 * k + 1) (by omega)⟩⟩
  · rintro ⟨⟨K₁, hK₁⟩, ⟨K₂, hK₂⟩⟩
    refine ⟨2 * max K₁ K₂, fun j hj ↦ ?_⟩
    let k : ℕ := j / 2
    have hk₁ : K₁ ≤ k := by omega
    have hk₂ : K₂ ≤ k := by omega
    rcases Nat.mod_two_eq_zero_or_one j with hmod | hmod
    · have hj_eq : j = 2 * k := by omega
      rw [hj_eq]
      exact hK₁ k hk₁
    · have hj_eq : j = 2 * k + 1 := by omega
      rw [hj_eq]
      exact hK₂ k hk₂

private lemma liminf_ereal_eq_min_even_odd (f : ℕ → EReal) :
    Filter.liminf f Filter.atTop =
      min (Filter.liminf (fun k : ℕ ↦ f (2 * k)) Filter.atTop)
        (Filter.liminf (fun k : ℕ ↦ f (2 * k + 1)) Filter.atTop) := by
  refine le_antisymm ?_ ?_
  · refine le_min ?_ ?_
    · rw [Filter.liminf_eq, Filter.liminf_eq]
      exact sSup_le_sSup fun a ha ↦ (eventually_nat_iff_even_and_odd.mp ha).1
    · rw [Filter.liminf_eq, Filter.liminf_eq]
      exact sSup_le_sSup fun a ha ↦ (eventually_nat_iff_even_and_odd.mp ha).2
  · refine le_of_forall_lt_imp_le_of_dense fun x hx ↦ ?_
    rw [lt_min_iff] at hx
    have hev0 : ∀ᶠ k : ℕ in Filter.atTop, x ≤ f (2 * k) :=
      (Filter.eventually_lt_of_lt_liminf hx.1).mono fun _ h ↦ h.le
    have hev1 : ∀ᶠ k : ℕ in Filter.atTop, x ≤ f (2 * k + 1) :=
      (Filter.eventually_lt_of_lt_liminf hx.2).mono fun _ h ↦ h.le
    exact Filter.le_liminf_of_le (Filter.isCoboundedUnder_ge_of_le Filter.atTop fun _ ↦ le_top)
      (eventually_nat_iff_even_and_odd.mpr ⟨hev0, hev1⟩)

private lemma lt_logGrowthLiminf_even_subseq {q : ℕ → ℕ} {τ η : ℝ}
    (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j) (hτ : 0 < τ) (hη : τ + 1 < η)
    (heven_lim : Filter.liminf
      (fun k : ℕ ↦ ((Real.log (q (2 * k + 1)) / Real.log (q (2 * k)) : ℝ) : EReal))
      Filter.atTop = ((τ + 1 : ℝ) : EReal))
    (hodd_lim : Filter.liminf
      (fun k : ℕ ↦ ((Real.log (q (2 * k + 2)) / Real.log (q (2 * k + 1)) : ℝ) : EReal))
      Filter.atTop = (η : EReal)) :
    ((τ * (2 + τ) + 1 : ℝ) : EReal) < logGrowthLiminf (fun k : ℕ ↦ q (2 * k)) := by
  let α₂ : ℝ := (τ + 1 + η) / 2
  have hα₂_gt : τ + 1 < α₂ := by dsimp [α₂]; linarith
  have hα₂_lt : α₂ < η := by dsimp [α₂]; linarith
  have hα₂_pos : 0 < α₂ := by linarith
  have hquot_lt : (τ + 1) ^ 2 / α₂ < τ + 1 := by
    rw [div_lt_iff₀ hα₂_pos, sq]
    exact mul_lt_mul_of_pos_left hα₂_gt (by linarith)
  let L : ℝ := max 1 ((τ + 1) ^ 2 / α₂)
  have hL_lt : L < τ + 1 := max_lt (by linarith) hquot_lt
  let α₁ : ℝ := (L + (τ + 1)) / 2
  have hα₁_gt1 : 1 < α₁ := by
    have h1L : 1 ≤ L := le_max_left _ _
    dsimp [α₁]
    linarith
  have hα₁_lt : α₁ < τ + 1 := by dsimp [α₁]; linarith
  have hprod_gt : τ * (2 + τ) + 1 < α₁ * α₂ := by
    have hL_ge : (τ + 1) ^ 2 / α₂ ≤ L := le_max_right _ _
    have hdiv_lt : (τ + 1) ^ 2 / α₂ < α₁ := by dsimp [α₁]; linarith
    have hsq_lt : (τ + 1) ^ 2 < α₁ * α₂ := (div_lt_iff₀ hα₂_pos).mp hdiv_lt
    linarith [show τ * (2 + τ) + 1 = (τ + 1) ^ 2 by ring]
  have hev_even : ∀ᶠ k : ℕ in Filter.atTop,
      ((α₁ : ℝ) : EReal) <
        ((Real.log (q (2 * k + 1)) / Real.log (q (2 * k)) : ℝ) : EReal) := by
    refine Filter.eventually_lt_of_lt_liminf ?_
    rw [heven_lim]
    exact_mod_cast hα₁_lt
  have hev_odd : ∀ᶠ k : ℕ in Filter.atTop,
      ((α₂ : ℝ) : EReal) <
        ((Real.log (q (2 * k + 2)) / Real.log (q (2 * k + 1)) : ℝ) : EReal) := by
    refine Filter.eventually_lt_of_lt_liminf ?_
    rw [hodd_lim]
    exact_mod_cast hα₂_lt
  have hev_prod : ∀ᶠ k : ℕ in Filter.atTop,
      ((α₁ * α₂ : ℝ) : EReal) ≤
        ((Real.log (q (2 * (k + 1))) / Real.log (q (2 * k)) : ℝ) : EReal) := by
    filter_upwards [Filter.eventually_ge_atTop 1, hev_even, hev_odd] with k hk he ho
    rw [EReal.coe_lt_coe_iff] at he ho
    have hq_even1 : 1 ≤ q (2 * k) := hq (2 * k) (by omega)
    have hq_odd1 : 1 ≤ q (2 * k + 1) := hq (2 * k + 1) (by omega)
    have hq_even2 : 2 ≤ q (2 * k) := by
      by_contra hlt2
      have heq1 : q (2 * k) = 1 := by omega
      rw [heq1, Nat.cast_one, Real.log_one, div_zero] at he
      linarith
    have hq_odd2 : 2 ≤ q (2 * k + 1) := by
      by_contra hlt2
      have heq1 : q (2 * k + 1) = 1 := by omega
      rw [heq1, Nat.cast_one, Real.log_one, div_zero] at ho
      linarith
    have hlog_even_pos : 0 < Real.log (q (2 * k)) :=
      Real.log_pos (by exact_mod_cast (show 1 < q (2 * k) by omega))
    have hlog_odd_pos : 0 < Real.log (q (2 * k + 1)) :=
      Real.log_pos (by exact_mod_cast (show 1 < q (2 * k + 1) by omega))
    have hm1 : α₁ * Real.log (q (2 * k)) < Real.log (q (2 * k + 1)) :=
      (lt_div_iff₀ hlog_even_pos).mp he
    have hm2 : α₂ * Real.log (q (2 * k + 1)) < Real.log (q (2 * k + 2)) :=
      (lt_div_iff₀ hlog_odd_pos).mp ho
    have hcomb : (α₁ * α₂) * Real.log (q (2 * k)) < Real.log (q (2 * (k + 1))) := by
      have hidx : 2 * (k + 1) = 2 * k + 2 := by ring
      rw [hidx]
      calc (α₁ * α₂) * Real.log (q (2 * k))
          = α₂ * (α₁ * Real.log (q (2 * k))) := by ring
        _ < α₂ * Real.log (q (2 * k + 1)) := mul_lt_mul_of_pos_left hm1 hα₂_pos
        _ < Real.log (q (2 * k + 2)) := hm2
    exact EReal.coe_le_coe_iff.mpr ((lt_div_iff₀ hlog_even_pos).mpr hcomb).le
  have hle_liminf : ((α₁ * α₂ : ℝ) : EReal) ≤ logGrowthLiminf (fun k : ℕ ↦ q (2 * k)) := by
    rw [logGrowthLiminf_def]
    exact Filter.le_liminf_of_le
      (Filter.isCoboundedUnder_ge_of_le Filter.atTop fun _ ↦ le_top) hev_prod
  exact (EReal.coe_lt_coe_iff.mpr hprod_gt).trans_le hle_liminf

private lemma subset_expShrinkingSet_zero_of_even_subseq (d : ℕ) {q : ℕ → ℕ} {τ : ℝ}
    (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j) (hτ : 0 < τ)
    (heven_le : ∀ k : ℕ, 1 ≤ k → (q (2 * k + 1) : ℝ) ≤ (1 / 4 : ℝ) * (q (2 * k) : ℝ) ^ (τ + 1))
    (heven_dvd : ∀ k : ℕ, 1 ≤ k → q (2 * k) ∣ q (2 * k + 1)) :
    {x : EuclideanSpace ℝ (Fin d) |
      x ∈ expShrinkingSet d (fun k : ℕ ↦ q (2 * k)) 0 (τ * (2 + τ)) ∧
        ∀ i : Fin d, x i < (q 1 : ℝ) ^ (-(τ + 1))} ⊆
      expShrinkingSet d q 0 τ := by
  intro x ⟨hx_even, hx_lt⟩
  rw [mem_expShrinkingSet] at hx_even ⊢
  refine ⟨hx_even.1, fun j hj i ↦ ?_⟩
  have hxi_Ico := mem_unitHalfOpenCube.mp hx_even.1 i
  simp only [PiLp.zero_apply, sub_zero]
  rcases eq_or_lt_of_le hj with rfl | hj2
  · have hq1_pos : (0 : ℝ) < q 1 := Nat.cast_pos.mpr (hq 1 le_rfl)
    have hmul_nonneg : 0 ≤ (q 1 : ℝ) * x i := mul_nonneg hq1_pos.le hxi_Ico.1
    have hrpow : (q 1 : ℝ) * (q 1 : ℝ) ^ (-(τ + 1)) = (q 1 : ℝ) ^ (-τ) := by
      rw [mul_comm, ← Real.rpow_add_one hq1_pos.ne']
      congr 1
      ring
    calc Real.distInt ((q 1 : ℝ) * x i)
        ≤ |(q 1 : ℝ) * x i - (0 : ℤ)| := Real.distInt_le_abs_sub_int _ 0
      _ = (q 1 : ℝ) * x i := by rw [Int.cast_zero, sub_zero, abs_of_nonneg hmul_nonneg]
      _ < (q 1 : ℝ) * (q 1 : ℝ) ^ (-(τ + 1)) := mul_lt_mul_of_pos_left (hx_lt i) hq1_pos
      _ = (q 1 : ℝ) ^ (-τ) := hrpow
  · let k : ℕ := j / 2
    have hk : 1 ≤ k := by omega
    have hdist_even :
        Real.distInt ((q (2 * k) : ℝ) * x i) < (q (2 * k) : ℝ) ^ (-(τ * (2 + τ))) := by
      simpa only [PiLp.zero_apply, sub_zero] using hx_even.2 k hk i
    rcases Nat.mod_two_eq_zero_or_one j with hmod | hmod
    · have hj_eq : j = 2 * k := by omega
      rw [hj_eq]
      have hq2k_ge1 : (1 : ℝ) ≤ q (2 * k) := by exact_mod_cast hq (2 * k) (by omega)
      have hexp_le : -(τ * (2 + τ)) ≤ -τ := by nlinarith
      exact hdist_even.trans_le (Real.rpow_le_rpow_of_exponent_le hq2k_ge1 hexp_le)
    · have hj_eq : j = 2 * k + 1 := by omega
      rw [hj_eq]
      obtain ⟨m, hm⟩ := heven_dvd k hk
      have hq_odd_ge1 : 1 ≤ q (2 * k + 1) := hq (2 * k + 1) (by omega)
      have hq_even_pos : (0 : ℝ) < q (2 * k) := Nat.cast_pos.mpr (hq (2 * k) (by omega))
      have hq_odd_pos : (0 : ℝ) < q (2 * k + 1) := Nat.cast_pos.mpr hq_odd_ge1
      have hm_pos : (0 : ℝ) < m := by
        have hm1 : 0 < m := by
          by_contra hm0
          have hm_eq : m = 0 := by omega
          rw [hm_eq, mul_zero] at hm
          omega
        positivity
      obtain ⟨p, hp⟩ := distInt_lt_iff.mp hdist_even
      have hmul_p :
          (q (2 * k + 1) : ℝ) * x i - (((m : ℤ) * p : ℤ) : ℝ) =
            (m : ℝ) * ((q (2 * k) : ℝ) * x i - (p : ℝ)) := by
        rw [hm]
        push_cast
        ring
      have hmR : (m : ℝ) = (q (2 * k + 1) : ℝ) * (q (2 * k) : ℝ) ^ (-1 : ℝ) := by
        rw [hm, Real.rpow_neg_one]
        push_cast
        field_simp [hq_even_pos.ne']
      have hq_odd_le : (q (2 * k + 1) : ℝ) ≤ (q (2 * k) : ℝ) ^ (τ + 1) := by
        have hpow_nonneg : 0 ≤ (q (2 * k) : ℝ) ^ (τ + 1) := Real.rpow_nonneg hq_even_pos.le _
        linarith [heven_le k hk]
      have hrpow_le :
          ((q (2 * k) : ℝ) ^ (τ + 1)) ^ (-(τ + 1)) ≤ (q (2 * k + 1) : ℝ) ^ (-(τ + 1)) :=
        Real.rpow_le_rpow_of_nonpos hq_odd_pos hq_odd_le (by linarith)
      have hprod_eq :
          (m : ℝ) * (q (2 * k) : ℝ) ^ (-(τ * (2 + τ))) =
            (q (2 * k + 1) : ℝ) * ((q (2 * k) : ℝ) ^ (τ + 1)) ^ (-(τ + 1)) := by
        rw [hmR, mul_assoc, ← Real.rpow_add hq_even_pos, ← Real.rpow_mul hq_even_pos.le]
        congr 2
        ring
      have hrhs_eq :
          (q (2 * k + 1) : ℝ) * (q (2 * k + 1) : ℝ) ^ (-(τ + 1)) =
            (q (2 * k + 1) : ℝ) ^ (-τ) := by
        rw [mul_comm, ← Real.rpow_add_one hq_odd_pos.ne']
        congr 1
        ring
      calc Real.distInt ((q (2 * k + 1) : ℝ) * x i)
          ≤ |(q (2 * k + 1) : ℝ) * x i - (((m : ℤ) * p : ℤ) : ℝ)| :=
            Real.distInt_le_abs_sub_int _ _
        _ = (m : ℝ) * |(q (2 * k) : ℝ) * x i - (p : ℝ)| := by
            rw [hmul_p, abs_mul, abs_of_pos hm_pos]
        _ < (m : ℝ) * (q (2 * k) : ℝ) ^ (-(τ * (2 + τ))) :=
            mul_lt_mul_of_pos_left hp hm_pos
        _ = (q (2 * k + 1) : ℝ) * ((q (2 * k) : ℝ) ^ (τ + 1)) ^ (-(τ + 1)) := hprod_eq
        _ ≤ (q (2 * k + 1) : ℝ) * (q (2 * k + 1) : ℝ) ^ (-(τ + 1)) :=
            mul_le_mul_of_nonneg_left hrpow_le hq_odd_pos.le
        _ = (q (2 * k + 1) : ℝ) ^ (-τ) := hrhs_eq

private noncomputable def altGrowthSeq (τ η : ℝ) (q₀ : ℕ) : ℕ → ℕ
  | 0 => q₀
  | j + 1 =>
    let m := altGrowthSeq τ η q₀ j
    if Even j then m * ⌊(1 / 4 : ℝ) * (m : ℝ) ^ τ⌋₊ else ⌊(m : ℝ) ^ η⌋₊

end AlternatingGrowthHelpers

/-- When $\eta > \tau + 1$, the even-index logarithmic ratios
$\frac{\log q_{2k+1}}{\log q_{2k}}$ have lower limit $\tau + 1$, and the odd-index logarithmic
ratios $\frac{\log q_{2k+2}}{\log q_{2k+1}}$ have lower limit $\eta$, the overall exponent
`Papers.arxiv_2302_10379.logGrowthLiminf` equals the critical value $\tau + 1$. -/
theorem logGrowthLiminf_eq_of_even_odd_growth {q : ℕ → ℕ} {τ η : ℝ}
    (hη : τ + 1 < η)
    (heven_lim : Filter.liminf
      (fun k : ℕ ↦ ((Real.log (q (2 * k + 1)) / Real.log (q (2 * k)) : ℝ) : EReal))
      Filter.atTop = ((τ + 1 : ℝ) : EReal))
    (hodd_lim : Filter.liminf
      (fun k : ℕ ↦ ((Real.log (q (2 * k + 2)) / Real.log (q (2 * k + 1)) : ℝ) : EReal))
      Filter.atTop = (η : EReal)) :
    logGrowthLiminf q = ((τ + 1 : ℝ) : EReal) := by
  rw [logGrowthLiminf_def, liminf_ereal_eq_min_even_odd, heven_lim, hodd_lim]
  exact min_eq_left (EReal.coe_lt_coe_iff.mpr hη).le

/-- For every dimension $d \in \mathbb{N}$, under alternating even/odd denominator growth with
$q_j \ge 1$ ($j \ge 1$), $\tau > 0$, $\eta > \tau + 1$,
$\liminf_{k \to \infty} \frac{\log q_{2k+1}}{\log q_{2k}} = \tau + 1$,
$q_{2k+1} \le \frac{1}{4} q_{2k}^{\tau + 1}$, $q_{2k} \mid q_{2k+1}$ ($k \ge 1$), and
$\liminf_{k \to \infty} \frac{\log q_{2k+2}}{\log q_{2k+1}} = \eta$, the homogeneous shrinking set
$\Lambda_d^{\mathbf{0}}(\tau)$ satisfies the Hausdorff-dimension lower bound
$$\frac{d\bigl(1 - \tau(2 + \tau)\,\mathrm{cumLogRatioLimsup}(k \mapsto q_{2k})\bigr)}
  {\tau(2 + \tau) + 1}
  \le \dim_H\bigl(\Lambda_d^{\mathbf{0}}(\tau)\bigr).$$ -/
theorem le_dimH_expShrinkingSet_zero_of_even_odd_growth (d : ℕ) {q : ℕ → ℕ} {τ η : ℝ}
    (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j)
    (hτ : 0 < τ)
    (hη : τ + 1 < η)
    (heven_lim : Filter.liminf
      (fun k : ℕ ↦ ((Real.log (q (2 * k + 1)) / Real.log (q (2 * k)) : ℝ) : EReal))
      Filter.atTop = ((τ + 1 : ℝ) : EReal))
    (heven_le : ∀ k : ℕ, 1 ≤ k → (q (2 * k + 1) : ℝ) ≤ (1 / 4 : ℝ) * (q (2 * k) : ℝ) ^ (τ + 1))
    (heven_dvd : ∀ k : ℕ, 1 ≤ k → q (2 * k) ∣ q (2 * k + 1))
    (hodd_lim : Filter.liminf
      (fun k : ℕ ↦ ((Real.log (q (2 * k + 2)) / Real.log (q (2 * k + 1)) : ℝ) : EReal))
      Filter.atTop = (η : EReal)) :
    ENNReal.ofReal
      ((d : ℝ) * (1 - τ * (2 + τ) * cumLogRatioLimsup (fun k : ℕ ↦ q (2 * k))) /
        (τ * (2 + τ) + 1)) ≤
      dimH (expShrinkingSet d q 0 τ) := by
  have hτHat : 0 < τ * (2 + τ) := by positivity
  have hqBar : ∀ k : ℕ, 1 ≤ k → 1 ≤ q (2 * k) := fun k hk ↦ hq (2 * k) (by omega)
  have hq1_pos : (0 : ℝ) < q 1 := Nat.cast_pos.mpr (hq 1 le_rfl)
  have hε : 0 < (q 1 : ℝ) ^ (-(τ + 1)) := Real.rpow_pos_of_pos hq1_pos _
  have hhBar := lt_logGrowthLiminf_even_subseq hq hτ hη heven_lim hodd_lim
  rw [← dimH_expShrinkingSet_zero_inter_Iio d hτHat hε hqBar hhBar]
  exact dimH_mono (subset_expShrinkingSet_zero_of_even_subseq d hq hτ heven_le heven_dvd)

/-- For every dimension $d \ge 1$, under alternating even/odd denominator growth with $q_j \ge 1$
($j \ge 1$), $\tau > 0$, $\eta > \tau + 1$,
$\liminf_{k \to \infty} \frac{\log q_{2k+1}}{\log q_{2k}} = \tau + 1$,
$q_{2k+1} \le \frac{1}{4} q_{2k}^{\tau + 1}$, $q_{2k} \mid q_{2k+1}$ ($k \ge 1$), and
$\liminf_{k \to \infty} \frac{\log q_{2k+2}}{\log q_{2k+1}} = \eta$, the homogeneous shrinking set
$\Lambda_d^{\mathbf{0}}(\tau)$ has strictly positive Hausdorff dimension. -/
theorem pos_dimH_expShrinkingSet_zero_of_even_odd_growth {d : ℕ} (hd : 1 ≤ d) {q : ℕ → ℕ} {τ η : ℝ}
    (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j)
    (hτ : 0 < τ)
    (hη : τ + 1 < η)
    (heven_lim : Filter.liminf
      (fun k : ℕ ↦ ((Real.log (q (2 * k + 1)) / Real.log (q (2 * k)) : ℝ) : EReal))
      Filter.atTop = ((τ + 1 : ℝ) : EReal))
    (heven_le : ∀ k : ℕ, 1 ≤ k → (q (2 * k + 1) : ℝ) ≤ (1 / 4 : ℝ) * (q (2 * k) : ℝ) ^ (τ + 1))
    (heven_dvd : ∀ k : ℕ, 1 ≤ k → q (2 * k) ∣ q (2 * k + 1))
    (hodd_lim : Filter.liminf
      (fun k : ℕ ↦ ((Real.log (q (2 * k + 2)) / Real.log (q (2 * k + 1)) : ℝ) : EReal))
      Filter.atTop = (η : EReal)) :
    0 < dimH (expShrinkingSet d q 0 τ) := by
  have hτHat : 0 < τ * (2 + τ) := by positivity
  have hqBar : ∀ k : ℕ, 1 ≤ k → 1 ≤ q (2 * k) := fun k hk ↦ hq (2 * k) (by omega)
  have hhBar := lt_logGrowthLiminf_even_subseq hq hτ hη heven_lim hodd_lim
  have hnum_pos : 0 < 1 - τ * (2 + τ) * cumLogRatioLimsup (fun k : ℕ ↦ q (2 * k)) :=
    pos_one_sub_mul_cumLogRatioLimsup hτHat hqBar hhBar
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hval_pos :
      0 < (d : ℝ) * (1 - τ * (2 + τ) * cumLogRatioLimsup (fun k : ℕ ↦ q (2 * k))) /
        (τ * (2 + τ) + 1) :=
    div_pos (mul_pos hd_pos hnum_pos) (by positivity)
  exact (ENNReal.ofReal_pos.mpr hval_pos).trans_le
    (le_dimH_expShrinkingSet_zero_of_even_odd_growth d hq hτ hη heven_lim heven_le heven_dvd
      hodd_lim)

/-- One-dimensional specialization under alternating even/odd denominator growth: when $q_j \ge 1$
($j \ge 1$), $\tau > 0$, $\eta > \tau + 1$,
$\liminf_{k \to \infty} \frac{\log q_{2k+1}}{\log q_{2k}} = \tau + 1$,
$q_{2k+1} \le \frac{1}{4} q_{2k}^{\tau + 1}$, $q_{2k} \mid q_{2k+1}$ ($k \ge 1$), and
$\liminf_{k \to \infty} \frac{\log q_{2k+2}}{\log q_{2k+1}} = \eta$, the one-dimensional
homogeneous shrinking set $\Lambda_1^{\mathbf{0}}(\tau)$ has strictly positive Hausdorff dimension.
-/
theorem pos_dimH_expShrinkingSet_one_zero_of_even_odd_growth {q : ℕ → ℕ} {τ η : ℝ}
    (hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j)
    (hτ : 0 < τ)
    (hη : τ + 1 < η)
    (heven_lim : Filter.liminf
      (fun k : ℕ ↦ ((Real.log (q (2 * k + 1)) / Real.log (q (2 * k)) : ℝ) : EReal))
      Filter.atTop = ((τ + 1 : ℝ) : EReal))
    (heven_le : ∀ k : ℕ, 1 ≤ k → (q (2 * k + 1) : ℝ) ≤ (1 / 4 : ℝ) * (q (2 * k) : ℝ) ^ (τ + 1))
    (heven_dvd : ∀ k : ℕ, 1 ≤ k → q (2 * k) ∣ q (2 * k + 1))
    (hodd_lim : Filter.liminf
      (fun k : ℕ ↦ ((Real.log (q (2 * k + 2)) / Real.log (q (2 * k + 1)) : ℝ) : EReal))
      Filter.atTop = (η : EReal)) :
    0 < dimH (expShrinkingSet 1 q 0 τ) :=
  pos_dimH_expShrinkingSet_zero_of_even_odd_growth le_rfl hq hτ hη heven_lim heven_le heven_dvd
    hodd_lim

/-- For every $\tau > 0$ and $\eta > \tau + 1$, there exists a positive integer sequence
$(q_j)_{j \ge 1}$ satisfying the alternating even/odd growth conditions
($\liminf_{k \to \infty} \frac{\log q_{2k+1}}{\log q_{2k}} = \tau + 1$,
$q_{2k+1} \le \frac{1}{4} q_{2k}^{\tau + 1}$, $q_{2k} \mid q_{2k+1}$ for $k \ge 1$, and
$\liminf_{k \to \infty} \frac{\log q_{2k+2}}{\log q_{2k+1}} = \eta$), so that
$\mathrm{logGrowthLiminf}(q) = \tau + 1$ while $0 < \dim_H(\Lambda_1^{\mathbf{0}}(\tau))$. -/
theorem exists_seq_critical_pos_dimH {τ η : ℝ} (hτ : 0 < τ) (hη : τ + 1 < η) :
    ∃ q : ℕ → ℕ,
      (∀ j : ℕ, 1 ≤ j → 1 ≤ q j) ∧
      Filter.liminf
        (fun k : ℕ ↦ ((Real.log (q (2 * k + 1)) / Real.log (q (2 * k)) : ℝ) : EReal))
        Filter.atTop = ((τ + 1 : ℝ) : EReal) ∧
      (∀ k : ℕ, 1 ≤ k → (q (2 * k + 1) : ℝ) ≤ (1 / 4 : ℝ) * (q (2 * k) : ℝ) ^ (τ + 1)) ∧
      (∀ k : ℕ, 1 ≤ k → q (2 * k) ∣ q (2 * k + 1)) ∧
      Filter.liminf
        (fun k : ℕ ↦ ((Real.log (q (2 * k + 2)) / Real.log (q (2 * k + 1)) : ℝ) : EReal))
        Filter.atTop = (η : EReal) ∧
      logGrowthLiminf q = ((τ + 1 : ℝ) : EReal) ∧
      0 < dimH (expShrinkingSet 1 q 0 τ) := by
  obtain ⟨q₀, hq₀τ⟩ :=
    (((tendsto_rpow_atTop hτ).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 8).exists
  let q : ℕ → ℕ := altGrowthSeq τ η q₀
  have hstep_def : ∀ j : ℕ,
      q (j + 1) =
        if Even j then q j * ⌊(1 / 4 : ℝ) * (q j : ℝ) ^ τ⌋₊ else ⌊(q j : ℝ) ^ η⌋₊ :=
    fun _ ↦ rfl
  have hrec : ∀ j : ℕ, j + 2 ≤ q j ∧ 8 < (q j : ℝ) ^ τ := by
    intro j
    induction j with
    | zero => exact ⟨two_le_of_eight_lt_rpow hτ hq₀τ, hq₀τ⟩
    | succ j ih =>
      obtain ⟨hj_ge, hjτ⟩ := ih
      have hqj_pos : (0 : ℝ) < q j := Nat.cast_pos.mpr (by omega)
      have hqjR : (2 : ℝ) ≤ q j := by exact_mod_cast (show 2 ≤ q j by omega)
      have hltN : q j < q (j + 1) := by
        rw [hstep_def j]
        split_ifs with hev
        · have hfl_gt :
              (1 / 4 : ℝ) * (q j : ℝ) ^ τ - 1 < (⌊(1 / 4 : ℝ) * (q j : ℝ) ^ τ⌋₊ : ℝ) :=
            Nat.sub_one_lt_floor _
          have hm_gt1 : (1 : ℝ) < (⌊(1 / 4 : ℝ) * (q j : ℝ) ^ τ⌋₊ : ℝ) := by linarith
          have hm_ge2 : 2 ≤ ⌊(1 / 4 : ℝ) * (q j : ℝ) ^ τ⌋₊ := by
            have : 1 < ⌊(1 / 4 : ℝ) * (q j : ℝ) ^ τ⌋₊ := by exact_mod_cast hm_gt1
            omega
          calc q j = q j * 1 := (mul_one _).symm
            _ < q j * ⌊(1 / 4 : ℝ) * (q j : ℝ) ^ τ⌋₊ :=
                Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        · have hpow_ge : (q j : ℝ) ^ (τ + 1) ≤ (q j : ℝ) ^ η :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) hη.le
          have hpow_gt : 8 * (q j : ℝ) < (q j : ℝ) ^ (τ + 1) := by
            rw [Real.rpow_add_one hqj_pos.ne' τ]
            exact mul_lt_mul_of_pos_right hjτ hqj_pos
          have hfl_gt : (q j : ℝ) ^ η - 1 < (⌊(q j : ℝ) ^ η⌋₊ : ℝ) := Nat.sub_one_lt_floor _
          have hltR : (q j : ℝ) < (⌊(q j : ℝ) ^ η⌋₊ : ℝ) := by linarith
          exact_mod_cast hltR
      have hltR : (q j : ℝ) < q (j + 1) := by exact_mod_cast hltN
      exact ⟨by omega, hjτ.trans_le (Real.rpow_le_rpow hqj_pos.le hltR.le hτ.le)⟩
  have hq : ∀ j : ℕ, 1 ≤ j → 1 ≤ q j := fun j _ ↦ by have := (hrec j).1; omega
  have heven_eq : ∀ k : ℕ,
      q (2 * k + 1) = q (2 * k) * ⌊(1 / 4 : ℝ) * (q (2 * k) : ℝ) ^ τ⌋₊ := fun k ↦ by
    simp only [hstep_def, even_two_mul, ↓reduceIte]
  have hodd_eq : ∀ k : ℕ, q (2 * k + 2) = ⌊(q (2 * k + 1) : ℝ) ^ η⌋₊ := fun k ↦ by
    have hnot : ¬Even (2 * k + 1) := by simp
    change q ((2 * k + 1) + 1) = _
    simp only [hstep_def, hnot, ↓reduceIte]
  have heven_dvd : ∀ k : ℕ, 1 ≤ k → q (2 * k) ∣ q (2 * k + 1) :=
    fun k _ ↦ ⟨⌊(1 / 4 : ℝ) * (q (2 * k) : ℝ) ^ τ⌋₊, heven_eq k⟩
  have heven_bounds : ∀ k : ℕ,
      (1 / 8 : ℝ) * (q (2 * k) : ℝ) ^ (τ + 1) ≤ (q (2 * k + 1) : ℝ) ∧
        (q (2 * k + 1) : ℝ) ≤ (1 / 4 : ℝ) * (q (2 * k) : ℝ) ^ (τ + 1) := by
    intro k
    have hqk_pos : (0 : ℝ) < q (2 * k) := Nat.cast_pos.mpr (by have := (hrec (2 * k)).1; omega)
    have hqkτ : 8 < (q (2 * k) : ℝ) ^ τ := (hrec (2 * k)).2
    let m : ℕ := ⌊(1 / 4 : ℝ) * (q (2 * k) : ℝ) ^ τ⌋₊
    have hm_hi : (m : ℝ) ≤ (1 / 4 : ℝ) * (q (2 * k) : ℝ) ^ τ := Nat.floor_le (by positivity)
    have hm_gt : (1 / 4 : ℝ) * (q (2 * k) : ℝ) ^ τ - 1 < (m : ℝ) := Nat.sub_one_lt_floor _
    have hm_lo : (1 / 8 : ℝ) * (q (2 * k) : ℝ) ^ τ ≤ (m : ℝ) := by linarith
    have hcast : (q (2 * k + 1) : ℝ) = (q (2 * k) : ℝ) * (m : ℝ) := by
      rw [heven_eq k]; push_cast; rfl
    have hrpow : (q (2 * k) : ℝ) * (q (2 * k) : ℝ) ^ τ = (q (2 * k) : ℝ) ^ (τ + 1) := by
      rw [mul_comm, ← Real.rpow_add_one hqk_pos.ne' τ]
    have hlo_mul := mul_le_mul_of_nonneg_left hm_lo hqk_pos.le
    have hhi_mul := mul_le_mul_of_nonneg_left hm_hi hqk_pos.le
    rw [← mul_left_comm (1 / 8 : ℝ), hrpow, ← hcast] at hlo_mul
    rw [← mul_left_comm (1 / 4 : ℝ), hrpow, ← hcast] at hhi_mul
    exact ⟨hlo_mul, hhi_mul⟩
  have heven_le : ∀ k : ℕ, 1 ≤ k →
      (q (2 * k + 1) : ℝ) ≤ (1 / 4 : ℝ) * (q (2 * k) : ℝ) ^ (τ + 1) :=
    fun k _ ↦ (heven_bounds k).2
  have hlog_all : Filter.Tendsto (fun j : ℕ ↦ Real.log (q j)) Filter.atTop Filter.atTop := by
    have hq_tend : Filter.Tendsto q Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_mono (fun j ↦ by dsimp; have := (hrec j).1; omega) Filter.tendsto_id
    exact Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hq_tend)
  have hlog_even : Filter.Tendsto (fun k : ℕ ↦ Real.log (q (2 * k))) Filter.atTop Filter.atTop :=
    hlog_all.comp (Filter.tendsto_atTop_mono (fun k ↦ by dsimp; omega) Filter.tendsto_id)
  have hlog_odd :
      Filter.Tendsto (fun k : ℕ ↦ Real.log (q (2 * k + 1))) Filter.atTop Filter.atTop :=
    hlog_all.comp (Filter.tendsto_atTop_mono (fun k ↦ by dsimp; omega) Filter.tendsto_id)
  have heven_tend :
      Filter.Tendsto (fun k : ℕ ↦ Real.log (q (2 * k + 1)) / Real.log (q (2 * k)))
        Filter.atTop (nhds (τ + 1)) := by
    refine tendsto_log_div_of_rpow_sandwich (c₁ := 1 / 8) (c₂ := 1 / 4)
      (by norm_num) (by norm_num) hlog_even ?_
    exact Filter.Eventually.of_forall fun k ↦
      ⟨by have := (hrec (2 * k)).1; omega, (heven_bounds k).1, (heven_bounds k).2⟩
  have hodd_tend :
      Filter.Tendsto (fun k : ℕ ↦ Real.log (q (2 * k + 2)) / Real.log (q (2 * k + 1)))
        Filter.atTop (nhds η) := by
    refine tendsto_log_div_of_rpow_sandwich (c₁ := 1 / 2) (c₂ := 1)
      (by norm_num) (by norm_num) hlog_odd ?_
    refine Filter.Eventually.of_forall fun k ↦ ?_
    have hge2 : 2 ≤ q (2 * k + 1) := by have := (hrec (2 * k + 1)).1; omega
    have hpos : (0 : ℝ) < q (2 * k + 1) := by positivity
    have hge2R : (2 : ℝ) ≤ q (2 * k + 1) := by exact_mod_cast hge2
    have hτ_gt : 8 < (q (2 * k + 1) : ℝ) ^ τ := (hrec (2 * k + 1)).2
    have hpow_ge : (q (2 * k + 1) : ℝ) ^ (τ + 1) ≤ (q (2 * k + 1) : ℝ) ^ η :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) hη.le
    have hpow_gt16 : 16 < (q (2 * k + 1) : ℝ) ^ (τ + 1) := by
      rw [Real.rpow_add_one hpos.ne' τ]; nlinarith
    have hhi : (q (2 * k + 2) : ℝ) ≤ 1 * (q (2 * k + 1) : ℝ) ^ η := by
      rw [one_mul, hodd_eq k]; exact Nat.floor_le (by positivity)
    have hfl_gt : (q (2 * k + 1) : ℝ) ^ η - 1 < (q (2 * k + 2) : ℝ) := by
      rw [hodd_eq k]; exact Nat.sub_one_lt_floor _
    exact ⟨hge2, by linarith, hhi⟩
  have heven_lim := liminf_ereal_eq_of_tendsto heven_tend
  have hodd_lim := liminf_ereal_eq_of_tendsto hodd_tend
  exact ⟨q, hq, heven_lim, heven_le, heven_dvd, hodd_lim,
    logGrowthLiminf_eq_of_even_odd_growth hη heven_lim hodd_lim,
    pos_dimH_expShrinkingSet_one_zero_of_even_odd_growth hq hτ hη heven_lim heven_le heven_dvd
      hodd_lim⟩

end Papers.arxiv_2302_10379
