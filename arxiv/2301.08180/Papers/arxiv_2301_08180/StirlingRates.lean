module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Wolfgang König and Charles Kwofie,
"The throughput in multi-channel (slotted) ALOHA: large deviations and analysis of bad events",
arXiv:2301.08180 (v1), https://arxiv.org/abs/2301.08180.
Original paper copyright (c) 2023 Wolfgang König and Charles Kwofie, licensed under Creative
Commons Attribution 4.0 International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by or affiliation with the original authors or copyright holders is implied.
See Papers/arxiv_2301_08180/README.md. -/

public import Mathlib.Probability.Distributions.Binomial
public import Mathlib.Probability.Distributions.Poisson.Basic
public import Papers.arxiv_2301_08180.Defs
public import Papers.arxiv_2301_08180.ExcessAndRemark

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Stirling
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Uniform Stirling Asymptotics for Global vs. Local Slotted ALOHA

Uniform non-asymptotic Stirling log-ratio bounds between `Bin(⌊b N⌋₊, p)` and both `Poi(b p N)`
and `Bin(N ⌊b N⌋₊, p / N)`, compact-set uniform convergence, all-`k` exponential upper bounds,
open-ball lower bounds, and the boundary `p = 1` Stirling rate, from Wolfgang König and Charles
Kwofie, *The throughput in multi-channel (slotted) ALOHA: large deviations and analysis of bad
events* (`arXiv:2301.08180v1`, `main.tex`). All results are proved
under standard Lean axioms.

## Main declarations

- **Uniform Stirling asymptotics (`§2.2`, `§2.5`)**: `tendsto_uniform_log_binomial_div_poisson`,
  `tendsto_uniform_log_binomial_div_localBinomial`,
  `tendsto_uniformOn_log_binomial_div_poisson_of_isCompact`,
  `tendsto_uniformOn_log_binomial_div_localBinomial_of_isCompact`,
  `binomial_real_singleton_le_exp_mul_poisson`,
  `binomial_real_singleton_le_exp_mul_localBinomial`,
  `exists_mem_ball_exp_mul_poisson_le_binomial`,
  `exists_mem_ball_exp_mul_localBinomial_le_binomial`,
  `tendsto_one_div_mul_log_poisson_alohaParticipants`.

## Source correspondence

- `main.tex`, `§2.2` (lines 615–626) & `§2.5` (lines 714–731):
  uniform Stirling approximation comparing `(G)` against `(L)` and `Poi(b p N)`.

## Formalization Notes

None. -/

public section
noncomputable section
open Filter MeasureTheory ProbabilityTheory Set Topology TauCeti.Probability
open scoped ENNReal NNReal ProbabilityTheory unitInterval
namespace Papers.arxiv_2301_08180

/-! ### 1. Non-asymptotic Stirling factorial bounds and `(G)` vs `(L)` log-ratios -/

private lemma le_log_factorial_self_mul_log_sub (n : ℕ) :
    (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) ≤ Real.log (n.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hst := Stirling.le_log_factorial_stirling hn.ne'
    have hlogn : 0 ≤ Real.log (n : ℝ) := Real.log_nonneg (by exact_mod_cast hn)
    have hlogpi : 0 ≤ Real.log (2 * Real.pi) := Real.log_nonneg (by linarith [Real.two_le_pi])
    linarith

private lemma log_factorial_le_self_mul_log_sub_add (n : ℕ) :
    Real.log (n.factorial : ℝ) ≤
      (n : ℝ) * Real.log (n : ℝ) - (n : ℝ) + Real.log (max (n : ℝ) 1) / 2 + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hant := Stirling.log_stirlingSeq'_antitone (Nat.zero_le m)
    simp only [Function.comp_apply, Nat.succ_eq_add_one, zero_add] at hant
    rw [Stirling.log_stirlingSeq_formula (m + 1), Stirling.stirlingSeq_one] at hant
    have h1 : Real.log (Real.exp 1 / Real.sqrt 2) = 1 - Real.log 2 / 2 := by
      rw [Real.log_div (Real.exp_pos 1).ne' (Real.sqrt_ne_zero'.mpr (by positivity)),
        Real.log_exp, Real.log_sqrt (by positivity)]
    have h2 : Real.log (2 * ((m + 1 : ℕ) : ℝ)) = Real.log 2 + Real.log ((m + 1 : ℕ) : ℝ) :=
      Real.log_mul (by positivity) (by positivity)
    have h3 : Real.log (((m + 1 : ℕ) : ℝ) / Real.exp 1) =
        Real.log ((m + 1 : ℕ) : ℝ) - 1 := by
      rw [Real.log_div (by positivity) (Real.exp_pos 1).ne', Real.log_exp]
    rw [h1, h2, h3] at hant
    rw [max_eq_left (by exact_mod_cast Nat.succ_pos m)]
    nlinarith [show (0 : ℝ) ≤ ((m + 1 : ℕ) : ℝ) by positivity]

private lemma tendsto_alohaParticipants_div_mul {b : ℝ} (hb : 0 < b) :
    Tendsto (fun N : ℕ ↦ (alohaParticipants b N : ℝ) / (b * (N : ℝ))) atTop (𝓝 1) := by
  have h1 : (fun N : ℕ ↦ (alohaParticipants b N : ℝ) / (b * (N : ℝ))) =
      fun N : ℕ ↦ ((alohaParticipants b N : ℝ) / (N : ℝ)) / b := by funext N; ring
  rw [h1, ← div_self hb.ne']; exact (tendsto_alohaParticipants_div hb.le).div_const b

private lemma tendsto_log_mul_add_one_div (b : ℝ) (hb : 0 < b) :
    Tendsto (fun N : ℕ ↦ (Real.log (b * (N : ℝ) + 1) + 2) / (N : ℝ)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N : ℕ ↦ Real.log (b * (N : ℝ) + 1) / (N : ℝ)) atTop (𝓝 0) := by
    have hrpow : Tendsto (fun x : ℝ ↦ Real.log x / x) atTop (𝓝 0) := by
      simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 one_ne_zero
    have hlim : Tendsto (fun N : ℕ ↦
        (Real.log (b * (N : ℝ) + 1) / (b * (N : ℝ) + 1)) * (b + 1 / (N : ℝ))) atTop (𝓝 0) := by
      have ht1 := hrpow.comp
        ((tendsto_natCast_atTop_atTop.const_mul_atTop hb).atTop_add
          (tendsto_const_nhds (x := (1 : ℝ))))
      have ht2 : Tendsto (fun N : ℕ ↦ b + 1 / (N : ℝ)) atTop (𝓝 b) := by
        simpa using tendsto_const_nhds.add (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
      simpa using ht1.mul ht2
    refine squeeze_zero_norm' (f := fun N : ℕ ↦ Real.log (b * (N : ℝ) + 1) / (N : ℝ)) ?_ hlim
    filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
    have hdne : b * (N : ℝ) + 1 ≠ 0 := by positivity
    rw [Real.norm_of_nonneg (div_nonneg
      (Real.log_nonneg (by linarith [show 0 ≤ b * (N : ℝ) by positivity])) hNpos.le)]
    have heq : (Real.log (b * (N : ℝ) + 1) / (b * (N : ℝ) + 1)) * (b + 1 / (N : ℝ)) =
        Real.log (b * (N : ℝ) + 1) / (N : ℝ) := by field_simp
    rw [heq]
  have h2 : Tendsto (fun N : ℕ ↦ (2 : ℝ) / (N : ℝ)) atTop (𝓝 0) := by
    simpa [div_eq_mul_inv] using
      tendsto_const_nhds.mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  simpa [add_div] using h1.add h2

private lemma eventually_one_le_alohaParticipants {b : ℝ} (hb : 0 < b) :
    ∀ᶠ N : ℕ in atTop, 1 ≤ alohaParticipants b N := by
  have hm_div := tendsto_alohaParticipants_div hb.le
  have hgt := (tendsto_order.mp hm_div).1 (b / 2) (by linarith)
  filter_upwards [hgt, eventually_ge_atTop (max 1 (⌈2 / b⌉₊ + 1))] with N hmN hN
  have hN_ge : ⌈2 / b⌉₊ + 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (le_trans (le_max_left _ _) hN)
  have h2b : 2 / b ≤ (N : ℝ) := (Nat.le_ceil _).trans (Nat.cast_le.mpr (by omega))
  have h1 : (1 : ℝ) < (alohaParticipants b N : ℝ) := by
    have : 1 ≤ (b / 2) * (N : ℝ) := by
      rw [div_mul_eq_mul_div, one_le_div (by positivity)]; linarith [(div_le_iff₀ hb).mp h2b]
    nlinarith [(lt_div_iff₀ hNpos).mp hmN]
  exact Nat.one_le_iff_ne_zero.mpr fun h0 ↦ by simp [h0] at h1; linarith

private lemma log_binomial_div_poisson_eq {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p) (hp₁ : p < 1)
    {N k : ℕ} (hN : 1 ≤ N) (hk : k ≤ alohaParticipants b N) :
    Real.log ((binomial (alohaParticipants b N) (alohaGlobalProb p)).real {k} /
        (poissonMeasure (Real.toNNReal (b * p * (N : ℝ)))).real {k}) =
      Real.log ((alohaParticipants b N).factorial : ℝ) -
        Real.log (((alohaParticipants b N) - k).factorial : ℝ) -
        (k : ℝ) * Real.log (b * (N : ℝ)) +
        (((alohaParticipants b N) - k : ℕ) : ℝ) * Real.log (1 - p) +
        b * p * (N : ℝ) := by
  set m := alohaParticipants b N
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  rw [binomial_real_singleton, poissonMeasure_real_singleton,
    coe_alohaGlobalProb_of_mem hp₀.le hp₁.le,
    Real.coe_toNNReal _ (by positivity), Nat.cast_choose ℝ hk]
  have hm_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  have hmk_pos : (0 : ℝ) < ((m - k).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos (m - k))
  have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hmkfac : ((m - k).factorial : ℝ) ≠ 0 := hmk_pos.ne'
  have hmfac : (m.factorial : ℝ) ≠ 0 := hm_pos.ne'
  have hp_ne : p ≠ 0 := hp₀.ne'
  have hbN_pos : 0 < b * (N : ℝ) := by positivity
  have hratio : ((m.factorial : ℝ) / (k.factorial * (m - k).factorial : ℝ) *
      p ^ k * (1 - p) ^ (m - k)) /
      (Real.exp (-(b * p * (N : ℝ))) * (b * p * (N : ℝ)) ^ k / (k.factorial : ℝ)) =
      ((m.factorial : ℝ) / ((m - k).factorial : ℝ)) * (b * (N : ℝ))⁻¹ ^ k *
        (1 - p) ^ (m - k) * Real.exp (b * p * (N : ℝ)) := by
    have hpow : (b * p * (N : ℝ)) ^ k = p ^ k * (b * (N : ℝ)) ^ k := by
      rw [show b * p * (N : ℝ) = p * (b * (N : ℝ)) by ring, mul_pow]
    rw [hpow, Real.exp_neg]; field_simp
    rw [one_div, ← mul_pow, mul_inv_cancel₀ hbN_pos.ne', one_pow]
  have hterm_pos : 0 < ((m.factorial : ℝ) / ((m - k).factorial : ℝ)) * (b * (N : ℝ))⁻¹ ^ k :=
    mul_pos (div_pos hm_pos hmk_pos) (pow_pos (inv_pos.mpr hbN_pos) k)
  rw [hratio, Real.log_mul (mul_pos hterm_pos (pow_pos (sub_pos.mpr hp₁) _)).ne'
      (Real.exp_pos _).ne',
    Real.log_mul hterm_pos.ne' (pow_pos (sub_pos.mpr hp₁) _).ne',
    Real.log_mul (div_pos hm_pos hmk_pos).ne' (pow_pos (inv_pos.mpr hbN_pos) _).ne',
    Real.log_div hm_pos.ne' hmk_pos.ne', Real.log_pow, Real.log_inv, Real.log_pow, Real.log_exp]
  ring

private lemma approx_excess_term1 {b p m_N x₁ x₂ δg ε : ℝ} (hb : 0 < b) (hp1_pos : 0 < 1 - p)
    (hmN_nn : 0 ≤ m_N) (hmN_le : m_N ≤ b + 1)
    (hx₁ : x₁ ∈ Set.Icc 0 ((1 - p)⁻¹ + 1)) (hx₂ : x₂ ∈ Set.Icc 0 ((1 - p)⁻¹ + 1))
    (hdist : dist x₁ x₂ < δg)
    (hδg : ∀ x ∈ Set.Icc 0 ((1 - p)⁻¹ + 1), ∀ y ∈ Set.Icc 0 ((1 - p)⁻¹ + 1),
      dist x y < δg → dist (x * Real.log x) (y * Real.log y) < ε / (4 * (b + 1) * (1 - p)))
    (hmdiff : |m_N - b| * ((1 - p) * (((1 - p)⁻¹ + 1) * |Real.log ((1 - p)⁻¹ + 1)| + 1)) < ε / 4) :
    |m_N * ((1 - p) * (x₁ * Real.log x₁)) - b * ((1 - p) * (x₂ * Real.log x₂))| < ε / 2 := by
  have hg_close : |x₁ * Real.log x₁ - x₂ * Real.log x₂| < ε / (4 * (b + 1) * (1 - p)) :=
    hδg x₁ hx₁ x₂ hx₂ hdist
  have hg2_bound : |x₂ * Real.log x₂| ≤ ((1 - p)⁻¹ + 1) * |Real.log ((1 - p)⁻¹ + 1)| + 1 := by
    rw [abs_mul, abs_of_nonneg hx₂.1]
    rcases le_or_gt x₂ 1 with hx2_le1 | hx2_gt1
    · have hx2_log : x₂ * |Real.log x₂| ≤ 1 := by
        rcases eq_or_lt_of_le hx₂.1 with hx2_0 | hx2_pos
        · rw [← hx2_0]; simp
        · rw [abs_of_nonpos (Real.log_nonpos hx2_pos.le hx2_le1)]
          have hle := Real.log_le_sub_one_of_pos (inv_pos.mpr hx2_pos)
          rw [Real.log_inv] at hle; nlinarith [mul_inv_cancel₀ hx2_pos.ne']
      nlinarith [abs_nonneg (Real.log ((1 - p)⁻¹ + 1)), show 0 ≤ (1 - p)⁻¹ + 1 by positivity]
    · have hx2_log : |Real.log x₂| ≤ |Real.log ((1 - p)⁻¹ + 1)| := by
        rw [abs_of_pos (Real.log_pos hx2_gt1),
          abs_of_pos (Real.log_pos (by linarith [show 0 < (1 - p)⁻¹ by positivity]))]
        exact Real.log_le_log (by positivity) hx₂.2
      have := mul_le_mul hx₂.2 hx2_log (abs_nonneg _) (by positivity)
      linarith
  have hb1 : m_N * (1 - p) * |x₁ * Real.log x₁ - x₂ * Real.log x₂| < ε / 4 := by
    have hb1_ne : b + 1 ≠ 0 := by positivity
    have hp1_ne : 1 - p ≠ 0 := hp1_pos.ne'
    calc
      m_N * (1 - p) * |x₁ * Real.log x₁ - x₂ * Real.log x₂|
        ≤ (b + 1) * (1 - p) * |x₁ * Real.log x₁ - x₂ * Real.log x₂| := by gcongr
      _ < (b + 1) * (1 - p) * (ε / (4 * (b + 1) * (1 - p))) := by gcongr
      _ = ε / 4 := by field_simp
  have hb2 : |m_N - b| * ((1 - p) * |x₂ * Real.log x₂|) < ε / 4 := by
    calc
      |m_N - b| * ((1 - p) * |x₂ * Real.log x₂|)
        ≤ |m_N - b| * ((1 - p) * (((1 - p)⁻¹ + 1) * |Real.log ((1 - p)⁻¹ + 1)| + 1)) := by gcongr
      _ < ε / 4 := hmdiff
  have hsplit : m_N * ((1 - p) * (x₁ * Real.log x₁)) - b * ((1 - p) * (x₂ * Real.log x₂)) =
      m_N * (1 - p) * (x₁ * Real.log x₁ - x₂ * Real.log x₂) +
      (m_N - b) * ((1 - p) * (x₂ * Real.log x₂)) := by ring
  have h1 : |m_N * (1 - p) * (x₁ * Real.log x₁ - x₂ * Real.log x₂)| =
      m_N * (1 - p) * |x₁ * Real.log x₁ - x₂ * Real.log x₂| := by
    rw [abs_mul, abs_mul, abs_of_nonneg hmN_nn, abs_of_pos hp1_pos]
  have h2 : |(m_N - b) * ((1 - p) * (x₂ * Real.log x₂))| =
      |m_N - b| * ((1 - p) * |x₂ * Real.log x₂|) := by
    rw [abs_mul, abs_mul, abs_of_pos hp1_pos]
  rw [hsplit, show ε / 2 = ε / 4 + ε / 4 by ring]
  refine (abs_add_le _ _).trans_lt (add_lt_add ?_ ?_)
  · simpa [h1] using hb1
  · simpa [h2] using hb2

/-- Uniform Stirling asymptotic convergence of
`- (1 / N) log (Bin(⌊b N⌋₊, p)({k}) / Poi(b p N)({k}))` to `alohaGlobalExcessReal b p (k / N)`
across all `0 ≤ k ≤ ⌊b N⌋₊`. -/
theorem tendsto_uniform_log_binomial_div_poisson {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p)
    (hp₁ : p < 1) :
    ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ k ≤ alohaParticipants b N,
      |-(1 / (N : ℝ)) * Real.log ((binomial (alohaParticipants b N) (alohaGlobalProb p)).real {k} /
          (poissonMeasure (Real.toNNReal (b * p * (N : ℝ)))).real {k}) -
        alohaGlobalExcessReal b p ((k : ℝ) / (N : ℝ))| < ε := by
  intro ε hε
  have hp1_pos : 0 < 1 - p := sub_pos.mpr hp₁
  have hg_uc : UniformContinuousOn (fun x : ℝ ↦ x * Real.log x) (Set.Icc 0 ((1 - p)⁻¹ + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_mul_log.continuousOn
  obtain ⟨δg, hδg_pos, hδg⟩ := Metric.uniformContinuousOn_iff.mp hg_uc
    (ε / (4 * (b + 1) * (1 - p))) (by positivity)
  have hm_div := tendsto_alohaParticipants_div hb.le
  have hm_ratio := tendsto_alohaParticipants_div_mul hb
  have hlog_m_ratio : Tendsto (fun N : ℕ ↦
      Real.log ((alohaParticipants b N : ℝ) / (b * (N : ℝ)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hm_ratio
  have hev_stirl := (tendsto_order.mp (tendsto_log_mul_add_one_div b hb)).2 (ε / 4) (by positivity)
  have hev_logm : ∀ᶠ N : ℕ in atTop,
      b * |Real.log ((alohaParticipants b N : ℝ) / (b * (N : ℝ)))| < ε / 4 := by
    have ht := (tendsto_const_nhds (x := b)).mul hlog_m_ratio.abs
    simp only [abs_zero, mul_zero] at ht; exact (tendsto_order.mp ht).2 (ε / 4) (by positivity)
  have hev_mdiff : ∀ᶠ N : ℕ in atTop,
      |(alohaParticipants b N : ℝ) / (N : ℝ) - b| *
        ((1 - p) * (((1 - p)⁻¹ + 1) * |Real.log ((1 - p)⁻¹ + 1)| + 1)) < ε / 4 := by
    have ht := (hm_div.sub (tendsto_const_nhds (x := b))).abs.mul_const
      ((1 - p) * (((1 - p)⁻¹ + 1) * |Real.log ((1 - p)⁻¹ + 1)| + 1))
    simp only [sub_self, abs_zero, zero_mul] at ht
    exact (tendsto_order.mp ht).2 (ε / 4) (by positivity)
  have hev_xdiff : ∀ᶠ N : ℕ in atTop,
      |1 - (alohaParticipants b N : ℝ) / (b * (N : ℝ))| / (1 - p) < δg := by
    have ht := ((tendsto_const_nhds (x := (1 : ℝ))).sub hm_ratio).abs.div_const (1 - p)
    simp only [sub_self, abs_zero, zero_div] at ht; exact (tendsto_order.mp ht).2 δg hδg_pos
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_one_le_alohaParticipants hb,
    hev_stirl, hev_logm, hev_mdiff, hev_xdiff] with N hN hm1 hstirl hlogm hmdiff hxdiff k hk
  set m := alohaParticipants b N
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm_le_bN : (m : ℝ) ≤ b * (N : ℝ) := alohaParticipants_le_mul hb.le N
  have hlog_err : (Real.log (max (m : ℝ) 1) / 2 + 1) +
      (Real.log (max (((m - k : ℕ) : ℝ)) 1) / 2 + 1) ≤ Real.log (b * (N : ℝ) + 1) + 2 := by
    have hm_max : max (m : ℝ) 1 ≤ b * (N : ℝ) + 1 :=
      max_le (by linarith) (by linarith [show 0 ≤ b * (N : ℝ) by positivity])
    have hmk_max : max (((m - k : ℕ) : ℝ)) 1 ≤ b * (N : ℝ) + 1 :=
      max_le (by linarith [show ((m - k : ℕ) : ℝ) ≤ (m : ℝ) from Nat.cast_le.mpr (Nat.sub_le m k)])
        (by linarith [show 0 ≤ b * (N : ℝ) by positivity])
    linarith [Real.log_le_log (by positivity) hm_max, Real.log_le_log (by positivity) hmk_max]
  have hmain_id :
      ((m : ℝ) * Real.log (m : ℝ) - (m : ℝ)) -
        (((m - k : ℕ) : ℝ) * Real.log (((m - k : ℕ) : ℝ)) - ((m - k : ℕ) : ℝ)) -
        (k : ℝ) * Real.log (b * (N : ℝ)) + ((m - k : ℕ) : ℝ) * Real.log (1 - p) +
        b * p * (N : ℝ) =
      -((m - k : ℕ) : ℝ) * Real.log ((1 - (k : ℝ) / (m : ℝ)) / (1 - p)) -
        (k : ℝ) + (k : ℝ) * Real.log ((m : ℝ) / (b * (N : ℝ))) + b * p * (N : ℝ) := by
    rw [Nat.cast_sub hk]
    rcases eq_or_lt_of_le hk with rfl | hlt
    · rw [sub_self, zero_mul, sub_zero, zero_mul, add_zero, div_self hmpos.ne', sub_self,
        zero_div, Real.log_zero, neg_zero, zero_mul, zero_sub,
        Real.log_div hmpos.ne' (by positivity)]
      ring
    · have hmk_pos : 0 < (m : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hlt)
      have h1km : 1 - (k : ℝ) / (m : ℝ) = ((m : ℝ) - (k : ℝ)) / (m : ℝ) := by field_simp
      rw [h1km, Real.log_div (div_pos hmk_pos hmpos).ne' hp1_pos.ne',
        Real.log_div hmk_pos.ne' hmpos.ne', Real.log_div hmpos.ne' (by positivity)]
      ring
  let x₁ : ℝ := (1 - (k : ℝ) / (m : ℝ)) / (1 - p)
  let x₂ : ℝ := (1 - ((k : ℝ) / (N : ℝ)) / b) / (1 - p)
  have hx₁_mem : x₁ ∈ Set.Icc 0 ((1 - p)⁻¹ + 1) := by
    refine ⟨div_nonneg (sub_nonneg.mpr ((div_le_one hmpos).mpr (Nat.cast_le.mpr hk)))
      hp1_pos.le, ?_⟩
    dsimp [x₁]; rw [div_eq_mul_inv (1 - (k : ℝ) / (m : ℝ))]
    linarith [mul_le_of_le_one_left (inv_nonneg.mpr hp1_pos.le)
      (sub_le_self 1 (by positivity : 0 ≤ (k : ℝ) / (m : ℝ)))]
  have hx₂_mem : x₂ ∈ Set.Icc 0 ((1 - p)⁻¹ + 1) := by
    have hkN_le_b : (k : ℝ) / (N : ℝ) ≤ b :=
      (div_le_iff₀ hNpos).mpr ((Nat.cast_le.mpr hk).trans hm_le_bN)
    refine ⟨div_nonneg (sub_nonneg.mpr ((div_le_one hb).mpr hkN_le_b)) hp1_pos.le, ?_⟩
    dsimp [x₂]; rw [div_eq_mul_inv (1 - ((k : ℝ) / (N : ℝ)) / b)]
    linarith [mul_le_of_le_one_left (inv_nonneg.mpr hp1_pos.le)
      (sub_le_self 1 (by positivity : 0 ≤ ((k : ℝ) / (N : ℝ)) / b))]
  have hdist_x : dist x₁ x₂ < δg := by
    rw [Real.dist_eq]
    have hdiff : x₁ - x₂ = ((k : ℝ) / (m : ℝ)) * (((m : ℝ) / (b * (N : ℝ))) - 1) / (1 - p) := by
      dsimp [x₁, x₂]; field_simp; ring
    rw [hdiff, abs_div, abs_of_pos hp1_pos, abs_mul,
      abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hmpos.le), abs_sub_comm]
    have hk_le1 : (k : ℝ) / (m : ℝ) ≤ 1 := (div_le_one hmpos).mpr (Nat.cast_le.mpr hk)
    calc
      (k : ℝ) / (m : ℝ) * |1 - (m : ℝ) / (b * (N : ℝ))| / (1 - p)
        ≤ 1 * |1 - (m : ℝ) / (b * (N : ℝ))| / (1 - p) := by gcongr
      _ = |1 - (m : ℝ) / (b * (N : ℝ))| / (1 - p) := by ring
      _ < δg := hxdiff
  have hterm1 : |((m - k : ℕ) : ℝ) / (N : ℝ) * Real.log ((1 - (k : ℝ) / (m : ℝ)) / (1 - p)) -
      (b - (k : ℝ) / (N : ℝ)) * Real.log ((1 - ((k : ℝ) / (N : ℝ)) / b) / (1 - p))| < ε / 2 := by
    have heq1 : ((m - k : ℕ) : ℝ) / (N : ℝ) * Real.log ((1 - (k : ℝ) / (m : ℝ)) / (1 - p)) =
        ((m : ℝ) / (N : ℝ)) * ((1 - p) * (x₁ * Real.log x₁)) := by
      rw [Nat.cast_sub hk]; dsimp [x₁]; field_simp
    have heq2 : (b - (k : ℝ) / (N : ℝ)) * Real.log ((1 - ((k : ℝ) / (N : ℝ)) / b) / (1 - p)) =
        b * ((1 - p) * (x₂ * Real.log x₂)) := by dsimp [x₂]; field_simp
    rw [heq1, heq2]
    exact approx_excess_term1 hb hp1_pos (div_nonneg hmpos.le hNpos.le)
      (by linarith [(div_le_iff₀ hNpos).mpr hm_le_bN]) hx₁_mem hx₂_mem hdist_x hδg hmdiff
  have hterm2 : |((k : ℝ) / (N : ℝ)) * Real.log ((m : ℝ) / (b * (N : ℝ)))| < ε / 4 := by
    rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg _) hNpos.le)]
    have hkN_le : (k : ℝ) / (N : ℝ) ≤ b :=
      (div_le_iff₀ hNpos).mpr ((Nat.cast_le.mpr hk).trans hm_le_bN)
    calc
      (k : ℝ) / (N : ℝ) * |Real.log ((m : ℝ) / (b * (N : ℝ)))|
        ≤ b * |Real.log ((m : ℝ) / (b * (N : ℝ)))| := by gcongr
      _ < ε / 4 := hlogm
  rw [log_binomial_div_poisson_eq hb hp₀ hp₁ hN hk]
  let L := Real.log (m.factorial : ℝ) - Real.log ((m - k).factorial : ℝ) -
    (k : ℝ) * Real.log (b * (N : ℝ)) + ((m - k : ℕ) : ℝ) * Real.log (1 - p) + b * p * (N : ℝ)
  let M_main := -((m - k : ℕ) : ℝ) * Real.log ((1 - (k : ℝ) / (m : ℝ)) / (1 - p)) -
    (k : ℝ) + (k : ℝ) * Real.log ((m : ℝ) / (b * (N : ℝ))) + b * p * (N : ℝ)
  have hLM : |L - M_main| ≤ Real.log (b * (N : ℝ) + 1) + 2 := by
    rw [abs_le]; constructor <;> linarith [le_log_factorial_self_mul_log_sub m,
      log_factorial_le_self_mul_log_sub_add m, le_log_factorial_self_mul_log_sub (m - k),
      log_factorial_le_self_mul_log_sub_add (m - k), hlog_err, hmain_id]
  have hscaled_LM : |-(1 / (N : ℝ)) * L - (-(1 / (N : ℝ)) * M_main)| < ε / 4 := by
    rw [show -(1 / (N : ℝ)) * L - (-(1 / (N : ℝ)) * M_main) = -(L - M_main) / (N : ℝ) by ring,
      abs_div, abs_neg, abs_of_pos hNpos]
    exact (div_le_div_of_nonneg_right hLM hNpos.le).trans_lt hstirl
  have hmain_excess : |-(1 / (N : ℝ)) * M_main - alohaGlobalExcessReal b p ((k : ℝ) / (N : ℝ))| <
      ε / 2 + ε / 4 := by
    have heq : -(1 / (N : ℝ)) * M_main - alohaGlobalExcessReal b p ((k : ℝ) / (N : ℝ)) =
        (((m - k : ℕ) : ℝ) / (N : ℝ) * Real.log ((1 - (k : ℝ) / (m : ℝ)) / (1 - p)) -
          (b - (k : ℝ) / (N : ℝ)) * Real.log ((1 - ((k : ℝ) / (N : ℝ)) / b) / (1 - p))) -
        ((k : ℝ) / (N : ℝ)) * Real.log ((m : ℝ) / (b * (N : ℝ))) := by
      dsimp [M_main]; rw [alohaGlobalExcessReal_def]; field_simp; ring
    rw [heq]; exact (abs_sub _ _).trans_lt (add_lt_add hterm1 hterm2)
  change |-(1 / (N : ℝ)) * L - alohaGlobalExcessReal b p ((k : ℝ) / (N : ℝ))| < ε
  exact (abs_sub_le _ _ _).trans_lt
    ((add_lt_add hscaled_LM hmain_excess).trans_eq (by ring))

private lemma log_localBinomial_div_poisson_eq {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p)
    {N k : ℕ} (hN : 1 ≤ N) (hpN : p < (N : ℝ)) (hk : k ≤ alohaParticipants b N) :
    Real.log ((binomial (N * alohaParticipants b N) (alohaLocalSlotProb p N)).real {k} /
        (poissonMeasure (Real.toNNReal (b * p * (N : ℝ)))).real {k}) =
      (∑ i ∈ Finset.range k,
        Real.log (((N * alohaParticipants b N - i : ℕ) : ℝ) / (b * (N : ℝ) ^ 2))) +
        ((N * alohaParticipants b N - k : ℕ) : ℝ) * Real.log (1 - p / (N : ℝ)) +
        b * p * (N : ℝ) := by
  set m := alohaParticipants b N
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hkNm : k ≤ N * m := hk.trans (Nat.le_mul_of_pos_left m hN)
  rw [binomial_real_singleton, poissonMeasure_real_singleton,
    coe_alohaLocalSlotProb_of_mem hp₀.le hpN.le,
    Real.coe_toNNReal _ (by positivity), Nat.choose_eq_descFactorial_div_factorial,
    Nat.cast_div (Nat.factorial_dvd_descFactorial _ _)
      (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)),
    Nat.descFactorial_eq_prod_range, Nat.cast_prod]
  have hprod_pos : 0 < ∏ i ∈ Finset.range k, ((N * m - i : ℕ) : ℝ) :=
    Finset.prod_pos fun i hi ↦ Nat.cast_pos.mpr (by have := Finset.mem_range.mp hi; omega)
  have h1pN_pos : 0 < 1 - p / (N : ℝ) := sub_pos.mpr ((div_lt_one hNpos).mpr hpN)
  have hratio : ((∏ i ∈ Finset.range k, ((N * m - i : ℕ) : ℝ)) / (k.factorial : ℝ) *
      (p / (N : ℝ)) ^ k * (1 - p / (N : ℝ)) ^ (N * m - k)) /
      (Real.exp (-(b * p * (N : ℝ))) * (b * p * (N : ℝ)) ^ k / (k.factorial : ℝ)) =
      (∏ i ∈ Finset.range k, (((N * m - i : ℕ) : ℝ) / (b * (N : ℝ) ^ 2))) *
        (1 - p / (N : ℝ)) ^ (N * m - k) * Real.exp (b * p * (N : ℝ)) := by
    have hkfac : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
    have hp_ne : p ≠ 0 := hp₀.ne'; have hb_ne : b ≠ 0 := hb.ne'
    have hprod_div : (∏ i ∈ Finset.range k, ((N * m - i : ℕ) : ℝ)) / (b * (N : ℝ) ^ 2) ^ k =
        ∏ i ∈ Finset.range k, (((N * m - i : ℕ) : ℝ) / (b * (N : ℝ) ^ 2)) := by
      rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range]
    have hpow_eq : (p / (N : ℝ)) ^ k / (b * p * (N : ℝ)) ^ k = ((b * (N : ℝ) ^ 2) ^ k)⁻¹ := by
      rw [← div_pow, ← inv_pow]; congr 1; field_simp
    rw [Real.exp_neg, ← hprod_div, div_eq_mul_inv _ ((b * (N : ℝ) ^ 2) ^ k), ← hpow_eq]
    field_simp
  have hprod2_pos : 0 < ∏ i ∈ Finset.range k, (((N * m - i : ℕ) : ℝ) / (b * (N : ℝ) ^ 2)) :=
    Finset.prod_pos fun i hi ↦
      div_pos (Nat.cast_pos.mpr (by have := Finset.mem_range.mp hi; omega)) (by positivity)
  rw [hratio, Real.log_mul (mul_pos hprod2_pos (pow_pos h1pN_pos _)).ne' (Real.exp_pos _).ne',
    Real.log_mul hprod2_pos.ne' (pow_pos h1pN_pos _).ne',
    Real.log_prod (fun i hi ↦ (div_pos (Nat.cast_pos.mpr (by have := Finset.mem_range.mp hi; omega))
      (by positivity)).ne'),
    Real.log_pow, Real.log_exp]

private lemma tendsto_uniform_log_localBinomial_div_poisson {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p) :
    ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ k ≤ alohaParticipants b N,
      |(1 / (N : ℝ)) * Real.log
          ((binomial (N * alohaParticipants b N) (alohaLocalSlotProb p N)).real {k} /
           (poissonMeasure (Real.toNNReal (b * p * (N : ℝ)))).real {k})| < ε := by
  intro ε hε
  have hm_div := tendsto_alohaParticipants_div hb.le
  have hm_ratio := tendsto_alohaParticipants_div_mul hb
  have harg : Tendsto (fun N : ℕ ↦
      (alohaParticipants b N : ℝ) / (b * (N : ℝ)) - 1 / (N : ℝ)) atTop (𝓝 1) := by
    simpa using hm_ratio.sub (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
  have hlog_low : Tendsto (fun N : ℕ ↦
      b * |Real.log ((alohaParticipants b N : ℝ) / (b * (N : ℝ)) - 1 / (N : ℝ))|) atTop (𝓝 0) := by
    have hlog := (Real.continuousAt_log one_ne_zero).tendsto.comp harg
    simp only [Function.comp_def, Real.log_one] at hlog
    simpa using (tendsto_const_nhds (x := b)).mul hlog.abs
  have hlog1p : Tendsto (fun N : ℕ ↦ (N : ℝ) * Real.log (1 - p / (N : ℝ))) atTop (𝓝 (-p)) := by
    have hd : HasDerivAt Real.log 1 1 := by simpa using Real.hasDerivAt_log one_ne_zero
    have hseq : Tendsto (fun N : ℕ ↦ -p / (N : ℝ)) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have ht := (tendsto_const_nhds (x := -p)).mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
        rw [mul_zero] at ht; simpa [div_eq_mul_inv] using ht
      · filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
        simp [hp₀.ne', (Nat.cast_pos.mpr hN).ne']
    have hcomp := hd.tendsto_slope_zero.comp hseq
    simp only [Function.comp_def, smul_eq_mul, Real.log_one, sub_zero] at hcomp
    have hev : (fun N : ℕ ↦ (-p / (N : ℝ))⁻¹ * Real.log (1 + -p / (N : ℝ))) =ᶠ[atTop]
        fun N : ℕ ↦ ((N : ℝ) * Real.log (1 - p / (N : ℝ))) / (-p) := by
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN
      have hNne : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr hN).ne'; have hpne : p ≠ 0 := hp₀.ne'
      rw [show 1 + -p / (N : ℝ) = 1 - p / (N : ℝ) by ring]; field_simp
    have hcomp' := ((tendsto_congr' hev).mp hcomp).mul_const (-p)
    have heq_fin : (fun N : ℕ ↦ ((N : ℝ) * Real.log (1 - p / (N : ℝ))) / (-p) * (-p)) =
        fun N : ℕ ↦ (N : ℝ) * Real.log (1 - p / (N : ℝ)) := by
      funext N; exact div_mul_cancel₀ _ (neg_ne_zero.mpr hp₀.ne')
    rw [heq_fin, one_mul] at hcomp'; exact hcomp'
  have hev1 := (tendsto_order.mp hlog_low).2 (ε / 2) (by positivity)
  have hev2 : ∀ᶠ N : ℕ in atTop,
      |((alohaParticipants b N : ℝ) / (N : ℝ)) * ((N : ℝ) * Real.log (1 - p / (N : ℝ))) + b * p| <
        ε / 4 := by
    have ht := ((hm_div.mul hlog1p).add (tendsto_const_nhds (x := b * p))).abs
    rw [show b * (-p) + b * p = 0 by ring, abs_zero] at ht
    exact (tendsto_order.mp ht).2 (ε / 4) (by positivity)
  have hev3 : ∀ᶠ N : ℕ in atTop,
      (b / (N : ℝ)) * |(N : ℝ) * Real.log (1 - p / (N : ℝ))| < ε / 4 := by
    have hbN : Tendsto (fun N : ℕ ↦ b / (N : ℝ)) atTop (𝓝 0) := by
      simpa [div_eq_mul_inv] using
        (tendsto_const_nhds (x := b)).mul (tendsto_one_div_atTop_nhds_zero_nat (𝕜 := ℝ))
    have ht := hbN.mul hlog1p.abs; rw [zero_mul] at ht
    exact (tendsto_order.mp ht).2 (ε / 4) (by positivity)
  have hev_lb : ∀ᶠ N : ℕ in atTop,
      1 / 2 ≤ (alohaParticipants b N : ℝ) / (b * (N : ℝ)) - 1 / (N : ℝ) :=
    ((tendsto_order.mp harg).1 (1 / 2) (by norm_num)).mono fun _ h ↦ h.le
  filter_upwards [eventually_ge_atTop (max 1 (⌈p⌉₊ + 1)), hev1, hev2, hev3, hev_lb] with
    N hN h1 h2 h3 hlb k hk
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge : ⌈p⌉₊ + 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hpN : p < (N : ℝ) := (Nat.le_ceil p).trans_lt (Nat.cast_lt.mpr (by omega))
  set m := alohaParticipants b N
  have hm_le_bN : (m : ℝ) ≤ b * (N : ℝ) := alohaParticipants_le_mul hb.le N
  rw [log_localBinomial_div_poisson_eq hb hp₀ hN1 hpN hk]
  have hsum_bound : |∑ i ∈ Finset.range k,
      Real.log (((N * m - i : ℕ) : ℝ) / (b * (N : ℝ) ^ 2))| ≤
      (k : ℝ) * |Real.log ((m : ℝ) / (b * (N : ℝ)) - 1 / (N : ℝ))| := by
    have hlow_pos : 0 < (m : ℝ) / (b * (N : ℝ)) - 1 / (N : ℝ) := by linarith
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    have hterm : ∀ i ∈ Finset.range k,
        |Real.log (((N * m - i : ℕ) : ℝ) / (b * (N : ℝ) ^ 2))| ≤
          |Real.log ((m : ℝ) / (b * (N : ℝ)) - 1 / (N : ℝ))| := by
      intro i hi
      have hik : i < k := Finset.mem_range.mp hi
      have him : i ≤ N * m := (hik.le.trans hk).trans (Nat.le_mul_of_pos_left m hN1)
      have hcast : ((N * m - i : ℕ) : ℝ) = (N : ℝ) * (m : ℝ) - (i : ℝ) := by
        rw [Nat.cast_sub him, Nat.cast_mul]
      have hle1 : ((N * m - i : ℕ) : ℝ) / (b * (N : ℝ) ^ 2) ≤ 1 := by
        rw [div_le_one (by positivity), hcast]
        nlinarith [show (0 : ℝ) ≤ (i : ℝ) by positivity,
          show (N : ℝ) * (m : ℝ) ≤ b * (N : ℝ) ^ 2 by nlinarith]
      have hge_low : (m : ℝ) / (b * (N : ℝ)) - 1 / (N : ℝ) ≤
          ((N * m - i : ℕ) : ℝ) / (b * (N : ℝ) ^ 2) := by
        rw [hcast]
        have hi_le : (i : ℝ) ≤ b * (N : ℝ) := (Nat.cast_le.mpr (hik.le.trans hk)).trans hm_le_bN
        have hdiff : ((N : ℝ) * (m : ℝ) - (i : ℝ)) / (b * (N : ℝ) ^ 2) -
            ((m : ℝ) / (b * (N : ℝ)) - 1 / (N : ℝ)) =
            (b * (N : ℝ) - (i : ℝ)) / (b * (N : ℝ) ^ 2) := by
          have hNne : (N : ℝ) ≠ 0 := hNpos.ne'; have hbne : b ≠ 0 := hb.ne'; field_simp; ring
        have hnn : 0 ≤ (b * (N : ℝ) - (i : ℝ)) / (b * (N : ℝ) ^ 2) :=
          div_nonneg (sub_nonneg.mpr hi_le) (by positivity)
        linarith
      have hpos_i : 0 < ((N * m - i : ℕ) : ℝ) / (b * (N : ℝ) ^ 2) := lt_of_lt_of_le hlow_pos hge_low
      rw [abs_of_nonpos (Real.log_nonpos hpos_i.le hle1),
        abs_of_nonpos (Real.log_nonpos hlow_pos.le (by linarith))]
      linarith [Real.log_le_log hlow_pos hge_low]
    exact (Finset.sum_le_sum hterm).trans (by
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, le_rfl])
  have h1_scaled : (1 / (N : ℝ)) *
      |∑ i ∈ Finset.range k, Real.log (((N * m - i : ℕ) : ℝ) / (b * (N : ℝ) ^ 2))| < ε / 2 := by
    have hkN_le : (k : ℝ) / (N : ℝ) ≤ b :=
      (div_le_iff₀ hNpos).mpr ((Nat.cast_le.mpr hk).trans hm_le_bN)
    calc
      (1 / (N : ℝ)) * |∑ i ∈ Finset.range k, Real.log (((N * m - i : ℕ) : ℝ) / (b * (N : ℝ) ^ 2))|
        ≤ ((k : ℝ) / (N : ℝ)) * |Real.log ((m : ℝ) / (b * (N : ℝ)) - 1 / (N : ℝ))| := by
          have hmul := mul_le_mul_of_nonneg_left hsum_bound (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
          linarith [show (1 / (N : ℝ)) * ((k : ℝ) *
              |Real.log ((m : ℝ) / (b * (N : ℝ)) - 1 / (N : ℝ))|) =
            ((k : ℝ) / (N : ℝ)) * |Real.log ((m : ℝ) / (b * (N : ℝ)) - 1 / (N : ℝ))| by ring]
      _ ≤ b * |Real.log ((m : ℝ) / (b * (N : ℝ)) - 1 / (N : ℝ))| := by gcongr
      _ < ε / 2 := h1
  have hkNm : k ≤ N * m := hk.trans (Nat.le_mul_of_pos_left m hN1)
  have h2_scaled : |(1 / (N : ℝ)) * (((N * m - k : ℕ) : ℝ) * Real.log (1 - p / (N : ℝ)) +
      b * p * (N : ℝ))| < ε / 2 := by
    have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
    have heq : (1 / (N : ℝ)) * (((N * m - k : ℕ) : ℝ) * Real.log (1 - p / (N : ℝ)) +
        b * p * (N : ℝ)) =
        (((m : ℝ) / (N : ℝ)) * ((N : ℝ) * Real.log (1 - p / (N : ℝ))) + b * p) -
        ((k : ℝ) / (N : ℝ) ^ 2) * ((N : ℝ) * Real.log (1 - p / (N : ℝ))) := by
      rw [Nat.cast_sub hkNm, Nat.cast_mul]; field_simp; ring
    rw [heq]
    have hkN2 : (k : ℝ) / (N : ℝ) ^ 2 ≤ b / (N : ℝ) := by
      have hkN_le : (k : ℝ) / (N : ℝ) ≤ b :=
        (div_le_iff₀ hNpos).mpr ((Nat.cast_le.mpr hk).trans hm_le_bN)
      calc
        (k : ℝ) / (N : ℝ) ^ 2 = ((k : ℝ) / (N : ℝ)) / (N : ℝ) := by ring
        _ ≤ b / (N : ℝ) := div_le_div_of_nonneg_right hkN_le hNpos.le
    have habs2 : |((k : ℝ) / (N : ℝ) ^ 2) * ((N : ℝ) * Real.log (1 - p / (N : ℝ)))| ≤
        (b / (N : ℝ)) * |(N : ℝ) * Real.log (1 - p / (N : ℝ))| := by
      rw [abs_mul, abs_of_nonneg (div_nonneg (Nat.cast_nonneg k) (sq_nonneg (N : ℝ)))]
      gcongr
    linarith [abs_sub (((m : ℝ) / (N : ℝ)) * ((N : ℝ) * Real.log (1 - p / (N : ℝ))) + b * p)
      (((k : ℝ) / (N : ℝ) ^ 2) * ((N : ℝ) * Real.log (1 - p / (N : ℝ))))]
  rw [add_assoc, mul_add]
  refine (abs_add_le _ _).trans_lt ?_
  rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
  linarith

/-- Uniform Stirling asymptotic convergence of
`- (1 / N) log (Bin(⌊b N⌋₊, p)({k}) / Bin(N ⌊b N⌋₊, p / N)({k}))` to
`alohaGlobalExcessReal b p (k / N)` across all `0 ≤ k ≤ ⌊b N⌋₊`. -/
theorem tendsto_uniform_log_binomial_div_localBinomial {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p)
    (hp₁ : p < 1) :
    ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ k ≤ alohaParticipants b N,
      |-(1 / (N : ℝ)) * Real.log ((binomial (alohaParticipants b N) (alohaGlobalProb p)).real {k} /
          (binomial (N * alohaParticipants b N) (alohaLocalSlotProb p N)).real {k}) -
        alohaGlobalExcessReal b p ((k : ℝ) / (N : ℝ))| < ε := by
  intro ε hε
  filter_upwards [eventually_ge_atTop (max 1 (⌈p⌉₊ + 1)),
    tendsto_uniform_log_binomial_div_poisson hb hp₀ hp₁ (ε / 2) (half_pos hε),
    tendsto_uniform_log_localBinomial_div_poisson hb hp₀ (ε / 2) (half_pos hε)] with
    N hN hpoi hloc k hk
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge : ⌈p⌉₊ + 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hpN : p < (N : ℝ) := (Nat.le_ceil p).trans_lt (Nat.cast_lt.mpr (by omega))
  set m := alohaParticipants b N
  have hkNm : k ≤ N * m := hk.trans (Nat.le_mul_of_pos_left m hN1)
  have hbin_pos : 0 < (binomial m (alohaGlobalProb p)).real {k} := by
    rw [binomial_real_singleton, coe_alohaGlobalProb_of_mem hp₀.le hp₁.le]
    exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hk)) (pow_pos hp₀ k))
      (pow_pos (sub_pos.mpr hp₁) _)
  have hloc_pos : 0 < (binomial (N * m) (alohaLocalSlotProb p N)).real {k} := by
    rw [binomial_real_singleton, coe_alohaLocalSlotProb_of_mem hp₀.le hpN.le]
    exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hkNm))
      (pow_pos (div_pos hp₀ hNpos) k)) (pow_pos (sub_pos.mpr ((div_lt_one hNpos).mpr hpN)) _)
  have hpoi_pos : 0 < (poissonMeasure (Real.toNNReal (b * p * (N : ℝ)))).real {k} :=
    poissonMeasure_real_singleton_pos k (Real.toNNReal_pos.mpr (by positivity))
  have hlog_split : Real.log ((binomial m (alohaGlobalProb p)).real {k} /
        (binomial (N * m) (alohaLocalSlotProb p N)).real {k}) =
      Real.log ((binomial m (alohaGlobalProb p)).real {k} /
        (poissonMeasure (Real.toNNReal (b * p * (N : ℝ)))).real {k}) -
      Real.log ((binomial (N * m) (alohaLocalSlotProb p N)).real {k} /
        (poissonMeasure (Real.toNNReal (b * p * (N : ℝ)))).real {k}) := by
    rw [Real.log_div hbin_pos.ne' hloc_pos.ne', Real.log_div hbin_pos.ne' hpoi_pos.ne',
      Real.log_div hloc_pos.ne' hpoi_pos.ne']; ring
  rw [hlog_split]
  have heq : -(1 / (N : ℝ)) * (Real.log ((binomial m (alohaGlobalProb p)).real {k} /
        (poissonMeasure (Real.toNNReal (b * p * (N : ℝ)))).real {k}) -
      Real.log ((binomial (N * m) (alohaLocalSlotProb p N)).real {k} /
        (poissonMeasure (Real.toNNReal (b * p * (N : ℝ)))).real {k})) -
      alohaGlobalExcessReal b p ((k : ℝ) / (N : ℝ)) =
      (-(1 / (N : ℝ)) * Real.log ((binomial m (alohaGlobalProb p)).real {k} /
        (poissonMeasure (Real.toNNReal (b * p * (N : ℝ)))).real {k}) -
        alohaGlobalExcessReal b p ((k : ℝ) / (N : ℝ))) +
      (1 / (N : ℝ)) * Real.log ((binomial (N * m) (alohaLocalSlotProb p N)).real {k} /
        (poissonMeasure (Real.toNNReal (b * p * (N : ℝ)))).real {k}) := by ring
  rw [heq]
  exact (abs_add_le _ _).trans_lt (by linarith [hpoi k hk, hloc k hk])

/-! ### 2. Compact-set uniform convergence, all-`k` upper bounds, and open-ball lower bounds -/

private lemma compact_uniform_of_unif_log_ratio {b p : ℝ} (hb : 0 < b) (den : ℕ → ℕ → ℝ)
    (hunif : ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ k ≤ alohaParticipants b N,
      |-(1 / (N : ℝ)) * Real.log
          ((binomial (alohaParticipants b N) (alohaGlobalProb p)).real {k} / den N k) -
        alohaGlobalExcessReal b p ((k : ℝ) / (N : ℝ))| < ε)
    {K : Set ℝ} (hK : IsCompact K) :
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ N : ℕ in atTop, ∀ a ∈ K, ∀ k ≤ alohaParticipants b N,
      |(k : ℝ) / (N : ℝ) - a| < δ →
        |-(1 / (N : ℝ)) * Real.log
            ((binomial (alohaParticipants b N) (alohaGlobalProb p)).real {k} / den N k) -
          alohaGlobalExcessReal b p a| < ε := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuousOn_iff.mp
    ((hK.union isCompact_Icc).uniformContinuousOn_of_continuous
      (continuous_alohaGlobalExcessReal b p).continuousOn) (ε / 2) (half_pos hε)
  refine ⟨δ, hδ_pos, ?_⟩
  filter_upwards [eventually_ge_atTop (1 : ℕ), hunif (ε / 2) (half_pos hε)] with
    N hN hN_unif a ha k hk hka
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hk_mem : (k : ℝ) / (N : ℝ) ∈ K ∪ Set.Icc 0 b := Or.inr
    ⟨div_nonneg (Nat.cast_nonneg _) hNpos.le,
     (div_le_iff₀ hNpos).mpr ((Nat.cast_le.mpr hk).trans (alohaParticipants_le_mul hb.le N))⟩
  have h2 : |alohaGlobalExcessReal b p ((k : ℝ) / (N : ℝ)) - alohaGlobalExcessReal b p a| < ε / 2 :=
    hδ _ hk_mem a (Or.inl ha) (by rwa [Real.dist_eq])
  exact (abs_sub_le _ _ _).trans_lt ((add_lt_add (hN_unif k hk) h2).trans_eq (add_halves ε))

private lemma upper_bound_of_unif_log_ratio {b p : ℝ} (hp₀ : 0 < p) (hp₁ : p < 1)
    (den : ℕ → ℕ → ℝ) (hden_pos : ∀ᶠ N : ℕ in atTop, ∀ k ≤ alohaParticipants b N, 0 < den N k)
    (hunif : ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ k ≤ alohaParticipants b N,
      |-(1 / (N : ℝ)) * Real.log
          ((binomial (alohaParticipants b N) (alohaGlobalProb p)).real {k} / den N k) -
        alohaGlobalExcessReal b p ((k : ℝ) / (N : ℝ))| < ε) :
    ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ k ≤ alohaParticipants b N,
      (binomial (alohaParticipants b N) (alohaGlobalProb p)).real {k} ≤
        Real.exp (-(N : ℝ) * (alohaGlobalExcessReal b p ((k : ℝ) / (N : ℝ)) - ε)) * den N k := by
  intro ε hε
  filter_upwards [eventually_ge_atTop (1 : ℕ), hden_pos, hunif ε hε] with N hN hden hN_unif k hk
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hbin_pos : 0 < (binomial (alohaParticipants b N) (alohaGlobalProb p)).real {k} := by
    rw [binomial_real_singleton, coe_alohaGlobalProb_of_mem hp₀.le hp₁.le]
    exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hk)) (pow_pos hp₀ k))
      (pow_pos (sub_pos.mpr hp₁) _)
  have h1 := (abs_lt.mp (hN_unif k hk)).1
  have hlog : Real.log ((binomial (alohaParticipants b N) (alohaGlobalProb p)).real {k} / den N k) ≤
      -(N : ℝ) * (alohaGlobalExcessReal b p ((k : ℝ) / (N : ℝ)) - ε) := by
    have hmul := mul_le_mul_of_nonneg_left h1.le hNpos.le
    have hlhs : (N : ℝ) * (alohaGlobalExcessReal b p ((k : ℝ) / (N : ℝ)) - ε) =
        -(-(N : ℝ) * (alohaGlobalExcessReal b p ((k : ℝ) / (N : ℝ)) - ε)) := by ring
    have hrhs : (N : ℝ) * (-(1 / (N : ℝ)) *
        Real.log ((binomial (alohaParticipants b N) (alohaGlobalProb p)).real {k} / den N k)) =
        -Real.log ((binomial (alohaParticipants b N) (alohaGlobalProb p)).real {k} / den N k) := by
      field_simp
    linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (div_pos hbin_pos (hden k hk))] at hexp
  exact (div_le_iff₀ (hden k hk)).mp hexp

private lemma open_ball_lower_bound_of_unif_log_ratio {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p)
    (hp₁ : p < 1) (den : ℕ → ℕ → ℝ)
    (hden_pos : ∀ᶠ N : ℕ in atTop, ∀ k ≤ alohaParticipants b N, 0 < den N k)
    (hunif : ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ k ≤ alohaParticipants b N,
      |-(1 / (N : ℝ)) * Real.log
          ((binomial (alohaParticipants b N) (alohaGlobalProb p)).real {k} / den N k) -
        alohaGlobalExcessReal b p ((k : ℝ) / (N : ℝ))| < ε)
    {a : ℝ} (ha : a ∈ Set.Ioo 0 b) {r : ℝ} (hr : 0 < r) :
    ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∃ k ≤ alohaParticipants b N,
      (k : ℝ) / (N : ℝ) ∈ Metric.ball a r ∧
      Real.exp (-(N : ℝ) * (alohaGlobalExcessReal b p a + ε)) * den N k ≤
        (binomial (alohaParticipants b N) (alohaGlobalProb p)).real {k} := by
  intro ε hε
  obtain ⟨δ, hδ_pos, hcomp⟩ :=
    compact_uniform_of_unif_log_ratio hb den hunif isCompact_singleton ε hε
  have hba : 0 < b - a := sub_pos.mpr ha.2
  filter_upwards [eventually_ge_atTop (max 1 (max (⌈(b - a)⁻¹⌉₊ + 1) (⌈(min δ r)⁻¹⌉₊ + 1))),
    hden_pos, hcomp] with N hN hden hN_comp
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge1 : ⌈(b - a)⁻¹⌉₊ + 1 ≤ N :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN)
  have hN_ge2 : ⌈(min δ r)⁻¹⌉₊ + 1 ≤ N :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN)
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  let k : ℕ := ⌊a * (N : ℝ)⌋₊
  have hk_le : (k : ℝ) ≤ a * (N : ℝ) := Nat.floor_le (mul_nonneg ha.1.le hNpos.le)
  have hk_gt : a * (N : ℝ) - 1 < (k : ℝ) := by linarith [Nat.lt_floor_add_one (a * (N : ℝ))]
  have hk_m : k ≤ alohaParticipants b N := by
    have h1 : (b - a)⁻¹ < (N : ℝ) := (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr (by omega))
    have h2 : 1 ≤ (b - a) * (N : ℝ) := by have := (inv_lt_iff_one_lt_mul₀ hba).mp h1; linarith
    have hlt : (k : ℝ) < (alohaParticipants b N : ℝ) := by
      linarith [sub_one_lt_alohaParticipants b N,
        show (b - a) * (N : ℝ) = b * (N : ℝ) - a * (N : ℝ) by ring]
    exact Nat.le_of_lt (Nat.cast_lt.mp hlt)
  have hdist_ka : |(k : ℝ) / (N : ℝ) - a| < min δ r := by
    have hdiff : |(k : ℝ) / (N : ℝ) - a| = (a * (N : ℝ) - (k : ℝ)) / (N : ℝ) := by
      rw [abs_of_nonpos (by rw [sub_nonpos, div_le_iff₀ hNpos]; exact hk_le)]; field_simp; ring
    rw [hdiff, div_lt_iff₀ hNpos]
    have h1 : (min δ r)⁻¹ < (N : ℝ) := (Nat.le_ceil _).trans_lt (Nat.cast_lt.mpr (by omega))
    have h2 : 1 < min δ r * (N : ℝ) := by
      linarith [(inv_lt_iff_one_lt_mul₀ (lt_min hδ_pos hr)).mp h1, mul_comm (min δ r) (N : ℝ)]
    linarith
  have hbin_pos : 0 < (binomial (alohaParticipants b N) (alohaGlobalProb p)).real {k} := by
    rw [binomial_real_singleton, coe_alohaGlobalProb_of_mem hp₀.le hp₁.le]
    exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hk_m)) (pow_pos hp₀ k))
      (pow_pos (sub_pos.mpr hp₁) _)
  have h2 := (abs_lt.mp (hN_comp a (mem_singleton a) k hk_m
    (hdist_ka.trans_le (min_le_left _ _)))).2
  have hlog : -(N : ℝ) * (alohaGlobalExcessReal b p a + ε) ≤
      Real.log ((binomial (alohaParticipants b N) (alohaGlobalProb p)).real {k} / den N k) := by
    have hmul := mul_le_mul_of_nonneg_left h2.le hNpos.le
    have hrhs : (N : ℝ) * (alohaGlobalExcessReal b p a + ε) =
        -(-(N : ℝ) * (alohaGlobalExcessReal b p a + ε)) := by ring
    have hlhs : (N : ℝ) * (-(1 / (N : ℝ)) *
        Real.log ((binomial (alohaParticipants b N) (alohaGlobalProb p)).real {k} / den N k)) =
        -Real.log ((binomial (alohaParticipants b N) (alohaGlobalProb p)).real {k} / den N k) := by
      field_simp
    linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (div_pos hbin_pos (hden k hk_m))] at hexp
  exact ⟨k, hk_m, by rw [Metric.mem_ball, Real.dist_eq]; exact hdist_ka.trans_le (min_le_right _ _),
    (le_div_iff₀ (hden k hk_m)).mp hexp⟩

private lemma poisson_den_eventually_pos {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p) :
    ∀ᶠ N : ℕ in atTop, ∀ k ≤ alohaParticipants b N,
      0 < (poissonMeasure (Real.toNNReal (b * p * (N : ℝ)))).real {k} := by
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with N hN k _
  exact poissonMeasure_real_singleton_pos k (Real.toNNReal_pos.mpr (by positivity))

private lemma localBinomial_den_eventually_pos {b p : ℝ} (hp₀ : 0 < p) :
    ∀ᶠ N : ℕ in atTop, ∀ k ≤ alohaParticipants b N,
      0 < (binomial (N * alohaParticipants b N) (alohaLocalSlotProb p N)).real {k} := by
  filter_upwards [eventually_ge_atTop (max 1 (⌈p⌉₊ + 1))] with N hN k hk
  have hN1 : 1 ≤ N := le_trans (le_max_left _ _) hN
  have hN_ge : ⌈p⌉₊ + 1 ≤ N := le_trans (le_max_right _ _) hN
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hpN : p < (N : ℝ) := (Nat.le_ceil p).trans_lt (Nat.cast_lt.mpr (by omega))
  have hkNm : k ≤ N * alohaParticipants b N := hk.trans (Nat.le_mul_of_pos_left _ hN1)
  rw [binomial_real_singleton, coe_alohaLocalSlotProb_of_mem hp₀.le hpN.le]
  exact mul_pos (mul_pos (Nat.cast_pos.mpr (Nat.choose_pos hkNm))
    (pow_pos (div_pos hp₀ hNpos) k)) (pow_pos (sub_pos.mpr ((div_lt_one hNpos).mpr hpN)) _)

/-- Uniform convergence on compact subsets `K` for `(G)` vs `Poi(b p N)`. -/
theorem tendsto_uniformOn_log_binomial_div_poisson_of_isCompact {b p : ℝ} (hb : 0 < b)
    (hp₀ : 0 < p) (hp₁ : p < 1) {K : Set ℝ} (hK : IsCompact K) :
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ N : ℕ in atTop, ∀ a ∈ K, ∀ k ≤ alohaParticipants b N,
      |(k : ℝ) / (N : ℝ) - a| < δ →
        |-(1 / (N : ℝ)) * Real.log
            ((binomial (alohaParticipants b N) (alohaGlobalProb p)).real {k} /
             (poissonMeasure (Real.toNNReal (b * p * (N : ℝ)))).real {k}) -
          alohaGlobalExcessReal b p a| < ε :=
  compact_uniform_of_unif_log_ratio hb _
    (tendsto_uniform_log_binomial_div_poisson hb hp₀ hp₁) hK

/-- Uniform convergence on compact subsets `K` for `(G)` vs `Bin(N ⌊b N⌋₊, p / N)`. -/
theorem tendsto_uniformOn_log_binomial_div_localBinomial_of_isCompact {b p : ℝ} (hb : 0 < b)
    (hp₀ : 0 < p) (hp₁ : p < 1) {K : Set ℝ} (hK : IsCompact K) :
    ∀ ε > 0, ∃ δ > 0, ∀ᶠ N : ℕ in atTop, ∀ a ∈ K, ∀ k ≤ alohaParticipants b N,
      |(k : ℝ) / (N : ℝ) - a| < δ →
        |-(1 / (N : ℝ)) * Real.log
            ((binomial (alohaParticipants b N) (alohaGlobalProb p)).real {k} /
             (binomial (N * alohaParticipants b N) (alohaLocalSlotProb p N)).real {k}) -
          alohaGlobalExcessReal b p a| < ε :=
  compact_uniform_of_unif_log_ratio hb _
    (tendsto_uniform_log_binomial_div_localBinomial hb hp₀ hp₁) hK

/-- Explicit exponential upper bound valid for ALL `k ≤ alohaParticipants b N` comparing `(G)`
against `Poi(b p N)`. -/
theorem binomial_real_singleton_le_exp_mul_poisson {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p)
    (hp₁ : p < 1) :
    ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ k ≤ alohaParticipants b N,
      (binomial (alohaParticipants b N) (alohaGlobalProb p)).real {k} ≤
        Real.exp (-(N : ℝ) * (alohaGlobalExcessReal b p ((k : ℝ) / (N : ℝ)) - ε)) *
          (poissonMeasure (Real.toNNReal (b * p * (N : ℝ)))).real {k} :=
  upper_bound_of_unif_log_ratio hp₀ hp₁ _ (poisson_den_eventually_pos hb hp₀)
    (tendsto_uniform_log_binomial_div_poisson hb hp₀ hp₁)

/-- Explicit exponential upper bound valid for ALL `k ≤ alohaParticipants b N` comparing `(G)`
against `Bin(N ⌊b N⌋₊, p / N)`. -/
theorem binomial_real_singleton_le_exp_mul_localBinomial {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p)
    (hp₁ : p < 1) :
    ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∀ k ≤ alohaParticipants b N,
      (binomial (alohaParticipants b N) (alohaGlobalProb p)).real {k} ≤
        Real.exp (-(N : ℝ) * (alohaGlobalExcessReal b p ((k : ℝ) / (N : ℝ)) - ε)) *
          (binomial (N * alohaParticipants b N) (alohaLocalSlotProb p N)).real {k} :=
  upper_bound_of_unif_log_ratio hp₀ hp₁ _ (localBinomial_den_eventually_pos hp₀)
    (tendsto_uniform_log_binomial_div_localBinomial hb hp₀ hp₁)

/-- Exponential lower bound on open balls in `(0, b)` comparing `(G)` against `Poi(b p N)`. -/
theorem exists_mem_ball_exp_mul_poisson_le_binomial {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p)
    (hp₁ : p < 1) {a : ℝ} (ha : a ∈ Set.Ioo 0 b) {r : ℝ} (hr : 0 < r) :
    ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∃ k ≤ alohaParticipants b N,
      (k : ℝ) / (N : ℝ) ∈ Metric.ball a r ∧
      Real.exp (-(N : ℝ) * (alohaGlobalExcessReal b p a + ε)) *
        (poissonMeasure (Real.toNNReal (b * p * (N : ℝ)))).real {k} ≤
        (binomial (alohaParticipants b N) (alohaGlobalProb p)).real {k} :=
  open_ball_lower_bound_of_unif_log_ratio hb hp₀ hp₁ _ (poisson_den_eventually_pos hb hp₀)
    (tendsto_uniform_log_binomial_div_poisson hb hp₀ hp₁) ha hr

/-- Exponential lower bound on open balls in `(0, b)` comparing `(G)` against
`Bin(N ⌊b N⌋₊, p / N)`. -/
theorem exists_mem_ball_exp_mul_localBinomial_le_binomial {b p : ℝ} (hb : 0 < b) (hp₀ : 0 < p)
    (hp₁ : p < 1) {a : ℝ} (ha : a ∈ Set.Ioo 0 b) {r : ℝ} (hr : 0 < r) :
    ∀ ε > 0, ∀ᶠ N : ℕ in atTop, ∃ k ≤ alohaParticipants b N,
      (k : ℝ) / (N : ℝ) ∈ Metric.ball a r ∧
      Real.exp (-(N : ℝ) * (alohaGlobalExcessReal b p a + ε)) *
        (binomial (N * alohaParticipants b N) (alohaLocalSlotProb p N)).real {k} ≤
        (binomial (alohaParticipants b N) (alohaGlobalProb p)).real {k} :=
  open_ball_lower_bound_of_unif_log_ratio hb hp₀ hp₁ _ (localBinomial_den_eventually_pos hp₀)
    (tendsto_uniform_log_binomial_div_localBinomial hb hp₀ hp₁) ha hr

/-- Boundary Stirling exponential rate at `p = 1`: `(1 / N) log Poi(b N)({⌊b N⌋₊}) → 0`. -/
theorem tendsto_one_div_mul_log_poisson_alohaParticipants {b : ℝ} (hb : 0 < b) :
    Tendsto (fun N : ℕ ↦
      (1 / (N : ℝ)) *
        Real.log ((poissonMeasure (Real.toNNReal (b * (N : ℝ)))).real {alohaParticipants b N}))
      atTop (𝓝 0) := by
  have hm_div := tendsto_alohaParticipants_div hb.le
  have hm_ratio := tendsto_alohaParticipants_div_mul hb
  have hlog_m_ratio : Tendsto (fun N : ℕ ↦
      Real.log ((alohaParticipants b N : ℝ) / (b * (N : ℝ)))) atTop (𝓝 0) := by
    simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp hm_ratio
  have hbound_lim : Tendsto (fun N : ℕ ↦
      (Real.log (b * (N : ℝ) + 1) + 2) / (N : ℝ) +
        |b - (alohaParticipants b N : ℝ) / (N : ℝ)| +
        b * |Real.log ((alohaParticipants b N : ℝ) / (b * (N : ℝ)))|) atTop (𝓝 0) := by
    have ht1 := tendsto_log_mul_add_one_div b hb
    have ht2 := ((tendsto_const_nhds (x := b)).sub hm_div).abs
    rw [sub_self, abs_zero] at ht2
    have ht3 := (tendsto_const_nhds (x := b)).mul hlog_m_ratio.abs
    simp only [abs_zero, mul_zero] at ht3
    simpa using (ht1.add ht2).add ht3
  refine squeeze_zero_norm' ?_ hbound_lim
  filter_upwards [eventually_ge_atTop (1 : ℕ), eventually_one_le_alohaParticipants hb] with N hN hm1
  set m := alohaParticipants b N
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hNne : (N : ℝ) ≠ 0 := hNpos.ne'
  have hmpos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hm_le_bN : (m : ℝ) ≤ b * (N : ℝ) := alohaParticipants_le_mul hb.le N
  have hm_fac_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
  rw [poissonMeasure_real_singleton, Real.coe_toNNReal _ (by positivity),
    Real.log_div (mul_pos (Real.exp_pos _) (pow_pos (by positivity) m)).ne' hm_fac_pos.ne',
    Real.log_mul (Real.exp_pos _).ne' (pow_pos (by positivity) m).ne', Real.log_exp, Real.log_pow]
  have hmain_eq :
      (-(b * (N : ℝ)) + (m : ℝ) * Real.log (b * (N : ℝ)) - Real.log (m.factorial : ℝ)) =
        (((m : ℝ) * Real.log (m : ℝ) - (m : ℝ)) - Real.log (m.factorial : ℝ)) -
          (b * (N : ℝ) - (m : ℝ)) -
          (m : ℝ) * Real.log ((m : ℝ) / (b * (N : ℝ))) := by
    rw [Real.log_div hmpos.ne' (by positivity)]; ring
  have hfac_err : |((m : ℝ) * Real.log (m : ℝ) - (m : ℝ)) - Real.log (m.factorial : ℝ)| ≤
      Real.log (b * (N : ℝ) + 1) + 2 := by
    have hm_max : max (m : ℝ) 1 ≤ b * (N : ℝ) + 1 :=
      max_le (by linarith) (by linarith [show 0 ≤ b * (N : ℝ) by positivity])
    rw [abs_le]; constructor <;>
      linarith [le_log_factorial_self_mul_log_sub m, log_factorial_le_self_mul_log_sub_add m,
        Real.log_le_log (by positivity) hm_max]
  rw [hmain_eq, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))]
  have htri : |(((m : ℝ) * Real.log (m : ℝ) - (m : ℝ)) - Real.log (m.factorial : ℝ)) -
      (b * (N : ℝ) - (m : ℝ)) - (m : ℝ) * Real.log ((m : ℝ) / (b * (N : ℝ)))| ≤
      |((m : ℝ) * Real.log (m : ℝ) - (m : ℝ)) - Real.log (m.factorial : ℝ)| +
        |b * (N : ℝ) - (m : ℝ)| +
        |(m : ℝ) * Real.log ((m : ℝ) / (b * (N : ℝ)))| :=
    (abs_sub _ _).trans (by gcongr; exact abs_sub _ _)
  have h1 : (1 / (N : ℝ)) *
      |((m : ℝ) * Real.log (m : ℝ) - (m : ℝ)) - Real.log (m.factorial : ℝ)| ≤
      (Real.log (b * (N : ℝ) + 1) + 2) / (N : ℝ) := by
    have := mul_le_mul_of_nonneg_left hfac_err (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
    linarith [show (1 / (N : ℝ)) * (Real.log (b * (N : ℝ) + 1) + 2) =
      (Real.log (b * (N : ℝ) + 1) + 2) / (N : ℝ) by ring]
  have h2 : (1 / (N : ℝ)) * |b * (N : ℝ) - (m : ℝ)| = |b - (m : ℝ) / (N : ℝ)| := by
    have hdiff : b * (N : ℝ) - (m : ℝ) = (N : ℝ) * (b - (m : ℝ) / (N : ℝ)) := by field_simp
    rw [hdiff, abs_mul, abs_of_pos hNpos]; field_simp
  have h3 : (1 / (N : ℝ)) * |(m : ℝ) * Real.log ((m : ℝ) / (b * (N : ℝ)))| ≤
      b * |Real.log ((m : ℝ) / (b * (N : ℝ)))| := by
    rw [abs_mul, abs_of_nonneg hmpos.le,
      show (1 / (N : ℝ)) * ((m : ℝ) * |Real.log ((m : ℝ) / (b * (N : ℝ)))|) =
        ((m : ℝ) / (N : ℝ)) * |Real.log ((m : ℝ) / (b * (N : ℝ)))| by ring]
    have hmN_le : (m : ℝ) / (N : ℝ) ≤ b := (div_le_iff₀ hNpos).mpr hm_le_bN
    gcongr
  have hmul_tri := mul_le_mul_of_nonneg_left htri (by positivity : (0 : ℝ) ≤ 1 / (N : ℝ))
  linarith [show (1 / (N : ℝ)) *
      (|((m : ℝ) * Real.log (m : ℝ) - (m : ℝ)) - Real.log (m.factorial : ℝ)| +
        |b * (N : ℝ) - (m : ℝ)| + |(m : ℝ) * Real.log ((m : ℝ) / (b * (N : ℝ)))|) =
      (1 / (N : ℝ)) * |((m : ℝ) * Real.log (m : ℝ) - (m : ℝ)) - Real.log (m.factorial : ℝ)| +
        (1 / (N : ℝ)) * |b * (N : ℝ) - (m : ℝ)| +
        (1 / (N : ℝ)) * |(m : ℝ) * Real.log ((m : ℝ) / (b * (N : ℝ)))| by ring]

end Papers.arxiv_2301_08180
