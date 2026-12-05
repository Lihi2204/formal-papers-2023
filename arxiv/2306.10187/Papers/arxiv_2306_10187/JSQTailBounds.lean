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

public import Papers.arxiv_2306_10187.JSQLimitingDist

import PaperLib.Probability.MarkovChain.FosterDrift

/-!
# Exponential Tail Bounds and Large Deviations for Continuous-Time JSQ

This module formalizes Theorem 2 and its proof
(`JSQ_cont.tex`, lines 54–67, 255–306) for the `n`-server continuous-time Join-the-Shortest-Queue
(JSQ) system from Jhunjhunwala, Hurtado-Lange, and Maguluri (`arXiv:2306.10187v1`).

Specifically:
1. Using Lemma 4 (`jsq_mgf_steady_state`), Claim 1 (`jsq_abs_integral_jsqBeta_sub_le`), and exact
   Chernoff optimization at `θ_{x,n} = (1 / ε_n) log (x / ((1 - ε_n) (x + ε_n)))`, we prove the
   non-asymptotic exponential upper tail bound `\eqref{eq: jsq_cont_tail_bound}` for all
   `x > 1 - ε_n` whenever `ε_n ∈ (0, 1 / 2]` and `n ε_n log(1 / ε_n) < jsqThetaPerp / 4`.
2. Using steady-state cut-set flux balance across `{q | jsqTotal q ≤ k}`, we prove pooled-`M/M/1`
   stochastic dominance `(1 - ε_n)^m ≤ ℙ_{π_n}(jsqTotal q ≥ m)` for all `n ≥ 1`, `ε_n ∈ (0, 1)`,
   and `m : ℕ` (with exact equality `(1 - ε_n)^m` when `n = 1`), and deduce the sharp exponential
   lower tail bounds `(1 - ε_n) exp(-θ_n x) ≤ (1 - ε_n)^{⌊x / ε_n⌋ + 1} ≤ ℙ_{π_n}(ε_n q̄ > x)` and
   `(1 - ε_n) exp(-θ_n x) ≤ ℙ_{π_n}(ε_n q̄ ≥ x)` for all `x ≥ 0`.
3. Combining the upper and lower exponential tail bounds, we establish the exact logarithmic
   large-deviation decay rate `-(1 / x) log ℙ_{π_n}(ε_n q̄ > x) → θ_n ∈ (1, 1 / (1 - ε_n))` as
   `x → ∞` (`\eqref{eq: jsq_cont_large_dev}`), together with concrete counterexamples to the
   unreflected prefactor `(1 - ε_n)⁻¹` in `\eqref{eq: jsq_cont_tail_lowerbound}` and an explicit
   multi-server super-slowdown witness (`n ≥ 2`, `α > 1`) inhabiting all hypotheses of Theorem 2.

## Main declarations

* Non-asymptotic exponential upper tail bounds (`\eqref{eq: jsq_cont_tail_bound}`):
  `jsqKappa2`, `jsqKappa2_def`, `jsqKappa2_pos`, `jsq_total_nonstrict_upper_tail_bound`,
  `jsq_total_upper_tail_bound`.
* Pooled-`M/M/1` stochastic dominance and lower tail bounds
  (`\eqref{eq: jsq_cont_tail_lowerbound}`):
  `jsq_total_ge_nat_lower_bound`, `jsq_total_eq_one_ge_nat`, `jsq_total_lower_tail_bound`,
  `jsq_total_nonstrict_lower_tail_bound`, `jsq_total_grid_lower_tail_bound`.
* Counterexamples, large-deviation limit (`\eqref{eq: jsq_cont_large_dev}`), and witness:
  `exists_jsq_counterexample_tail_lowerbound`,
  `exists_jsq_multiserver_counterexample_tail_lowerbound`, `jsq_total_large_deviation`,
  `exists_jsq_super_slowdown_witness`.

## Source correspondence

In `arXiv:2306.10187v1`:
* `JSQ_cont.tex` (`\label{thm: jsq_cont_tail_bound}`, lines 54–67, 255–306).

## Formalization Notes

In `arXiv:2306.10187v1` (`JSQ_cont.tex`,
`\eqref{eq: jsq_cont_tail_lowerbound}`, lines 58–61 and 299–302), the pooled-`M/M/1` lower-tail
derivation writes `(1 - ε_n)^{⌈x / ε_n⌉} ≥ (1 - ε_n)^{x / ε_n - 1} = (1 - ε_n)⁻¹ exp(-θ_n x)`.
Because `0 < 1 - ε_n < 1`, `t ↦ (1 - ε_n)^t` is decreasing rather than increasing, and for `x ≥ 0`
strict exceedance `ε_n q_{ssq} > x` on `ℕ` is `q_{ssq} ≥ ⌊x / ε_n⌋ + 1 ≤ x / ε_n + 1`, giving
`(1 - ε_n)^{⌊x / ε_n⌋ + 1} ≥ (1 - ε_n)^{x / ε_n + 1} = (1 - ε_n) exp(-θ_n x)`
(`jsq_total_lower_tail_bound`; see `exists_jsq_counterexample_tail_lowerbound` and
`exists_jsq_multiserver_counterexample_tail_lowerbound` for concrete counterexamples to the
`(1 - ε_n)⁻¹` prefactor). The logarithmic large-deviation limit `\eqref{eq: jsq_cont_large_dev}` as
`x → ∞` is unaffected and holds verbatim (`jsq_total_large_deviation`).
-/

public section

noncomputable section

namespace Papers.arxiv_2306_10187

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal BigOperators Topology

/-! ### 1. SSC Tail Constant `jsqKappa2` and Non-Asymptotic Upper Tail Bound -/

/-- State-Space-Collapse error prefactor `κ_2 = 4 e κ_⊥^2 / θ_⊥` in the JSQ upper tail bound. -/
def jsqKappa2 : ℝ :=
  4 * Real.exp 1 * jsqKappaPerp ^ 2 / jsqThetaPerp

/-- Definitional expansion of `jsqKappa2`. -/
theorem jsqKappa2_def :
    jsqKappa2 = 4 * Real.exp 1 * jsqKappaPerp ^ 2 / jsqThetaPerp := by
  unfold jsqKappa2; rfl

/-- Positivity of `jsqKappa2`. -/
theorem jsqKappa2_pos : 0 < jsqKappa2 := by
  rw [jsqKappa2_def, jsqKappaPerp_def, jsqThetaPerp_def]
  positivity

private lemma half_lt_log_two : (1 : ℝ) / 2 < Real.log 2 := by
  rw [Real.lt_log_iff_exp_lt two_pos]
  have h1 : (3 : ℝ) / 4 ≤ Real.exp (-(1 : ℝ) / 4) := by
    linarith [Real.add_one_le_exp (-(1 : ℝ) / 4)]
  have hm := mul_le_mul_of_nonneg_right h1 (Real.exp_pos (1 / 4 : ℝ)).le
  rw [← Real.exp_add, show -(1 : ℝ) / 4 + 1 / 4 = 0 by ring, Real.exp_zero] at hm
  have hstep : Real.exp (1 / 4 : ℝ) ≤ 4 / 3 := by linarith
  have hpow : Real.exp (1 / 2 : ℝ) = (Real.exp (1 / 4 : ℝ)) ^ 2 := by
    rw [← Real.exp_nat_mul]; congr 1; norm_num
  rw [hpow]
  exact (pow_le_pow_left₀ (Real.exp_pos _).le hstep 2).trans_lt (by norm_num)

private lemma log_two_lt_one : Real.log 2 < 1 := by
  rw [Real.log_lt_iff_lt_exp two_pos]
  linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]

/-- **Non-strict exponential upper tail bound for scaled JSQ total queue length**: for `n ≥ 1`,
`0 < mu`, `ε ∈ (0, 1 / 2]`, `lam = n * mu * (1 - ε)`, `n * ε * log(1 / ε) < jsqThetaPerp / 4`, and
`1 - ε < x`,
`ℙ_{π_n}(ε * jsqTotal q ≥ x) ≤ 2 e x (1 - jsqKappa2 * n * ε * log ε) exp(-heavyTrafficRate ε * x)`.
-/
theorem jsq_total_nonstrict_upper_tail_bound {n : ℕ} [NeZero n] {lam mu ε x : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioc 0 (1 / 2)) (hlam : lam = (n : ℝ) * mu * (1 - ε))
    (hperp : (n : ℝ) * ε * Real.log (1 / ε) < jsqThetaPerp / 4) (hx : 1 - ε < x) :
    (jsqStationaryMeasure n lam mu).real {q | x ≤ ε * (jsqTotal q : ℝ)} ≤
      2 * Real.exp 1 * x * (1 - jsqKappa2 * (n : ℝ) * ε * Real.log ε) *
        Real.exp (-heavyTrafficRate ε * x) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hε_pos : 0 < ε := hε.1
  have hε_oo : ε ∈ Set.Ioo 0 1 := ⟨hε_pos, by linarith [hε.2]⟩
  have h1m : 0 < 1 - ε := sub_pos.mpr hε_oo.2
  have hx_gt_eps : ε < x := by linarith [hε.2]
  have hx_pos : 0 < x := hε_pos.trans hx_gt_eps
  have hxe_pos : 0 < x + ε := add_pos hx_pos hε_pos
  set ν := jsqStationaryMeasure n lam mu
  let ratio : ℝ := x / ((1 - ε) * (x + ε))
  have hratio_gt1 : 1 < ratio := by
    dsimp only [ratio]
    rw [one_lt_div (mul_pos h1m hxe_pos)]
    nlinarith
  have hratio_pos : 0 < ratio := zero_lt_one.trans hratio_gt1
  let θs : ℝ := (1 / ε) * Real.log ratio
  have hθs_pos : 0 < θs := mul_pos (one_div_pos.mpr hε_pos) (Real.log_pos hratio_gt1)
  have hratio_lt : ratio < 1 / (1 - ε) := by
    dsimp only [ratio]
    rw [div_lt_div_iff₀ (mul_pos h1m hxe_pos) h1m]
    nlinarith [mul_pos h1m hε_pos]
  have hθs_lt_rate : θs < heavyTrafficRate ε := by
    rw [heavyTrafficRate_def]
    exact mul_lt_mul_of_pos_left (Real.log_lt_log hratio_pos hratio_lt) (one_div_pos.mpr hε_pos)
  have hθs_le2 : θs ≤ 2 := hθs_lt_rate.le.trans (heavyTrafficRate_le_two hε)
  have hge2 : (2 : ℝ) ≤ 1 / ε := (le_div_iff₀ hε_pos).mpr (by linarith [hε.2])
  have hlog_gt_half : 1 / 2 < Real.log (1 / ε) :=
    half_lt_log_two.trans_le (Real.log_le_log two_pos hge2)
  have hlog_pos : 0 < Real.log (1 / ε) := by linarith
  have h2_perp : 2 * |θs| * (n : ℝ) * ε * Real.log (1 / ε) < jsqThetaPerp := by
    rw [abs_of_pos hθs_pos]
    have hprod_pos : 0 < (n : ℝ) * ε * Real.log (1 / ε) :=
      mul_pos (mul_pos hn hε_pos) hlog_pos
    nlinarith
  have h1_perp : θs * (n : ℝ) * ε ≤ jsqThetaPerp := by
    have hθnε_pos : 0 < θs * (n : ℝ) * ε := mul_pos (mul_pos hθs_pos hn) hε_pos
    rw [abs_of_pos hθs_pos] at h2_perp
    nlinarith
  obtain ⟨hV_int, _, hmgf_eq⟩ := jsq_mgf_steady_state hmu hε_oo (fun _ ↦ hε.2) hlam
    hθs_lt_rate h1_perp
  have hβ_err := jsq_abs_integral_jsqBeta_sub_le hmu hε hlam hθs_lt_rate h2_perp
  have hκ2_nonneg : 0 ≤ 1 - jsqKappa2 * (n : ℝ) * ε * Real.log ε := by
    have hlog_neg : Real.log ε < 0 := Real.log_neg hε_pos hε_oo.2
    have hprod_neg : jsqKappa2 * (n : ℝ) * ε * Real.log ε < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (mul_pos jsqKappa2_pos hn) hε_pos) hlog_neg
    linarith
  have hβ_le : ∫ q, jsqBeta mu ε θs q ∂ν ≤
      (n : ℝ) * mu * ε * (1 - jsqKappa2 * (n : ℝ) * ε * Real.log ε) := by
    have h1 : (∫ q, jsqBeta mu ε θs q ∂ν) - (n : ℝ) * mu * ε ≤
        mu * ((2 * Real.exp 1 * jsqKappaPerp ^ 2 / jsqThetaPerp) *
          |θs| * (n : ℝ) ^ 2 * ε ^ 2 * Real.log (1 / ε)) :=
      (le_abs_self _).trans hβ_err
    rw [abs_of_pos hθs_pos] at h1
    have hlog_inv : Real.log (1 / ε) = -Real.log ε := by rw [one_div, Real.log_inv]
    have hc_pos : 0 ≤ (2 * Real.exp 1 * jsqKappaPerp ^ 2 / jsqThetaPerp) *
        (n : ℝ) ^ 2 * ε ^ 2 * Real.log (1 / ε) := by
      have := jsqKappaPerp_pos; have := jsqThetaPerp_pos
      positivity
    have hmul2 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hθs_le2 hc_pos) hmu.le
    rw [jsqKappa2_def]
    linarith [show mu * (θs * ((2 * Real.exp 1 * jsqKappaPerp ^ 2 / jsqThetaPerp) *
        (n : ℝ) ^ 2 * ε ^ 2 * Real.log (1 / ε))) =
        mu * ((2 * Real.exp 1 * jsqKappaPerp ^ 2 / jsqThetaPerp) *
          θs * (n : ℝ) ^ 2 * ε ^ 2 * Real.log (1 / ε)) by ring,
      show mu * (2 * ((2 * Real.exp 1 * jsqKappaPerp ^ 2 / jsqThetaPerp) *
        (n : ℝ) ^ 2 * ε ^ 2 * Real.log (1 / ε))) =
        -(n : ℝ) * mu * ε * ((4 * Real.exp 1 * jsqKappaPerp ^ 2 / jsqThetaPerp) *
          (n : ℝ) * ε * Real.log ε) by rw [hlog_inv]; ring]
  have hexp_θs : Real.exp (ε * θs) = ratio := by
    dsimp only [θs]
    rw [← mul_assoc, mul_one_div_cancel hε_pos.ne', one_mul, Real.exp_log hratio_pos]
  have hγ_eq : jsqGamma n lam mu ε θs = (n : ℝ) * mu * ε / (x + ε) := by
    rw [jsqGamma_def, hexp_θs, hlam]
    dsimp only [ratio]
    have h1m_ne := h1m.ne'; have hxe_ne := hxe_pos.ne'
    field_simp [h1m_ne, hxe_ne]; ring
  have hmgf_le : ∫ q, Real.exp (θs * ε * (jsqTotal q : ℝ)) ∂ν ≤
      (x + ε) * (1 - jsqKappa2 * (n : ℝ) * ε * Real.log ε) := by
    rw [hmgf_eq, hγ_eq]
    have hnmε_pos : 0 < (n : ℝ) * mu * ε := mul_pos (mul_pos hn hmu) hε_pos
    have hinv_pos : 0 ≤ 1 / ((n : ℝ) * mu * ε / (x + ε)) := by positivity
    calc (1 / ((n : ℝ) * mu * ε / (x + ε))) * ∫ q, jsqBeta mu ε θs q ∂ν
        ≤ (1 / ((n : ℝ) * mu * ε / (x + ε))) *
            ((n : ℝ) * mu * ε * (1 - jsqKappa2 * (n : ℝ) * ε * Real.log ε)) :=
          mul_le_mul_of_nonneg_left hβ_le hinv_pos
      _ = (x + ε) * (1 - jsqKappa2 * (n : ℝ) * ε * Real.log ε) := by
          have hnmε_ne := hnmε_pos.ne'; have hxe_ne := hxe_pos.ne'
          field_simp [hnmε_ne, hxe_ne]
  have hset : {q : Fin n → ℕ | Real.exp (θs * x) ≤ Real.exp (θs * ε * (jsqTotal q : ℝ))} =
      {q : Fin n → ℕ | x ≤ ε * (jsqTotal q : ℝ)} := by
    ext q
    simp only [Set.mem_ofPred_eq, Real.exp_le_exp, mul_assoc, mul_le_mul_iff_right₀ hθs_pos]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ ↦ (Real.exp_pos _).le) hV_int (Real.exp (θs * x))
  rw [hset] at hmarkov
  have hprob_θs : ν.real {q | x ≤ ε * (jsqTotal q : ℝ)} ≤
      (x + ε) * (1 - jsqKappa2 * (n : ℝ) * ε * Real.log ε) * Real.exp (-θs * x) := by
    have hm := mul_le_mul_of_nonneg_right (hmarkov.trans hmgf_le) (Real.exp_pos (-θs * x)).le
    have hlhs : Real.exp (θs * x) * ν.real {q | x ≤ ε * (jsqTotal q : ℝ)} *
        Real.exp (-θs * x) = ν.real {q | x ≤ ε * (jsqTotal q : ℝ)} := by
      calc Real.exp (θs * x) * ν.real {q | x ≤ ε * (jsqTotal q : ℝ)} * Real.exp (-θs * x)
          = (Real.exp (θs * x) * Real.exp (-θs * x)) *
              ν.real {q | x ≤ ε * (jsqTotal q : ℝ)} := by ring
        _ = 1 * ν.real {q | x ≤ ε * (jsqTotal q : ℝ)} := by
            rw [← Real.exp_add, show θs * x + -θs * x = 0 by ring, Real.exp_zero]
        _ = ν.real {q | x ≤ ε * (jsqTotal q : ℝ)} := one_mul _
    rwa [hlhs] at hm
  have hexp_bound : Real.exp (-θs * x) ≤ Real.exp 1 * Real.exp (-heavyTrafficRate ε * x) := by
    have hlog_ratio : Real.log ratio =
        Real.log (1 / (1 - ε)) - Real.log ((x + ε) / x) := by
      have hr_eq : ratio = (1 / (1 - ε)) / ((x + ε) / x) := by
        dsimp only [ratio]
        have h1m_ne := h1m.ne'; have hx_ne := hx_pos.ne'; have hxe_ne := hxe_pos.ne'
        field_simp [h1m_ne, hx_ne, hxe_ne]
      rw [hr_eq, Real.log_div (one_div_pos.mpr h1m).ne' (div_pos hxe_pos hx_pos).ne']
    have harg : -θs * x = -heavyTrafficRate ε * x + (x / ε) * Real.log ((x + ε) / x) := by
      dsimp only [θs]
      rw [hlog_ratio, heavyTrafficRate_def]; ring
    have hlog_le : Real.log ((x + ε) / x) ≤ ε / x := by
      have h1 := Real.log_le_sub_one_of_pos (div_pos hxe_pos hx_pos)
      have hsub : (x + ε) / x - 1 = ε / x := by field_simp [hx_pos.ne']; ring
      linarith
    have hmul_le : (x / ε) * Real.log ((x + ε) / x) ≤ 1 := by
      calc (x / ε) * Real.log ((x + ε) / x)
          ≤ (x / ε) * (ε / x) := mul_le_mul_of_nonneg_left hlog_le (div_nonneg hx_pos.le hε_pos.le)
        _ = 1 := by field_simp [hx_pos.ne', hε_pos.ne']
    rw [← Real.exp_add]
    exact Real.exp_le_exp.mpr (by linarith)
  have hxe_le : x + ε ≤ 2 * x := by linarith
  calc ν.real {q | x ≤ ε * (jsqTotal q : ℝ)}
      ≤ (x + ε) * (1 - jsqKappa2 * (n : ℝ) * ε * Real.log ε) * Real.exp (-θs * x) := hprob_θs
    _ ≤ (2 * x) * (1 - jsqKappa2 * (n : ℝ) * ε * Real.log ε) *
          (Real.exp 1 * Real.exp (-heavyTrafficRate ε * x)) :=
        mul_le_mul
          (mul_le_mul_of_nonneg_right hxe_le hκ2_nonneg)
          hexp_bound (Real.exp_pos _).le (by positivity)
    _ = 2 * Real.exp 1 * x * (1 - jsqKappa2 * (n : ℝ) * ε * Real.log ε) *
          Real.exp (-heavyTrafficRate ε * x) := by ring

/-- **Exponential upper tail bound for scaled JSQ total queue length**: for `n ≥ 1`, `0 < mu`,
`ε ∈ (0, 1 / 2]`, `lam = n * mu * (1 - ε)`, `n * ε * log(1 / ε) < jsqThetaPerp / 4`, and
`1 - ε < x`,
`ℙ_{π_n}(ε * jsqTotal q > x) ≤ 2 e x (1 - jsqKappa2 * n * ε * log ε) exp(-heavyTrafficRate ε * x)`.
-/
theorem jsq_total_upper_tail_bound {n : ℕ} [NeZero n] {lam mu ε x : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioc 0 (1 / 2)) (hlam : lam = (n : ℝ) * mu * (1 - ε))
    (hperp : (n : ℝ) * ε * Real.log (1 / ε) < jsqThetaPerp / 4) (hx : 1 - ε < x) :
    (jsqStationaryMeasure n lam mu).real {q | x < ε * (jsqTotal q : ℝ)} ≤
      2 * Real.exp 1 * x * (1 - jsqKappa2 * (n : ℝ) * ε * Real.log ε) *
        Real.exp (-heavyTrafficRate ε * x) :=
  (measureReal_mono (μ := jsqStationaryMeasure n lam mu)
    (s₁ := {q | x < ε * (jsqTotal q : ℝ)}) (s₂ := {q | x ≤ ε * (jsqTotal q : ℝ)})
    (fun _ (hq : x < _) ↦ hq.le)
    (measure_ne_top (jsqStationaryMeasure n lam mu) _)).trans
    (jsq_total_nonstrict_upper_tail_bound hmu hε hlam hperp hx)

/-! ### 2. Pooled-`M/M/1` Stochastic Dominance and Sharp Lower Tail Bounds -/

/-- Exact steady-state cut-set flux balance across `{q | jsqTotal q ≤ k}`: arrivals out of level
`k` at rate `lam` balance departures out of level `k + 1` at rate `mu * (# busy servers)`. -/
private lemma jsqTotal_cut_balance {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε)) (k : ℕ) :
    lam * (jsqStationaryMeasure n lam mu).real {q | jsqTotal q = k} =
      ∫ q, mu * (∑ j : Fin n, if 0 < q j then (1 : ℝ) else 0) *
        (if jsqTotal q = k + 1 then (1 : ℝ) else 0)
        ∂(jsqStationaryMeasure n lam mu) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hlam_pos : 0 < lam := by rw [hlam]; exact mul_pos (mul_pos hn hmu) (sub_pos.mpr hε.2)
  have hstab : lam < (n : ℝ) * mu := by rw [hlam]; nlinarith [mul_pos hn hmu, hε.1]
  set ν := jsqStationaryMeasure n lam mu
  let fk (q : Fin n → ℕ) : ℝ := if k < jsqTotal q then 1 else 0
  have hfk_int : Integrable fk ν :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (ae_of_all _ fun q ↦ by dsimp only [fk]; split_ifs <;> norm_num)
  have hzero := Kernel.integral_sub_eq_zero_of_invariant (jsqKernel (n := n) hlam_pos hmu)
    (jsqStationaryMeasure_invariant hlam_pos hmu hstab) hfk_int
  have hΛ : 0 < lam + (n : ℝ) * mu := add_pos hlam_pos (mul_pos hn hmu)
  have hdr_zero : ∫ q, jsqDriftOp lam mu fk q ∂ν = 0 := by
    simp_rw [integral_jsqKernel_sub_eq_jsqDriftOp_div hlam_pos hmu fk, div_eq_inv_mul] at hzero
    rw [integral_const_mul] at hzero
    exact (mul_eq_zero.mp hzero).resolve_left (inv_ne_zero hΛ.ne')
  have hdr_pt (q : Fin n → ℕ) : jsqDriftOp lam mu fk q =
      lam * (if jsqTotal q = k then (1 : ℝ) else 0) -
        mu * (∑ j : Fin n, if 0 < q j then (1 : ℝ) else 0) *
          (if jsqTotal q = k + 1 then (1 : ℝ) else 0) := by
    have hcard : ((jsqArgmin q).card : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (card_jsqArgmin_pos q).ne'
    have harr_pt (i : Fin n) :
        fk (q + Pi.single i 1) - fk q = if jsqTotal q = k then (1 : ℝ) else 0 := by
      dsimp only [fk]; rw [jsqTotal_add_single]
      split_ifs <;> first | omega | norm_num
    have hdep_pt (j : Fin n) :
        (if 0 < q j then fk (q - Pi.single j 1) - fk q else 0) =
          -(if 0 < q j then (1 : ℝ) else 0) *
            (if jsqTotal q = k + 1 then (1 : ℝ) else 0) := by
      by_cases hj : 0 < q j
      · have hle : 1 ≤ jsqTotal q := hj.trans_le (le_jsqTotal q j)
        simp only [hj, ↓reduceIte, fk, jsqTotal_sub_single hj]
        split_ifs <;> first | omega | norm_num
      · simp only [hj, ↓reduceIte]; ring
    rw [jsqDriftOp_def]
    simp_rw [harr_pt, hdep_pt, Finset.sum_const, nsmul_eq_mul, neg_mul, Finset.sum_neg_distrib,
      ← Finset.sum_mul]
    field_simp [hcard]; ring
  simp_rw [hdr_pt] at hdr_zero
  have harr_int : Integrable (fun q : Fin n → ℕ ↦
      lam * (if jsqTotal q = k then (1 : ℝ) else 0)) ν :=
    (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
      (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)).const_mul lam
  have hdep_int : Integrable (fun q : Fin n → ℕ ↦
      mu * (∑ j : Fin n, if 0 < q j then (1 : ℝ) else 0) *
        (if jsqTotal q = k + 1 then (1 : ℝ) else 0)) ν :=
    Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (mu * (n : ℝ))
      (ae_of_all _ fun q ↦ by
        have hs : (∑ j : Fin n, if 0 < q j then (1 : ℝ) else 0) ≤ (n : ℝ) := by
          calc ∑ j : Fin n, (if 0 < q j then (1 : ℝ) else 0)
              ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
            _ = (n : ℝ) := by simp
        rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hmu.le
          (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num))
          (by split_ifs <;> norm_num))]
        split_ifs
        · simpa using mul_le_mul_of_nonneg_left hs hmu.le
        · rw [mul_zero]; positivity)
  rw [integral_sub harr_int hdep_int, integral_const_mul] at hdr_zero
  have hind : ∫ q, (if jsqTotal q = k then (1 : ℝ) else 0) ∂ν = ν.real {q | jsqTotal q = k} := by
    have h1 : (fun q : Fin n → ℕ ↦ if jsqTotal q = k then (1 : ℝ) else 0) =
        {q : Fin n → ℕ | jsqTotal q = k}.indicator 1 := funext fun q ↦ by simp [Set.indicator]
    rw [h1, integral_indicator_one MeasurableSet.of_discrete]
  rw [hind] at hdr_zero
  linarith

private lemma tendsto_measureReal_jsqTotal_ge {n : ℕ} (lam mu : ℝ) :
    Tendsto (fun N : ℕ ↦ (jsqStationaryMeasure n lam mu).real {q | N ≤ jsqTotal q})
      atTop (𝓝 0) := by
  set ν := jsqStationaryMeasure n lam mu
  have h0 : (0 : ℝ) = ∫ _q, (0 : ℝ) ∂ν := by simp
  have hlim : Tendsto (fun N : ℕ ↦ ∫ q, (if N ≤ jsqTotal q then (1 : ℝ) else 0) ∂ν)
      atTop (𝓝 (∫ _q, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1 : ℝ))
      (fun _ ↦ Measurable.of_discrete.aestronglyMeasurable) (integrable_const _)
      (fun _ ↦ ae_of_all _ fun _ ↦ by split_ifs <;> norm_num) (ae_of_all _ fun q ↦ ?_)
    exact tendsto_atTop_of_eventually_const (i₀ := jsqTotal q + 1) fun N hN ↦ by
      split_ifs <;> first | omega | rfl
  rw [h0]
  refine hlim.congr fun N ↦ ?_
  have h1 : (fun q : Fin n → ℕ ↦ if N ≤ jsqTotal q then (1 : ℝ) else 0) =
      {q : Fin n → ℕ | N ≤ jsqTotal q}.indicator 1 := funext fun q ↦ by simp [Set.indicator]
  rw [h1, integral_indicator_one MeasurableSet.of_discrete]

private lemma tendsto_measureReal_jsqTotal_add_ge {n : ℕ} (lam mu : ℝ) (m : ℕ) :
    Tendsto (fun N : ℕ ↦ (jsqStationaryMeasure n lam mu).real {q | m + N ≤ jsqTotal q})
      atTop (𝓝 0) :=
  ((tendsto_measureReal_jsqTotal_ge (n := n) lam mu).comp (tendsto_add_atTop_nat m)).congr
    fun N ↦ by dsimp only [Function.comp_apply]; rw [Nat.add_comm]

private lemma jsqTotal_tail_split {n : ℕ} (lam mu : ℝ) (k : ℕ) :
    (jsqStationaryMeasure n lam mu).real {q | k ≤ jsqTotal q} =
      (jsqStationaryMeasure n lam mu).real {q | jsqTotal q = k} +
        (jsqStationaryMeasure n lam mu).real {q | k + 1 ≤ jsqTotal q} := by
  have hunion : {q : Fin n → ℕ | k ≤ jsqTotal q} =
      {q | jsqTotal q = k} ∪ {q | k + 1 ≤ jsqTotal q} := by
    ext q; simp only [Set.mem_ofPred_eq, Set.mem_union]; omega
  have hdisj : Disjoint {q : Fin n → ℕ | jsqTotal q = k} {q | k + 1 ≤ jsqTotal q} :=
    Set.disjoint_left.mpr fun q h1 h2 ↦ by simp only [Set.mem_ofPred_eq] at h1 h2; omega
  rw [hunion, measureReal_union hdisj MeasurableSet.of_discrete]

private lemma jsqTotal_sum_range_eq_sub {n : ℕ} (lam mu : ℝ) (m N : ℕ) :
    (∑ j ∈ Finset.range N, (jsqStationaryMeasure n lam mu).real {q | jsqTotal q = m + j}) =
      (jsqStationaryMeasure n lam mu).real {q | m ≤ jsqTotal q} -
        (jsqStationaryMeasure n lam mu).real {q | m + N ≤ jsqTotal q} := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, ← Nat.add_assoc, jsqTotal_tail_split lam mu (m + N)]
    ring

/-- **Pooled-`M/M/1` stochastic-dominance tail lower bound**: for any `n ≥ 1`, `0 < mu`,
`ε ∈ (0, 1)`, `lam = n * mu * (1 - ε)`, and `m : ℕ`,
`(1 - ε) ^ m ≤ (jsqStationaryMeasure n lam mu).real {q | m ≤ jsqTotal q}`. -/
theorem jsq_total_ge_nat_lower_bound {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε)) (m : ℕ) :
    (1 - ε) ^ m ≤ (jsqStationaryMeasure n lam mu).real {q | m ≤ jsqTotal q} := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  let ν := jsqStationaryMeasure n lam mu
  have h1m : 0 < 1 - ε := sub_pos.mpr hε.2
  have ha_step (k : ℕ) : (1 - ε) * ν.real {q | jsqTotal q = k} ≤
      ν.real {q | jsqTotal q = k + 1} := by
    have hbal := jsqTotal_cut_balance (n := n) hmu hε hlam k
    have hdep_int : Integrable (fun q : Fin n → ℕ ↦
        mu * (∑ j : Fin n, if 0 < q j then (1 : ℝ) else 0) *
          (if jsqTotal q = k + 1 then (1 : ℝ) else 0)) ν :=
      Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable (mu * (n : ℝ))
        (ae_of_all _ fun q ↦ by
          have hs : (∑ j : Fin n, if 0 < q j then (1 : ℝ) else 0) ≤ (n : ℝ) := by
            calc ∑ j : Fin n, (if 0 < q j then (1 : ℝ) else 0)
                ≤ ∑ _j : Fin n, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
              _ = (n : ℝ) := by simp
          rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg hmu.le
            (Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num))
            (by split_ifs <;> norm_num))]
          split_ifs
          · simpa using mul_le_mul_of_nonneg_left hs hmu.le
          · rw [mul_zero]; positivity)
    have hdom_int : Integrable (fun q : Fin n → ℕ ↦
        ((n : ℝ) * mu) * (if jsqTotal q = k + 1 then (1 : ℝ) else 0)) ν :=
      (Integrable.of_bound Measurable.of_discrete.aestronglyMeasurable 1
        (ae_of_all _ fun _ ↦ by split_ifs <;> norm_num)).const_mul _
    have hrhs_le : (∫ q, mu * (∑ j : Fin n, if 0 < q j then (1 : ℝ) else 0) *
        (if jsqTotal q = k + 1 then (1 : ℝ) else 0) ∂ν) ≤
        (n : ℝ) * mu * ν.real {q | jsqTotal q = k + 1} := by
      calc (∫ q, mu * (∑ j : Fin n, if 0 < q j then (1 : ℝ) else 0) *
              (if jsqTotal q = k + 1 then (1 : ℝ) else 0) ∂ν)
          ≤ ∫ q, ((n : ℝ) * mu) * (if jsqTotal q = k + 1 then (1 : ℝ) else 0) ∂ν :=
            integral_mono hdep_int hdom_int fun q ↦ by
              have hs : (∑ j : Fin n, if 0 < q j then (1 : ℝ) else 0) ≤ (n : ℝ) := by
                calc ∑ j : Fin n, (if 0 < q j then (1 : ℝ) else 0)
                    ≤ ∑ _j : Fin n, (1 : ℝ) :=
                      Finset.sum_le_sum fun _ _ ↦ by split_ifs <;> norm_num
                  _ = (n : ℝ) := by simp
              split_ifs
              · nlinarith
              · simp
        _ = (n : ℝ) * mu * ν.real {q | jsqTotal q = k + 1} := by
            rw [integral_const_mul]
            have h1 : (fun q : Fin n → ℕ ↦ if jsqTotal q = k + 1 then (1 : ℝ) else 0) =
                {q : Fin n → ℕ | jsqTotal q = k + 1}.indicator 1 :=
              funext fun q ↦ by simp [Set.indicator]
            rw [h1, integral_indicator_one MeasurableSet.of_discrete]
    have hle : lam * ν.real {q | jsqTotal q = k} ≤
        (n : ℝ) * mu * ν.real {q | jsqTotal q = k + 1} := hbal.trans_le hrhs_le
    have hle' : ((n : ℝ) * mu) * ((1 - ε) * ν.real {q | jsqTotal q = k}) ≤
        ((n : ℝ) * mu) * ν.real {q | jsqTotal q = k + 1} := by
      linarith [show lam * ν.real {q | jsqTotal q = k} =
        ((n : ℝ) * mu) * ((1 - ε) * ν.real {q | jsqTotal q = k}) by rw [hlam]; ring]
    exact le_of_mul_le_mul_left hle' (mul_pos hn hmu)
  have hS_step (k : ℕ) : (1 - ε) * ν.real {q | k ≤ jsqTotal q} ≤
      ν.real {q | k + 1 ≤ jsqTotal q} := by
    have hfin (N : ℕ) :
        (1 - ε) * (ν.real {q | k ≤ jsqTotal q} - ν.real {q | k + N ≤ jsqTotal q}) ≤
          ν.real {q | k + 1 ≤ jsqTotal q} - ν.real {q | k + 1 + N ≤ jsqTotal q} := by
      rw [← jsqTotal_sum_range_eq_sub, ← jsqTotal_sum_range_eq_sub, Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [show k + 1 + j = (k + j) + 1 by omega]
      exact ha_step (k + j)
    have hlim1 : Tendsto (fun N : ℕ ↦
        (1 - ε) * (ν.real {q | k ≤ jsqTotal q} - ν.real {q | k + N ≤ jsqTotal q}))
        atTop (𝓝 ((1 - ε) * ν.real {q | k ≤ jsqTotal q})) := by
      simpa only [sub_zero] using
        ((tendsto_const_nhds (x := ν.real {q | k ≤ jsqTotal q})).sub
          (tendsto_measureReal_jsqTotal_add_ge (n := n) lam mu k)).const_mul (1 - ε)
    have hlim2 : Tendsto (fun N : ℕ ↦
        ν.real {q | k + 1 ≤ jsqTotal q} - ν.real {q | k + 1 + N ≤ jsqTotal q})
        atTop (𝓝 (ν.real {q | k + 1 ≤ jsqTotal q})) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := ν.real {q | k + 1 ≤ jsqTotal q})).sub
          (tendsto_measureReal_jsqTotal_add_ge (n := n) lam mu (k + 1))
    exact le_of_tendsto_of_tendsto hlim1 hlim2 (Eventually.of_forall hfin)
  induction m with
  | zero =>
    have huniv : {q : Fin n → ℕ | 0 ≤ jsqTotal q} = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ Nat.zero_le _
    rw [pow_zero, huniv, probReal_univ]
  | succ m ih =>
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left ih h1m.le).trans (hS_step m)

/-- Exact single-server (`n = 1`) geometric tail formula:
`(jsqStationaryMeasure 1 lam mu).real {q | m ≤ jsqTotal q} = (1 - ε) ^ m`. -/
theorem jsq_total_eq_one_ge_nat {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (1 : ℝ) * mu * (1 - ε)) (m : ℕ) :
    (jsqStationaryMeasure 1 lam mu).real {q | m ≤ jsqTotal q} = (1 - ε) ^ m := by
  let ν := jsqStationaryMeasure 1 lam mu
  have ha_step (k : ℕ) : (1 - ε) * ν.real {q | jsqTotal q = k} =
      ν.real {q | jsqTotal q = k + 1} := by
    have hbal := jsqTotal_cut_balance (n := 1) hmu hε (by push_cast; exact hlam) k
    have hpt (q : Fin 1 → ℕ) :
        mu * (∑ j : Fin 1, if 0 < q j then (1 : ℝ) else 0) *
          (if jsqTotal q = k + 1 then (1 : ℝ) else 0) =
          mu * (if jsqTotal q = k + 1 then (1 : ℝ) else 0) := by
      rw [Fin.sum_univ_one]
      have htot : jsqTotal q = q 0 := by simp [jsqTotal_def]
      split_ifs with h1 h2 <;> first | omega | ring
    simp_rw [hpt] at hbal
    rw [integral_const_mul] at hbal
    have hind : ∫ q, (if jsqTotal q = k + 1 then (1 : ℝ) else 0) ∂ν =
        ν.real {q | jsqTotal q = k + 1} := by
      have h1 : (fun q : Fin 1 → ℕ ↦ if jsqTotal q = k + 1 then (1 : ℝ) else 0) =
          {q : Fin 1 → ℕ | jsqTotal q = k + 1}.indicator 1 :=
        funext fun q ↦ by simp [Set.indicator]
      rw [h1, integral_indicator_one MeasurableSet.of_discrete]
    have heq : mu * ((1 - ε) * ν.real {q | jsqTotal q = k}) =
        mu * ν.real {q | jsqTotal q = k + 1} := by
      have hb : lam * ν.real {q | jsqTotal q = k} = mu * ν.real {q | jsqTotal q = k + 1} := by
        change lam * ν.real {q | jsqTotal q = k} =
          mu * ∫ q, (if jsqTotal q = k + 1 then (1 : ℝ) else 0) ∂ν at hbal
        rwa [hind] at hbal
      linarith [show lam * ν.real {q | jsqTotal q = k} =
        mu * ((1 - ε) * ν.real {q | jsqTotal q = k}) by rw [hlam]; ring]
    exact mul_left_cancel₀ hmu.ne' heq
  have hS_step (k : ℕ) : ν.real {q | k + 1 ≤ jsqTotal q} =
      (1 - ε) * ν.real {q | k ≤ jsqTotal q} := by
    have hfin (N : ℕ) :
        ν.real {q | k + 1 ≤ jsqTotal q} - ν.real {q | k + 1 + N ≤ jsqTotal q} =
          (1 - ε) * (ν.real {q | k ≤ jsqTotal q} - ν.real {q | k + N ≤ jsqTotal q}) := by
      rw [← jsqTotal_sum_range_eq_sub, ← jsqTotal_sum_range_eq_sub, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [show k + 1 + j = (k + j) + 1 by omega, ha_step (k + j)]
    have hlim1 : Tendsto (fun N : ℕ ↦
        ν.real {q | k + 1 ≤ jsqTotal q} - ν.real {q | k + 1 + N ≤ jsqTotal q})
        atTop (𝓝 (ν.real {q | k + 1 ≤ jsqTotal q})) := by
      simpa only [sub_zero] using
        (tendsto_const_nhds (x := ν.real {q | k + 1 ≤ jsqTotal q})).sub
          (tendsto_measureReal_jsqTotal_add_ge (n := 1) lam mu (k + 1))
    have hlim2 : Tendsto (fun N : ℕ ↦
        (1 - ε) * (ν.real {q | k ≤ jsqTotal q} - ν.real {q | k + N ≤ jsqTotal q}))
        atTop (𝓝 ((1 - ε) * ν.real {q | k ≤ jsqTotal q})) := by
      simpa only [sub_zero] using
        ((tendsto_const_nhds (x := ν.real {q | k ≤ jsqTotal q})).sub
          (tendsto_measureReal_jsqTotal_add_ge (n := 1) lam mu k)).const_mul (1 - ε)
    exact tendsto_nhds_unique hlim1 (hlim2.congr fun N ↦ (hfin N).symm)
  induction m with
  | zero =>
    have huniv : {q : Fin 1 → ℕ | 0 ≤ jsqTotal q} = Set.univ :=
      Set.eq_univ_of_forall fun _ ↦ Nat.zero_le _
    rw [pow_zero, huniv, probReal_univ]
  | succ m ih =>
    rw [hS_step m, ih, pow_succ']

/-- **Sharp pooled-`M/M/1` exponential lower tail bound for scaled JSQ total queue length**: for
any `n ≥ 1`, `0 < mu`, `ε ∈ (0, 1)`, `lam = n * mu * (1 - ε)`, and `0 ≤ x`,
`(1 - ε) * exp(-heavyTrafficRate ε * x) ≤ (1 - ε) ^ (⌊x / ε⌋₊ + 1) ≤ ℙ_{π_n}(ε * jsqTotal q > x)`.
-/
theorem jsq_total_lower_tail_bound {n : ℕ} [NeZero n] {lam mu ε x : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε)) (hx : 0 ≤ x) :
    (1 - ε) * Real.exp (-heavyTrafficRate ε * x) ≤ (1 - ε) ^ (Nat.floor (x / ε) + 1) ∧
      (1 - ε) ^ (Nat.floor (x / ε) + 1) ≤
        (jsqStationaryMeasure n lam mu).real {q | x < ε * (jsqTotal q : ℝ)} := by
  have h1m_pos : 0 < 1 - ε := sub_pos.mpr hε.2
  have h1m_le1 : 1 - ε ≤ 1 := by linarith [hε.1]
  set k : ℕ := Nat.floor (x / ε)
  refine ⟨?_, ?_⟩
  · rw [exp_neg_heavyTrafficRate_mul hε x]
    have hlhs : (1 - ε) * (1 - ε) ^ (x / ε) = (1 - ε) ^ (x / ε + 1) := by
      rw [Real.rpow_add h1m_pos, Real.rpow_one, mul_comm]
    have hrhs : (1 - ε) ^ (k + 1) = (1 - ε) ^ (((k + 1 : ℕ) : ℝ)) :=
      (Real.rpow_natCast (1 - ε) (k + 1)).symm
    rw [hlhs, hrhs]
    have hexp_le : ((k + 1 : ℕ) : ℝ) ≤ x / ε + 1 := by
      rw [Nat.cast_add, Nat.cast_one]
      linarith [Nat.floor_le (div_nonneg hx hε.1.le)]
    exact Real.rpow_le_rpow_of_exponent_ge h1m_pos h1m_le1 hexp_le
  · refine (jsq_total_ge_nat_lower_bound hmu hε hlam (k + 1)).trans
      (measureReal_mono (μ := jsqStationaryMeasure n lam mu)
        (s₁ := {q | k + 1 ≤ jsqTotal q}) (s₂ := {q | x < ε * (jsqTotal q : ℝ)})
        (fun q hq ↦ ?_) (measure_ne_top (jsqStationaryMeasure n lam mu) _))
    simp only [Set.mem_ofPred_eq] at hq ⊢
    have hlt : x / ε < (jsqTotal q : ℝ) := by
      calc x / ε < (k : ℝ) + 1 := Nat.lt_floor_add_one (x / ε)
        _ = ((k + 1 : ℕ) : ℝ) := by push_cast; ring
        _ ≤ (jsqTotal q : ℝ) := by exact_mod_cast hq
    have hm := mul_lt_mul_of_pos_left hlt hε.1
    rwa [mul_div_cancel₀ x hε.1.ne'] at hm

/-- Non-strict lower tail bound: for `0 ≤ x`,
`(1 - ε) * exp(-heavyTrafficRate ε * x) ≤ (1 - ε) ^ ⌈x / ε⌉₊ ≤ ℙ_{π_n}(ε * jsqTotal q ≥ x)`. -/
theorem jsq_total_nonstrict_lower_tail_bound {n : ℕ} [NeZero n] {lam mu ε x : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε)) (hx : 0 ≤ x) :
    (1 - ε) * Real.exp (-heavyTrafficRate ε * x) ≤ (1 - ε) ^ Nat.ceil (x / ε) ∧
      (1 - ε) ^ Nat.ceil (x / ε) ≤
        (jsqStationaryMeasure n lam mu).real {q | x ≤ ε * (jsqTotal q : ℝ)} := by
  have h1m_pos : 0 < 1 - ε := sub_pos.mpr hε.2
  have h1m_le1 : 1 - ε ≤ 1 := by linarith [hε.1]
  set k : ℕ := Nat.ceil (x / ε)
  refine ⟨?_, ?_⟩
  · rw [exp_neg_heavyTrafficRate_mul hε x]
    have hlhs : (1 - ε) * (1 - ε) ^ (x / ε) = (1 - ε) ^ (x / ε + 1) := by
      rw [Real.rpow_add h1m_pos, Real.rpow_one, mul_comm]
    have hrhs : (1 - ε) ^ k = (1 - ε) ^ (k : ℝ) := (Real.rpow_natCast (1 - ε) k).symm
    rw [hlhs, hrhs]
    have hexp_le : (k : ℝ) ≤ x / ε + 1 :=
      (Nat.ceil_lt_add_one (div_nonneg hx hε.1.le)).le
    exact Real.rpow_le_rpow_of_exponent_ge h1m_pos h1m_le1 hexp_le
  · refine (jsq_total_ge_nat_lower_bound hmu hε hlam k).trans
      (measureReal_mono (μ := jsqStationaryMeasure n lam mu)
        (s₁ := {q | k ≤ jsqTotal q}) (s₂ := {q | x ≤ ε * (jsqTotal q : ℝ)})
        (fun q hq ↦ ?_) (measure_ne_top (jsqStationaryMeasure n lam mu) _))
    simp only [Set.mem_ofPred_eq] at hq ⊢
    have hle : x / ε ≤ (jsqTotal q : ℝ) :=
      (Nat.le_ceil (x / ε)).trans (by exact_mod_cast hq)
    have hm := mul_le_mul_of_nonneg_left hle hε.1.le
    rwa [mul_div_cancel₀ x hε.1.ne'] at hm

/-- Exact prefactor-`1` lower bound at every lattice multiple `x = m * ε`:
`exp(-heavyTrafficRate ε * (m * ε)) ≤ ℙ_{π_n}(ε * jsqTotal q ≥ m * ε)`. -/
theorem jsq_total_grid_lower_tail_bound {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioo 0 1) (hlam : lam = (n : ℝ) * mu * (1 - ε)) (m : ℕ) :
    Real.exp (-heavyTrafficRate ε * ((m : ℝ) * ε)) ≤
      (jsqStationaryMeasure n lam mu).real {q | (m : ℝ) * ε ≤ ε * (jsqTotal q : ℝ)} := by
  rw [exp_neg_heavyTrafficRate_mul hε ((m : ℝ) * ε), mul_div_cancel_right₀ (m : ℝ) hε.1.ne',
    Real.rpow_natCast]
  refine (jsq_total_ge_nat_lower_bound hmu hε hlam m).trans
    (measureReal_mono (μ := jsqStationaryMeasure n lam mu)
      (s₁ := {q | m ≤ jsqTotal q}) (s₂ := {q | (m : ℝ) * ε ≤ ε * (jsqTotal q : ℝ)})
      (fun q hq ↦ ?_) (measure_ne_top (jsqStationaryMeasure n lam mu) _))
  simp only [Set.mem_ofPred_eq] at hq ⊢
  have hm : (m : ℝ) ≤ (jsqTotal q : ℝ) := by exact_mod_cast hq
  nlinarith [hε.1]

/-! ### 3. Counterexamples, Exact Large-Deviation Limit, and Multi-Server Witness -/

private lemma one_server_counterexample_at_inv_nat {k : ℕ} (hk : 2 ≤ k) :
    (1 / (k : ℝ)) ∈ Set.Ioc 0 (1 / 2) ∧
      (jsqStationaryMeasure 1 ((1 : ℝ) * 1 * (1 - 1 / (k : ℝ))) 1).real
        {q | (1 : ℝ) < (1 / (k : ℝ)) * (jsqTotal q : ℝ)} <
        (1 / (1 - 1 / (k : ℝ))) * Real.exp (-heavyTrafficRate (1 / (k : ℝ)) * 1) ∧
      (jsqStationaryMeasure 1 ((1 : ℝ) * 1 * (1 - 1 / (k : ℝ))) 1).real
        {q | (1 : ℝ) ≤ (1 / (k : ℝ)) * (jsqTotal q : ℝ)} <
        (1 / (1 - 1 / (k : ℝ))) * Real.exp (-heavyTrafficRate (1 / (k : ℝ)) * 1) := by
  set ε : ℝ := 1 / (k : ℝ)
  set lam : ℝ := (1 : ℝ) * 1 * (1 - ε)
  have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := two_pos.trans_le hk_ge2
  have hε_pos : 0 < ε := one_div_pos.mpr hk_pos
  have hε_le_half : ε ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hk_ge2
  have hε_oc : ε ∈ Set.Ioc 0 (1 / 2) := ⟨hε_pos, hε_le_half⟩
  have hε_oo : ε ∈ Set.Ioo 0 1 := ⟨hε_pos, hε_le_half.trans_lt (by norm_num)⟩
  have h1m_pos : 0 < 1 - ε := sub_pos.mpr hε_oo.2
  have hrhs_eq : (1 / (1 - ε)) * Real.exp (-heavyTrafficRate ε * 1) = (1 - ε) ^ (k - 1) := by
    rw [exp_neg_heavyTrafficRate_mul hε_oo 1]
    have hdiv : (1 : ℝ) / ε = (k : ℝ) := one_div_one_div (k : ℝ)
    rw [hdiv, Real.rpow_natCast]
    have hk_succ : k = (k - 1) + 1 := (Nat.sub_add_cancel (by omega)).symm
    conv_lhs => rw [hk_succ]
    rw [pow_succ', ← mul_assoc, one_div_mul_cancel h1m_pos.ne', one_mul]
  have hset_ge : {q : Fin 1 → ℕ | (1 : ℝ) ≤ ε * (jsqTotal q : ℝ)} =
      {q : Fin 1 → ℕ | k ≤ jsqTotal q} := by
    ext q
    simp only [Set.mem_ofPred_eq]
    have hiff : (1 : ℝ) ≤ ε * (jsqTotal q : ℝ) ↔ (k : ℝ) ≤ (jsqTotal q : ℝ) := by
      rw [show ε * (jsqTotal q : ℝ) = (jsqTotal q : ℝ) / (k : ℝ) by dsimp only [ε]; ring,
        le_div_iff₀ hk_pos, one_mul]
    exact hiff.trans Nat.cast_le
  have hge_val : (jsqStationaryMeasure 1 lam 1).real {q | (1 : ℝ) ≤ ε * (jsqTotal q : ℝ)} =
      (1 - ε) ^ k := by
    rw [hset_ge]
    exact jsq_total_eq_one_ge_nat zero_lt_one hε_oo rfl k
  have hlt_nonstrict : (jsqStationaryMeasure 1 lam 1).real {q | (1 : ℝ) ≤ ε * (jsqTotal q : ℝ)} <
      (1 / (1 - ε)) * Real.exp (-heavyTrafficRate ε * 1) := by
    rw [hge_val, hrhs_eq]
    exact pow_lt_pow_right_of_lt_one₀ h1m_pos (by linarith [hε_pos]) (by omega)
  have hlt_strict : (jsqStationaryMeasure 1 lam 1).real {q | (1 : ℝ) < ε * (jsqTotal q : ℝ)} <
      (1 / (1 - ε)) * Real.exp (-heavyTrafficRate ε * 1) :=
    (measureReal_mono (μ := jsqStationaryMeasure 1 lam 1)
      (s₁ := {q | (1 : ℝ) < ε * (jsqTotal q : ℝ)})
      (s₂ := {q | (1 : ℝ) ≤ ε * (jsqTotal q : ℝ)})
      (fun _ (hq : (1 : ℝ) < _) ↦ hq.le)
      (measure_ne_top (jsqStationaryMeasure 1 lam 1) _)).trans_lt hlt_nonstrict
  exact ⟨hε_oc, hlt_strict, hlt_nonstrict⟩

/-- **Single-server counterexample (`n = 1, mu = 1, ε = 1 / 10000, x = 1 > 1 - ε`) to the
unreflected `(1 - ε)⁻¹` lower-tail prefactor**: satisfies `ε ∈ (0, 1 / 2]`,
`n * ε * log(1 / ε) < jsqThetaPerp / 4`, and `1 - ε < x`, yet both `ℙ(ε q̄ > x)` and `ℙ(ε q̄ ≥ x)`
are strictly smaller than `(1 / (1 - ε)) * exp(-heavyTrafficRate ε * x)`. -/
theorem exists_jsq_counterexample_tail_lowerbound :
    ∃ (n : ℕ) (_ : NeZero n) (lam mu ε x : ℝ),
      0 < mu ∧ ε ∈ Set.Ioc 0 (1 / 2) ∧ lam = (n : ℝ) * mu * (1 - ε) ∧
      (n : ℝ) * ε * Real.log (1 / ε) < jsqThetaPerp / 4 ∧ 1 - ε < x ∧
      (jsqStationaryMeasure n lam mu).real {q | x < ε * (jsqTotal q : ℝ)} <
        (1 / (1 - ε)) * Real.exp (-heavyTrafficRate ε * x) ∧
      (jsqStationaryMeasure n lam mu).real {q | x ≤ ε * (jsqTotal q : ℝ)} <
        (1 / (1 - ε)) * Real.exp (-heavyTrafficRate ε * x) := by
  obtain ⟨hε_oc, hlt_strict, hlt_nonstrict⟩ :=
    one_server_counterexample_at_inv_nat (k := 10000) (by norm_num)
  let ε : ℝ := 1 / ((10000 : ℕ) : ℝ)
  have hperp : ((1 : ℕ) : ℝ) * ε * Real.log (1 / ε) < jsqThetaPerp / 4 := by
    have hpow : (1 / ε) ≤ (2 : ℝ) ^ 14 := by dsimp only [ε]; norm_num
    have hlog : Real.log (1 / ε) < 14 := by
      calc Real.log (1 / ε) ≤ Real.log ((2 : ℝ) ^ 14) :=
            Real.log_le_log (by dsimp only [ε]; norm_num) hpow
        _ = 14 * Real.log 2 := by rw [Real.log_pow]; norm_num
        _ < 14 * 1 := mul_lt_mul_of_pos_left log_two_lt_one (by norm_num)
        _ = 14 := mul_one 14
    rw [jsqThetaPerp_def]
    dsimp only [ε]
    norm_num at hlog ⊢
    linarith
  exact ⟨1, ⟨by norm_num⟩, (1 : ℝ) * 1 * (1 - ε), 1, ε, 1, zero_lt_one, hε_oc,
    by push_cast; rfl, hperp, by dsimp only [ε]; norm_num, hlt_strict, hlt_nonstrict⟩

/-- **Multi-server counterexample (`n = 2 ≥ 2, mu = 1, ε = 1 / 100000, x = ε / 2 > 0`) to the
unreflected `(1 - ε)⁻¹` lower-tail prefactor**: satisfies `n ≥ 2`, `ε ∈ (0, 1 / 2]`, and
`n * ε * log(1 / ε) < jsqThetaPerp / 4`, while `(1 / (1 - ε)) * exp(-heavyTrafficRate ε * x) > 1`
strictly exceeds the total probability mass `1`. -/
theorem exists_jsq_multiserver_counterexample_tail_lowerbound :
    ∃ (n : ℕ) (_ : NeZero n) (lam mu ε x : ℝ),
      2 ≤ n ∧ 0 < mu ∧ ε ∈ Set.Ioc 0 (1 / 2) ∧ lam = (n : ℝ) * mu * (1 - ε) ∧
      (n : ℝ) * ε * Real.log (1 / ε) < jsqThetaPerp / 4 ∧ 0 < x ∧
      (jsqStationaryMeasure n lam mu).real {q | x < ε * (jsqTotal q : ℝ)} <
        (1 / (1 - ε)) * Real.exp (-heavyTrafficRate ε * x) := by
  let ε : ℝ := 1 / 100000
  let lam : ℝ := ((2 : ℕ) : ℝ) * 1 * (1 - ε)
  let x : ℝ := ε / 2
  have hε_oc : ε ∈ Set.Ioc 0 (1 / 2) := ⟨by norm_num [ε], by norm_num [ε]⟩
  have hε_oo : ε ∈ Set.Ioo 0 1 := ⟨by norm_num [ε], by norm_num [ε]⟩
  have hperp : ((2 : ℕ) : ℝ) * ε * Real.log (1 / ε) < jsqThetaPerp / 4 := by
    have hpow : (1 / ε) ≤ (2 : ℝ) ^ 17 := by norm_num [ε]
    have hlog : Real.log (1 / ε) < 17 := by
      calc Real.log (1 / ε) ≤ Real.log ((2 : ℝ) ^ 17) := Real.log_le_log (by norm_num [ε]) hpow
        _ = 17 * Real.log 2 := by rw [Real.log_pow]; norm_num
        _ < 17 * 1 := mul_lt_mul_of_pos_left log_two_lt_one (by norm_num)
        _ = 17 := mul_one 17
    rw [jsqThetaPerp_def]
    dsimp only [ε]
    norm_num at hlog ⊢
    linarith
  have hgt1 : 1 < (1 / (1 - ε)) * Real.exp (-heavyTrafficRate ε * x) := by
    rw [exp_neg_heavyTrafficRate_mul hε_oo x]
    have hxdiv : x / ε = 1 / 2 := by dsimp only [x, ε]; norm_num
    rw [hxdiv]
    have h1m_pos : 0 < 1 - ε := by norm_num [ε]
    have h1m_lt1 : 1 - ε < 1 := by norm_num [ε]
    have hrpow_gt : 1 - ε < (1 - ε) ^ (1 / 2 : ℝ) := by
      simpa only [Real.rpow_one] using
        Real.rpow_lt_rpow_of_exponent_gt h1m_pos h1m_lt1 (by norm_num : (1 / 2 : ℝ) < 1)
    rw [one_div_mul_eq_div, one_lt_div h1m_pos]
    exact hrpow_gt
  refine ⟨2, ⟨by norm_num⟩, lam, 1, ε, x, by norm_num, zero_lt_one, hε_oc, rfl, hperp,
    by positivity, measureReal_le_one.trans_lt hgt1⟩

/-- **Exact logarithmic large-deviation decay rate for scaled JSQ total queue length**:
for `n ≥ 1`, `0 < mu`, `ε ∈ (0, 1 / 2]`, `lam = n * mu * (1 - ε)`, and
`n * ε * log(1 / ε) < jsqThetaPerp / 4`,
`-(1 / x) * log ℙ_{π_n}(ε * jsqTotal q > x) → heavyTrafficRate ε ∈ (1, 1 / (1 - ε))` as `x → ∞`. -/
theorem jsq_total_large_deviation {n : ℕ} [NeZero n] {lam mu ε : ℝ}
    (hmu : 0 < mu) (hε : ε ∈ Set.Ioc 0 (1 / 2)) (hlam : lam = (n : ℝ) * mu * (1 - ε))
    (hperp : (n : ℝ) * ε * Real.log (1 / ε) < jsqThetaPerp / 4) :
    Tendsto (fun x : ℝ ↦ -(1 / x) * Real.log
        ((jsqStationaryMeasure n lam mu).real {q | x < ε * (jsqTotal q : ℝ)}))
        atTop (𝓝 (heavyTrafficRate ε)) ∧
      heavyTrafficRate ε ∈ Set.Ioo 1 (1 / (1 - ε)) := by
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hε_oo : ε ∈ Set.Ioo 0 1 := ⟨hε.1, by linarith [hε.2]⟩
  have hc₁ : 0 < 1 - ε := sub_pos.mpr hε_oo.2
  have hc₂ : 0 < 2 * Real.exp 1 * (1 - jsqKappa2 * (n : ℝ) * ε * Real.log ε) := by
    have hlog_neg : Real.log ε < 0 := Real.log_neg hε.1 hε_oo.2
    have hprod_neg : jsqKappa2 * (n : ℝ) * ε * Real.log ε < 0 :=
      mul_neg_of_pos_of_neg (mul_pos (mul_pos jsqKappa2_pos hn) hε.1) hlog_neg
    exact mul_pos (by positivity) (by linarith)
  refine ⟨tendsto_neg_inv_mul_log_of_exp_sandwich (x₀ := 1 - ε) hc₁ hc₂
    (fun x hx ↦ ?_) (fun x hx ↦ ?_), mem_Ioo_heavyTrafficRate hε_oo⟩
  · obtain ⟨h1, h2⟩ := jsq_total_lower_tail_bound hmu hε_oo hlam (hc₁.trans hx).le
    exact h1.trans h2
  · exact (jsq_total_upper_tail_bound hmu hε hlam hperp hx).trans_eq (by ring)

/-- **Multi-server super-slowdown witness (`n = 100000 ≥ 2, mu = 1, α = 2 > 1`)**: exhibits a
concrete genuine multi-server JSQ system in the `α > 1` super-slowdown regime satisfying
`2 ≤ n`, `ε = n ^ (-α) ∈ (0, 1 / 2]`, and `n * ε * log(1 / ε) < jsqThetaPerp / 4`. -/
theorem exists_jsq_super_slowdown_witness :
    ∃ (n : ℕ) (_ : NeZero n) (lam mu α ε : ℝ),
      2 ≤ n ∧ 0 < mu ∧ 1 < α ∧ ε = (n : ℝ) ^ (-α) ∧
      ε ∈ Set.Ioc 0 (1 / 2) ∧ lam = (n : ℝ) * mu * (1 - ε) ∧
      (n : ℝ) * ε * Real.log (1 / ε) < jsqThetaPerp / 4 := by
  let ε : ℝ := ((100000 : ℕ) : ℝ) ^ (-(2 : ℝ))
  let lam : ℝ := ((100000 : ℕ) : ℝ) * 1 * (1 - ε)
  have hε_val : ε = 1 / 10000000000 := by
    dsimp only [ε]
    rw [Real.rpow_neg (by norm_num), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  have hε_oc : ε ∈ Set.Ioc 0 (1 / 2) := by rw [hε_val]; exact ⟨by norm_num, by norm_num⟩
  have hperp : ((100000 : ℕ) : ℝ) * ε * Real.log (1 / ε) < jsqThetaPerp / 4 := by
    rw [hε_val]
    have hpow : (1 / (1 / 10000000000 : ℝ)) ≤ (2 : ℝ) ^ 34 := by norm_num
    have hlog : Real.log (1 / (1 / 10000000000 : ℝ)) < 34 := by
      calc Real.log (1 / (1 / 10000000000 : ℝ))
          ≤ Real.log ((2 : ℝ) ^ 34) := Real.log_le_log (by norm_num) hpow
        _ = 34 * Real.log 2 := by rw [Real.log_pow]; norm_num
        _ < 34 * 1 := mul_lt_mul_of_pos_left log_two_lt_one (by norm_num)
        _ = 34 := mul_one 34
    rw [jsqThetaPerp_def]
    norm_num at hlog ⊢
    linarith
  exact ⟨100000, ⟨by norm_num⟩, lam, 1, 2, ε, by norm_num, zero_lt_one, one_lt_two, rfl,
    hε_oc, rfl, hperp⟩

end Papers.arxiv_2306_10187

end

end
