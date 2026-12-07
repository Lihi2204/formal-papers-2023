module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kelbert, Harold A. Moreno-Franco,
   Nikolai P. Pogorelov, "Optimal Risk Policies and Periodic Dividend Strategies for an Insurance
   Company" (arXiv: "An Optimal Periodic Dividend and Risk Control Problem for an Insurance
   Company"), arXiv:2312.17131v2, https://arxiv.org/abs/2312.17131. Copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17131.ProblemSetup
public import Papers.arxiv_2312_17131.NonCheapHighMargin
public import Papers.arxiv_2312_17131.NonCheapLowMarginHighGamma
public import Papers.arxiv_2312_17131.NonCheapLowMarginLowGammaProps
public import Papers.arxiv_2312_17131.CheapHighGamma
public import Papers.arxiv_2312_17131.CheapLowGamma
public import Papers.arxiv_2312_17131.AsymptoticHighAndCheap
public import Papers.arxiv_2312_17131.AsymptoticLowMargin
public import Papers.arxiv_2312_17131.Verification.MainVerification

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

/-!
# End-to-End Optimal Periodic Dividend and Reinsurance Strategies

This module combines the Verification Theorem (`ver0`, Theorem 2.3) with the explicit HJB solutions
constructed across all parameter regimes (`0 < \eta \le \mu`, `\gamma > 0`), including the two
critical observation intensities `\gamma = \gamma_1` and `\gamma = \bar{\gamma}_1`, together with
non-vacuity instantiations on the canonical Brownian--Poisson probability space for all three
parameter rows of Table 1.

## Main results

* `optimal_nonCheapHighMargin`: end-to-end optimal value function and periodic barrier strategy
  for `\mu \ge 2\eta` (`\gamma > \gamma_0` and `0 < \gamma \le \gamma_0`, Proposition `T1`).
* `optimal_nonCheapLowMarginHighGamma`, `optimal_nonCheapLowMarginCritical`,
  `optimal_nonCheapLowMarginLowGamma`: end-to-end optimal strategies for `\eta < \mu < 2\eta`
  across `\gamma > \gamma_1`, `\gamma = \gamma_1`, and `0 < \gamma < \gamma_1` (`T2`, `T3`).
* `optimal_cheapHighGamma`, `optimal_cheapCritical`, `optimal_cheapLowGamma`: end-to-end optimal
  strategies for cheap reinsurance `\eta = \mu` across `\gamma > \bar{\gamma}_1`,
  `\gamma = \bar{\gamma}_1`, and `0 < \gamma < \bar{\gamma}_1` (`T2_1`, `prop6`).
* `optimal_complete_classification`: unified classification covering all `0 < \eta \le \mu` and
  `\gamma > 0`.
* `optimal_table1_nonvacuity`: concrete non-vacuity on the canonical Brownian--Poisson probability
  space for all three Table 1 parameter rows.

## Source correspondence

`OPR_one_barrier_claims_12_12_23.tex`: Section 3 *Optimal strategy*
paragraphs (lines 459–463, 622–627, 796–803, 916–921), Section 4 critical solutions
(lines 955–960, 1015–1025), and Section 5 Table 1 (lines 1030–1044).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal Topology

namespace Papers.arxiv_2312_17131

section Helpers

private lemma nonempty_of_sInf_pos {s : Set ℝ} (h : 0 < sInf s) : s.Nonempty := by
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty.mp hne, Real.sInf_empty] at h
  exact lt_irrefl 0 h

private lemma maxRetention_nonempty_of_pos {σ μ : ℝ} {v : ℝ → ℝ}
    (h : 0 < maxRetentionThreshold σ μ v) :
    {y : ℝ | 0 < y ∧ 1 ≤ -μ * deriv v y / (σ ^ 2 * deriv (deriv v) y)}.Nonempty :=
  nonempty_of_sInf_pos (maxRetentionThreshold_def σ μ v ▸ h)

private lemma dividendBarrier_nonempty_of_pos {v : ℝ → ℝ}
    (h : 0 < dividendBarrierThreshold v) :
    {y : ℝ | 0 < y ∧ deriv v y < 1}.Nonempty :=
  nonempty_of_sInf_pos (dividendBarrierThreshold_def v ▸ h)

private lemma nonempty_thresholds_of_exp_linear_tail {v : ℝ → ℝ}
    {δ σ μ γ b c lam d : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ) (hγ : 0 < γ)
    (hb : 0 ≤ b) (hlam : lam < 0)
    (hv_conc : ∀ x > 0, deriv (deriv v) x < 0)
    (htail : ∀ x > b, v x = c * Real.exp (lam * (x - b)) + (γ / (γ + δ)) * (x + d)) :
    {x : ℝ | 0 < x ∧ 1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)}.Nonempty ∧
      {x : ℝ | 0 < x ∧ deriv v x < 1}.Nonempty := by
  have h1_deriv : ∀ x > b, HasDerivAt v (c * lam * Real.exp (lam * (x - b)) + γ / (γ + δ)) x := by
    intro x hx
    have hev : v =ᶠ[𝓝 x] fun t ↦ c * Real.exp (lam * (t - b)) + (γ / (γ + δ)) * (t + d) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht using htail t ht
    have h1 : HasDerivAt (fun t ↦ c * Real.exp (lam * (t - b)))
        (c * lam * Real.exp (lam * (x - b))) x :=
      ((((hasDerivAt_id' x).sub_const b).const_mul lam).exp.const_mul c).congr_deriv (by ring)
    have h2 : HasDerivAt (fun t ↦ (γ / (γ + δ)) * (t + d)) (γ / (γ + δ)) x :=
      (((hasDerivAt_id' x).add_const d).const_mul (γ / (γ + δ))).congr_deriv (by ring)
    exact (h1.add h2).congr_of_eventuallyEq hev
  have h2_deriv : ∀ x > b, HasDerivAt (deriv v) (c * lam ^ 2 * Real.exp (lam * (x - b))) x := by
    intro x hx
    have hev : deriv v =ᶠ[𝓝 x] fun t ↦ c * lam * Real.exp (lam * (t - b)) + γ / (γ + δ) := by
      filter_upwards [Ioi_mem_nhds hx] with t ht using (h1_deriv t ht).deriv
    have h1 : HasDerivAt (fun t ↦ c * lam * Real.exp (lam * (t - b)) + γ / (γ + δ))
        (c * lam ^ 2 * Real.exp (lam * (x - b))) x :=
      (((((hasDerivAt_id' x).sub_const b).const_mul lam).exp.const_mul (c * lam)).add_const
        (γ / (γ + δ))).congr_deriv (by ring)
    exact h1.congr_of_eventuallyEq hev
  have hc_neg : c < 0 := by
    have hneg := hv_conc (b + 1) (by linarith)
    rw [(h2_deriv (b + 1) (lt_add_one b)).deriv] at hneg
    have hpos : 0 < lam ^ 2 * Real.exp (lam * (b + 1 - b)) :=
      mul_pos (sq_pos_of_neg hlam) (Real.exp_pos _)
    nlinarith
  have hexp_tend : Tendsto (fun x : ℝ ↦ Real.exp (lam * (x - b))) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp
      ((tendsto_atTop_add_const_right atTop (-b) tendsto_id).const_mul_atTop_of_neg hlam)
  have hslope_lt : γ / (γ + δ) < 1 := (div_lt_one (add_pos hγ hδ)).mpr (by linarith)
  have hslope_pos : 0 < γ / (γ + δ) := div_pos hγ (add_pos hγ hδ)
  have hdv_tend : Tendsto (fun x ↦ c * lam * Real.exp (lam * (x - b)) + γ / (γ + δ))
      atTop (𝓝 (γ / (γ + δ))) := by
    simpa only [mul_zero, zero_add] using (hexp_tend.const_mul (c * lam)).add_const (γ / (γ + δ))
  have hd2_tend : Tendsto (fun x ↦ -(c * lam ^ 2 * Real.exp (lam * (x - b)))) atTop (𝓝 0) := by
    simpa only [mul_zero, neg_zero] using (hexp_tend.const_mul (c * lam ^ 2)).neg
  have hratio_ev : ∀ᶠ x in atTop,
      b < x ∧ deriv v x < 1 ∧ 1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x) := by
    have hlt1 : ∀ᶠ x in atTop, c * lam * Real.exp (lam * (x - b)) + γ / (γ + δ) < 1 :=
      hdv_tend.eventually (Iio_mem_nhds hslope_lt)
    have hgt_half : ∀ᶠ x in atTop,
        γ / (γ + δ) / 2 < c * lam * Real.exp (lam * (x - b)) + γ / (γ + δ) :=
      hdv_tend.eventually (Ioi_mem_nhds (half_lt_self hslope_pos))
    have hsmall : ∀ᶠ x in atTop,
        -(c * lam ^ 2 * Real.exp (lam * (x - b))) < μ * (γ / (γ + δ) / 2) / σ ^ 2 :=
      hd2_tend.eventually (Iio_mem_nhds (div_pos (mul_pos hμ (half_pos hslope_pos))
        (sq_pos_of_pos hσ)))
    filter_upwards [eventually_gt_atTop b, hlt1, hgt_half, hsmall] with x hbx h1 h2 h3
    refine ⟨hbx, (h1_deriv x hbx).deriv ▸ h1, ?_⟩
    rw [(h1_deriv x hbx).deriv, (h2_deriv x hbx).deriv]
    have hden_neg : σ ^ 2 * (c * lam ^ 2 * Real.exp (lam * (x - b))) < 0 :=
      mul_neg_of_pos_of_neg (sq_pos_of_pos hσ)
        (mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hc_neg (sq_pos_of_neg hlam))
          (Real.exp_pos _))
    rw [le_div_iff_of_neg hden_neg]
    have h3' : σ ^ 2 * (-(c * lam ^ 2 * Real.exp (lam * (x - b)))) < μ * (γ / (γ + δ) / 2) :=
      (lt_div_iff₀' (sq_pos_of_pos hσ)).mp h3
    have h2' : μ * (γ / (γ + δ) / 2) < μ * (c * lam * Real.exp (lam * (x - b)) + γ / (γ + δ)) :=
      mul_lt_mul_of_pos_left h2 hμ
    linarith
  obtain ⟨x, hbx, hlt1, hge1⟩ := hratio_ev.exists
  exact ⟨⟨x, hb.trans_lt hbx, hge1⟩, ⟨x, hb.trans_lt hbx, hlt1⟩⟩

end Helpers

section OptimalRegimes

variable {Ω : Type*} {mΩ : MeasurableSpace Ω}

/-- **Optimal strategy for non-cheap high-margin reinsurance (`\mu \ge 2\eta`, Section 3.1.1)**:
for every `\gamma > 0`, the value function equals `highMarginSol` (when `\gamma > \gamma_0`,
with `b_\gamma > 0`) or `highMarginZeroBarrierSol` (when `\gamma \le \gamma_0`, with
`b_\gamma = 0`), and full retention (`x_\gamma = 0`) paired with the periodic barrier `b_\gamma`
is optimal. -/
theorem optimal_nonCheapHighMargin {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P)
    (hComplete : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[ℋ 0] A)
    {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hμη : 2 * η ≤ μ)
    {x : ℝ} (hx : 0 ≤ x) :
    let v := if gamma0Threshold δ σ η < (γ : ℝ)
      then highMarginSol δ σ η (γ : ℝ) (highMarginBarrier δ σ η (γ : ℝ))
      else highMarginZeroBarrierSol δ σ η (γ : ℝ)
    let bγ := if gamma0Threshold δ σ η < (γ : ℝ) then highMarginBarrier δ σ η (γ : ℝ) else 0
    valueFunction ℋ W Nγ P δ σ μ η x = v x ∧
      ∃ u ν X, IsPeriodicBarrierStrategy ℋ W Nγ P σ μ η x v 0 bγ u ν X ∧
        expectedNpv δ Nγ ν X P = v x := by
  dsimp only
  have hγR : (0 : ℝ) < (γ : ℝ) := NNReal.coe_pos.mpr hγ
  have hημ : η ≤ μ := by linarith
  have hμ : 0 < μ := lt_of_lt_of_le hη hημ
  have hlam : lambdaGamma δ σ η (γ : ℝ) < 0 := lambdaGamma_neg hδ.le hσ hη hγR
  by_cases hgt : gamma0Threshold δ σ η < (γ : ℝ)
  · rw [ite_eq_left hgt, ite_eq_left hgt]
    obtain ⟨hhjb, hc2, hcont, hmono, hconc, hratio, hxγ, hbγ⟩ := (T1 hδ hσ hη hμη hγR).1 hgt
    have hb_pos := highMarginBarrier_pos hδ hσ hη hgt
    obtain ⟨hx_ne, hb_ne⟩ := nonempty_thresholds_of_exp_linear_tail hδ hσ hμ hγR hb_pos.le hlam
      hconc (c := c12Coeff δ σ η (γ : ℝ) (highMarginBarrier δ σ η (γ : ℝ)))
      (d := -highMarginBarrier δ σ η (γ : ℝ) +
        c11Coeff δ σ η (γ : ℝ) (highMarginBarrier δ σ η (γ : ℝ)) *
          h1Func δ σ η (highMarginBarrier δ σ η (γ : ℝ)) + η / ((γ : ℝ) + δ))
      (fun y hy ↦ by
        rw [highMarginSol_def, ite_eq_right (not_lt_of_gt hy)]; ring)
    obtain ⟨hV, u, ν, X, hBar, hnpv, _⟩ := ver0 hγ hSetup hComplete hδ hσ hη hημ hhjb hc2 hcont
      hmono.monotoneOn hconc hratio hx_ne hb_ne hx
    rw [hxγ, hbγ] at hBar
    exact ⟨hV, u, ν, X, hBar, hnpv⟩
  · rw [ite_eq_right hgt, ite_eq_right hgt]
    obtain ⟨hhjb, hc2, hcont, hmono, hconc, hratio, hxγ, hbγ⟩ :=
      (T1 hδ hσ hη hμη hγR).2 (not_lt.mp hgt)
    obtain ⟨hx_ne, hb_ne⟩ := nonempty_thresholds_of_exp_linear_tail hδ hσ hμ hγR le_rfl hlam
      hconc (c := -((γ : ℝ) * η / ((γ : ℝ) + δ) ^ 2)) (d := η / ((γ : ℝ) + δ))
      (fun y _ ↦ by rw [highMarginZeroBarrierSol_def, sub_zero])
    obtain ⟨hV, u, ν, X, hBar, hnpv, _⟩ := ver0 hγ hSetup hComplete hδ hσ hη hημ hhjb hc2 hcont
      hmono.monotoneOn hconc hratio hx_ne hb_ne hx
    rw [hxγ, hbγ] at hBar
    exact ⟨hV, u, ν, X, hBar, hnpv⟩

/-- **Optimal strategy for non-cheap low-margin reinsurance, high intensity (`\gamma > \gamma_1`,
Section 3.1.2, Proposition `T2`)**: `0 < \bar{x} < b_\gamma`. -/
theorem optimal_nonCheapLowMarginHighGamma {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P)
    (hComplete : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[ℋ 0] A)
    {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η)
    (hγ1 : gamma1Threshold δ σ μ η < (γ : ℝ)) {x : ℝ} (hx : 0 ≤ x) :
    let xBar := xBarThreshold δ σ μ η
    let bγ := lowMarginBarrierHigh δ σ μ η (γ : ℝ)
    let v := lowMarginHighGammaSol δ σ μ η (γ : ℝ) bγ
    valueFunction ℋ W Nγ P δ σ μ η x = v x ∧
      ∃ u ν X, IsPeriodicBarrierStrategy ℋ W Nγ P σ μ η x v xBar bγ u ν X ∧
        expectedNpv δ Nγ ν X P = v x := by
  dsimp only
  obtain ⟨hxb, hhjb, _, hc2, hcont, hmono, hconc, hratio, _, _, hxγ, hbγ⟩ :=
    T2 hδ hσ hη hημ hμ2η hγ1
  have hxBar_pos := xBarThreshold_pos hδ hσ hη hημ hμ2η
  have hx_ne := maxRetention_nonempty_of_pos (hxγ.symm ▸ hxBar_pos)
  have hb_ne := dividendBarrier_nonempty_of_pos (hbγ.symm ▸ hxBar_pos.trans hxb)
  obtain ⟨hV, u, ν, X, hBar, hnpv, _⟩ := ver0 hγ hSetup hComplete hδ hσ hη hημ.le hhjb hc2 hcont
    hmono.monotoneOn hconc hratio hx_ne hb_ne hx
  rw [hxγ, hbγ] at hBar
  exact ⟨hV, u, ν, X, hBar, hnpv⟩

/-- **Optimal strategy for non-cheap low-margin reinsurance at the critical intensity
`\gamma = \gamma_1` (Section 4.1.2)**: `x_{\gamma_1} = b_{\gamma_1} = \bar{x}`. -/
theorem optimal_nonCheapLowMarginCritical {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P)
    (hComplete : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[ℋ 0] A)
    {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η)
    (hγ1 : (γ : ℝ) = gamma1Threshold δ σ μ η) {x : ℝ} (hx : 0 ≤ x) :
    let xBar := xBarThreshold δ σ μ η
    let v := lowMarginCriticalSol δ σ μ η
    valueFunction ℋ W Nγ P δ σ μ η x = v x ∧
      ∃ u ν X, IsPeriodicBarrierStrategy ℋ W Nγ P σ μ η x v xBar xBar u ν X ∧
        expectedNpv δ Nγ ν X P = v x := by
  dsimp only
  obtain ⟨hhjb, hc2, hcont, hmono, hconc, hratio, _, _, hxγ, hbγ⟩ :=
    lowMarginCriticalSol_isHjbSolution hδ hσ hη hημ hμ2η
  have hxBar_pos := xBarThreshold_pos hδ hσ hη hημ hμ2η
  have hx_ne := maxRetention_nonempty_of_pos (hxγ.symm ▸ hxBar_pos)
  have hb_ne := dividendBarrier_nonempty_of_pos (hbγ.symm ▸ hxBar_pos)
  obtain ⟨hV, u, ν, X, hBar, hnpv, _⟩ := ver0 hγ hSetup hComplete hδ hσ hη hημ.le (hγ1 ▸ hhjb)
    hc2 hcont hmono.monotoneOn hconc hratio hx_ne hb_ne hx
  rw [hxγ, hbγ] at hBar
  exact ⟨hV, u, ν, X, hBar, hnpv⟩

/-- **Optimal strategy for non-cheap low-margin reinsurance, low intensity
`0 < \gamma < \gamma_1` (Section 3.1.2, Proposition `T3`)**: `0 = b_\gamma < x_\gamma` when
`\gamma \le \gamma_2` and `0 < b_\gamma < x_\gamma` when `\gamma_2 < \gamma < \gamma_1`. -/
theorem optimal_nonCheapLowMarginLowGamma {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P)
    (hComplete : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[ℋ 0] A)
    {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η)
    (hγ1 : (γ : ℝ) < gamma1Threshold δ σ μ η) {x : ℝ} (hx : 0 ≤ x) :
    let γ₂ := gamma2Threshold δ σ μ η
    let v := if (γ : ℝ) ≤ γ₂ then lowMarginZeroBarrierSol δ σ μ η (γ : ℝ)
      else lowMarginLowGammaSol δ σ μ η (γ : ℝ) (lowMarginBarrierLow δ σ μ η (γ : ℝ))
    let xγ := if (γ : ℝ) ≤ γ₂ then lowMarginZeroBarrierXB δ σ μ η (γ : ℝ)
      else lowMarginRetentionLow δ σ μ η (γ : ℝ)
    let bγ := if (γ : ℝ) ≤ γ₂ then (0 : ℝ) else lowMarginBarrierLow δ σ μ η (γ : ℝ)
    valueFunction ℋ W Nγ P δ σ μ η x = v x ∧
      ∃ u ν X, IsPeriodicBarrierStrategy ℋ W Nγ P σ μ η x v xγ bγ u ν X ∧
        expectedNpv δ Nγ ν X P = v x := by
  dsimp only
  obtain ⟨_, _, _, _, hhjb, _, hc2, hcont, hmono, hconc, hratio, hxγ, hbγ, hx_ne, hb_ne⟩ :=
    T3 hδ hσ hη hημ hμ2η ⟨NNReal.coe_pos.mpr hγ, hγ1⟩
  obtain ⟨hV, u, ν, X, hBar, hnpv, _⟩ := ver0 hγ hSetup hComplete hδ hσ hη hημ.le hhjb hc2 hcont
    hmono.monotoneOn hconc hratio hx_ne hb_ne hx
  rw [hxγ, hbγ] at hBar
  exact ⟨hV, u, ν, X, hBar, hnpv⟩

/-- **Optimal strategy for cheap reinsurance, high intensity (`\gamma > \bar{\gamma}_1`,
Section 3.2, Proposition `T2_1`)**: `0 < \hat{x} < b_\gamma`. -/
theorem optimal_cheapHighGamma {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P)
    (hComplete : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[ℋ 0] A)
    {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ1 : gamma1BarThreshold δ σ μ < (γ : ℝ)) {x : ℝ} (hx : 0 ≤ x) :
    let xHat := xHatCheap δ σ μ
    let bγ := xHat + g4Inv δ σ μ (f1Cheap δ σ μ (γ : ℝ))
    let v := cheapHighGammaSol δ σ μ (γ : ℝ) bγ
    valueFunction ℋ W Nγ P δ σ μ μ x = v x ∧
      ∃ u ν X, IsPeriodicBarrierStrategy ℋ W Nγ P σ μ μ x v xHat bγ u ν X ∧
        expectedNpv δ Nγ ν X P = v x := by
  dsimp only
  obtain ⟨hxb, hhjb, _, hc2, hcont, hmono, hconc, hratio, _, hxγ, hbγ⟩ := T2_1 hδ hσ hμ hγ1
  have hxHat_pos := xHatCheap_pos hδ hσ hμ
  have hx_ne := maxRetention_nonempty_of_pos (hxγ.symm ▸ hxHat_pos)
  have hb_ne := dividendBarrier_nonempty_of_pos (hbγ.symm ▸ hxHat_pos.trans hxb)
  obtain ⟨hV, u, ν, X, hBar, hnpv, _⟩ := ver0 hγ hSetup hComplete hδ hσ hμ le_rfl hhjb hc2 hcont
    hmono.monotoneOn hconc hratio hx_ne hb_ne hx
  rw [hxγ, hbγ] at hBar
  exact ⟨hV, u, ν, X, hBar, hnpv⟩

/-- **Optimal strategy for cheap reinsurance at the critical intensity
`\gamma = \bar{\gamma}_1` (Section 4.2)**: `x_{\bar{\gamma}_1} = b_{\bar{\gamma}_1} = \hat{x}`. -/
theorem optimal_cheapCritical {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P)
    (hComplete : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[ℋ 0] A)
    {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ1 : (γ : ℝ) = gamma1BarThreshold δ σ μ) {x : ℝ} (hx : 0 ≤ x) :
    let xHat := xHatCheap δ σ μ
    let v := cheapCriticalSol δ σ μ
    valueFunction ℋ W Nγ P δ σ μ μ x = v x ∧
      ∃ u ν X, IsPeriodicBarrierStrategy ℋ W Nγ P σ μ μ x v xHat xHat u ν X ∧
        expectedNpv δ Nγ ν X P = v x := by
  dsimp only
  obtain ⟨hhjb, hc2, hcont, hmono, hconc, hratio, hxγ, hbγ⟩ :=
    cheapCriticalSol_isHjbSolution hδ hσ hμ
  have hxHat_pos := xHatCheap_pos hδ hσ hμ
  have hx_ne := maxRetention_nonempty_of_pos (hxγ.symm ▸ hxHat_pos)
  have hb_ne := dividendBarrier_nonempty_of_pos (hbγ.symm ▸ hxHat_pos)
  obtain ⟨hV, u, ν, X, hBar, hnpv, _⟩ := ver0 hγ hSetup hComplete hδ hσ hμ le_rfl (hγ1 ▸ hhjb)
    hc2 hcont hmono.monotoneOn hconc hratio hx_ne hb_ne hx
  rw [hxγ, hbγ] at hBar
  exact ⟨hV, u, ν, X, hBar, hnpv⟩

/-- **Optimal strategy for cheap reinsurance, low intensity (`0 < \gamma < \bar{\gamma}_1`,
Section 3.2, Proposition `prop6`)**: `0 < b_\gamma < x_\gamma`. -/
theorem optimal_cheapLowGamma {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P)
    (hComplete : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[ℋ 0] A)
    {δ σ μ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hμ : 0 < μ)
    (hγ1 : (γ : ℝ) < gamma1BarThreshold δ σ μ) {x : ℝ} (hx : 0 ≤ x) :
    let bγ := cheapBarrierLow δ σ μ (γ : ℝ)
    let xγ := cheapRetentionLow δ σ μ (γ : ℝ)
    let v := cheapLowGammaSol δ σ μ (γ : ℝ) bγ
    valueFunction ℋ W Nγ P δ σ μ μ x = v x ∧
      ∃ u ν X, IsPeriodicBarrierStrategy ℋ W Nγ P σ μ μ x v xγ bγ u ν X ∧
        expectedNpv δ Nγ ν X P = v x := by
  dsimp only
  obtain ⟨hb_pos, hbx, hhjb, _, hc2, hcont, hmono, hconc, hratio, _, hxγ, hbγ⟩ :=
    prop6 hδ hσ hμ ⟨NNReal.coe_pos.mpr hγ, hγ1⟩
  have hx_ne := maxRetention_nonempty_of_pos (hxγ.symm ▸ hb_pos.trans hbx)
  have hb_ne := dividendBarrier_nonempty_of_pos (hbγ.symm ▸ hb_pos)
  obtain ⟨hV, u, ν, X, hBar, hnpv, _⟩ := ver0 hγ hSetup hComplete hδ hσ hμ le_rfl hhjb hc2 hcont
    hmono.monotoneOn hconc hratio hx_ne hb_ne hx
  rw [hxγ, hbγ] at hBar
  exact ⟨hV, u, ν, X, hBar, hnpv⟩

/-- **Complete classification of optimal periodic dividend and reinsurance strategies**: for every
parameter tuple `\delta, \sigma, \eta, \mu, \gamma > 0` with `\eta \le \mu` and every initial
surplus `x \ge 0`, there exists a `C^2((0, \infty))` HJB solution `v` with thresholds
`x_\gamma, b_\gamma \ge 0` such that `V(x) = v(x)` and the periodic barrier strategy with
thresholds `(x_\gamma, b_\gamma)` attains `V(x)`. -/
theorem optimal_complete_classification {ℋ : Filtration ℝ≥0 mΩ} {W : ℝ≥0 → Ω → ℝ}
    {Nγ : Ω → Measure ℝ≥0} {γ : ℝ≥0} (hγ : 0 < γ) {P : Measure Ω}
    (hSetup : IsBrownianPoissonSetup ℋ W Nγ γ P)
    (hComplete : ∀ A : Set Ω, MeasurableSet A → P A = 0 → MeasurableSet[ℋ 0] A)
    {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η) (hημ : η ≤ μ) :
    ∃ v : ℝ → ℝ, ∃ xγ bγ : ℝ,
      0 ≤ xγ ∧ 0 ≤ bγ ∧ isHjbSolution δ σ μ η (γ : ℝ) v ∧
      ∀ x ≥ 0, valueFunction ℋ W Nγ P δ σ μ η x = v x ∧
        ∃ u ν X, IsPeriodicBarrierStrategy ℋ W Nγ P σ μ η x v xγ bγ u ν X ∧
          expectedNpv δ Nγ ν X P = v x := by
  have hγR : (0 : ℝ) < (γ : ℝ) := NNReal.coe_pos.mpr hγ
  rcases eq_or_lt_of_le hημ with rfl | hημ_lt
  · rcases lt_trichotomy (γ : ℝ) (gamma1BarThreshold δ σ η) with hlt | heq | hgt
    · obtain ⟨hb_pos, hbx, hhjb, _⟩ := prop6 hδ hσ hη ⟨hγR, hlt⟩
      exact ⟨_, _, _, (hb_pos.trans hbx).le, hb_pos.le, hhjb,
        fun x hx ↦ optimal_cheapLowGamma hγ hSetup hComplete hδ hσ hη hlt hx⟩
    · obtain ⟨hhjb, _⟩ := cheapCriticalSol_isHjbSolution hδ hσ hη
      have hxHat := xHatCheap_pos hδ hσ hη
      exact ⟨_, _, _, hxHat.le, hxHat.le, heq ▸ hhjb,
        fun x hx ↦ optimal_cheapCritical hγ hSetup hComplete hδ hσ hη heq hx⟩
    · obtain ⟨hxb, hhjb, _⟩ := T2_1 hδ hσ hη hgt
      have hxHat := xHatCheap_pos hδ hσ hη
      exact ⟨_, _, _, hxHat.le, (hxHat.trans hxb).le, hhjb,
        fun x hx ↦ optimal_cheapHighGamma hγ hSetup hComplete hδ hσ hη hgt hx⟩
  · rcases le_or_gt (2 * η) μ with hμη | hμ2η
    · by_cases hgt : gamma0Threshold δ σ η < (γ : ℝ)
      · obtain ⟨hhjb, _⟩ := (T1 hδ hσ hη hμη hγR).1 hgt
        refine ⟨_, 0, highMarginBarrier δ σ η (γ : ℝ), le_rfl,
          (highMarginBarrier_pos hδ hσ hη hgt).le, hhjb, fun x hx ↦ ?_⟩
        simpa only [ite_eq_left hgt] using
          optimal_nonCheapHighMargin hγ hSetup hComplete hδ hσ hη hμη hx
      · obtain ⟨hhjb, _⟩ := (T1 hδ hσ hη hμη hγR).2 (not_lt.mp hgt)
        refine ⟨_, 0, 0, le_rfl, le_rfl, hhjb, fun x hx ↦ ?_⟩
        simpa only [ite_eq_right hgt] using
          optimal_nonCheapHighMargin hγ hSetup hComplete hδ hσ hη hμη hx
    · rcases lt_trichotomy (γ : ℝ) (gamma1Threshold δ σ μ η) with hlt | heq | hgt
      · obtain ⟨hb_nn, hbx, _, _, hhjb, _⟩ := T3 hδ hσ hη hημ_lt hμ2η ⟨hγR, hlt⟩
        exact ⟨_, _, _, (hb_nn.trans hbx.le), hb_nn, hhjb,
          fun x hx ↦ optimal_nonCheapLowMarginLowGamma hγ hSetup hComplete hδ hσ hη hημ_lt
            hμ2η hlt hx⟩
      · obtain ⟨hhjb, _⟩ := lowMarginCriticalSol_isHjbSolution hδ hσ hη hημ_lt hμ2η
        have hxBar := xBarThreshold_pos hδ hσ hη hημ_lt hμ2η
        exact ⟨_, _, _, hxBar.le, hxBar.le, heq ▸ hhjb,
          fun x hx ↦ optimal_nonCheapLowMarginCritical hγ hSetup hComplete hδ hσ hη hημ_lt
            hμ2η heq hx⟩
      · obtain ⟨hxb, hhjb, _⟩ := T2 hδ hσ hη hημ_lt hμ2η hgt
        have hxBar := xBarThreshold_pos hδ hσ hη hημ_lt hμ2η
        exact ⟨_, _, _, hxBar.le, (hxBar.trans hxb).le, hhjb,
          fun x hx ↦ optimal_nonCheapLowMarginHighGamma hγ hSetup hComplete hδ hσ hη hημ_lt
            hμ2η hgt hx⟩

/-- **Table 1 non-vacuity on the canonical Brownian--Poisson probability space**: for every
`\gamma > 0`, all three Table 1 parameter regimes — Row 1 (`\delta = 0.5, \sigma = 0.3, \mu = 1.2,
\eta = 0.2`, high-margin non-cheap), Row 2 (`\delta = 1.5, \sigma = 0.3, \mu = 0.8, \eta = 0.5`,
low-margin non-cheap), and Row 3 (`\delta = 1.5, \sigma = 0.5, \mu = 0.7, \eta = 0.7`, cheap
reinsurance) — admit a nontrivial canonical Brownian--Poisson setup on which the value function
equals the constructed HJB solution and is attained by an optimal periodic barrier strategy. -/
theorem optimal_table1_nonvacuity {γ : ℝ≥0} (hγ : 0 < γ) :
    ∃ (Ω : Type) (mΩ : MeasurableSpace Ω) (ℋ : Filtration ℝ≥0 mΩ)
      (W : ℝ≥0 → Ω → ℝ) (Nγ : Ω → Measure ℝ≥0) (P : @Measure Ω mΩ),
      Nontrivial Ω ∧ @IsProbabilityMeasure Ω mΩ P ∧ ℋ.IsRightContinuous ∧
      IsBrownianPoissonSetup ℋ W Nγ γ P ∧
      (∀ (δ σ μ η : ℝ), (δ, σ, μ, η) ∈
        ({(1 / 2, 3 / 10, 6 / 5, 1 / 5), (3 / 2, 3 / 10, 4 / 5, 1 / 2),
          (3 / 2, 1 / 2, 7 / 10, 7 / 10)} : Set (ℝ × ℝ × ℝ × ℝ)) →
        ∃ v : ℝ → ℝ, ∃ xγ bγ : ℝ,
          0 ≤ xγ ∧ 0 ≤ bγ ∧ isHjbSolution δ σ μ η (γ : ℝ) v ∧
          ∀ x ≥ 0, valueFunction ℋ W Nγ P δ σ μ η x = v x ∧
            ∃ u ν X, IsPeriodicBarrierStrategy ℋ W Nγ P σ μ η x v xγ bγ u ν X ∧
              expectedNpv δ Nγ ν X P = v x) := by
  obtain ⟨Ω, mΩ, ℋ, W, Nγ, P, hNontriv, hProb, hRC, hComp, hSetup⟩ := exists_brownianPoissonSetup γ
  refine ⟨Ω, mΩ, ℋ, W, Nγ, P, hNontriv, hProb, hRC, hSetup, fun δ σ μ η hmem ↦ ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at hmem
  rcases hmem with ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl⟩
  · exact optimal_complete_classification hγ hSetup hComp
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact optimal_complete_classification hγ hSetup hComp
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  · exact optimal_complete_classification hγ hSetup hComp
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)

end OptimalRegimes

end Papers.arxiv_2312_17131

end
