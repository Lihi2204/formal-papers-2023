module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mark Kelbert, Harold A. Moreno-Franco,
   Nikolai P. Pogorelov, "Optimal Risk Policies and Periodic Dividend Strategies for an Insurance
   Company" (arXiv: "An Optimal Periodic Dividend and Risk Control Problem for an Insurance
   Company"), arXiv:2312.17131v1, https://arxiv.org/abs/2312.17131. Copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_17131.ProblemSetup

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Global Lipschitz Regularity of the Optimal Feedback Retention Policy

This module establishes global Lipschitz continuity, monotonicity, and `[0, 1]`-range bounds for
the optimal risk-retention feedback policy `u^*(x)` of Kelbert, Moreno-Franco, and Pogorelov
(`arXiv:2312.17131v1`), under standard Lean axioms.

Rather than differentiating the HJB equation to obtain a third-order ODE for `v'''`, we isolate
the retention ratio `R(x) = -\mu v'(x) / (\sigma^2 v''(x))` directly from the coupled free-boundary
NLPDS (`p1`): dividing the NLPDS on `(0, x_\gamma)` by `v'(x) > 0` expresses `R(x)` purely in
terms of `v(x) / v'(x)` and `1 / v'(x)`, whose derivatives involve only `v''(x) / v'(x) =
-\mu / (\sigma^2 R(x))`. Cancelling `R(x)` yields a uniform bound on `|R'(x)|` on both
`(0, \min(x_\gamma, b_\gamma))` and `(b_\gamma, x_\gamma)`, hence global Lipschitz continuity on
`(0, \infty)` and on its monotone continuous extension to `\mathbb{R}`.

## Main declarations

* `deriv_pos_Ioi_of_c2_conc`: strict positivity `0 < v'(x)` for all `x > 0`.
* `monotoneOn_optimalRetentionFeedback_Ioi`: global monotonicity of `u^*(x)` on `(0, \infty)`.
* `lipschitzOnWith_optimalRetentionFeedback`: `optimalRetentionFeedback` is globally Lipschitz on
  `Set.Ioi 0`.
* `extendedOptimalRetention`, `extendedOptimalRetention_eq_of_pos`,
  `extendedOptimalRetention_mem_Icc`, `monotone_extendedOptimalRetention`,
  `lipschitzWith_extendedOptimalRetention`: global `[0, 1]`-valued monotone Lipschitz extension
  to `\mathbb{R}` matching `u^*(x)` on `(0, \infty)`.

## Source correspondence

* `OPR_one_barrier_claims_12_12_23.tex`: Section `\ref{S2}`,
  Lipschitz regularity of `u^*(x)` for strong existence and uniqueness of the controlled SDE
  `\eqref{SDE2}` (lines 320–332).

## Formalization notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory Filter Set
open scoped Topology NNReal

namespace Papers.arxiv_2312_17131

/-! ### 1. First-Derivative Positivity and Mean-Value Lower Bounds -/

section DerivativeBounds

private lemma hasDerivAt_of_c2_Ioi {v : ℝ → ℝ} (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0))
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt v (deriv v x) x :=
  ((hv_c2.differentiableOn (by decide)).differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt

private lemma hasDerivAt_deriv_of_c2_Ioi {v : ℝ → ℝ} (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0))
    {x : ℝ} (hx : 0 < x) :
    HasDerivAt (deriv v) (deriv (deriv v) x) x := by
  have h1 : ContDiffOn ℝ 1 (derivWithin v (Set.Ioi 0)) (Set.Ioi 0) :=
    hv_c2.derivWithin (uniqueDiffOn_Ioi 0) (by decide)
  have h1' : ContDiffOn ℝ 1 (deriv v) (Set.Ioi 0) :=
    h1.congr fun y hy ↦ (derivWithin_of_isOpen isOpen_Ioi hy).symm
  exact ((h1'.differentiableOn (by decide)).differentiableAt (isOpen_Ioi.mem_nhds hx)).hasDerivAt

private lemma strictAntiOn_deriv_Ioi' {v : ℝ → ℝ} (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0))
    (hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0) :
    StrictAntiOn (deriv v) (Set.Ioi 0) := by
  refine strictAntiOn_of_deriv_neg (convex_Ioi 0)
    (fun x hx ↦ (hasDerivAt_deriv_of_c2_Ioi hv_c2 hx).continuousAt.continuousWithinAt)
    fun x hx ↦ ?_
  rw [interior_Ioi] at hx
  exact hv_conc2 x hx

/-- For any `C^2`, monotone, strictly concave candidate value function on `(0, \infty)`,
`0 < v'(x)` holds strictly for all `x > 0`. -/
theorem deriv_pos_Ioi_of_c2_conc {v : ℝ → ℝ} (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0))
    (hv_mono : MonotoneOn v (Set.Ioi 0)) (hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0)
    {x : ℝ} (hx : 0 < x) :
    0 < deriv v x := by
  have hx1 : 0 < x + 1 := by linarith
  have hdw : 0 ≤ derivWithin v (Set.Ioi 0) (x + 1) := hv_mono.derivWithin_nonneg
  rw [derivWithin_of_isOpen isOpen_Ioi hx1] at hdw
  exact hdw.trans_lt (strictAntiOn_deriv_Ioi' hv_c2 hv_conc2 hx hx1 (lt_add_one x))

private lemma pos_of_c2_conc {v : ℝ → ℝ} (hv0 : v 0 = 0)
    (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0)) (hv_cont : ContinuousOn v (Set.Ici 0))
    (hv_mono : MonotoneOn v (Set.Ioi 0)) (hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0)
    {x : ℝ} (hx : 0 < x) :
    0 < v x := by
  have hcont : ContinuousOn v (Set.Icc 0 x) := hv_cont.mono (fun _ hy ↦ hy.1)
  have hderiv : ∀ y ∈ Set.Ioo 0 x, HasDerivAt v (deriv v y) y :=
    fun y hy ↦ hasDerivAt_of_c2_Ioi hv_c2 hy.1
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope v (deriv v) hx hcont hderiv
  simp only [hv0, sub_zero] at hslope
  rw [eq_div_iff hx.ne'] at hslope
  have hdv := deriv_pos_Ioi_of_c2_conc hv_c2 hv_mono hv_conc2 hc.1
  rw [← hslope]
  exact mul_pos hdv hx

end DerivativeBounds

/-! ### 2. Lipschitz Regularity of the Retention Ratio on `(0, x_\gamma)` -/

section RatioLipschitz

private noncomputable def ratioFn (σ μ : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)

private lemma ratioFn_pos {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) {v : ℝ → ℝ}
    (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0)) (hv_mono : MonotoneOn v (Set.Ioi 0))
    (hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0) {x : ℝ} (hx : 0 < x) :
    0 < ratioFn σ μ v x := by
  have hnum : 0 < μ * deriv v x :=
    mul_pos hμ (deriv_pos_Ioi_of_c2_conc hv_c2 hv_mono hv_conc2 hx)
  have hden : 0 < -(σ ^ 2 * deriv (deriv v) x) :=
    neg_pos.mpr (mul_neg_of_pos_of_neg (sq_pos_of_pos hσ) (hv_conc2 x hx))
  have heq : ratioFn σ μ v x = (μ * deriv v x) / (-(σ ^ 2 * deriv (deriv v) x)) := by
    simp only [ratioFn]
    ring
  rw [heq]
  exact div_pos hnum hden

private lemma ratioFn_eq_optimalRetentionFeedback {σ μ : ℝ} {v : ℝ → ℝ} {xγ x : ℝ}
    (hx : x < xγ) :
    ratioFn σ μ v x = optimalRetentionFeedback σ μ v xγ x := by
  rw [optimalRetentionFeedback_def, ite_eq_left hx]
  rfl

private lemma monotoneOn_ratioFn_Ioo {σ μ : ℝ} (hμ : 0 < μ) {v : ℝ → ℝ}
    (hv_ratio : AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0)) :
    MonotoneOn (ratioFn σ μ v) (Set.Ioo 0 (maxRetentionThreshold σ μ v)) := by
  intro x hx y hy hxy
  rw [ratioFn_eq_optimalRetentionFeedback hx.2, ratioFn_eq_optimalRetentionFeedback hy.2]
  exact monotoneOn_optimalRetentionFeedback (σ := σ) hμ hv_ratio hx hy hxy

private lemma continuousOn_ratioFn {σ : ℝ} (hσ : 0 < σ) (μ : ℝ) {v : ℝ → ℝ}
    (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0)) (hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0) :
    ContinuousOn (ratioFn σ μ v) (Set.Ioi 0) := by
  intro x hx
  have h1 : HasDerivAt (fun y ↦ -μ * deriv v y) (-μ * deriv (deriv v) x) x :=
    (hasDerivAt_deriv_of_c2_Ioi hv_c2 hx).const_mul (-μ)
  have h2c : ContDiffOn ℝ 0 (deriv (deriv v)) (Set.Ioi 0) := by
    have h1c : ContDiffOn ℝ 1 (deriv v) (Set.Ioi 0) :=
      (hv_c2.derivWithin (uniqueDiffOn_Ioi 0) (by decide)).congr
        fun y hy ↦ (derivWithin_of_isOpen isOpen_Ioi hy).symm
    exact (h1c.derivWithin (uniqueDiffOn_Ioi 0) (by decide)).congr
      fun y hy ↦ (derivWithin_of_isOpen isOpen_Ioi hy).symm
  have h2 : ContinuousAt (fun y ↦ σ ^ 2 * deriv (deriv v) y) x :=
    (continuous_const.continuousOn.mul h2c.continuousOn).continuousAt (isOpen_Ioi.mem_nhds hx)
  have hden : σ ^ 2 * deriv (deriv v) x ≠ 0 :=
    mul_ne_zero (pow_ne_zero 2 hσ.ne') (hv_conc2 x hx).ne
  exact (h1.continuousAt.div h2 hden).continuousWithinAt

private lemma ratioFn_lipschitz_lower_branch {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η ≤ μ) {v : ℝ → ℝ}
    (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0)) (hv_cont : ContinuousOn v (Set.Ici 0))
    (hv_mono : MonotoneOn v (Set.Ioi 0)) (hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0)
    (hnlpds : isNlpdsSolution δ σ μ η γ v (maxRetentionThreshold σ μ v)
      (dividendBarrierThreshold v)) :
    let b := min (maxRetentionThreshold σ μ v) (dividendBarrierThreshold v)
    ∀ x ∈ Set.Ioo 0 b, ∀ y ∈ Set.Ioo 0 b,
      |ratioFn σ μ v x - ratioFn σ μ v y| ≤ (2 * δ / μ + μ / σ ^ 2) * |x - y| := by
  intro b
  have hμ : 0 < μ := hη.trans_le hημ
  let f₁ : ℝ → ℝ := fun x ↦ 2 * (μ - η) / μ + (2 * δ / μ) * (v x / deriv v x)
  have hf₁_eq : ∀ x ∈ Set.Ioo 0 b, ratioFn σ μ v x = f₁ x := by
    intro x hx
    have hx_xγ : x ∈ Set.Ioo 0 (maxRetentionThreshold σ μ v) :=
      ⟨hx.1, hx.2.trans_le (min_le_left _ _)⟩
    have hnot_bγ : ¬ (dividendBarrierThreshold v < x) :=
      not_lt.mpr (hx.2.trans_le (min_le_right _ _)).le
    have hode := hnlpds.2.1 x hx_xγ
    rw [ite_eq_right hnot_bγ, add_zero] at hode
    have hdv_ne : deriv v x ≠ 0 := (deriv_pos_Ioi_of_c2_conc hv_c2 hv_mono hv_conc2 hx.1).ne'
    have hd2_ne : deriv (deriv v) x ≠ 0 := (hv_conc2 x hx.1).ne
    have hσ_ne : σ ≠ 0 := hσ.ne'
    have hμ_ne : μ ≠ 0 := hμ.ne'
    dsimp only [ratioFn, f₁]
    field_simp [hσ_ne, hd2_ne, hμ_ne, hdv_ne] at hode ⊢
    linarith
  have hf₁_deriv : ∀ x ∈ Set.Ioo 0 b,
      HasDerivAt f₁ (2 * δ / μ + μ / σ ^ 2 -
        2 * (μ - η) / (σ ^ 2 * ratioFn σ μ v x)) x := by
    intro x hx
    have hdv_pos := deriv_pos_Ioi_of_c2_conc hv_c2 hv_mono hv_conc2 hx.1
    have hdv_ne : deriv v x ≠ 0 := hdv_pos.ne'
    have hd2_ne : deriv (deriv v) x ≠ 0 := (hv_conc2 x hx.1).ne
    have hσ_ne : σ ≠ 0 := hσ.ne'
    have hμ_ne : μ ≠ 0 := hμ.ne'
    have hq : HasDerivAt (fun y ↦ v y / deriv v y)
        ((deriv v x * deriv v x - v x * deriv (deriv v) x) / (deriv v x) ^ 2) x :=
      (hasDerivAt_of_c2_Ioi hv_c2 hx.1).div (hasDerivAt_deriv_of_c2_Ioi hv_c2 hx.1) hdv_ne
    have hf₁d := (hq.const_mul (2 * δ / μ)).const_add (2 * (μ - η) / μ)
    have hr_eq : ratioFn σ μ v x = f₁ x := hf₁_eq x hx
    have hval : (2 * δ / μ) *
        ((deriv v x * deriv v x - v x * deriv (deriv v) x) / (deriv v x) ^ 2) =
        2 * δ / μ + μ / σ ^ 2 - 2 * (μ - η) / (σ ^ 2 * ratioFn σ μ v x) := by
      have hr0 : ratioFn σ μ v x ≠ 0 :=
        (ratioFn_pos hσ hμ hv_c2 hv_mono hv_conc2 hx.1).ne'
      have hv_eq : v x = (μ * deriv v x * (ratioFn σ μ v x - 2 * (μ - η) / μ)) / (2 * δ) := by
        rw [hr_eq]
        dsimp only [f₁]
        field_simp [hμ_ne, hdv_ne, hδ.ne']
        ring
      have hd2_eq : deriv (deriv v) x = -μ * deriv v x / (σ ^ 2 * ratioFn σ μ v x) := by
        dsimp only [ratioFn]
        field_simp [hσ_ne, hd2_ne, hμ_ne, hdv_ne]
      rw [hv_eq, hd2_eq]
      field_simp [hσ_ne, hμ_ne, hdv_ne, hδ.ne', hr0]
      ring
    rwa [hval] at hf₁d
  have hf₁_bd : ∀ x ∈ Set.Ioo 0 b,
      |2 * δ / μ + μ / σ ^ 2 - 2 * (μ - η) / (σ ^ 2 * ratioFn σ μ v x)| ≤
        2 * δ / μ + μ / σ ^ 2 := by
    intro x hx
    have hdv_pos := deriv_pos_Ioi_of_c2_conc hv_c2 hv_mono hv_conc2 hx.1
    have hv_pos := pos_of_c2_conc hnlpds.1 hv_c2 hv_cont hv_mono hv_conc2 hx.1
    have hr_pos := ratioFn_pos hσ hμ hv_c2 hv_mono hv_conc2 hx.1
    have hr_ge : 2 * (μ - η) / μ ≤ ratioFn σ μ v x := by
      rw [hf₁_eq x hx]
      dsimp only [f₁]
      have hpos_term : 0 ≤ (2 * δ / μ) * (v x / deriv v x) := by positivity
      linarith
    have hsub_nonneg : 0 ≤ 2 * (μ - η) / (σ ^ 2 * ratioFn σ μ v x) := by
      have h1 : 0 ≤ μ - η := sub_nonneg.mpr hημ
      positivity
    have hsub_le : 2 * (μ - η) / (σ ^ 2 * ratioFn σ μ v x) ≤ μ / σ ^ 2 := by
      rcases eq_or_lt_of_le hημ with rfl | hlt
      · simp only [sub_self, mul_zero, zero_div]
        positivity
      · have hpos1 : 0 < 2 * (μ - η) / μ := by positivity
        have hmul : σ ^ 2 * (2 * (μ - η) / μ) ≤ σ ^ 2 * ratioFn σ μ v x :=
          mul_le_mul_of_nonneg_left hr_ge (sq_nonneg σ)
        have hpos_den : 0 < σ ^ 2 * (2 * (μ - η) / μ) := by positivity
        calc 2 * (μ - η) / (σ ^ 2 * ratioFn σ μ v x)
            ≤ 2 * (μ - η) / (σ ^ 2 * (2 * (μ - η) / μ)) :=
              div_le_div_of_nonneg_left (by positivity) hpos_den hmul
          _ = μ / σ ^ 2 := by
              field_simp [hσ.ne', hμ.ne', (sub_pos.mpr hlt).ne']
    have hA : 0 ≤ 2 * δ / μ := by positivity
    have hB : 0 ≤ μ / σ ^ 2 := by positivity
    rw [abs_le]
    constructor <;> linarith
  have hlip : ∀ x ∈ Set.Ioo 0 b, ∀ y ∈ Set.Ioo 0 b,
      ‖f₁ x - f₁ y‖ ≤ (2 * δ / μ + μ / σ ^ 2) * ‖x - y‖ := by
    intro x hx y hy
    refine Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z hz ↦ (hf₁_deriv z hz).differentiableAt)
      (fun z hz ↦ ?_) (convex_Ioo 0 b) hy hx
    rw [Real.norm_eq_abs, (hf₁_deriv z hz).deriv]
    exact hf₁_bd z hz
  intro x hx y hy
  rw [hf₁_eq x hx, hf₁_eq y hy]
  simpa only [Real.norm_eq_abs] using hlip x hx y hy

private lemma ratioFn_lipschitz_upper_branch {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η ≤ μ) (hγ : 0 < γ) {v : ℝ → ℝ}
    (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0)) (hv_cont : ContinuousOn v (Set.Ici 0))
    (hv_mono : MonotoneOn v (Set.Ioi 0)) (hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0)
    (hv_ratio : AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0))
    (hbγ_ne : {x : ℝ | 0 < x ∧ deriv v x < 1}.Nonempty)
    (hnlpds : isNlpdsSolution δ σ μ η γ v (maxRetentionThreshold σ μ v)
      (dividendBarrierThreshold v))
    (hb_lt : dividendBarrierThreshold v < maxRetentionThreshold σ μ v) :
    ∃ L ≥ 0, ∀ x ∈ Set.Ioo (dividendBarrierThreshold v) (maxRetentionThreshold σ μ v),
      ∀ y ∈ Set.Ioo (dividendBarrierThreshold v) (maxRetentionThreshold σ μ v),
        |ratioFn σ μ v x - ratioFn σ μ v y| ≤ L * |x - y| := by
  have hμ : 0 < μ := hη.trans_le hημ
  set xγ := maxRetentionThreshold σ μ v
  set bγ := dividendBarrierThreshold v
  have hbγ_nonneg : 0 ≤ bγ := dividendBarrierThreshold_nonneg hbγ_ne
  have hxγ_pos : 0 < xγ := hbγ_nonneg.trans_lt hb_lt
  have hdv_xγ_pos : 0 < deriv v xγ := deriv_pos_Ioi_of_c2_conc hv_c2 hv_mono hv_conc2 hxγ_pos
  let c₀ : ℝ := bγ - v bγ
  let f₂ : ℝ → ℝ := fun x ↦
    2 * (μ - η) / μ + (2 * (δ + γ) / μ) * (v x / deriv v x) -
      (2 * γ / μ) * ((x - c₀) / deriv v x)
  have hf₂_eq : ∀ x ∈ Set.Ioo bγ xγ, ratioFn σ μ v x = f₂ x := by
    intro x hx
    have hx_pos : 0 < x := hbγ_nonneg.trans_lt hx.1
    have hx_xγ : x ∈ Set.Ioo 0 xγ := ⟨hx_pos, hx.2⟩
    have hode := hnlpds.2.1 x hx_xγ
    rw [ite_eq_left hx.1] at hode
    have hdv_ne : deriv v x ≠ 0 := (deriv_pos_Ioi_of_c2_conc hv_c2 hv_mono hv_conc2 hx_pos).ne'
    have hd2_ne : deriv (deriv v) x ≠ 0 := (hv_conc2 x hx_pos).ne
    have hσ_ne : σ ≠ 0 := hσ.ne'
    have hμ_ne : μ ≠ 0 := hμ.ne'
    dsimp only [ratioFn, f₂, c₀]
    field_simp [hσ_ne, hd2_ne, hμ_ne, hdv_ne] at hode ⊢
    linarith
  have hf₂_deriv : ∀ x ∈ Set.Ioo bγ xγ,
      HasDerivAt f₂ (2 * (δ + γ) / μ - 2 * γ / (μ * deriv v x) +
        μ / σ ^ 2 - 2 * (μ - η) / (σ ^ 2 * ratioFn σ μ v x)) x := by
    intro x hx
    have hx_pos : 0 < x := hbγ_nonneg.trans_lt hx.1
    have hdv_pos := deriv_pos_Ioi_of_c2_conc hv_c2 hv_mono hv_conc2 hx_pos
    have hdv_ne : deriv v x ≠ 0 := hdv_pos.ne'
    have hd2_ne : deriv (deriv v) x ≠ 0 := (hv_conc2 x hx_pos).ne
    have hσ_ne : σ ≠ 0 := hσ.ne'
    have hμ_ne : μ ≠ 0 := hμ.ne'
    have hq₁ : HasDerivAt (fun y ↦ v y / deriv v y)
        ((deriv v x * deriv v x - v x * deriv (deriv v) x) / (deriv v x) ^ 2) x :=
      (hasDerivAt_of_c2_Ioi hv_c2 hx_pos).div (hasDerivAt_deriv_of_c2_Ioi hv_c2 hx_pos) hdv_ne
    have hsub : HasDerivAt (fun y ↦ y - c₀) 1 x := by
      simpa using (hasDerivAt_id x).sub_const c₀
    have hq₂ : HasDerivAt (fun y ↦ (y - c₀) / deriv v y)
        ((1 * deriv v x - (x - c₀) * deriv (deriv v) x) / (deriv v x) ^ 2) x :=
      hsub.div (hasDerivAt_deriv_of_c2_Ioi hv_c2 hx_pos) hdv_ne
    have hf₂d := ((hq₁.const_mul (2 * (δ + γ) / μ)).const_add (2 * (μ - η) / μ)).sub
      (hq₂.const_mul (2 * γ / μ))
    have hr_eq : ratioFn σ μ v x = f₂ x := hf₂_eq x hx
    have hr0 : ratioFn σ μ v x ≠ 0 := (ratioFn_pos hσ hμ hv_c2 hv_mono hv_conc2 hx_pos).ne'
    have hlin : (δ + γ) * v x - γ * (x - c₀) =
        (μ * deriv v x * ratioFn σ μ v x) / 2 - (μ - η) * deriv v x := by
      rw [hr_eq]
      dsimp only [f₂]
      field_simp [hμ_ne, hdv_ne]
      ring
    have hval : (2 * (δ + γ) / μ) *
          ((deriv v x * deriv v x - v x * deriv (deriv v) x) / (deriv v x) ^ 2) -
        (2 * γ / μ) *
          ((1 * deriv v x - (x - c₀) * deriv (deriv v) x) / (deriv v x) ^ 2) =
        2 * (δ + γ) / μ - 2 * γ / (μ * deriv v x) + μ / σ ^ 2 -
          2 * (μ - η) / (σ ^ 2 * ratioFn σ μ v x) := by
      have hcomb : (2 * (δ + γ) / μ) *
            ((deriv v x * deriv v x - v x * deriv (deriv v) x) / (deriv v x) ^ 2) -
          (2 * γ / μ) *
            ((1 * deriv v x - (x - c₀) * deriv (deriv v) x) / (deriv v x) ^ 2) =
          2 * (δ + γ) / μ - 2 * γ / (μ * deriv v x) -
            (2 / μ) * (deriv (deriv v) x / (deriv v x) ^ 2) *
              ((δ + γ) * v x - γ * (x - c₀)) := by
        field_simp [hμ_ne, hdv_ne]
        ring
      have hd2_eq : deriv (deriv v) x = -μ * deriv v x / (σ ^ 2 * ratioFn σ μ v x) := by
        dsimp only [ratioFn]
        field_simp [hσ_ne, hd2_ne, hμ_ne, hdv_ne]
      rw [hcomb, hlin, hd2_eq]
      field_simp [hσ_ne, hμ_ne, hdv_ne, hr0]
      ring
    rwa [hval] at hf₂d
  have hrmin_ex : ∃ rmin > 0, η < μ → ∀ x ∈ Set.Ioo bγ xγ, rmin ≤ ratioFn σ μ v x := by
    rcases eq_or_lt_of_le hημ with rfl | hlt
    · exact ⟨1, zero_lt_one, fun hlt ↦ absurd hlt (lt_irrefl _)⟩
    · have hμη_pos : 0 < μ - η := sub_pos.mpr hlt
      rcases eq_or_lt_of_le hbγ_nonneg with hb0 | hb_pos
      · refine ⟨(μ - η) / μ, by positivity, fun _ x hx ↦ ?_⟩
        have hx' : x ∈ Set.Ioo 0 xγ := ⟨by rw [hb0]; exact hx.1, hx.2⟩
        let x₀ : ℝ := min (xγ / 2) ((μ - η) * deriv v xγ / (4 * γ))
        have hx₀_pos : 0 < x₀ := lt_min (by positivity) (by positivity)
        have hx₀_lt : x₀ < xγ := (min_le_left _ _).trans_lt (half_lt_self hxγ_pos)
        have hsmall : ∀ z ∈ Set.Ioo 0 xγ, z ≤ x₀ → (μ - η) / μ ≤ ratioFn σ μ v z := by
          intro z hz hzx₀
          have hz_bγ : z ∈ Set.Ioo bγ xγ := ⟨by rw [← hb0]; exact hz.1, hz.2⟩
          have hdv_gt : deriv v xγ < deriv v z :=
            strictAntiOn_deriv_Ioi' hv_c2 hv_conc2 hz.1 hxγ_pos hz.2
          have hdv_z : 0 < deriv v z := hdv_xγ_pos.trans hdv_gt
          have hv_pos := pos_of_c2_conc hnlpds.1 hv_c2 hv_cont hv_mono hv_conc2 hz.1
          have hc₀_eq : c₀ = 0 := by simp [c₀, ← hb0, hnlpds.1]
          rw [hf₂_eq z hz_bγ]
          dsimp only [f₂]
          rw [hc₀_eq, sub_zero]
          have h1 : 0 ≤ (2 * (δ + γ) / μ) * (v z / deriv v z) := by positivity
          have h2 : (2 * γ / μ) * (z / deriv v z) ≤ (μ - η) / (2 * μ) := by
            have hz_le : z ≤ (μ - η) * deriv v xγ / (4 * γ) := hzx₀.trans (min_le_right _ _)
            have hdiv_le : z / deriv v z ≤ z / deriv v xγ :=
              div_le_div_of_nonneg_left hz.1.le hdv_xγ_pos hdv_gt.le
            have h2γμ : 0 ≤ 2 * γ / μ := by positivity
            have hmul_le : (2 * γ / μ) * (z / deriv v z) ≤
                (2 * γ / μ) * (((μ - η) * deriv v xγ / (4 * γ)) / deriv v xγ) :=
              mul_le_mul_of_nonneg_left
                (hdiv_le.trans (div_le_div_of_nonneg_right hz_le hdv_xγ_pos.le)) h2γμ
            have hsimp : (2 * γ / μ) * (((μ - η) * deriv v xγ / (4 * γ)) / deriv v xγ) =
                (μ - η) / (2 * μ) := by
              field_simp [hμ.ne', hγ.ne', hdv_xγ_pos.ne']
              ring
            linarith
          have h32 : (μ - η) / μ ≤ 2 * (μ - η) / μ - (μ - η) / (2 * μ) := by
            have heq : 2 * (μ - η) / μ - (μ - η) / (2 * μ) = 3 * (μ - η) / (2 * μ) := by
              field_simp [hμ.ne']; ring
            rw [heq, div_le_div_iff₀ hμ (by positivity)]
            nlinarith [sub_nonneg.mpr hlt.le]
          linarith
        rcases le_total x x₀ with hle | hge
        · exact hsmall x hx' hle
        · exact (hsmall x₀ ⟨hx₀_pos, hx₀_lt⟩ le_rfl).trans
            (monotoneOn_ratioFn_Ioo hμ hv_ratio ⟨hx₀_pos, hx₀_lt⟩ hx' hge)
      · refine ⟨ratioFn σ μ v bγ, ratioFn_pos hσ hμ hv_c2 hv_mono hv_conc2 hb_pos,
          fun _ x hx ↦ ?_⟩
        exact monotoneOn_ratioFn_Ioo hμ hv_ratio ⟨hb_pos, hb_lt⟩
          ⟨hb_pos.trans hx.1, hx.2⟩ hx.1.le
  obtain ⟨rmin, hrmin_pos, hrmin_le⟩ := hrmin_ex
  let L₂ : ℝ :=
    2 * (δ + γ) / μ + 2 * γ / (μ * deriv v xγ) + μ / σ ^ 2 +
      2 * (μ - η) / (σ ^ 2 * rmin)
  have hL₂_nn : 0 ≤ L₂ := by
    have h1 : 0 ≤ μ - η := sub_nonneg.mpr hημ
    positivity
  have hf₂_bd : ∀ x ∈ Set.Ioo bγ xγ,
      |2 * (δ + γ) / μ - 2 * γ / (μ * deriv v x) + μ / σ ^ 2 -
        2 * (μ - η) / (σ ^ 2 * ratioFn σ μ v x)| ≤ L₂ := by
    intro x hx
    have hx_pos : 0 < x := hbγ_nonneg.trans_lt hx.1
    have hdv_gt : deriv v xγ < deriv v x :=
      strictAntiOn_deriv_Ioi' hv_c2 hv_conc2 hx_pos hxγ_pos hx.2
    have hdv_x : 0 < deriv v x := hdv_xγ_pos.trans hdv_gt
    have hterm2 : |2 * γ / (μ * deriv v x)| ≤ 2 * γ / (μ * deriv v xγ) := by
      rw [abs_of_pos (by positivity)]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity)
        (mul_le_mul_of_nonneg_left hdv_gt.le hμ.le)
    have hterm4 : |2 * (μ - η) / (σ ^ 2 * ratioFn σ μ v x)| ≤
        2 * (μ - η) / (σ ^ 2 * rmin) := by
      rcases eq_or_lt_of_le hημ with rfl | hlt
      · simp only [sub_self, mul_zero, zero_div, abs_zero]
        positivity
      · have hμη_pos : 0 < μ - η := sub_pos.mpr hlt
        have hr_pos := ratioFn_pos hσ hμ hv_c2 hv_mono hv_conc2 hx_pos
        rw [abs_of_pos (div_pos (mul_pos two_pos hμη_pos) (mul_pos (sq_pos_of_pos hσ) hr_pos))]
        exact div_le_div_of_nonneg_left (mul_nonneg two_pos.le hμη_pos.le)
          (mul_pos (sq_pos_of_pos hσ) hrmin_pos)
          (mul_le_mul_of_nonneg_left (hrmin_le hlt x hx) (sq_nonneg σ))
    have hterm1 : |2 * (δ + γ) / μ| = 2 * (δ + γ) / μ := abs_of_pos (by positivity)
    have hterm3 : |μ / σ ^ 2| = μ / σ ^ 2 := abs_of_pos (by positivity)
    calc |2 * (δ + γ) / μ - 2 * γ / (μ * deriv v x) + μ / σ ^ 2 -
            2 * (μ - η) / (σ ^ 2 * ratioFn σ μ v x)|
        ≤ |2 * (δ + γ) / μ - 2 * γ / (μ * deriv v x) + μ / σ ^ 2| +
            |2 * (μ - η) / (σ ^ 2 * ratioFn σ μ v x)| := abs_sub _ _
      _ ≤ |2 * (δ + γ) / μ - 2 * γ / (μ * deriv v x)| + |μ / σ ^ 2| +
            |2 * (μ - η) / (σ ^ 2 * ratioFn σ μ v x)| := by
          linarith [abs_add_le (2 * (δ + γ) / μ - 2 * γ / (μ * deriv v x)) (μ / σ ^ 2)]
      _ ≤ |2 * (δ + γ) / μ| + |2 * γ / (μ * deriv v x)| + |μ / σ ^ 2| +
            |2 * (μ - η) / (σ ^ 2 * ratioFn σ μ v x)| := by
          linarith [abs_sub (2 * (δ + γ) / μ) (2 * γ / (μ * deriv v x))]
      _ ≤ L₂ := by
          rw [hterm1, hterm3]
          dsimp only [L₂]
          linarith
  have hlip : ∀ x ∈ Set.Ioo bγ xγ, ∀ y ∈ Set.Ioo bγ xγ,
      ‖f₂ x - f₂ y‖ ≤ L₂ * ‖x - y‖ := by
    intro x hx y hy
    refine Convex.norm_image_sub_le_of_norm_deriv_le
      (fun z hz ↦ (hf₂_deriv z hz).differentiableAt)
      (fun z hz ↦ ?_) (convex_Ioo bγ xγ) hy hx
    rw [Real.norm_eq_abs, (hf₂_deriv z hz).deriv]
    exact hf₂_bd z hz
  refine ⟨L₂, hL₂_nn, fun x hx y hy ↦ ?_⟩
  rw [hf₂_eq x hx, hf₂_eq y hy]
  simpa only [Real.norm_eq_abs] using hlip x hx y hy

private lemma ratioFn_lipschitz_Ioo {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η ≤ μ) (hγ : 0 < γ) {v : ℝ → ℝ}
    (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0)) (hv_cont : ContinuousOn v (Set.Ici 0))
    (hv_mono : MonotoneOn v (Set.Ioi 0)) (hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0)
    (hv_ratio : AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0))
    (hbγ_ne : {x : ℝ | 0 < x ∧ deriv v x < 1}.Nonempty)
    (hnlpds : isNlpdsSolution δ σ μ η γ v (maxRetentionThreshold σ μ v)
      (dividendBarrierThreshold v))
    (_hxγ_pos : 0 < maxRetentionThreshold σ μ v) :
    ∃ L ≥ 0, ∀ x ∈ Set.Ioo 0 (maxRetentionThreshold σ μ v),
      ∀ y ∈ Set.Ioo 0 (maxRetentionThreshold σ μ v),
        |ratioFn σ μ v x - ratioFn σ μ v y| ≤ L * |x - y| := by
  have hμ : 0 < μ := hη.trans_le hημ
  set xγ := maxRetentionThreshold σ μ v
  set bγ := dividendBarrierThreshold v
  let L₁ : ℝ := 2 * δ / μ + μ / σ ^ 2
  have hL₁_nn : 0 ≤ L₁ := by positivity
  have hlow := ratioFn_lipschitz_lower_branch hδ hσ hη hημ hv_c2 hv_cont hv_mono hv_conc2 hnlpds
  rcases le_or_gt xγ bγ with hxb | hbx
  · refine ⟨L₁, hL₁_nn, fun x hx y hy ↦ ?_⟩
    have hmin : min xγ bγ = xγ := min_eq_left hxb
    exact hlow x (hmin ▸ hx) y (hmin ▸ hy)
  · obtain ⟨L₂, hL₂_nn, hup⟩ := ratioFn_lipschitz_upper_branch hδ hσ hη hημ hγ hv_c2 hv_cont
      hv_mono hv_conc2 hv_ratio hbγ_ne hnlpds hbx
    have hbγ_nonneg : 0 ≤ bγ := dividendBarrierThreshold_nonneg hbγ_ne
    rcases eq_or_lt_of_le hbγ_nonneg with hb0 | hb_pos
    · refine ⟨L₂, hL₂_nn, fun x hx y hy ↦ ?_⟩
      have hx' : x ∈ Set.Ioo bγ xγ := ⟨by change bγ < x; rw [← hb0]; exact hx.1, hx.2⟩
      have hy' : y ∈ Set.Ioo bγ xγ := ⟨by change bγ < y; rw [← hb0]; exact hy.1, hy.2⟩
      exact hup x hx' y hy'
    · let L : ℝ := max L₁ L₂
      have hL_nn : 0 ≤ L := le_max_of_le_left hL₁_nn
      have hcont_bγ : ContinuousAt (ratioFn σ μ v) bγ :=
        (continuousOn_ratioFn hσ μ hv_c2 hv_conc2).continuousAt (isOpen_Ioi.mem_nhds hb_pos)
      have hleft_bγ : ∀ x ∈ Set.Ioo 0 bγ,
          |ratioFn σ μ v x - ratioFn σ μ v bγ| ≤ L * (bγ - x) := by
        intro x hx
        let yn : ℕ → ℝ := fun n ↦ bγ - (bγ - x) * (1 / (((n + 1 : ℕ) : ℝ) + 1))
        have hyn_tendsto : Tendsto yn atTop (𝓝 bγ) := by
          have h0 : Tendsto (fun n : ℕ ↦ (bγ - x) * (1 / (((n + 1 : ℕ) : ℝ) + 1)))
              atTop (𝓝 0) := by
            simpa only [mul_zero] using
              (tendsto_const_nhds (x := bγ - x)).mul ((tendsto_add_atTop_iff_nat 1).mpr
                (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
          simpa only [yn, sub_zero] using tendsto_const_nhds.sub h0
        have hyn_mem : ∀ n : ℕ, yn n ∈ Set.Ioo 0 bγ := by
          intro n
          have hn2 : (1 : ℝ) < (((n + 1 : ℕ) : ℝ) + 1) := by
            push_cast
            linarith
          have hdiv_lt : (bγ - x) * (1 / (((n + 1 : ℕ) : ℝ) + 1)) < bγ - x := by
            rw [mul_one_div]
            exact div_lt_self (sub_pos.mpr hx.2) hn2
          have hdiv_pos : 0 < (bγ - x) * (1 / (((n + 1 : ℕ) : ℝ) + 1)) := by
            have h1 : 0 < bγ - x := sub_pos.mpr hx.2
            positivity
          exact ⟨by linarith [hx.1], by linarith⟩
        have hbd_n : ∀ n : ℕ,
            |ratioFn σ μ v x - ratioFn σ μ v (yn n)| ≤ L * (yn n - x) := by
          intro n
          have hmin : min xγ bγ = bγ := min_eq_right hbx.le
          have h1 := hlow x (hmin ▸ hx) (yn n) (hmin ▸ hyn_mem n)
          have hx_lt_yn : x < yn n := by
            have hn2 : (1 : ℝ) < (((n + 1 : ℕ) : ℝ) + 1) := by
              push_cast
              linarith
            have hdiv_lt : (bγ - x) * (1 / (((n + 1 : ℕ) : ℝ) + 1)) < bγ - x := by
              rw [mul_one_div]
              exact div_lt_self (sub_pos.mpr hx.2) hn2
            dsimp only [yn]
            linarith
          rw [abs_of_neg (sub_neg.mpr hx_lt_yn), neg_sub] at h1
          exact h1.trans
            (mul_le_mul_of_nonneg_right (le_max_left L₁ L₂) (sub_nonneg.mpr hx_lt_yn.le))
        have hlim_lhs : Tendsto (fun n ↦ |ratioFn σ μ v x - ratioFn σ μ v (yn n)|) atTop
            (𝓝 |ratioFn σ μ v x - ratioFn σ μ v bγ|) :=
          (continuous_abs.continuousAt.tendsto.comp
            (tendsto_const_nhds.sub (hcont_bγ.tendsto.comp hyn_tendsto)))
        have hlim_rhs : Tendsto (fun n ↦ L * (yn n - x)) atTop (𝓝 (L * (bγ - x))) :=
          tendsto_const_nhds.mul (hyn_tendsto.sub tendsto_const_nhds)
        exact le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs hbd_n
      have hright_bγ : ∀ y ∈ Set.Ioo bγ xγ,
          |ratioFn σ μ v bγ - ratioFn σ μ v y| ≤ L * (y - bγ) := by
        intro y hy
        let xn : ℕ → ℝ := fun n ↦ bγ + (y - bγ) * (1 / (((n + 1 : ℕ) : ℝ) + 1))
        have hxn_tendsto : Tendsto xn atTop (𝓝 bγ) := by
          have h0 : Tendsto (fun n : ℕ ↦ (y - bγ) * (1 / (((n + 1 : ℕ) : ℝ) + 1)))
              atTop (𝓝 0) := by
            simpa only [mul_zero] using
              (tendsto_const_nhds (x := y - bγ)).mul ((tendsto_add_atTop_iff_nat 1).mpr
                (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
          simpa only [xn, add_zero] using tendsto_const_nhds.add h0
        have hxn_mem : ∀ n : ℕ, xn n ∈ Set.Ioo bγ xγ := by
          intro n
          have hn2 : (1 : ℝ) < (((n + 1 : ℕ) : ℝ) + 1) := by
            push_cast
            linarith
          have hdiv_lt : (y - bγ) * (1 / (((n + 1 : ℕ) : ℝ) + 1)) < y - bγ := by
            rw [mul_one_div]
            exact div_lt_self (sub_pos.mpr hy.1) hn2
          have hdiv_pos : 0 < (y - bγ) * (1 / (((n + 1 : ℕ) : ℝ) + 1)) := by
            have h1 : 0 < y - bγ := sub_pos.mpr hy.1
            positivity
          exact ⟨by linarith, by linarith [hy.2]⟩
        have hbd_n : ∀ n : ℕ,
            |ratioFn σ μ v (xn n) - ratioFn σ μ v y| ≤ L * (y - xn n) := by
          intro n
          have h1 := hup (xn n) (hxn_mem n) y hy
          have hxn_lt_y : xn n < y := by
            have hn2 : (1 : ℝ) < (((n + 1 : ℕ) : ℝ) + 1) := by
              push_cast
              linarith
            have hdiv_lt : (y - bγ) * (1 / (((n + 1 : ℕ) : ℝ) + 1)) < y - bγ := by
              rw [mul_one_div]
              exact div_lt_self (sub_pos.mpr hy.1) hn2
            dsimp only [xn]
            linarith
          rw [abs_of_neg (sub_neg.mpr hxn_lt_y), neg_sub] at h1
          exact h1.trans
            (mul_le_mul_of_nonneg_right (le_max_right L₁ L₂) (sub_nonneg.mpr hxn_lt_y.le))
        have hlim_lhs : Tendsto (fun n ↦ |ratioFn σ μ v (xn n) - ratioFn σ μ v y|) atTop
            (𝓝 |ratioFn σ μ v bγ - ratioFn σ μ v y|) :=
          continuous_abs.continuousAt.tendsto.comp
            ((hcont_bγ.tendsto.comp hxn_tendsto).sub tendsto_const_nhds)
        have hlim_rhs : Tendsto (fun n ↦ L * (y - xn n)) atTop (𝓝 (L * (y - bγ))) :=
          tendsto_const_nhds.mul (tendsto_const_nhds.sub hxn_tendsto)
        exact le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs hbd_n
      have hordered : ∀ x ∈ Set.Ioo 0 xγ, ∀ y ∈ Set.Ioo 0 xγ, x ≤ y →
          |ratioFn σ μ v x - ratioFn σ μ v y| ≤ L * (y - x) := by
        intro x hx y hy hxy
        rcases lt_trichotomy x bγ with hxb' | rfl | hbx'
        · rcases lt_trichotomy y bγ with hyb' | rfl | hby'
          · have hmin : min xγ bγ = bγ := min_eq_right hbx.le
            have h1 := hlow x (hmin ▸ ⟨hx.1, hxb'⟩) y (hmin ▸ ⟨hy.1, hyb'⟩)
            rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] at h1
            exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left L₁ L₂) (sub_nonneg.mpr hxy))
          · exact hleft_bγ x ⟨hx.1, hxb'⟩
          · calc |ratioFn σ μ v x - ratioFn σ μ v y|
                ≤ |ratioFn σ μ v x - ratioFn σ μ v bγ| +
                    |ratioFn σ μ v bγ - ratioFn σ μ v y| := abs_sub_le _ _ _
              _ ≤ L * (bγ - x) + L * (y - bγ) :=
                  add_le_add (hleft_bγ x ⟨hx.1, hxb'⟩) (hright_bγ y ⟨hby', hy.2⟩)
              _ = L * (y - x) := by ring
        · rcases eq_or_lt_of_le hxy with rfl | hby'
          · simp
          · exact hright_bγ y ⟨hby', hy.2⟩
        · have h1 := hup x ⟨hbx', hx.2⟩ y ⟨hbx'.trans_le hxy, hy.2⟩
          rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] at h1
          exact h1.trans (mul_le_mul_of_nonneg_right (le_max_right L₁ L₂) (sub_nonneg.mpr hxy))
      refine ⟨L, hL_nn, fun x hx y hy ↦ ?_⟩
      rcases le_total x y with hxy | hyx
      · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
        exact hordered x hx y hy hxy
      · rw [abs_sub_comm (ratioFn σ μ v x) (ratioFn σ μ v y), abs_sub_comm x y,
          abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub]
        exact hordered y hy x hx hyx

end RatioLipschitz

/-! ### 3. Global Monotonicity, Lipschitz Continuity, and Extension to `\mathbb{R}` -/

section GlobalExtension

/-- The candidate optimal retention feedback policy `u^*(x)` is globally monotone increasing on
`(0, \infty)`. -/
theorem monotoneOn_optimalRetentionFeedback_Ioi {σ μ : ℝ} (hμ : 0 < μ) {v : ℝ → ℝ}
    (hv_ratio : AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0)) :
    MonotoneOn (optimalRetentionFeedback σ μ v (maxRetentionThreshold σ μ v)) (Set.Ioi 0) := by
  set xγ := maxRetentionThreshold σ μ v
  intro x hx y hy hxy
  by_cases hx_lt : x < xγ
  · by_cases hy_lt : y < xγ
    · exact monotoneOn_optimalRetentionFeedback hμ hv_ratio ⟨hx, hx_lt⟩ ⟨hy, hy_lt⟩ hxy
    · have hlt : optimalRetentionFeedback σ μ v (maxRetentionThreshold σ μ v) x < 1 :=
        optimalRetentionFeedback_lt_one_of_lt ⟨hx, hx_lt⟩
      change optimalRetentionFeedback σ μ v (maxRetentionThreshold σ μ v) x ≤
        optimalRetentionFeedback σ μ v (maxRetentionThreshold σ μ v) y
      have hy_not_lt : ¬ (y < maxRetentionThreshold σ μ v) := hy_lt
      rw [optimalRetentionFeedback_def σ μ v _ y, ite_eq_right hy_not_lt]
      exact hlt.le
  · rw [optimalRetentionFeedback_def, ite_eq_right hx_lt, optimalRetentionFeedback_def,
      ite_eq_right (fun hy_lt ↦ hx_lt (hxy.trans_lt hy_lt))]

/-- On `(0, \infty)`, the candidate optimal retention feedback policy `u^*(x)` is globally
Lipschitz continuous. -/
theorem lipschitzOnWith_optimalRetentionFeedback {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η ≤ μ) (hγ : 0 < γ) {v : ℝ → ℝ}
    (hv_hjb : isHjbSolution δ σ μ η γ v)
    (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0)) (hv_cont : ContinuousOn v (Set.Ici 0))
    (hv_mono : MonotoneOn v (Set.Ioi 0)) (hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0)
    (hv_ratio : AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0))
    (hxγ_ne : {x : ℝ | 0 < x ∧ 1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)}.Nonempty)
    (hbγ_ne : {x : ℝ | 0 < x ∧ deriv v x < 1}.Nonempty) :
    ∃ K : ℝ≥0, LipschitzOnWith K
      (optimalRetentionFeedback σ μ v (maxRetentionThreshold σ μ v)) (Set.Ioi 0) := by
  have hμ : 0 < μ := hη.trans_le hημ
  set xγ := maxRetentionThreshold σ μ v
  set uStar : ℝ → ℝ := optimalRetentionFeedback σ μ v xγ
  have hnlpds := (p1 hσ hη hημ hγ hv_c2 hv_cont hv_mono hv_conc2 hv_ratio hxγ_ne hbγ_ne).mp hv_hjb
  have hxγ_nonneg : 0 ≤ xγ := maxRetentionThreshold_nonneg hxγ_ne
  rcases eq_or_lt_of_le hxγ_nonneg with hxγ0 | hxγ_pos
  · refine ⟨0, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    have hu_eq : ∀ z ∈ Set.Ioi 0, uStar z = 1 := fun z hz ↦ by
      dsimp only [uStar]
      rw [optimalRetentionFeedback_def, ite_eq_right (not_lt.mpr (hxγ0 ▸ hz.le))]
    rw [hu_eq x hx, hu_eq y hy, dist_self]
    simp
  · obtain ⟨L, hL_nn, hL_Ioo⟩ := ratioFn_lipschitz_Ioo hδ hσ hη hημ hγ hv_c2 hv_cont
      hv_mono hv_conc2 hv_ratio hbγ_ne hnlpds hxγ_pos
    have hu_Ioo : ∀ x ∈ Set.Ioo 0 xγ, ∀ y ∈ Set.Ioo 0 xγ,
        |uStar x - uStar y| ≤ L * |x - y| := by
      intro x hx y hy
      dsimp only [uStar]
      rw [← ratioFn_eq_optimalRetentionFeedback hx.2, ← ratioFn_eq_optimalRetentionFeedback hy.2]
      exact hL_Ioo x hx y hy
    have hcont_xγ : ContinuousAt uStar xγ :=
      (continuousOn_optimalRetentionFeedback hσ hμ hv_c2 hv_conc2 hv_ratio
        hxγ_ne).continuousAt (isOpen_Ioi.mem_nhds hxγ_pos)
    have hu_xγ : uStar xγ = 1 := by
      dsimp only [uStar]
      rw [optimalRetentionFeedback_def, ite_eq_right (lt_irrefl xγ)]
    have hleft_xγ : ∀ x ∈ Set.Ioo 0 xγ, |uStar x - 1| ≤ L * (xγ - x) := by
      intro x hx
      let yn : ℕ → ℝ := fun n ↦ xγ - (xγ - x) * (1 / (((n + 1 : ℕ) : ℝ) + 1))
      have hyn_tendsto : Tendsto yn atTop (𝓝 xγ) := by
        have h0 : Tendsto (fun n : ℕ ↦ (xγ - x) * (1 / (((n + 1 : ℕ) : ℝ) + 1)))
            atTop (𝓝 0) := by
          simpa only [mul_zero] using
            (tendsto_const_nhds (x := xγ - x)).mul ((tendsto_add_atTop_iff_nat 1).mpr
              (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)))
        simpa only [yn, sub_zero] using tendsto_const_nhds.sub h0
      have hyn_mem : ∀ n : ℕ, yn n ∈ Set.Ioo 0 xγ := by
        intro n
        have hn2 : (1 : ℝ) < (((n + 1 : ℕ) : ℝ) + 1) := by
          push_cast
          linarith
        have hdiv_lt : (xγ - x) * (1 / (((n + 1 : ℕ) : ℝ) + 1)) < xγ - x := by
          rw [mul_one_div]
          exact div_lt_self (sub_pos.mpr hx.2) hn2
        have hdiv_pos : 0 < (xγ - x) * (1 / (((n + 1 : ℕ) : ℝ) + 1)) := by
          have h1 : 0 < xγ - x := sub_pos.mpr hx.2
          positivity
        exact ⟨by linarith [hx.1], by linarith⟩
      have hbd_n : ∀ n : ℕ, |uStar x - uStar (yn n)| ≤ L * (yn n - x) := by
        intro n
        have h1 := hu_Ioo x hx (yn n) (hyn_mem n)
        have hx_lt_yn : x < yn n := by
          have hn2 : (1 : ℝ) < (((n + 1 : ℕ) : ℝ) + 1) := by
            push_cast
            linarith
          have hdiv_lt : (xγ - x) * (1 / (((n + 1 : ℕ) : ℝ) + 1)) < xγ - x := by
            rw [mul_one_div]
            exact div_lt_self (sub_pos.mpr hx.2) hn2
          dsimp only [yn]
          linarith
        rw [abs_of_neg (sub_neg.mpr hx_lt_yn), neg_sub] at h1
        exact h1
      have hlim_lhs : Tendsto (fun n ↦ |uStar x - uStar (yn n)|) atTop
          (𝓝 |uStar x - uStar xγ|) :=
        continuous_abs.continuousAt.tendsto.comp
          (tendsto_const_nhds.sub (hcont_xγ.tendsto.comp hyn_tendsto))
      have hlim_rhs : Tendsto (fun n ↦ L * (yn n - x)) atTop (𝓝 (L * (xγ - x))) :=
        tendsto_const_nhds.mul (hyn_tendsto.sub tendsto_const_nhds)
      rw [← hu_xγ]
      exact le_of_tendsto_of_tendsto' hlim_lhs hlim_rhs hbd_n
    have hordered : ∀ x ∈ Set.Ioi 0, ∀ y ∈ Set.Ioi 0, x ≤ y →
        |uStar x - uStar y| ≤ L * (y - x) := by
      intro x hx y hy hxy
      by_cases hx_lt : x < xγ
      · by_cases hy_lt : y < xγ
        · have h1 := hu_Ioo x ⟨hx, hx_lt⟩ y ⟨hy, hy_lt⟩
          rwa [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub] at h1
        · have hy_eq : uStar y = 1 := by
            dsimp only [uStar]
            rw [optimalRetentionFeedback_def, ite_eq_right hy_lt]
          rw [hy_eq]
          have hxγ_le : xγ ≤ y := not_lt.mp hy_lt
          exact (hleft_xγ x ⟨hx, hx_lt⟩).trans
            (mul_le_mul_of_nonneg_left (by linarith) hL_nn)
      · have hx_eq : uStar x = 1 := by
          dsimp only [uStar]
          rw [optimalRetentionFeedback_def, ite_eq_right hx_lt]
        have hy_eq : uStar y = 1 := by
          dsimp only [uStar]
          rw [optimalRetentionFeedback_def, ite_eq_right (fun hy_lt ↦ hx_lt (hxy.trans_lt hy_lt))]
        rw [hx_eq, hy_eq, sub_self, abs_zero]
        exact mul_nonneg hL_nn (sub_nonneg.mpr hxy)
    refine ⟨⟨L, hL_nn⟩, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
    rw [Real.dist_eq, Real.dist_eq]
    rcases le_total x y with hxy | hyx
    · rw [abs_of_nonpos (sub_nonpos.mpr hxy), neg_sub]
      exact hordered x hx y hy hxy
    · rw [abs_sub_comm (uStar x) (uStar y), abs_sub_comm x y,
        abs_of_nonpos (sub_nonpos.mpr hyx), neg_sub]
      exact hordered y hy x hx hyx

/-- Global continuous monotone extension of `optimalRetentionFeedback` to `\mathbb{R}`, matching
`optimalRetentionFeedback \sigma \mu v x_\gamma x` for all `x > 0` and taking its right limit
at `0` for `x \le 0`. -/
def extendedOptimalRetention (σ μ : ℝ) (v : ℝ → ℝ) (x : ℝ) : ℝ :=
  if 0 < x then optimalRetentionFeedback σ μ v (maxRetentionThreshold σ μ v) x
  else sInf ((optimalRetentionFeedback σ μ v (maxRetentionThreshold σ μ v)) '' Set.Ioi 0)

/-- Definitional unfolding lemma for `extendedOptimalRetention`. -/
theorem extendedOptimalRetention_def (σ μ : ℝ) (v : ℝ → ℝ) (x : ℝ) :
    extendedOptimalRetention σ μ v x =
      if 0 < x then optimalRetentionFeedback σ μ v (maxRetentionThreshold σ μ v) x
      else sInf ((optimalRetentionFeedback σ μ v (maxRetentionThreshold σ μ v)) '' Set.Ioi 0) := rfl

/-- On `(0, \infty)`, `extendedOptimalRetention` agrees identically with
`optimalRetentionFeedback`. -/
@[simp, grind =]
theorem extendedOptimalRetention_eq_of_pos (σ μ : ℝ) (v : ℝ → ℝ) {x : ℝ} (hx : 0 < x) :
    extendedOptimalRetention σ μ v x =
      optimalRetentionFeedback σ μ v (maxRetentionThreshold σ μ v) x :=
  ite_eq_left hx

/-- Globally on `\mathbb{R}`, `extendedOptimalRetention` takes values in `[0, 1]`. -/
theorem extendedOptimalRetention_mem_Icc {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) {v : ℝ → ℝ}
    (hv_mono : MonotoneOn v (Set.Ioi 0)) (hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0)
    (x : ℝ) :
    extendedOptimalRetention σ μ v x ∈ Set.Icc (0 : ℝ) 1 := by
  set uStar : ℝ → ℝ := optimalRetentionFeedback σ μ v (maxRetentionThreshold σ μ v)
  by_cases hx : 0 < x
  · rw [extendedOptimalRetention_eq_of_pos σ μ v hx]
    exact optimalRetentionFeedback_mem_Icc hσ hμ hv_mono hv_conc2 hx
  · rw [extendedOptimalRetention_def, ite_eq_right hx]
    have hne : (uStar '' Set.Ioi 0).Nonempty := ⟨uStar 1, 1, zero_lt_one, rfl⟩
    have hbdd : BddBelow (uStar '' Set.Ioi 0) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨y, hy, rfl⟩
      exact optimalRetentionFeedback_nonneg hσ hμ hv_mono hv_conc2 hy
    refine ⟨le_csInf hne ?_, csInf_le hbdd ⟨1, zero_lt_one, rfl⟩ |>.trans ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact optimalRetentionFeedback_nonneg hσ hμ hv_mono hv_conc2 hy
    · exact (optimalRetentionFeedback_mem_Icc hσ hμ hv_mono hv_conc2 zero_lt_one).2

/-- `extendedOptimalRetention` is globally monotone increasing on `\mathbb{R}`. -/
theorem monotone_extendedOptimalRetention {σ μ : ℝ} (hσ : 0 < σ) (hμ : 0 < μ) {v : ℝ → ℝ}
    (hv_mono : MonotoneOn v (Set.Ioi 0)) (hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0)
    (hv_ratio : AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0)) :
    Monotone (extendedOptimalRetention σ μ v) := by
  set uStar : ℝ → ℝ := optimalRetentionFeedback σ μ v (maxRetentionThreshold σ μ v)
  have hbdd : BddBelow (uStar '' Set.Ioi 0) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact optimalRetentionFeedback_nonneg hσ hμ hv_mono hv_conc2 hy
  intro x y hxy
  by_cases hx : 0 < x
  · have hy : 0 < y := hx.trans_le hxy
    rw [extendedOptimalRetention_eq_of_pos σ μ v hx, extendedOptimalRetention_eq_of_pos σ μ v hy]
    exact monotoneOn_optimalRetentionFeedback_Ioi hμ hv_ratio hx hy hxy
  · rw [extendedOptimalRetention_def, ite_eq_right hx]
    by_cases hy : 0 < y
    · rw [extendedOptimalRetention_eq_of_pos σ μ v hy]
      exact csInf_le hbdd ⟨y, hy, rfl⟩
    · rw [extendedOptimalRetention_def, ite_eq_right hy]

/-- `extendedOptimalRetention` is globally Lipschitz continuous on `\mathbb{R}`. -/
theorem lipschitzWith_extendedOptimalRetention {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η ≤ μ) (hγ : 0 < γ) {v : ℝ → ℝ}
    (hv_hjb : isHjbSolution δ σ μ η γ v)
    (hv_c2 : ContDiffOn ℝ 2 v (Set.Ioi 0)) (hv_cont : ContinuousOn v (Set.Ici 0))
    (hv_mono : MonotoneOn v (Set.Ioi 0)) (hv_conc2 : ∀ x > 0, deriv (deriv v) x < 0)
    (hv_ratio : AntitoneOn (fun x ↦ deriv v x / deriv (deriv v) x) (Set.Ioi 0))
    (hxγ_ne : {x : ℝ | 0 < x ∧ 1 ≤ -μ * deriv v x / (σ ^ 2 * deriv (deriv v) x)}.Nonempty)
    (hbγ_ne : {x : ℝ | 0 < x ∧ deriv v x < 1}.Nonempty) :
    ∃ K : ℝ≥0, LipschitzWith K (extendedOptimalRetention σ μ v) := by
  have hμ : 0 < μ := hη.trans_le hημ
  obtain ⟨K, hK⟩ := lipschitzOnWith_optimalRetentionFeedback hδ hσ hη hημ hγ hv_hjb
    hv_c2 hv_cont hv_mono hv_conc2 hv_ratio hxγ_ne hbγ_ne
  have hK_dist : ∀ x ∈ Set.Ioi 0, ∀ y ∈ Set.Ioi 0,
      dist (optimalRetentionFeedback σ μ v (maxRetentionThreshold σ μ v) x)
        (optimalRetentionFeedback σ μ v (maxRetentionThreshold σ μ v) y) ≤
        (K : ℝ) * dist x y :=
    lipschitzOnWith_iff_dist_le_mul.mp hK
  set uStar : ℝ → ℝ := optimalRetentionFeedback σ μ v (maxRetentionThreshold σ μ v)
  let u₀ : ℝ := sInf (uStar '' Set.Ioi 0)
  have hbdd : BddBelow (uStar '' Set.Ioi 0) := by
    refine ⟨0, ?_⟩
    rintro _ ⟨y, hy, rfl⟩
    exact optimalRetentionFeedback_nonneg hσ hμ hv_mono hv_conc2 hy
  have hu₀_bd : ∀ x > 0, |uStar x - u₀| ≤ (K : ℝ) * x := by
    intro x hx
    have hle1 : u₀ ≤ uStar x := csInf_le hbdd ⟨x, hx, rfl⟩
    have hle2 : uStar x - (K : ℝ) * x ≤ u₀ := by
      refine le_csInf ⟨uStar 1, 1, zero_lt_one, rfl⟩ ?_
      rintro _ ⟨y, hy, rfl⟩
      have hy_pos : 0 < y := hy
      rcases le_total y x with hyx | hxy
      · have hdist := hK_dist x hx y hy
        rw [Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hyx)] at hdist
        have h1 : uStar x - uStar y ≤ (K : ℝ) * (x - y) := (le_abs_self _).trans hdist
        have h2 : (K : ℝ) * (x - y) ≤ (K : ℝ) * x :=
          mul_le_mul_of_nonneg_left (by linarith) K.coe_nonneg
        linarith
      · have hmono := monotoneOn_optimalRetentionFeedback_Ioi (σ := σ) hμ hv_ratio hx hy hxy
        have hnn : 0 ≤ (K : ℝ) * x := mul_nonneg K.coe_nonneg hx.le
        linarith
    rw [abs_of_nonneg (sub_nonneg.mpr hle1)]
    linarith
  refine ⟨K, LipschitzWith.of_dist_le_mul fun x y ↦ ?_⟩
  rw [Real.dist_eq, Real.dist_eq]
  by_cases hx : 0 < x
  · rw [extendedOptimalRetention_eq_of_pos σ μ v hx]
    by_cases hy : 0 < y
    · rw [extendedOptimalRetention_eq_of_pos σ μ v hy]
      simpa only [Real.dist_eq] using hK_dist x hx y hy
    · have hy_le : y ≤ 0 := not_lt.mp hy
      have heq_y : extendedOptimalRetention σ μ v y = u₀ := by
        rw [extendedOptimalRetention_def, ite_eq_right hy]
      rw [heq_y, abs_of_nonneg (sub_nonneg.mpr (hy_le.trans hx.le))]
      exact (hu₀_bd x hx).trans (mul_le_mul_of_nonneg_left (by linarith) K.coe_nonneg)
  · have hx_le : x ≤ 0 := not_lt.mp hx
    have heq_x : extendedOptimalRetention σ μ v x = u₀ := by
      rw [extendedOptimalRetention_def, ite_eq_right hx]
    rw [heq_x]
    by_cases hy : 0 < y
    · rw [extendedOptimalRetention_eq_of_pos σ μ v hy, abs_sub_comm u₀ (uStar y),
        abs_sub_comm x y, abs_of_nonneg (sub_nonneg.mpr (hx_le.trans hy.le))]
      exact (hu₀_bd y hy).trans (mul_le_mul_of_nonneg_left (by linarith) K.coe_nonneg)
    · have heq_y : extendedOptimalRetention σ μ v y = u₀ := by
        rw [extendedOptimalRetention_def, ite_eq_right hy]
      rw [heq_y, sub_self, abs_zero]
      exact mul_nonneg K.coe_nonneg (abs_nonneg _)

end GlobalExtension

end Papers.arxiv_2312_17131

end
