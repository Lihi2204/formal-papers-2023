module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail Karapetyants, "A fast continuous
   time approach for non-smooth convex optimization using Tikhonov regularization technique",
   arXiv:2303.09980 (v1), https://arxiv.org/abs/2303.09980. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_09980.MainResult

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# General Parameter Asymptotic Analysis for `arXiv:2303.09980v1`

This module formalizes Section 4 (asymptotic analysis for general Tikhonov and Moreau parameter
schedules) from Mikhail Karapetyants, *"A fast continuous time approach for non-smooth convex
optimization using Tikhonov regularization technique"* (`arXiv:2303.09980v1`), under standard
Lean axioms.

## Main declarations

* `Papers.arxiv_2303_09980.integral_integratingFactor_mul_forcingTerm_le`: integral dominance of
  `integratingFactor * forcingTerm` by `integratingFactor * upperForcingTerm`.
* `Papers.arxiv_2303_09980.integratingFactor_eq_sqrt_div_mul_exp`,
  `Papers.arxiv_2303_09980.sqrt_div_le_integratingFactor`,
  `Papers.arxiv_2303_09980.tendsto_integratingFactor_atTop`: explicit representation, lower
  bound, and divergence `Γ(t) → +∞` of the integrating factor.
* `Papers.arxiv_2303_09980.tendsto_lyapunovEnergy_zero`: vanishing Lyapunov energy `E(t) → 0`
  and convergence of Moreau envelope and proximal objective values to `optValue Φ`.
* `Papers.arxiv_2303_09980.tendsto_lyapunovEnergy_div_eps_zero_and_trajectory`: vanishing ratio
  `E(t) / ε(t) → 0` and strong convergence `x(t) → minNormMinimizer Φ`.
* `Papers.arxiv_2303_09980.tendsto_lam_mul_lyapunovEnergy_zero`: vanishing product
  `λ(t) E(t) → 0`, quotient `E(t) / λ(t) → 0`, and squared proximal step
  `‖prox_{λ(t) Φ}(x(t)) - x(t)‖² → 0`.

## Source correspondence

Read against `arXiv:2303.09980v1`:

* Section 4 (`L724–736`): `integral_integratingFactor_mul_forcingTerm_le`.
* Section 4.1 (`L737–748`, asymptotic behaviour of `Γ`): `integratingFactor_eq_sqrt_div_mul_exp`,
  `sqrt_div_le_integratingFactor`, `tendsto_integratingFactor_atTop`.
* Section 4.2 (`L749–793`, `\eqref{Cond_0}`, asymptotic behaviour of `E`):
  `tendsto_lyapunovEnergy_zero`.
* Section 4.3 (`L794–819`, `\eqref{Cond_1}`, asymptotic behaviour of `E / ε` and strong trajectory
  convergence): `tendsto_lyapunovEnergy_div_eps_zero_and_trajectory`.
* Section 4.4 (`L820–855`, `\eqref{Cond_1}`, asymptotic behaviour of `λ E`):
  `tendsto_lam_mul_lyapunovEnergy_zero`.

## Formalization Notes

See `README.md#formalization-notes` for full details:

* **Section 4.4 (`L854`, clerical typo `E(t) / λ(t)` vs `λ(t) E(t)`)**: Subsection 4.4 is titled
  *"The asymptotic behaviour of the function `λ E`"* and bounds `λ(t) E(t)` on `L824–852` to drive
  the `2 λ(t) E(t)` term in the proximal step bound of Theorem 6 to zero, but the
  concluding display on `L854` writes `lim_{t → +∞} E(t) / λ(t) = 0`. In
  `tendsto_lam_mul_lyapunovEnergy_zero` we establish both the intended limit
  `lim_{t → +∞} λ(t) E(t) = 0` (together with `‖prox_{λ(t) Φ}(x(t)) - x(t)‖² → 0`) and the
  literal display `lim_{t → +∞} E(t) / λ(t) = 0` (using monotonicity `0 < λ(t₀ + 1) ≤ λ(t)`).
-/

public section

noncomputable section

namespace Papers.arxiv_2303_09980

open Filter Function MeasureTheory Set TauCeti Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

/-! ### 1. Calculus and Integral-Ratio Asymptotic Helpers -/

section AsymptoticHelpers

private lemma hasDerivAt_of_contDiffOn_gt {f : ℝ → ℝ} {t₀ t : ℝ}
    (hf : ContDiffOn ℝ 1 f (Ici t₀)) (ht : t₀ < t) :
    HasDerivAt f (deriv f t) t ∧ derivWithin f (Ici t₀) t = deriv f t := by
  have hd := ((hf.differentiableOn one_ne_zero t ht.le).hasDerivWithinAt).hasDerivAt
    (Ici_mem_nhds ht)
  exact ⟨hd.deriv ▸ hd, hd.deriv.symm⟩

private lemma continuousOn_deriv_of_contDiffOn_Ioi {f : ℝ → ℝ} {t₀ : ℝ}
    (hf : ContDiffOn ℝ 1 f (Ici t₀)) :
    ContinuousOn (deriv f) (Ioi t₀) :=
  ((hf.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) le_rfl).mono Ioi_subset_Ici_self).congr
    fun _ ht ↦ (hasDerivAt_of_contDiffOn_gt hf ht).2.symm

private lemma continuousOn_dampingRate_Ioi {α γ t₀ : ℝ} {eps : ℝ → ℝ}
    (heps_pos : ∀ s ≥ t₀, 0 < eps s) (heps_c1 : ContDiffOn ℝ 1 eps (Ici t₀)) :
    ContinuousOn (dampingRate α γ eps) (Ioi t₀) := by
  have heps_cont : ContinuousOn eps (Ioi t₀) := heps_c1.continuousOn.mono Ioi_subset_Ici_self
  rw [dampingRate_def]
  exact (continuousOn_const.mul (Real.continuous_sqrt.comp_continuousOn heps_cont)).sub
    ((continuousOn_deriv_of_contDiffOn_Ioi heps_c1).div (continuousOn_const.mul heps_cont)
      fun s hs ↦ mul_ne_zero two_ne_zero (heps_pos s hs.le).ne')

private lemma hasDerivAt_integratingFactor_of_gt {α γ t₀ t₁ t : ℝ} {eps : ℝ → ℝ}
    (heps_pos : ∀ s ≥ t₀, 0 < eps s) (heps_c1 : ContDiffOn ℝ 1 eps (Ici t₀))
    (ht₁ : t₀ < t₁) (ht : t₀ < t) :
    HasDerivAt (integratingFactor α γ eps t₁)
      (integratingFactor α γ eps t₁ t * dampingRate α γ eps t) t := by
  have hμ_cont := continuousOn_dampingRate_Ioi (α := α) (γ := γ) heps_pos heps_c1
  set m := (t₀ + min t₁ t) / 2
  have hm_gt : t₀ < m := by simp only [m]; linarith [lt_min ht₁ ht]
  have hm_lt_t₁ : m < t₁ := by simp only [m]; linarith [min_le_left t₁ t, lt_min ht₁ ht]
  have hm_lt_t : m < t := by simp only [m]; linarith [min_le_right t₁ t, lt_min ht₁ ht]
  let g : ℝ → ℝ := fun s ↦ dampingRate α γ eps (max s m)
  have hg_cont : Continuous g :=
    hμ_cont.comp_continuous (continuous_id.max continuous_const) fun s ↦
      hm_gt.trans_le (le_max_right s m)
  have hd_int : HasDerivAt (fun u ↦ ∫ r in t₁..u, g r) (dampingRate α γ eps t) t := by
    have h := (hg_cont.integral_hasStrictDerivAt t₁ t).hasDerivAt
    rwa [show g t = dampingRate α γ eps t from congrArg _ (max_eq_left hm_lt_t.le)] at h
  have hd_μ : HasDerivAt (fun u ↦ ∫ r in t₁..u, dampingRate α γ eps r)
      (dampingRate α γ eps t) t := by
    refine hd_int.congr_of_eventuallyEq ?_
    filter_upwards [Ioi_mem_nhds hm_lt_t] with u hu
    exact intervalIntegral.integral_congr fun r hr ↦ (congrArg (dampingRate α γ eps)
      (max_eq_left ((le_min hm_lt_t₁.le (mem_Ioi.1 hu).le).trans hr.1))).symm
  rw [integratingFactor_def]
  simpa only [integratingFactor_apply] using hd_μ.exp

private lemma rpow_three_halves_eq_mul_sqrt {y : ℝ} (hy : 0 < y) :
    y ^ ((3 : ℝ) / 2) = y * Real.sqrt y := by
  rw [show ((3 : ℝ) / 2) = 1 + 1 / 2 by norm_num, Real.rpow_add hy, Real.rpow_one,
    Real.sqrt_eq_rpow]

private lemma tendsto_inv_atTop_of_pos_of_tendsto_zero {f : ℝ → ℝ}
    (hf_pos : ∀ᶠ t in atTop, 0 < f t) (hf_lim : Tendsto f atTop (𝓝 0)) :
    Tendsto (fun t ↦ (f t)⁻¹) atTop atTop := by
  rw [tendsto_atTop]
  intro B
  have hB'_pos : 0 < max B 1 := lt_of_lt_of_le zero_lt_one (le_max_right B 1)
  filter_upwards [hf_pos, Metric.tendsto_nhds.1 hf_lim (max B 1)⁻¹ (inv_pos.2 hB'_pos)]
    with t hpos hdist
  rw [Real.dist_eq, sub_zero, abs_of_pos hpos] at hdist
  exact (le_max_left B 1).trans ((le_inv_comm₀ hB'_pos hpos).2 hdist.le)

private lemma tendsto_const_div_atTop_nhds_zero (c : ℝ) {g : ℝ → ℝ}
    (hg : Tendsto g atTop atTop) :
    Tendsto (fun t ↦ c / g t) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  set M := (|c| + 1) / (ε / 2)
  have hM_pos : 0 < M := by positivity
  filter_upwards [hg.eventually_ge_atTop M] with t ht
  have hg_pos : 0 < g t := hM_pos.trans_le ht
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hg_pos]
  have hle : |c| / g t ≤ ε / 2 := by
    rw [div_le_iff₀ hg_pos]
    have h1 : (ε / 2) * M = |c| + 1 := by simp only [M]; field_simp
    nlinarith
  linarith

private lemma tendsto_integral_div_atTop_of_deriv_ratio_zero {Ψ Ψ' F : ℝ → ℝ} {t₁ : ℝ}
    (hΨ_deriv : ∀ t ≥ t₁, HasDerivAt Ψ (Ψ' t) t)
    (hΨ'_cont : ContinuousOn Ψ' (Ici t₁))
    (hΨ'_pos : ∀ᶠ t in atTop, 0 < Ψ' t)
    (hΨ_top : Tendsto Ψ atTop atTop)
    (hF_int : ∀ t ≥ t₁, IntervalIntegrable F volume t₁ t)
    (hratio : Tendsto (fun t ↦ F t / Ψ' t) atTop (𝓝 0)) :
    Tendsto (fun t ↦ (∫ s in t₁..t, F s) / Ψ t) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hε2 : 0 < ε / 2 := half_pos hε
  have hev_ratio : ∀ᶠ s in atTop, t₁ ≤ s ∧ 0 < Ψ' s ∧ ‖F s‖ ≤ (ε / 2) * Ψ' s := by
    filter_upwards [eventually_ge_atTop t₁, hΨ'_pos,
      Metric.tendsto_nhds.1 hratio (ε / 2) hε2] with s hs₁ hpos hdist
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hpos, div_lt_iff₀ hpos] at hdist
    exact ⟨hs₁, hpos, by simpa only [Real.norm_eq_abs] using hdist.le⟩
  obtain ⟨T, hT_all⟩ := eventually_atTop.1 hev_ratio
  have hT_ge : t₁ ≤ T := (hT_all T le_rfl).1
  set C := ‖∫ s in t₁..T, F s‖ + (ε / 2) * ‖Ψ T‖
  filter_upwards [eventually_ge_atTop T, hΨ_top.eventually_gt_atTop 0,
    Metric.tendsto_nhds.1 (tendsto_const_div_atTop_nhds_zero C hΨ_top) (ε / 2) hε2]
    with t ht hΨt_pos hC_small
  have ht₁_le_t : t₁ ≤ t := hT_ge.trans ht
  have hint_Tt : IntervalIntegrable F volume T t := (hF_int t ht₁_le_t).mono_set
    (by rw [uIcc_of_le ht, uIcc_of_le ht₁_le_t]; exact fun s hs ↦ ⟨hT_ge.trans hs.1, hs.2⟩)
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals (hF_int T hT_ge) hint_Tt).symm
  have hint_Ψ' : IntervalIntegrable Ψ' volume T t :=
    (hΨ'_cont.mono (by rw [uIcc_of_le ht]; exact fun s hs ↦ hT_ge.trans hs.1)).intervalIntegrable
  have hftc : (∫ s in T..t, Ψ' s) = Ψ t - Ψ T :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hΨ_deriv s (by rw [uIcc_of_le ht] at hs; exact hT_ge.trans hs.1)) hint_Ψ'
  have htail : ‖∫ s in T..t, F s‖ ≤ (ε / 2) * (Ψ t - Ψ T) := by
    calc ‖∫ s in T..t, F s‖
        ≤ ∫ s in T..t, (ε / 2) * Ψ' s := intervalIntegral.norm_integral_le_of_norm_le ht
            (Eventually.of_forall fun s hs ↦ (hT_all s hs.1.le).2.2) (hint_Ψ'.const_mul (ε / 2))
      _ = (ε / 2) * (Ψ t - Ψ T) := by rw [intervalIntegral.integral_const_mul, hftc]
  have htot : ‖∫ s in t₁..t, F s‖ ≤ C + (ε / 2) * Ψ t := by
    have hΨT : -(Ψ T) ≤ ‖Ψ T‖ := neg_le_abs (Ψ T)
    calc ‖∫ s in t₁..t, F s‖
        ≤ ‖∫ s in t₁..T, F s‖ + ‖∫ s in T..t, F s‖ := hsplit ▸ norm_add_le _ _
      _ ≤ ‖∫ s in t₁..T, F s‖ + (ε / 2) * (Ψ t - Ψ T) := add_le_add le_rfl htail
      _ ≤ C + (ε / 2) * Ψ t := by simp only [C]; nlinarith
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hΨt_pos]
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hΨt_pos] at hC_small
  have hdiv_le : ‖∫ s in t₁..t, F s‖ / Ψ t ≤ C / Ψ t + ε / 2 := by
    calc ‖∫ s in t₁..t, F s‖ / Ψ t
        ≤ (C + (ε / 2) * Ψ t) / Ψ t := div_le_div_of_nonneg_right htot hΨt_pos.le
      _ = C / Ψ t + ε / 2 := by rw [add_div, mul_div_cancel_right₀ _ hΨt_pos.ne']
  have hC_lt : C / Ψ t < ε / 2 :=
    (div_le_div_of_nonneg_right (le_abs_self C) hΨt_pos.le).trans_lt hC_small
  simpa only [Real.norm_eq_abs] using hdiv_le.trans_lt (by linarith)

/-- Integral dominance of `integratingFactor * forcingTerm` by
`integratingFactor * upperForcingTerm` on `[t₁, t]` when `0 ≤ β`, `0 ≤ γ`, `t₀ < t₁ ≤ t`,
`eps` and `lam` are positive and continuously differentiable on `[t₀, +∞)`, and `deriv eps ≤ 0` on
`(t₀, +∞)`. -/
theorem integral_integratingFactor_mul_forcingTerm_le {α β γ a c t₀ t₁ t : ℝ}
    (hβ : 0 ≤ β) (hγ : 0 ≤ γ) {eps lam : ℝ → ℝ}
    (hlam_pos : ∀ s ≥ t₀, 0 < lam s) (heps_pos : ∀ s ≥ t₀, 0 < eps s)
    (hlam_c1 : ContDiffOn ℝ 1 lam (Ici t₀)) (heps_c1 : ContDiffOn ℝ 1 eps (Ici t₀))
    (hdeps : ∀ s > t₀, deriv eps s ≤ 0) (ht₁ : t₀ < t₁) (ht : t₁ ≤ t) :
    IntervalIntegrable
      (fun s ↦ integratingFactor α γ eps t₁ s * upperForcingTerm γ a c eps lam s) volume t₁ t ∧
    (∫ s in t₁..t, integratingFactor α γ eps t₁ s * forcingTerm β γ a c eps lam s) ≤
      ∫ s in t₁..t, integratingFactor α γ eps t₁ s * upperForcingTerm γ a c eps lam s := by
  have hsub_ioi : Icc t₁ t ⊆ Ioi t₀ := fun s hs ↦ ht₁.trans_le hs.1
  have hsub_ici : Icc t₁ t ⊆ Ici t₀ := fun s hs ↦ (ht₁.trans_le hs.1).le
  have heps_cont : ContinuousOn eps (Icc t₁ t) := heps_c1.continuousOn.mono hsub_ici
  have hlam_cont : ContinuousOn lam (Icc t₁ t) := hlam_c1.continuousOn.mono hsub_ici
  have hdlam_cont := (continuousOn_deriv_of_contDiffOn_Ioi hlam_c1).mono hsub_ioi
  have hdeps_cont := (continuousOn_deriv_of_contDiffOn_Ioi heps_c1).mono hsub_ioi
  have hsq_cont : ContinuousOn (fun s ↦ Real.sqrt (eps s)) (Icc t₁ t) :=
    Real.continuous_sqrt.comp_continuousOn heps_cont
  have hfrac1 : ContinuousOn (fun s ↦ 2 * deriv lam s / lam s) (Icc t₁ t) :=
    (continuousOn_const.mul hdlam_cont).div hlam_cont fun s hs ↦ (hlam_pos s (hsub_ici hs)).ne'
  have hfrac2 : ContinuousOn (fun s ↦ deriv eps s / eps s) (Icc t₁ t) :=
    hdeps_cont.div heps_cont fun s hs ↦ (heps_pos s (hsub_ici hs)).ne'
  have hΓ_cont : ContinuousOn (integratingFactor α γ eps t₁) (Icc t₁ t) := fun s hs ↦
    (hasDerivAt_integratingFactor_of_gt heps_pos heps_c1 ht₁
      (hsub_ioi hs)).continuousAt.continuousWithinAt
  have hg_cont : ContinuousOn (forcingTerm β γ a c eps lam) (Icc t₁ t) := by
    rw [forcingTerm_def]; fun_prop
  have hgt_cont : ContinuousOn (upperForcingTerm γ a c eps lam) (Icc t₁ t) := by
    rw [upperForcingTerm_def]; fun_prop
  have hint_g : IntervalIntegrable
      (fun s ↦ integratingFactor α γ eps t₁ s * forcingTerm β γ a c eps lam s) volume t₁ t :=
    (by rw [uIcc_of_le ht]; exact hΓ_cont.mul hg_cont :
      ContinuousOn _ (uIcc t₁ t)).intervalIntegrable
  have hint_gt : IntervalIntegrable
      (fun s ↦ integratingFactor α γ eps t₁ s * upperForcingTerm γ a c eps lam s) volume t₁ t :=
    (by rw [uIcc_of_le ht]; exact hΓ_cont.mul hgt_cont :
      ContinuousOn _ (uIcc t₁ t)).intervalIntegrable
  refine ⟨hint_gt, intervalIntegral.integral_mono_on ht hint_g hint_gt fun s hs ↦ ?_⟩
  exact mul_le_mul_of_nonneg_left
    (forcingTerm_le_upperForcingTerm hβ hγ a c (hdeps s (hsub_ioi hs)))
    (integratingFactor_pos α γ eps t₁ s).le

private lemma tendsto_lyapunovEnergy_div_scale_zero {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] {Φ : H → EReal}
    (hΦ : IsProper Φ) (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous Φ) (hmin : {x : H | IsMinOn Φ univ x}.Nonempty)
    {α β γ a c t₀ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ_lo : α / 2 ≤ γ) (hγ_hi : γ < α)
    (ha : 0 < a) (hc : 0 < c) {eps lam v : ℝ → ℝ}
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (heps_pos : ∀ t ≥ t₀, 0 < eps t)
    (hv_pos : ∀ t ≥ t₀, 0 < v t)
    (hlam_c1 : ContDiffOn ℝ 1 lam (Ici t₀)) (heps_c1 : ContDiffOn ℝ 1 eps (Ici t₀))
    (hv_c1 : ContDiffOn ℝ 1 v (Ici t₀))
    (hdlam : ∀ t > t₀, 0 ≤ deriv lam t) (hdeps : ∀ t > t₀, deriv eps t ≤ 0)
    (heps_lim : Tendsto eps atTop (𝓝 0)) {x₀ x₁ : H} {x : ℝ → H}
    (hx : IsStrongGlobalSolution Φ α β eps lam t₀ x₀ x₁ x)
    (hassump0 : ∀ᶠ t in atTop,
      deriv (fun s ↦ 1 / Real.sqrt (eps s)) t ≤
        min (2 * γ - α - γ * β * deriv eps t / (2 * eps t)) (α - γ * ((a + 1) / a)))
    (hassump1 : ∀ᶠ t in atTop,
      (2 * γ * (α - γ) + γ / c - 1) * eps t - β * deriv eps t ≤ 0)
    (hassump2 : ∀ᶠ t in atTop,
      2 * β * eps t ^ 2 + (2 - γ * β * Real.sqrt (eps t)) * deriv eps t ≤ 0)
    (hvΓ_top : ∀ t₁ > t₀, Tendsto (fun t ↦ v t * integratingFactor α γ eps t₁ t) atTop atTop)
    (hden_pos : ∀ᶠ t in atTop, 0 < deriv v t + v t * dampingRate α γ eps t)
    (hratio : Tendsto (fun t ↦ upperForcingTerm γ a c eps lam t /
      (deriv v t + v t * dampingRate α γ eps t)) atTop (𝓝 0)) :
    Tendsto (fun t ↦ lyapunovEnergy Φ β γ eps lam t₀ x t / v t) atTop (𝓝 0) := by
  obtain ⟨t₁, ht₁_gt, hmain⟩ := lyapunov_energy_and_gradient_estimates hΦ hconv hlsc hmin
    hα hβ hγ_lo hγ_hi ha hc hlam_pos heps_pos hlam_c1 heps_c1 hdlam hdeps heps_lim hx
    hassump0 hassump1 hassump2
  have hγ_nn : 0 ≤ γ := by linarith
  have hsub_ioi : Ici t₁ ⊆ Ioi t₀ := fun s hs ↦ ht₁_gt.trans_le hs
  set Γ := integratingFactor α γ eps t₁
  set F : ℝ → ℝ := fun s ↦ Γ s * upperForcingTerm γ a c eps lam s
  set Ψ : ℝ → ℝ := fun s ↦ v s * Γ s
  set Ψ' : ℝ → ℝ := fun s ↦ Γ s * (deriv v s + v s * dampingRate α γ eps s)
  have hΨ_deriv : ∀ s ≥ t₁, HasDerivAt Ψ (Ψ' s) s := by
    intro s hs
    convert ((hasDerivAt_of_contDiffOn_gt hv_c1 (hsub_ioi hs)).1.mul
      (hasDerivAt_integratingFactor_of_gt (α := α) (γ := γ) heps_pos heps_c1 ht₁_gt
        (hsub_ioi hs))) using 1
    simp only [Ψ']; ring
  have hΓ_cont : ContinuousOn Γ (Ici t₁) := fun s hs ↦
    (hasDerivAt_integratingFactor_of_gt heps_pos heps_c1 ht₁_gt
      (hsub_ioi hs)).continuousAt.continuousWithinAt
  have hΨ'_cont : ContinuousOn Ψ' (Ici t₁) :=
    hΓ_cont.mul (((continuousOn_deriv_of_contDiffOn_Ioi hv_c1).mono hsub_ioi).add
      ((hv_c1.continuousOn.mono fun s hs ↦ (hsub_ioi hs).le).mul
        ((continuousOn_dampingRate_Ioi heps_pos heps_c1).mono hsub_ioi)))
  have hΨ'_pos : ∀ᶠ s in atTop, 0 < Ψ' s :=
    hden_pos.mono fun s hs ↦ mul_pos (integratingFactor_pos α γ eps t₁ s) hs
  have hF_int : ∀ t ≥ t₁, IntervalIntegrable F volume t₁ t := fun t ht ↦
    (integral_integratingFactor_mul_forcingTerm_le hβ.le hγ_nn hlam_pos heps_pos
      hlam_c1 heps_c1 hdeps ht₁_gt ht).1
  have hF_ratio : Tendsto (fun t ↦ F t / Ψ' t) atTop (𝓝 0) :=
    hratio.congr' (Eventually.of_forall fun t ↦
      (mul_div_mul_left _ _ (integratingFactor_pos α γ eps t₁ t).ne').symm)
  have hint_lim := tendsto_integral_div_atTop_of_deriv_ratio_zero hΨ_deriv hΨ'_cont hΨ'_pos
    (hvΓ_top t₁ ht₁_gt) hF_int hF_ratio
  have htail_lim := tendsto_const_div_atTop_nhds_zero
    (Γ t₁ * lyapunovEnergy Φ β γ eps lam t₀ x t₁) (hvΓ_top t₁ ht₁_gt)
  have hrhs : Tendsto (fun t ↦
      (‖minNormMinimizer Φ‖ ^ 2 / 2) * ((∫ s in t₁..t, F s) / Ψ t) +
        (Γ t₁ * lyapunovEnergy Φ β γ eps lam t₀ x t₁) / Ψ t) atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      (hint_lim.const_mul (‖minNormMinimizer Φ‖ ^ 2 / 2)).add htail_lim
  refine squeeze_zero' ?_ ?_ hrhs
  · filter_upwards [eventually_ge_atTop t₁] with t ht
    have ht_le : t₀ ≤ t := (hsub_ioi ht).le
    exact div_nonneg
      (lyapunovEnergy_nonneg hΦ hconv hlsc β γ t₀ x (hlam_pos t ht_le) (heps_pos t ht_le))
      (hv_pos t ht_le).le
  · filter_upwards [eventually_ge_atTop t₁] with t ht
    have ht_le : t₀ ≤ t := (hsub_ioi ht).le
    have hv_t : 0 < v t := hv_pos t ht_le
    have hΓ_t : 0 < Γ t := integratingFactor_pos α γ eps t₁ t
    have hdom := (integral_integratingFactor_mul_forcingTerm_le (α := α) (a := a) (c := c)
      hβ.le hγ_nn hlam_pos heps_pos hlam_c1 heps_c1 hdeps ht₁_gt ht).2
    have hcoef_nn : 0 ≤ ‖minNormMinimizer Φ‖ ^ 2 / (2 * Γ t) := by positivity
    have hE_le := (hmain t ht).2.2.2.2.2.trans
      (add_le_add (mul_le_mul_of_nonneg_left hdom hcoef_nn) le_rfl)
    calc lyapunovEnergy Φ β γ eps lam t₀ x t / v t
        ≤ ((‖minNormMinimizer Φ‖ ^ 2 / (2 * Γ t)) * (∫ s in t₁..t, F s) +
            (Γ t₁ * lyapunovEnergy Φ β γ eps lam t₀ x t₁) / Γ t) / v t :=
          div_le_div_of_nonneg_right hE_le hv_t.le
      _ = (‖minNormMinimizer Φ‖ ^ 2 / 2) * ((∫ s in t₁..t, F s) / Ψ t) +
            (Γ t₁ * lyapunovEnergy Φ β γ eps lam t₀ x t₁) / Ψ t := by
          simp only [Ψ]
          have h1 : v t ≠ 0 := hv_t.ne'
          have h2 : Γ t ≠ 0 := hΓ_t.ne'
          field_simp

end AsymptoticHelpers

/-! ### 2. Subsection 4.1 (`L737–748`): Asymptotic Behaviour of `Γ` -/

section IntegratingFactorAsymptotics

/-- Explicit factorization
`integratingFactor α γ eps t₁ t = √(eps t₁ / eps t) * exp((α - γ) * ∫_{t₁}^t √(eps s) ds)` for a
positive continuously differentiable function `eps` on `[t₀, +∞)` and `t₀ ≤ t₁ ≤ t`. -/
theorem integratingFactor_eq_sqrt_div_mul_exp {α γ t₀ t₁ t : ℝ} {eps : ℝ → ℝ}
    (heps_pos : ∀ s ≥ t₀, 0 < eps s) (heps_c1 : ContDiffOn ℝ 1 eps (Ici t₀))
    (ht₁ : t₀ ≤ t₁) (ht : t₁ ≤ t) :
    integratingFactor α γ eps t₁ t =
      Real.sqrt (eps t₁ / eps t) * Real.exp ((α - γ) * ∫ s in t₁..t, Real.sqrt (eps s)) := by
  have hsub_ici : Icc t₁ t ⊆ Ici t₀ := fun s hs ↦ ht₁.trans hs.1
  have heps_cont : ContinuousOn eps (Icc t₁ t) := heps_c1.continuousOn.mono hsub_ici
  have hsqrt_int : IntervalIntegrable (fun s ↦ Real.sqrt (eps s)) volume t₁ t :=
    (by rw [uIcc_of_le ht]; exact Real.continuous_sqrt.comp_continuousOn heps_cont :
      ContinuousOn _ (uIcc t₁ t)).intervalIntegrable
  have hd_within_cont : ContinuousOn (fun s ↦ -derivWithin eps (Ici t₀) s / (2 * eps s))
      (Icc t₁ t) :=
    (((heps_c1.continuousOn_derivWithin (uniqueDiffOn_Ici t₀) le_rfl).mono hsub_ici).neg).div
      (continuousOn_const.mul heps_cont) fun s hs ↦
        mul_ne_zero two_ne_zero (heps_pos s (hsub_ici hs)).ne'
  have hlog_int_aux : IntervalIntegrable (fun s ↦ -derivWithin eps (Ici t₀) s / (2 * eps s))
      volume t₁ t :=
    (by rwa [uIcc_of_le ht] : ContinuousOn _ (uIcc t₁ t)).intervalIntegrable
  have hlog_int : IntervalIntegrable (fun s ↦ -deriv eps s / (2 * eps s)) volume t₁ t := by
    refine hlog_int_aux.congr ?_
    rw [uIoc_of_le ht]
    intro s hs; dsimp only
    rw [(hasDerivAt_of_contDiffOn_gt heps_c1 (lt_of_le_of_lt ht₁ hs.1)).2]
  let φ : ℝ → ℝ := fun s ↦ -(1 / 2 : ℝ) * Real.log (eps s)
  have hφ_cont : ContinuousOn φ (Icc t₁ t) :=
    continuousOn_const.mul (heps_cont.log fun s hs ↦ (heps_pos s (hsub_ici hs)).ne')
  have hφ_deriv : ∀ s ∈ Ioo t₁ t, HasDerivAt φ (-deriv eps s / (2 * eps s)) s := by
    intro s hs
    have hs_gt : t₀ < s := lt_of_le_of_lt ht₁ hs.1
    convert ((hasDerivAt_of_contDiffOn_gt heps_c1 hs_gt).1.log
      (heps_pos s hs_gt.le).ne').const_mul (-(1 / 2 : ℝ)) using 1
    ring
  have hint_log : (∫ s in t₁..t, -deriv eps s / (2 * eps s)) =
      (1 / 2 : ℝ) * Real.log (eps t₁ / eps t) := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht hφ_cont hφ_deriv hlog_int]
    simp only [φ]
    rw [Real.log_div (heps_pos t₁ ht₁).ne' (heps_pos t (ht₁.trans ht)).ne']
    ring
  have hμ_eq : dampingRate α γ eps =
      fun s ↦ (α - γ) * Real.sqrt (eps s) + (-deriv eps s / (2 * eps s)) := by
    ext s; rw [dampingRate_apply]; ring
  have hexp_log : Real.exp ((1 / 2 : ℝ) * Real.log (eps t₁ / eps t)) =
      Real.sqrt (eps t₁ / eps t) := by
    rw [Real.sqrt_eq_rpow,
      Real.rpow_def_of_pos (div_pos (heps_pos t₁ ht₁) (heps_pos t (ht₁.trans ht))), mul_comm]
  rw [integratingFactor_apply, hμ_eq,
    intervalIntegral.integral_add (hsqrt_int.const_mul (α - γ)) hlog_int,
    intervalIntegral.integral_const_mul, hint_log, add_comm, Real.exp_add, hexp_log]

/-- Lower bound `√(eps t₁ / eps t) ≤ integratingFactor α γ eps t₁ t` when `γ ≤ α` and
`t₀ ≤ t₁ ≤ t`. -/
theorem sqrt_div_le_integratingFactor {α γ t₀ t₁ t : ℝ} (hγα : γ ≤ α) {eps : ℝ → ℝ}
    (heps_pos : ∀ s ≥ t₀, 0 < eps s) (heps_c1 : ContDiffOn ℝ 1 eps (Ici t₀))
    (ht₁ : t₀ ≤ t₁) (ht : t₁ ≤ t) :
    Real.sqrt (eps t₁ / eps t) ≤ integratingFactor α γ eps t₁ t := by
  rw [integratingFactor_eq_sqrt_div_mul_exp heps_pos heps_c1 ht₁ ht]
  have hint_nn : 0 ≤ ∫ s in t₁..t, Real.sqrt (eps s) :=
    intervalIntegral.integral_nonneg ht fun s _ ↦ Real.sqrt_nonneg (eps s)
  exact le_mul_of_one_le_right (Real.sqrt_nonneg _)
    (Real.one_le_exp (mul_nonneg (sub_nonneg.2 hγα) hint_nn))

/-- Divergence `integratingFactor α γ eps t₁ t → +∞` as `t → +∞` when `γ ≤ α`, `t₀ ≤ t₁`, and
`eps` is positive and continuously differentiable on `[t₀, +∞)` with `eps t → 0`. -/
theorem tendsto_integratingFactor_atTop {α γ t₀ t₁ : ℝ} (hγα : γ ≤ α) {eps : ℝ → ℝ}
    (heps_pos : ∀ s ≥ t₀, 0 < eps s) (heps_c1 : ContDiffOn ℝ 1 eps (Ici t₀))
    (ht₁ : t₀ ≤ t₁) (heps_lim : Tendsto eps atTop (𝓝 0)) :
    Tendsto (integratingFactor α γ eps t₁) atTop atTop := by
  have hinv := tendsto_inv_atTop_of_pos_of_tendsto_zero
    ((eventually_ge_atTop t₀).mono fun t ht ↦ heps_pos t ht) heps_lim
  have hquot : Tendsto (fun t ↦ eps t₁ / eps t) atTop atTop := by
    simpa only [div_eq_mul_inv] using Tendsto.const_mul_atTop (heps_pos t₁ ht₁) hinv
  have hsqrt_top : Tendsto (fun t ↦ Real.sqrt (eps t₁ / eps t)) atTop atTop := by
    rw [tendsto_atTop]
    intro B
    filter_upwards [hquot.eventually_ge_atTop ((max B 0) ^ 2)] with t ht
    calc B ≤ max B 0 := le_max_left B 0
      _ = Real.sqrt ((max B 0) ^ 2) := (Real.sqrt_sq (le_max_right B 0)).symm
      _ ≤ Real.sqrt (eps t₁ / eps t) := Real.sqrt_le_sqrt ht
  refine tendsto_atTop_mono' atTop ?_ hsqrt_top
  filter_upwards [eventually_ge_atTop t₁] with t ht
  exact sqrt_div_le_integratingFactor hγα heps_pos heps_c1 ht₁ ht

end IntegratingFactorAsymptotics

/-! ### 3. Subsection 4.2 (`L749–793`): Asymptotic Behaviour of `E` (`\eqref{Cond_0}`) -/

section LyapunovEnergyZero

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma tendsto_deriv_eps_quotients_zero {α β γ a t₀ : ℝ} {eps : ℝ → ℝ}
    (heps_pos : ∀ t ≥ t₀, 0 < eps t) (heps_c1 : ContDiffOn ℝ 1 eps (Ici t₀))
    (hdeps : ∀ t > t₀, deriv eps t ≤ 0) (heps_lim : Tendsto eps atTop (𝓝 0))
    (hassump0 : ∀ᶠ t in atTop,
      deriv (fun s ↦ 1 / Real.sqrt (eps s)) t ≤
        min (2 * γ - α - γ * β * deriv eps t / (2 * eps t)) (α - γ * ((a + 1) / a))) :
    Tendsto (fun t ↦ deriv eps t / Real.sqrt (eps t)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ deriv eps t / eps t) atTop (𝓝 0) := by
  set K := 2 * (α - γ * ((a + 1) / a))
  have hev_base : ∀ᶠ t in atTop, 0 ≤ -deriv eps t ∧ 0 < eps t ∧
      -deriv eps t / (2 * eps t * Real.sqrt (eps t)) ≤ α - γ * ((a + 1) / a) := by
    filter_upwards [eventually_gt_atTop t₀, hassump0] with t ht h0
    have heps_t : 0 < eps t := heps_pos t ht.le
    have hinv := ((hasDerivAt_of_contDiffOn_gt heps_c1 ht).1.sqrt heps_t.ne').inv
      (Real.sqrt_pos.2 heps_t).ne'
    have hd : HasDerivAt (fun s ↦ 1 / Real.sqrt (eps s))
        (-deriv eps t / (2 * eps t * Real.sqrt (eps t))) t := by
      simp only [one_div]; convert hinv using 1; rw [Real.sq_sqrt heps_t.le]; field_simp
    exact ⟨neg_nonneg.2 (hdeps t ht), heps_t, hd.deriv ▸ h0.trans (min_le_right _ _)⟩
  have h1_neg : Tendsto (fun t ↦ -deriv eps t / Real.sqrt (eps t)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa only [mul_zero] using heps_lim.const_mul K)
    · filter_upwards [hev_base] with t ⟨hnn, _, _⟩; exact div_nonneg hnn (Real.sqrt_nonneg _)
    · filter_upwards [hev_base] with t ⟨_, hpos, hle⟩
      have hm := (div_le_iff₀ (by positivity : 0 < 2 * eps t * Real.sqrt (eps t))).1 hle
      rw [div_le_iff₀ (Real.sqrt_pos.2 hpos)]; simp only [K]; linarith
  have hsqrt_lim : Tendsto (fun t ↦ Real.sqrt (eps t)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      (Real.continuous_sqrt.tendsto 0).comp heps_lim
  have h2_neg : Tendsto (fun t ↦ -deriv eps t / eps t) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (by simpa only [mul_zero] using hsqrt_lim.const_mul K)
    · filter_upwards [hev_base] with t ⟨hnn, hpos, _⟩; exact div_nonneg hnn hpos.le
    · filter_upwards [hev_base] with t ⟨_, hpos, hle⟩
      have hm := (div_le_iff₀ (by positivity : 0 < 2 * eps t * Real.sqrt (eps t))).1 hle
      rw [div_le_iff₀ hpos]; simp only [K]; linarith
  exact ⟨by simpa only [neg_div, neg_neg, neg_zero] using h1_neg.neg,
    by simpa only [neg_div, neg_neg, neg_zero] using h2_neg.neg⟩

/-- Under the standing Lyapunov parameter hypotheses together with
`deriv lam t * eps t ^ (3 / 2) → 0` and `deriv lam t / lam t → 0`, the Lyapunov energy
`lyapunovEnergy Φ β γ eps lam t₀ x t` converges to `0` as `t → +∞`, and both the Moreau envelope
`moreauEnvelope Φ (lam t).toNNReal (x t)` and proximal objective value
`(Φ (proximalMap Φ (lam t).toNNReal (x t))).toReal` converge to `optValue Φ`. -/
theorem tendsto_lyapunovEnergy_zero {Φ : H → EReal}
    (hΦ : IsProper Φ) (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous Φ) (hmin : {x : H | IsMinOn Φ univ x}.Nonempty)
    {α β γ a c t₀ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ_lo : α / 2 ≤ γ) (hγ_hi : γ < α)
    (ha : 0 < a) (hc : 0 < c) {eps lam : ℝ → ℝ}
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (heps_pos : ∀ t ≥ t₀, 0 < eps t)
    (hlam_c1 : ContDiffOn ℝ 1 lam (Ici t₀)) (heps_c1 : ContDiffOn ℝ 1 eps (Ici t₀))
    (hdlam : ∀ t > t₀, 0 ≤ deriv lam t) (hdeps : ∀ t > t₀, deriv eps t ≤ 0)
    (heps_lim : Tendsto eps atTop (𝓝 0)) {x₀ x₁ : H} {x : ℝ → H}
    (hx : IsStrongGlobalSolution Φ α β eps lam t₀ x₀ x₁ x)
    (hassump0 : ∀ᶠ t in atTop,
      deriv (fun s ↦ 1 / Real.sqrt (eps s)) t ≤
        min (2 * γ - α - γ * β * deriv eps t / (2 * eps t)) (α - γ * ((a + 1) / a)))
    (hassump1 : ∀ᶠ t in atTop,
      (2 * γ * (α - γ) + γ / c - 1) * eps t - β * deriv eps t ≤ 0)
    (hassump2 : ∀ᶠ t in atTop,
      2 * β * eps t ^ 2 + (2 - γ * β * Real.sqrt (eps t)) * deriv eps t ≤ 0)
    (hcond0_prod : Tendsto (fun t ↦ deriv lam t * eps t ^ ((3 : ℝ) / 2)) atTop (𝓝 0))
    (hcond0_quot : Tendsto (fun t ↦ deriv lam t / lam t) atTop (𝓝 0)) :
    Tendsto (lyapunovEnergy Φ β γ eps lam t₀ x) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ moreauEnvelope Φ (lam t).toNNReal (x t)) atTop (𝓝 (optValue Φ)) ∧
      Tendsto (fun t ↦ (Φ (proximalMap Φ (lam t).toNNReal (x t))).toReal)
        atTop (𝓝 (optValue Φ)) := by
  have hγ_pos : 0 < γ := by linarith
  have hα_sub : 0 < α - γ := sub_pos.2 hγ_hi
  obtain ⟨hdeps_sqrt, hdeps_self⟩ :=
    tendsto_deriv_eps_quotients_zero heps_pos heps_c1 hdeps heps_lim hassump0
  have hmaj_lim : Tendsto (fun t ↦
      (deriv lam t * eps t ^ ((3 : ℝ) / 2) - deriv eps t / Real.sqrt (eps t) +
        γ * (2 * a + c * γ) * (2 * (deriv lam t / lam t) - deriv eps t / eps t) ^ 2) /
        (α - γ)) atTop (𝓝 0) := by
    have hlin := (hcond0_quot.const_mul 2).sub hdeps_self
    simpa using ((hcond0_prod.sub hdeps_sqrt).add
      ((hlin.pow 2).const_mul (γ * (2 * a + c * γ)))).div_const (α - γ)
  have hden_pos : ∀ᶠ t in atTop,
      0 < deriv (fun _ : ℝ ↦ (1 : ℝ)) t + 1 * dampingRate α γ eps t := by
    filter_upwards [eventually_gt_atTop t₀] with t ht
    rw [deriv_const, zero_add, one_mul, dampingRate_apply]
    have h1 : 0 < (α - γ) * Real.sqrt (eps t) :=
      mul_pos hα_sub (Real.sqrt_pos.2 (heps_pos t ht.le))
    linarith [div_nonpos_of_nonpos_of_nonneg (hdeps t ht) (mul_pos two_pos (heps_pos t ht.le)).le]
  have hratio : Tendsto (fun t ↦ upperForcingTerm γ a c eps lam t /
      (deriv (fun _ : ℝ ↦ (1 : ℝ)) t + 1 * dampingRate α γ eps t)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ hmaj_lim
    · filter_upwards [eventually_gt_atTop t₀, hden_pos] with t ht hpos
      exact div_nonneg
        (upperForcingTerm_nonneg hγ_pos.le ha.le hc.le (hdlam t ht) (hdeps t ht)) hpos.le
    · filter_upwards [eventually_gt_atTop t₀] with t ht
      have heps_t : 0 < eps t := heps_pos t ht.le
      have hsq_pos : 0 < Real.sqrt (eps t) := Real.sqrt_pos.2 heps_t
      have hgt_nn := upperForcingTerm_nonneg hγ_pos.le ha.le hc.le (hdlam t ht) (hdeps t ht)
      rw [deriv_const, zero_add, one_mul]
      have hμ_ge : (α - γ) * Real.sqrt (eps t) ≤ dampingRate α γ eps t := by
        rw [dampingRate_apply]
        linarith [div_nonpos_of_nonpos_of_nonneg (hdeps t ht) (mul_pos two_pos heps_t).le]
      calc upperForcingTerm γ a c eps lam t / dampingRate α γ eps t
          ≤ upperForcingTerm γ a c eps lam t / ((α - γ) * Real.sqrt (eps t)) :=
            div_le_div_of_nonneg_left hgt_nn (mul_pos hα_sub hsq_pos) hμ_ge
        _ = (deriv lam t * eps t ^ ((3 : ℝ) / 2) - deriv eps t / Real.sqrt (eps t) +
              γ * (2 * a + c * γ) * (2 * (deriv lam t / lam t) - deriv eps t / eps t) ^ 2) /
              (α - γ) := by
            rw [upperForcingTerm_apply, rpow_three_halves_eq_mul_sqrt heps_t]
            set r := Real.sqrt (eps t)
            have heps_eq : eps t = r ^ 2 := (Real.sq_sqrt heps_t.le).symm
            have hr : r ≠ 0 := hsq_pos.ne'
            have h3 : α - γ ≠ 0 := hα_sub.ne'
            rw [heps_eq]; field_simp
  have hE_lim : Tendsto (lyapunovEnergy Φ β γ eps lam t₀ x) atTop (𝓝 0) := by
    have hw := tendsto_lyapunovEnergy_div_scale_zero hΦ hconv hlsc hmin hα hβ hγ_lo hγ_hi ha hc
      hlam_pos heps_pos (v := fun _ ↦ 1) (fun _ _ ↦ zero_lt_one) hlam_c1 heps_c1 contDiffOn_const
      hdlam hdeps heps_lim hx hassump0 hassump1 hassump2
      (fun t₁ ht₁ ↦ by simpa only [one_mul] using
        tendsto_integratingFactor_atTop hγ_hi.le heps_pos heps_c1 ht₁.le heps_lim)
      hden_pos hratio
    simpa only [div_one] using hw
  have herr_lim : Tendsto (fun t ↦
      lyapunovEnergy Φ β γ eps lam t₀ x t + (eps t / 2) * ‖minNormMinimizer Φ‖ ^ 2)
      atTop (𝓝 0) := by
    simpa using hE_lim.add ((heps_lim.div_const 2).mul_const (‖minNormMinimizer Φ‖ ^ 2))
  have hmor_sub := squeeze_zero'
    ((eventually_ge_atTop t₀).mono fun t ht ↦ sub_nonneg.2
      (optValue_le_moreauEnvelope hΦ hconv hlsc hmin
        (Real.toNNReal_pos.2 (hlam_pos t ht)) (x t)))
    ((eventually_ge_atTop t₀).mono fun t ht ↦
      (moreauEnvelope_and_trajectory_bounds_of_lyapunovEnergy hΦ hconv hlsc hmin
        β γ t₀ x (hlam_pos t ht) (heps_pos t ht)).1) herr_lim
  have hprox_sub := squeeze_zero'
    ((eventually_ge_atTop t₀).mono fun t ht ↦
      (moreauEnvelope_sub_optValue_eq hΦ hconv hlsc hmin
        (Real.toNNReal_pos.2 (hlam_pos t ht)) (x t)).2)
    ((eventually_ge_atTop t₀).mono fun t ht ↦
      (moreauEnvelope_and_trajectory_bounds_of_lyapunovEnergy hΦ hconv hlsc hmin
        β γ t₀ x (hlam_pos t ht) (heps_pos t ht)).2.1) herr_lim
  exact ⟨hE_lim, by simpa only [zero_add, sub_add_cancel] using hmor_sub.add_const (optValue Φ),
    by simpa only [zero_add, sub_add_cancel] using hprox_sub.add_const (optValue Φ)⟩

end LyapunovEnergyZero

/-! ### 4. Subsections 4.3 & 4.4 (`L794–855`): Asymptotics of `E / ε` and `λ E` -/

section EnergyRatiosAndProducts

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma tendsto_eps_mul_integratingFactor_atTop {α γ t₀ t₁ : ℝ} {eps : ℝ → ℝ}
    (heps_pos : ∀ s ≥ t₀, 0 < eps s) (heps_c1 : ContDiffOn ℝ 1 eps (Ici t₀)) (ht₁ : t₀ ≤ t₁)
    (hcond1_exp : ∃ t_ref ≥ t₀, Tendsto (fun t ↦ Real.sqrt (eps t) *
      Real.exp ((α - γ) * ∫ s in t_ref..t, Real.sqrt (eps s))) atTop atTop) :
    Tendsto (fun t ↦ eps t * integratingFactor α γ eps t₁ t) atTop atTop := by
  obtain ⟨t_ref, ht_ref, hexp_ref⟩ := hcond1_exp
  have hsqrt_cont : ContinuousOn (fun s ↦ Real.sqrt (eps s)) (Ici t₀) :=
    Real.continuous_sqrt.comp_continuousOn heps_c1.continuousOn
  have hint_between : IntervalIntegrable (fun s ↦ Real.sqrt (eps s)) volume t₁ t_ref :=
    (hsqrt_cont.mono fun s (hs : s ∈ uIcc t₁ t_ref) ↦
      (le_min ht₁ ht_ref).trans hs.1).intervalIntegrable
  set c_shift := Real.sqrt (eps t₁) * Real.exp ((α - γ) * ∫ s in t₁..t_ref, Real.sqrt (eps s))
  have hc_pos : 0 < c_shift := mul_pos (Real.sqrt_pos.2 (heps_pos t₁ ht₁)) (Real.exp_pos _)
  refine (Tendsto.const_mul_atTop hc_pos hexp_ref).congr' ?_
  filter_upwards [eventually_ge_atTop (max t₁ t_ref)] with t ht
  have ht_ge_t₁ : t₁ ≤ t := (le_max_left t₁ t_ref).trans ht
  have ht_ge_ref : t_ref ≤ t := (le_max_right t₁ t_ref).trans ht
  have hint_tail : IntervalIntegrable (fun s ↦ Real.sqrt (eps s)) volume t_ref t :=
    (hsqrt_cont.mono fun s (hs : s ∈ uIcc t_ref t) ↦
      (le_min ht_ref (ht_ref.trans ht_ge_ref)).trans hs.1).intervalIntegrable
  have hsplit := (intervalIntegral.integral_add_adjacent_intervals hint_between hint_tail).symm
  have heps_t : 0 < eps t := heps_pos t (ht₁.trans ht_ge_t₁)
  have heps_t₁ : 0 < eps t₁ := heps_pos t₁ ht₁
  rw [integratingFactor_eq_sqrt_div_mul_exp heps_pos heps_c1 ht₁ ht_ge_t₁, hsplit, mul_add,
    Real.exp_add, Real.sqrt_div heps_t₁.le]
  have hid : eps t * (Real.sqrt (eps t₁) / Real.sqrt (eps t)) =
      Real.sqrt (eps t₁) * Real.sqrt (eps t) := by
    have : Real.sqrt (eps t) ≠ 0 := (Real.sqrt_pos.2 heps_t).ne'
    field_simp; rw [Real.sq_sqrt heps_t.le]
  calc c_shift * (Real.sqrt (eps t) * Real.exp ((α - γ) * ∫ s in t_ref..t, Real.sqrt (eps s)))
      = (Real.sqrt (eps t₁) * Real.sqrt (eps t)) *
          (Real.exp ((α - γ) * ∫ s in t₁..t_ref, Real.sqrt (eps s)) *
            Real.exp ((α - γ) * ∫ s in t_ref..t, Real.sqrt (eps s))) := by
        simp only [c_shift]; ring
    _ = eps t * ((Real.sqrt (eps t₁) / Real.sqrt (eps t)) *
          (Real.exp ((α - γ) * ∫ s in t₁..t_ref, Real.sqrt (eps s)) *
            Real.exp ((α - γ) * ∫ s in t_ref..t, Real.sqrt (eps s)))) := by
        rw [← hid]; ring

/-- Under the standing Lyapunov parameter hypotheses together with `lam t * eps t → 0`,
`√(eps t) * exp((α - γ) * ∫_{t_ref}^t √(eps s) ds) → +∞` for some `t_ref ≥ t₀`,
`deriv eps t / eps t ^ (3 / 2) → 0`, `deriv lam t * √(eps t) → 0`, and
`deriv lam t / (lam t * √(eps t)) → 0`, the energy-to-regularization ratio
`lyapunovEnergy Φ β γ eps lam t₀ x t / eps t` converges to `0` and the trajectory `x(t)` converges
strongly to `minNormMinimizer Φ` as `t → +∞`. -/
theorem tendsto_lyapunovEnergy_div_eps_zero_and_trajectory {Φ : H → EReal}
    (hΦ : IsProper Φ) (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous Φ) (hmin : {x : H | IsMinOn Φ univ x}.Nonempty)
    {α β γ a c t₀ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ_lo : α / 2 ≤ γ) (hγ_hi : γ < α)
    (ha : 0 < a) (hc : 0 < c) {eps lam : ℝ → ℝ}
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (heps_pos : ∀ t ≥ t₀, 0 < eps t)
    (hlam_c1 : ContDiffOn ℝ 1 lam (Ici t₀)) (heps_c1 : ContDiffOn ℝ 1 eps (Ici t₀))
    (hdlam : ∀ t > t₀, 0 ≤ deriv lam t) (hdeps : ∀ t > t₀, deriv eps t ≤ 0)
    (heps_lim : Tendsto eps atTop (𝓝 0))
    (hA0 : Tendsto (fun t ↦ lam t * eps t) atTop (𝓝 0)) {x₀ x₁ : H} {x : ℝ → H}
    (hx : IsStrongGlobalSolution Φ α β eps lam t₀ x₀ x₁ x)
    (hassump0 : ∀ᶠ t in atTop,
      deriv (fun s ↦ 1 / Real.sqrt (eps s)) t ≤
        min (2 * γ - α - γ * β * deriv eps t / (2 * eps t)) (α - γ * ((a + 1) / a)))
    (hassump1 : ∀ᶠ t in atTop,
      (2 * γ * (α - γ) + γ / c - 1) * eps t - β * deriv eps t ≤ 0)
    (hassump2 : ∀ᶠ t in atTop,
      2 * β * eps t ^ 2 + (2 - γ * β * Real.sqrt (eps t)) * deriv eps t ≤ 0)
    (hcond1_exp : ∃ t_ref ≥ t₀, Tendsto (fun t ↦ Real.sqrt (eps t) *
      Real.exp ((α - γ) * ∫ s in t_ref..t, Real.sqrt (eps s))) atTop atTop)
    (hcond1_eps : Tendsto (fun t ↦ deriv eps t / eps t ^ ((3 : ℝ) / 2)) atTop (𝓝 0))
    (hcond1_lam_mul : Tendsto (fun t ↦ deriv lam t * Real.sqrt (eps t)) atTop (𝓝 0))
    (hcond1_lam_div : Tendsto (fun t ↦ deriv lam t / (lam t * Real.sqrt (eps t))) atTop (𝓝 0)) :
    Tendsto (fun t ↦ lyapunovEnergy Φ β γ eps lam t₀ x t / eps t) atTop (𝓝 0) ∧
      Tendsto x atTop (𝓝 (minNormMinimizer Φ)) := by
  have hα_sub : 0 < α - γ := sub_pos.2 hγ_hi
  set D : ℝ → ℝ := fun s ↦ (1 / 2 : ℝ) * (deriv eps s / eps s ^ ((3 : ℝ) / 2)) + (α - γ)
  have hD_lim : Tendsto D atTop (𝓝 (α - γ)) := by
    simpa [D] using (hcond1_eps.const_mul (1 / 2 : ℝ)).add_const (α - γ)
  set N : ℝ → ℝ := fun s ↦
    deriv lam s * Real.sqrt (eps s) - deriv eps s / eps s ^ ((3 : ℝ) / 2) +
      γ * (2 * a + c * γ) *
        (2 * (deriv lam s / (lam s * Real.sqrt (eps s))) -
          deriv eps s / eps s ^ ((3 : ℝ) / 2)) ^ 2
  have hN_lim : Tendsto N atTop (𝓝 0) := by
    have hlin := (hcond1_lam_div.const_mul 2).sub hcond1_eps
    simpa [N] using (hcond1_lam_mul.sub hcond1_eps).add
      ((hlin.pow 2).const_mul (γ * (2 * a + c * γ)))
  have hND : Tendsto (fun t ↦ N t / D t) atTop (𝓝 0) := by
    rw [← zero_div (α - γ)]; exact hN_lim.div hD_lim hα_sub.ne'
  have hden_fact : ∀ s ≥ t₀,
      deriv eps s + eps s * dampingRate α γ eps s = eps s ^ ((3 : ℝ) / 2) * D s := by
    intro s hs
    have heps_s : 0 < eps s := heps_pos s hs
    simp only [D]; rw [dampingRate_apply, rpow_three_halves_eq_mul_sqrt heps_s]
    have : eps s ≠ 0 := heps_s.ne'
    field_simp; ring
  have hden_pos : ∀ᶠ s in atTop, 0 < deriv eps s + eps s * dampingRate α γ eps s := by
    filter_upwards [eventually_ge_atTop t₀, (tendsto_order.1 hD_lim).1 0 hα_sub] with s hs hDs
    rw [hden_fact s hs]
    exact mul_pos (Real.rpow_pos_of_pos (heps_pos s hs) _) hDs
  have hratio : Tendsto (fun t ↦
      upperForcingTerm γ a c eps lam t / (deriv eps t + eps t * dampingRate α γ eps t))
      atTop (𝓝 0) := by
    refine hND.congr' ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    have heps_t : 0 < eps t := heps_pos t ht
    have hN_eq : upperForcingTerm γ a c eps lam t / eps t ^ ((3 : ℝ) / 2) = N t := by
      simp only [N]; rw [upperForcingTerm_apply, rpow_three_halves_eq_mul_sqrt heps_t]
      set r := Real.sqrt (eps t)
      have heps_eq : eps t = r ^ 2 := (Real.sq_sqrt heps_t.le).symm
      have hr : r ≠ 0 := (Real.sqrt_pos.2 heps_t).ne'
      have hlam_ne : lam t ≠ 0 := (hlam_pos t ht).ne'
      rw [heps_eq]; field_simp
    rw [hden_fact t ht, ← hN_eq]
    have : eps t ^ ((3 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos heps_t _).ne'
    field_simp
  have hE_div := tendsto_lyapunovEnergy_div_scale_zero hΦ hconv hlsc hmin hα hβ hγ_lo hγ_hi ha hc
    hlam_pos heps_pos heps_pos hlam_c1 heps_c1 heps_c1 hdlam hdeps heps_lim hx
    hassump0 hassump1 hassump2
    (fun t₁ ht₁ ↦ tendsto_eps_mul_integratingFactor_atTop heps_pos heps_c1 ht₁.le hcond1_exp)
    hden_pos hratio
  exact ⟨hE_div, tendsto_minNormMinimizer_of_lyapunovEnergy_div_eps_tendsto_zero hΦ hconv hlsc
    hmin hlam_pos heps_pos heps_lim hA0 hE_div⟩

/-- Under the standing Lyapunov parameter hypotheses together with `lam t * eps t → 0`,
`√(eps t) * exp((α - γ) * ∫_{t_ref}^t √(eps s) ds) → +∞` for some `t_ref ≥ t₀`,
`deriv eps t / eps t ^ (3 / 2) → 0`, `deriv lam t * √(eps t) → 0`, and
`deriv lam t / (lam t * √(eps t)) → 0`, the scaled energy product
`lam t * lyapunovEnergy Φ β γ eps lam t₀ x t`, the energy quotient
`lyapunovEnergy Φ β γ eps lam t₀ x t / lam t`, and the squared proximal displacement
`‖proximalMap Φ (lam t).toNNReal (x t) - x t‖ ^ 2` all converge to `0` as `t → +∞`. -/
theorem tendsto_lam_mul_lyapunovEnergy_zero {Φ : H → EReal}
    (hΦ : IsProper Φ) (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2})
    (hlsc : LowerSemicontinuous Φ) (hmin : {x : H | IsMinOn Φ univ x}.Nonempty)
    {α β γ a c t₀ : ℝ} (hα : 0 < α) (hβ : 0 < β) (hγ_lo : α / 2 ≤ γ) (hγ_hi : γ < α)
    (ha : 0 < a) (hc : 0 < c) {eps lam : ℝ → ℝ}
    (hlam_pos : ∀ t ≥ t₀, 0 < lam t) (heps_pos : ∀ t ≥ t₀, 0 < eps t)
    (hlam_c1 : ContDiffOn ℝ 1 lam (Ici t₀)) (heps_c1 : ContDiffOn ℝ 1 eps (Ici t₀))
    (hdlam : ∀ t > t₀, 0 ≤ deriv lam t) (hdeps : ∀ t > t₀, deriv eps t ≤ 0)
    (heps_lim : Tendsto eps atTop (𝓝 0))
    (hA0 : Tendsto (fun t ↦ lam t * eps t) atTop (𝓝 0)) {x₀ x₁ : H} {x : ℝ → H}
    (hx : IsStrongGlobalSolution Φ α β eps lam t₀ x₀ x₁ x)
    (hassump0 : ∀ᶠ t in atTop,
      deriv (fun s ↦ 1 / Real.sqrt (eps s)) t ≤
        min (2 * γ - α - γ * β * deriv eps t / (2 * eps t)) (α - γ * ((a + 1) / a)))
    (hassump1 : ∀ᶠ t in atTop,
      (2 * γ * (α - γ) + γ / c - 1) * eps t - β * deriv eps t ≤ 0)
    (hassump2 : ∀ᶠ t in atTop,
      2 * β * eps t ^ 2 + (2 - γ * β * Real.sqrt (eps t)) * deriv eps t ≤ 0)
    (hcond1_exp : ∃ t_ref ≥ t₀, Tendsto (fun t ↦ Real.sqrt (eps t) *
      Real.exp ((α - γ) * ∫ s in t_ref..t, Real.sqrt (eps s))) atTop atTop)
    (hcond1_eps : Tendsto (fun t ↦ deriv eps t / eps t ^ ((3 : ℝ) / 2)) atTop (𝓝 0))
    (hcond1_lam_mul : Tendsto (fun t ↦ deriv lam t * Real.sqrt (eps t)) atTop (𝓝 0))
    (hcond1_lam_div : Tendsto (fun t ↦ deriv lam t / (lam t * Real.sqrt (eps t))) atTop (𝓝 0)) :
    Tendsto (fun t ↦ lam t * lyapunovEnergy Φ β γ eps lam t₀ x t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ lyapunovEnergy Φ β γ eps lam t₀ x t / lam t) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ ‖proximalMap Φ (lam t).toNNReal (x t) - x t‖ ^ 2) atTop (𝓝 0) := by
  have hα_sub : 0 < α - γ := sub_pos.2 hγ_hi
  set D : ℝ → ℝ := fun s ↦
    (α - γ) - (1 / 2 : ℝ) * (deriv eps s / eps s ^ ((3 : ℝ) / 2)) -
      deriv lam s / (lam s * Real.sqrt (eps s))
  have hD_lim : Tendsto D atTop (𝓝 (α - γ)) := by
    have h1 := (tendsto_const_nhds (x := α - γ)).sub (hcond1_eps.const_mul (1 / 2 : ℝ))
    simpa [D] using h1.sub hcond1_lam_div
  set N : ℝ → ℝ := fun s ↦
    (deriv lam s * Real.sqrt (eps s)) * (lam s * eps s) -
      (deriv eps s / eps s ^ ((3 : ℝ) / 2)) * (lam s * eps s) +
      γ * (2 * a + c * γ) *
        (4 * (deriv lam s * Real.sqrt (eps s)) * (deriv lam s / (lam s * Real.sqrt (eps s))) -
          4 * (deriv lam s * Real.sqrt (eps s)) * (deriv eps s / eps s ^ ((3 : ℝ) / 2)) +
          (deriv eps s / eps s ^ ((3 : ℝ) / 2)) ^ 2 * (lam s * eps s))
  have hN_lim : Tendsto N atTop (𝓝 0) := by
    have hquad := (((hcond1_lam_mul.const_mul 4).mul hcond1_lam_div).sub
      ((hcond1_lam_mul.const_mul 4).mul hcond1_eps)).add ((hcond1_eps.pow 2).mul hA0)
    simpa [N] using ((hcond1_lam_mul.mul hA0).sub (hcond1_eps.mul hA0)).add
      (hquad.const_mul (γ * (2 * a + c * γ)))
  have hND : Tendsto (fun t ↦ N t / D t) atTop (𝓝 0) := by
    rw [← zero_div (α - γ)]; exact hN_lim.div hD_lim hα_sub.ne'
  set v : ℝ → ℝ := fun s ↦ (lam s)⁻¹
  have hv_c1 : ContDiffOn ℝ 1 v (Ici t₀) := hlam_c1.inv fun t ht ↦ (hlam_pos t ht).ne'
  have hden_fact : ∀ s > t₀,
      deriv v s + v s * dampingRate α γ eps s = (Real.sqrt (eps s) / lam s) * D s := by
    intro s hs
    have heps_s : 0 < eps s := heps_pos s hs.le
    have hlam_s : 0 < lam s := hlam_pos s hs.le
    have hdv : deriv v s = -deriv lam s / (lam s) ^ 2 :=
      ((hasDerivAt_of_contDiffOn_gt hlam_c1 hs).1.inv hlam_s.ne').deriv
    simp only [v, D] at hdv ⊢
    rw [hdv, dampingRate_apply, rpow_three_halves_eq_mul_sqrt heps_s]
    set r := Real.sqrt (eps s)
    have heps_eq : eps s = r ^ 2 := (Real.sq_sqrt heps_s.le).symm
    have hr : r ≠ 0 := (Real.sqrt_pos.2 heps_s).ne'
    have h3 : lam s ≠ 0 := hlam_s.ne'
    rw [heps_eq]; field_simp; ring
  have hden_pos : ∀ᶠ s in atTop, 0 < deriv v s + v s * dampingRate α γ eps s := by
    filter_upwards [eventually_gt_atTop t₀, (tendsto_order.1 hD_lim).1 0 hα_sub] with s hs hDs
    rw [hden_fact s hs]
    exact mul_pos (div_pos (Real.sqrt_pos.2 (heps_pos s hs.le)) (hlam_pos s hs.le)) hDs
  have hratio : Tendsto (fun t ↦
      upperForcingTerm γ a c eps lam t / (deriv v t + v t * dampingRate α γ eps t))
      atTop (𝓝 0) := by
    refine hND.congr' ?_
    filter_upwards [eventually_gt_atTop t₀] with t ht
    have heps_t : 0 < eps t := heps_pos t ht.le
    have hlam_t : 0 < lam t := hlam_pos t ht.le
    have hN_eq : (lam t / Real.sqrt (eps t)) * upperForcingTerm γ a c eps lam t = N t := by
      simp only [N]; rw [upperForcingTerm_apply, rpow_three_halves_eq_mul_sqrt heps_t]
      set r := Real.sqrt (eps t)
      have heps_eq : eps t = r ^ 2 := (Real.sq_sqrt heps_t.le).symm
      have hr : r ≠ 0 := (Real.sqrt_pos.2 heps_t).ne'
      have h3 : lam t ≠ 0 := hlam_t.ne'
      rw [heps_eq]; field_simp; ring
    rw [hden_fact t ht, ← hN_eq]
    have h1 : Real.sqrt (eps t) ≠ 0 := (Real.sqrt_pos.2 heps_t).ne'
    have h2 : lam t ≠ 0 := hlam_t.ne'
    field_simp
  have hvΓ_top :
      ∀ t₁ > t₀, Tendsto (fun t ↦ v t * integratingFactor α γ eps t₁ t) atTop atTop := by
    intro t₁ ht₁
    have hepsΓ_top := tendsto_eps_mul_integratingFactor_atTop heps_pos heps_c1 ht₁.le hcond1_exp
    have hinv_prod := tendsto_inv_atTop_of_pos_of_tendsto_zero
      ((eventually_ge_atTop t₀).mono fun t ht ↦ mul_pos (hlam_pos t ht) (heps_pos t ht)) hA0
    have hprod_top : Tendsto
        (fun t ↦ (eps t * integratingFactor α γ eps t₁ t) * (lam t * eps t)⁻¹) atTop atTop := by
      rw [tendsto_atTop]; intro B
      filter_upwards [hepsΓ_top.eventually_ge_atTop (max B 1),
        hinv_prod.eventually_ge_atTop 1] with t ht₁' ht₂'
      have : 0 ≤ max B 1 := le_trans zero_le_one (le_max_right B 1)
      nlinarith [le_max_left B 1]
    refine hprod_top.congr' ?_
    filter_upwards [eventually_ge_atTop t₀] with t ht
    simp only [v]
    have h1 : eps t ≠ 0 := (heps_pos t ht).ne'
    have h2 : lam t ≠ 0 := (hlam_pos t ht).ne'
    field_simp
  have hlamE_lim : Tendsto (fun t ↦ lam t * lyapunovEnergy Φ β γ eps lam t₀ x t) atTop (𝓝 0) := by
    have hw := tendsto_lyapunovEnergy_div_scale_zero hΦ hconv hlsc hmin hα hβ hγ_lo hγ_hi ha hc
      hlam_pos heps_pos (fun t ht ↦ inv_pos.2 (hlam_pos t ht)) hlam_c1 heps_c1 hv_c1 hdlam hdeps
      heps_lim hx hassump0 hassump1 hassump2 hvΓ_top hden_pos hratio
    simpa only [v, div_inv_eq_mul, mul_comm] using hw
  have hE_div_lam :
      Tendsto (fun t ↦ lyapunovEnergy Φ β γ eps lam t₀ x t / lam t) atTop (𝓝 0) := by
    set s₀ := t₀ + 1
    have hs₀_gt : t₀ < s₀ := by simp only [s₀]; linarith
    have hs₀_pos : 0 < lam s₀ := hlam_pos s₀ hs₀_gt.le
    have hmaj : Tendsto
        (fun t ↦ (lam t * lyapunovEnergy Φ β γ eps lam t₀ x t) / (lam s₀) ^ 2) atTop (𝓝 0) := by
      simpa using hlamE_lim.div_const ((lam s₀) ^ 2)
    refine squeeze_zero' ?_ ?_ hmaj
    · filter_upwards [eventually_ge_atTop s₀] with t ht
      have ht_le : t₀ ≤ t := (hs₀_gt.trans_le ht).le
      exact div_nonneg
        (lyapunovEnergy_nonneg hΦ hconv hlsc β γ t₀ x (hlam_pos t ht_le) (heps_pos t ht_le))
        (hlam_pos t ht_le).le
    · filter_upwards [eventually_ge_atTop s₀] with t ht
      have ht_le : t₀ ≤ t := (hs₀_gt.trans_le ht).le
      have hlam_t : 0 < lam t := hlam_pos t ht_le
      have hE_nn := lyapunovEnergy_nonneg hΦ hconv hlsc β γ t₀ x hlam_t (heps_pos t ht_le)
      have hdlam_int : IntervalIntegrable (deriv lam) volume s₀ t :=
        ((continuousOn_deriv_of_contDiffOn_Ioi hlam_c1).mono
          (by rw [uIcc_of_le ht]; exact fun s hs ↦ hs₀_gt.trans_le hs.1)).intervalIntegrable
      have hftc : (∫ s in s₀..t, deriv lam s) = lam t - lam s₀ :=
        intervalIntegral.integral_eq_sub_of_hasDerivAt
          (fun s hs ↦ (hasDerivAt_of_contDiffOn_gt hlam_c1
            (by rw [uIcc_of_le ht] at hs; exact hs₀_gt.trans_le hs.1)).1) hdlam_int
      have hle_lam : lam s₀ ≤ lam t := by
        have hnn := intervalIntegral.integral_nonneg (μ := volume) ht fun s hs ↦
          hdlam s (hs₀_gt.trans_le hs.1)
        linarith
      calc lyapunovEnergy Φ β γ eps lam t₀ x t / lam t
          = (lam t * lyapunovEnergy Φ β γ eps lam t₀ x t) / (lam t) ^ 2 := by
            have : lam t ≠ 0 := hlam_t.ne'; field_simp
        _ ≤ (lam t * lyapunovEnergy Φ β γ eps lam t₀ x t) / (lam s₀) ^ 2 :=
            div_le_div_of_nonneg_left (mul_nonneg hlam_t.le hE_nn) (by positivity)
              (pow_le_pow_left₀ hs₀_pos.le hle_lam 2)
  have hprox_step :
      Tendsto (fun t ↦ ‖proximalMap Φ (lam t).toNNReal (x t) - x t‖ ^ 2) atTop (𝓝 0) := by
    have hmaj : Tendsto (fun t ↦
        2 * (lam t * lyapunovEnergy Φ β γ eps lam t₀ x t) +
          (lam t * eps t) * ‖minNormMinimizer Φ‖ ^ 2) atTop (𝓝 0) := by
      simpa using (hlamE_lim.const_mul 2).add (hA0.mul_const (‖minNormMinimizer Φ‖ ^ 2))
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ sq_nonneg _) ?_ hmaj
    filter_upwards [eventually_ge_atTop t₀] with t ht
    exact ((moreauEnvelope_and_trajectory_bounds_of_lyapunovEnergy hΦ hconv hlsc hmin
      β γ t₀ x (hlam_pos t ht) (heps_pos t ht)).2.2.1).trans_eq (by ring)
  exact ⟨hlamE_lim, hE_div_lam, hprox_step⟩

end EnergyRatiosAndProducts

end Papers.arxiv_2303_09980
