module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Max-Olivier Hongler, Renaud Rivier, "An
   exact bandit model for the risk-volatility tradeoff", arXiv:2311.13461,
   https://arxiv.org/abs/2311.13461. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13461.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.MonotoneConvergence
import Papers.arxiv_2311_13461.ResolventODE
import TauCeti.Topology.Order.MonotoneConvergence

/-!
# Monotonicity, Errata Counterexamples, and Regularized Smooth-Fit Barriers

This module continues Section 2 of Max-Olivier Hongler and Renaud Rivier, *An exact bandit model
for the risk-volatility tradeoff* (`arXiv:2311.13461v1`), under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.«arxiv-2311.13461».gittinsAnalyticFormula_mul_alpha_eq`,
  `Papers.«arxiv-2311.13461».reward_lt_alpha_mul_gittinsAnalyticFormula`,
  `Papers.«arxiv-2311.13461».hasDerivAt_gittinsAnalyticFormula`,
  `Papers.«arxiv-2311.13461».strictMono_gittinsAnalyticFormula`: integration-by-parts identity,
  strict reward dominance $h < \alpha M_\alpha$, exact derivative formula, and strict
  monotonicity of `gittinsAnalyticFormula`.
* `Papers.«arxiv-2311.13461».errata_paperSignedResolventCandidate_bm_ne`,
  `Papers.«arxiv-2311.13461».errata_neg_resolventSolution_bm_wronskian_neg`: counterexamples
  verifying the resolvent sign discrepancy in `arXiv:2311.13461v1` (`BAND_MR.tex:455, 502, 514`).
* `Papers.«arxiv-2311.13461».deriv_resolventSolution_abs_le`,
  `Papers.«arxiv-2311.13461».smoothFitBarrier`,
  `Papers.«arxiv-2311.13461».smoothFitBarrierReg`,
  `Papers.«arxiv-2311.13461».smoothFitBarrierReg_spec`,
  `Papers.«arxiv-2311.13461».contDiff_smoothFitBarrierReg`,
  `Papers.«arxiv-2311.13461».smoothFitBarrierReg_nonneg`,
  `Papers.«arxiv-2311.13461».exists_c2_bound_smoothFitBarrierReg`,
  `Papers.«arxiv-2311.13461».exists_generator_bound_smoothFitBarrierReg`: uniform derivative bound
  $|p_\alpha'| \le M_{h'}/\alpha_0$ and $C^2$-regularized smooth-fit barriers for Karatzas's
  verification proof.

## Source correspondence

* `BAND_MR.tex:445, 455, 472, 502, 514`: `errata_paperSignedResolventCandidate_bm_ne`,
  `errata_neg_resolventSolution_bm_wronskian_neg`.
* `BAND_MR.tex:436-485` (`\label{KARA}`, `\label{ALTERF}`):
  `gittinsAnalyticFormula_mul_alpha_eq`, `reward_lt_alpha_mul_gittinsAnalyticFormula`,
  `hasDerivAt_gittinsAnalyticFormula`, `strictMono_gittinsAnalyticFormula`,
  `deriv_resolventSolution_abs_le`, `smoothFitBarrier`, `smoothFitBarrierReg`,
  `smoothFitBarrierReg_spec`.
-/

public section

namespace Papers.arxiv_2311_13461

open Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped NNReal ENNReal Topology ContDiff

private lemma contDiff2_of_deriv2 {f d1 d2 : ℝ → ℝ} (h1 : ∀ x, HasDerivAt f (d1 x) x)
    (h2 : ∀ x, HasDerivAt d1 (d2 x) x) (hc : Continuous d2) : ContDiff ℝ 2 f := by
  have hd1 : deriv f = d1 := funext fun x ↦ (h1 x).deriv
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  exact ⟨fun x ↦ (h1 x).differentiableAt, by simp, contDiff_one_iff_deriv.mpr
    ⟨fun x ↦ (hd1 ▸ h2 x).differentiableAt, by simpa [hd1, funext fun x ↦ (h2 x).deriv] using hc⟩⟩

private lemma deriv_comp_neg_apply {u : ℝ → ℝ} (hu : Differentiable ℝ u) (x : ℝ) :
    deriv (fun y ↦ u (-y)) x = -deriv u (-x) :=
  (((hu (-x)).hasDerivAt.scomp x (hasDerivAt_neg x)).congr_deriv (by simp)).deriv

private lemma isBounded_range_of_abs_le {f : ℝ → ℝ} {B : ℝ} (h : ∀ x, |f x| ≤ B) :
    Bornology.IsBounded (range f) :=
  (Metric.isBounded_iff_subset_closedBall 0).mpr
    ⟨B, by rintro _ ⟨x, rfl⟩; simpa [Metric.mem_closedBall, Real.dist_eq] using h x⟩

private lemma abs_le_of_bounded {f : ℝ → ℝ} (h : Bornology.IsBounded (range f)) :
    ∃ B : ℝ, ∀ x, |f x| ≤ B :=
  let ⟨B, hB⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp h
  ⟨B, fun x ↦ by simpa [Metric.mem_closedBall, Real.dist_eq] using hB ⟨x, rfl⟩⟩

private lemma exists_lt_add_of_deriv_pos {f : ℝ → ℝ} {x₀ : ℝ}
    (hf : DifferentiableAt ℝ f x₀) (hd : 0 < deriv f x₀) :
    ∀ b > 0, ∃ t ∈ Ioo 0 b, f x₀ < f (x₀ + t) := fun _ hb ↦ by
  obtain ⟨t, ht_sl, ht_m⟩ := ((hf.hasDerivAt.tendsto_slope_zero_right.eventually
    (Ioi_mem_nhds hd)).and (Ioo_mem_nhdsGT hb)).exists
  rw [smul_eq_mul] at ht_sl
  exact ⟨t, ht_m, by linarith [pos_of_mul_pos_right ht_sl (inv_nonneg.mpr ht_m.1.le)]⟩

private lemma wronskian_comp_neg {φ η : ℝ → ℝ} (hφ : Differentiable ℝ φ)
    (hη : Differentiable ℝ η) (y : ℝ) :
    wronskian (fun z ↦ η (-z)) (fun z ↦ φ (-z)) y = wronskian φ η (-y) := by
  rw [wronskian_apply, wronskian_apply, deriv_comp_neg_apply hη y, deriv_comp_neg_apply hφ y]
  ring

private lemma integrableOn_Iic_of_comp_neg {f : ℝ → ℝ} {x : ℝ}
    (hf : IntegrableOn (fun s ↦ f (-s)) (Ioi (-x))) : IntegrableOn f (Iic x) := by
  simpa [Function.comp_def, neg_Ici] using
    ((Measure.measurePreserving_neg volume).integrableOn_comp_preimage
      (Homeomorph.neg ℝ).measurableEmbedding (f := fun s ↦ f (-s)) (s := Ici (-x))).mpr
      (hf.congr_set_ae Ioi_ae_eq_Ici.symm)

private lemma integrableOn_Ioi_of_hasDerivAt_nonpos {g g' : ℝ → ℝ} (z : ℝ)
    (hgd : ∀ s, HasDerivAt g (g' s) s) (hg'_pos : ∀ s, 0 < g' s) (hg_le : ∀ s, g s ≤ 0) :
    IntegrableOn g' (Ioi z) ∧ ∫ s in Ioi z, g' s ≤ -g z := by
  have hg_mono : Monotone g :=
    (strictMono_of_deriv_pos fun s ↦ by rw [(hgd s).deriv]; exact hg'_pos s).monotone
  have ht_neg : Tendsto (fun s ↦ -g s) atTop (𝓝 (⨅ t : Ici (0 : ℝ), -g t)) :=
    TauCeti.tendsto_atTop_ciInf_of_antitoneOn_Ici (fun _ _ _ _ hab ↦ neg_le_neg (hg_mono hab))
      ⟨0, by rintro _ ⟨t, -, rfl⟩; linarith [hg_le t]⟩
  have hL : 0 ≤ ⨅ t : Ici (0 : ℝ), -g t :=
    ge_of_tendsto ht_neg (Eventually.of_forall fun s ↦ by linarith [hg_le s])
  have ht : Tendsto g atTop (𝓝 (-(⨅ t : Ici (0 : ℝ), -g t))) := by simpa using ht_neg.neg
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun s _ ↦ hgd s) (fun s _ ↦ (hg'_pos s).le) ht, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun s _ ↦ hgd s) (fun s _ ↦ (hg'_pos s).le) ht]
  linarith

private lemma abs_setIntegral_mul_le {S : Set ℝ} {f g : ℝ → ℝ} {M : ℝ} (hM : ∀ s, |f s| ≤ M)
    (hg_nn : ∀ s, 0 ≤ g s) (hfg : IntegrableOn (fun s ↦ f s * g s) S) (hg : IntegrableOn g S) :
    |∫ s in S, f s * g s| ≤ M * ∫ s in S, g s := by
  rw [← Real.norm_eq_abs, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans (integral_mono hfg.norm (hg.const_mul M) ?_)
  intro s; change |f s * g s| ≤ M * g s; rw [abs_mul, abs_of_nonneg (hg_nn s)]
  exact mul_le_mul_of_nonneg_right (hM s) (hg_nn s)

private lemma abs_deriv_le_of_isAdmissible {h : ℝ → ℝ} {α k K : ℝ}
    (hadm : IsAdmissibleRewardStructure h α k K) : ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ x, |deriv h x| ≤ M₁ :=
  let ⟨M₁, hM₁⟩ := abs_le_of_bounded hadm.2.2.2.2.2.1
  ⟨max M₁ 0, le_max_right _ _, fun x ↦ (hM₁ x).trans (le_max_left _ _)⟩

private lemma tendsto_mul_zero_of_bounded {l : Filter ℝ} {f v : ℝ → ℝ} {M : ℝ}
    (hM : ∀ s, |f s| ≤ M) (hv : Tendsto v l (𝓝 0)) : Tendsto (f * v) l (𝓝 0) :=
  squeeze_zero_norm (fun s ↦ (norm_mul (f s) (v s)).le.trans
    (mul_le_mul_of_nonneg_right (by simpa [Real.norm_eq_abs] using hM s) (norm_nonneg (v s))))
    (by simpa [mul_zero] using (tendsto_zero_iff_norm_tendsto_zero.mp hv).const_mul M)

private lemma tendsto_neg_deriv_phi_div_wronskian_atTop {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ}
    {φ η : ℝ → ℝ} (hσ : 0 < σ) (hα : 0 < α) (hμ : Continuous μ)
    (hlin : ∃ C₀ C₁, ∀ x, |μ x| ≤ C₀ + C₁ * |x|)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (hφ0 : 0 < φ 0) (hη0 : 0 < η 0) :
    Tendsto (fun s ↦ -deriv φ s / wronskian φ η s) atTop (𝓝 0) := by
  have hφ := hhom.phi_pos_and_deriv_neg hσ hα hφ0; have hη := hhom.eta_pos_and_deriv_pos hσ hα hη0
  have hW := wronskian_pos_of_pos hσ hα hhom hφ0 hη0
  refine squeeze_zero_norm (fun s ↦ ?_)
    (hhom.tendsto_abs_eta_atTop hσ hα hμ hlin).inv_tendsto_atTop
  have hndφ : 0 < -deriv φ s := by linarith [(hφ s).2]
  rw [Real.norm_eq_abs, abs_of_pos (div_pos hndφ (hW s))]
  change -deriv φ s / wronskian φ η s ≤ |η s|⁻¹; rw [abs_of_pos (hη s).1]
  exact (div_le_div_of_nonneg_left hndφ.le (mul_pos hndφ (hη s).1)
    (by rw [wronskian_apply]; nlinarith [(hφ s).1, (hη s).2])).trans_eq
    (by field_simp [(hφ s).2.ne, (hη s).1.ne'])

private lemma deriv_phi_contDiff_two {σ : ℝ} {μ : ℝ → ℝ} {α : ℝ} {φ : ℝ → ℝ}
    (hσ : 0 < σ) (hμ : ContDiff ℝ 1 μ) (hφ_cd : ContDiff ℝ 2 φ)
    (hφ_ode : ∀ x, discountedGenerator σ μ α φ x = 0) : ContDiff ℝ 2 (deriv φ) := by
  have hcd_dφ1 := (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) φ from hφ_cd)).2.2
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_deriv]
  refine ⟨hcd_dφ1.differentiable one_ne_zero, by simp, ?_⟩
  rw [funext (discountedGenerator_eq_zero_deriv2 hσ hφ_ode)]
  exact (contDiff_const.mul (hφ_cd.of_le one_le_two)).sub
    (((contDiff_const.mul hμ).div_const _).mul hcd_dφ1)

private lemma phi_deriv2_ode_and_sign_of_pos {σ : ℝ} {μ : ℝ → ℝ} {α α₀ β : ℝ} {φ η : ℝ → ℝ}
    (hσ : 0 < σ) (hα : 0 < α) (hμ : ContDiff ℝ 1 μ)
    (hK : SatisfiesKaratzasDriftCondition μ α α₀ β)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (hφ0 : 0 < φ 0) :
    let ψ : ℝ → ℝ := fun x ↦ -deriv φ x
    ContDiff ℝ 2 ψ ∧ (∀ x, 0 < ψ x) ∧ (∀ x, deriv ψ x ≤ 0) ∧
      (∀ x, discountedGenerator σ μ α ψ x = -deriv μ x * ψ x) := by
  have hiff := satisfiesHomogeneousBoundaryODE_iff.mp hhom
  have hφ := hhom.phi_pos_and_deriv_neg hσ hα hφ0
  have hdφ_cd := deriv_phi_contDiff_two hσ hμ hiff.1 hiff.2.2.1
  let ψ : ℝ → ℝ := fun x ↦ -deriv φ x
  have hψ_pos : ∀ x, 0 < ψ x := fun x ↦ by dsimp [ψ]; linarith [(hφ x).2]
  have hψ_gen : ∀ x, discountedGenerator σ μ α ψ x = -deriv μ x * ψ x := fun x ↦ by
    have hd_rhs : HasDerivAt (fun y ↦ (2 * α / σ ^ 2) * φ y - (2 * μ y / σ ^ 2) * deriv φ y)
        ((2 * α / σ ^ 2) * deriv φ x - ((2 * deriv μ x / σ ^ 2) * deriv φ x +
          (2 * μ x / σ ^ 2) * deriv (deriv φ) x)) x :=
      ((hiff.1.differentiable two_ne_zero x).hasDerivAt.const_mul _).sub
        ((((hμ.differentiable one_ne_zero x).hasDerivAt.const_mul 2).div_const (σ ^ 2)).mul
          (hdφ_cd.differentiable two_ne_zero x).hasDerivAt)
    have hdψ1 : ∀ y, deriv ψ y = -deriv (deriv φ) y := fun y ↦
      (hdφ_cd.differentiable two_ne_zero y).hasDerivAt.neg.deriv
    have hfun : deriv (deriv φ) = fun y ↦ (2 * α / σ ^ 2) * φ y - (2 * μ y / σ ^ 2) * deriv φ y :=
      funext (discountedGenerator_eq_zero_deriv2 hσ hiff.2.2.1)
    have hdψ2 : deriv (deriv ψ) x = -deriv (deriv (deriv φ)) x := by
      rw [show deriv ψ = fun y ↦ -deriv (deriv φ) y from funext hdψ1]
      exact (hdφ_cd.differentiable_deriv_two x).hasDerivAt.neg.deriv
    rw [discountedGenerator_apply, hdψ2, hdψ1 x, hfun, hd_rhs.deriv, hfun]
    dsimp [ψ]; field_simp [pow_ne_zero 2 hσ.ne']; ring
  refine ⟨hdφ_cd.neg, hψ_pos, fun x₀ ↦ ?_, hψ_gen⟩; by_contra! hd_pos
  obtain ⟨t, ht_in, hψ_inc⟩ := exists_lt_add_of_deriv_pos
    (hdφ_cd.neg.differentiable two_ne_zero x₀) hd_pos 1 zero_lt_one
  have hψ_ge : ∀ R ≥ x₀ + t, ψ (x₀ + t) ≤ ψ R := fun R hR ↦ by
    obtain ⟨xm, hxm, hmax⟩ := isCompact_Icc.exists_isMaxOn
      ⟨x₀, left_mem_Icc.mpr (by linarith [ht_in.1])⟩ hdφ_cd.neg.continuous.continuousOn
    have hlo : x₀ < xm := lt_of_le_of_ne hxm.1 fun he ↦ by
      subst he; exact hψ_inc.not_ge (hmax ⟨by linarith [ht_in.1], hR⟩)
    obtain rfl : xm = R := by
      by_contra hne
      have hlt0 := discountedGenerator_lt_zero_of_isLocalMax (σ := σ) (μ := μ) hK.1 hdφ_cd.neg
        ((hmax.of_subset Ioo_subset_Icc_self).isLocalMax
          (Ioo_mem_nhds hlo (lt_of_le_of_ne hxm.2 hne))) (hψ_pos xm)
      have hg := hψ_gen xm; rw [discountedGenerator_apply] at hlt0 hg
      nlinarith [(hK.2.2 xm).1, hψ_pos xm]
    exact hmax ⟨by linarith [ht_in.1], hR⟩
  let c := ψ (x₀ + t); let R := (x₀ + t) + (φ (x₀ + t) + 1) / c
  have hc_pos : 0 < c := hψ_pos (x₀ + t)
  have hxR : x₀ + t ≤ R :=
    le_add_of_nonneg_right (div_pos (by linarith [(hφ (x₀ + t)).1]) hc_pos).le
  have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun y _ ↦ (hiff.1.differentiable two_ne_zero y).hasDerivAt)
    ((hiff.1.continuous_deriv one_le_two).intervalIntegrable (x₀ + t) R)
  have hint_le := intervalIntegral.integral_mono_on hxR
    ((hiff.1.continuous_deriv one_le_two).intervalIntegrable _ _)
    (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ -c) volume (x₀ + t) R)
    fun y hy ↦ by have h1 : c ≤ ψ y := hψ_ge y hy.1; dsimp [ψ] at h1; linarith
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint_le
  have hmul : (R - (x₀ + t)) * (-c) = -(φ (x₀ + t) + 1) := by
    dsimp [R]; field_simp [hc_pos.ne']; ring
  linarith [(hφ R).1, hint_eq, hint_le, hmul]

private lemma integral_neg_deriv_phi_div_wronskian_le_of_pos {σ : ℝ} {μ : ℝ → ℝ} {α α₀ β : ℝ}
    {φ η : ℝ → ℝ} (hσ : 0 < σ) (hα : 0 < α) (hμ : ContDiff ℝ 1 μ)
    (hK : SatisfiesKaratzasDriftCondition μ α α₀ β)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (hφ0 : 0 < φ 0) (hη0 : 0 < η 0) (z : ℝ) :
    IntegrableOn (fun s ↦ -deriv φ s / wronskian φ η s) (Ioi z) ∧
      ∫ s in Ioi z, -deriv φ s / wronskian φ η s ≤
        (σ ^ 2 / (2 * α₀)) * (deriv (deriv φ) z / wronskian φ η z) := by
  obtain ⟨hψ_cd, hψ_pos, hψ_anti, hψ_gen⟩ := phi_deriv2_ode_and_sign_of_pos hσ hα hμ hK hhom hφ0
  let ψ : ℝ → ℝ := fun x ↦ -deriv φ x; have hφ := hhom.phi_pos_and_deriv_neg hσ hα hφ0
  have hW := wronskian_pos_of_pos hσ hα hhom hφ0 hη0; have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  let g : ℝ → ℝ := fun s ↦ deriv ψ s / wronskian φ η s
  let g' : ℝ → ℝ := fun s ↦ 2 * (α - deriv μ s) * ψ s / (σ ^ 2 * wronskian φ η s)
  have hg_hd : ∀ s, HasDerivAt g (g' s) s := fun s ↦ by
    have hWs := (hW s).ne'
    have hd2 : deriv (deriv ψ) s =
        (2 * (α - deriv μ s) / σ ^ 2) * ψ s - (2 * μ s / σ ^ 2) * deriv ψ s := by
      have h0 := hψ_gen s; rw [discountedGenerator_apply] at h0
      field_simp [hσ2] at h0 ⊢; linarith
    exact ((hd2 ▸ (hψ_cd.differentiable_deriv_two s).hasDerivAt).div
      (hhom.hasDerivAt_wronskian hσ s) hWs).congr_deriv
      (by dsimp [g']; field_simp [hσ2, hWs]; ring)
  obtain ⟨hint_g', hint_le⟩ := integrableOn_Ioi_of_hasDerivAt_nonpos z hg_hd
    (fun s ↦ div_pos (mul_pos (mul_pos zero_lt_two (lt_of_lt_of_le hK.1 (hK.2.2 s).1)) (hψ_pos s))
      (mul_pos (sq_pos_of_pos hσ) (hW s)))
    fun s ↦ div_nonpos_of_nonpos_of_nonneg (hψ_anti s) (hW s).le
  have hdom : ∀ s, ‖-deriv φ s / wronskian φ η s‖ ≤ (σ ^ 2 / (2 * α₀)) * g' s := fun s ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith [(hφ s).2]) (hW s).le)]
    have hnum : 2 * α₀ * ψ s ≤ 2 * (α - deriv μ s) * ψ s :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hK.2.2 s).1 zero_le_two)
        (hψ_pos s).le
    have hden : 0 < σ ^ 2 * wronskian φ η s := mul_pos (sq_pos_of_pos hσ) (hW s)
    calc -deriv φ s / wronskian φ η s
        = (σ ^ 2 / (2 * α₀)) * (2 * α₀ * ψ s / (σ ^ 2 * wronskian φ η s)) := by
          dsimp [ψ]; field_simp [hσ2, hK.1.ne', (hW s).ne']
      _ ≤ (σ ^ 2 / (2 * α₀)) * g' s := by
          have hfac : 0 ≤ σ ^ 2 / (2 * α₀) := by positivity [hK.1.le]
          dsimp [g']; gcongr
  have hiff := satisfiesHomogeneousBoundaryODE_iff.mp hhom
  have hint_ker : IntegrableOn (fun s ↦ -deriv φ s / wronskian φ η s) (Ioi z) :=
    (hint_g'.const_mul (σ ^ 2 / (2 * α₀))).mono'
      (((hiff.1.continuous_deriv one_le_two).neg.div (continuous_wronskian_of_hom hhom)
        fun s ↦ (hW s).ne').aestronglyMeasurable) (Eventually.of_forall hdom)
  have hdψz : deriv ψ z = -deriv (deriv φ) z :=
    ((deriv_phi_contDiff_two hσ hμ hiff.1 hiff.2.2.1).differentiable
      two_ne_zero z).hasDerivAt.neg.deriv
  refine ⟨hint_ker, (integral_mono hint_ker (hint_g'.const_mul _) fun s ↦ ?_).trans
      ((integral_const_mul _ _).trans_le ((mul_le_mul_of_nonneg_left hint_le
        (div_nonneg (sq_nonneg σ) (by linarith [hK.1] : 0 ≤ 2 * α₀))).trans_eq
        (by dsimp [g]; rw [hdψz, neg_div, neg_neg])))⟩
  have h1 := hdom s
  rwa [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (by linarith [(hφ s).2]) (hW s).le)] at h1

private lemma integral_deriv_eta_div_wronskian_le_of_pos {σ : ℝ} {μ : ℝ → ℝ} {α α₀ β : ℝ}
    {φ η : ℝ → ℝ} (hσ : 0 < σ) (hα : 0 < α) (hμ : ContDiff ℝ 1 μ)
    (hK : SatisfiesKaratzasDriftCondition μ α α₀ β)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (hφ0 : 0 < φ 0) (hη0 : 0 < η 0) (z : ℝ) :
    IntegrableOn (fun s ↦ deriv η s / wronskian φ η s) (Iic z) ∧
      ∫ s in Iic z, deriv η s / wronskian φ η s ≤
        (σ ^ 2 / (2 * α₀)) * (deriv (deriv η) z / wronskian φ η z) := by
  have hK_rev : SatisfiesKaratzasDriftCondition (fun y ↦ -μ (-y)) α α₀ β :=
    ⟨hK.1, hK.2.1, fun y ↦ by
      have hd : deriv (fun t ↦ -μ (-t)) y = deriv μ (-y) :=
        (((hμ.differentiable one_ne_zero (-y)).hasDerivAt.scomp y
          (hasDerivAt_neg y)).neg.congr_deriv (by ring)).deriv
      rw [hd]; exact hK.2.2 (-y)⟩
  obtain ⟨hint_r, hle_r⟩ := integral_neg_deriv_phi_div_wronskian_le_of_pos hσ hα
    ((hμ.comp contDiff_neg).neg) hK_rev (satisfiesHomogeneousBoundaryODE_reflect hhom)
    (by simpa using hη0) (by simpa using hφ0) (-z)
  have hiff := satisfiesHomogeneousBoundaryODE_iff.mp hhom
  have hd_eq : ∀ y, -deriv (fun t ↦ η (-t)) y = deriv η (-y) := fun y ↦ by
    rw [deriv_comp_neg_apply (hiff.2.1.differentiable two_ne_zero) y, neg_neg]
  simp only [wronskian_comp_neg (hiff.1.differentiable two_ne_zero)
    (hiff.2.1.differentiable two_ne_zero), hd_eq] at hint_r hle_r
  have hd2_eq : deriv (deriv (fun t ↦ η (-t))) (-z) = deriv (deriv η) z := by
    rw [show deriv (fun t ↦ η (-t)) = fun y ↦ -deriv η (-y) from
      funext (deriv_comp_neg_apply (hiff.2.1.differentiable two_ne_zero))]
    have h1 := ((hiff.2.1.differentiable_deriv_two (-(-z))).hasDerivAt.scomp (-z)
      (hasDerivAt_neg (-z))).neg
    rw [neg_neg] at h1; exact (h1.congr_deriv (by ring)).deriv
  rw [hd2_eq, neg_neg] at hle_r
  refine ⟨integrableOn_Iic_of_comp_neg hint_r, ?_⟩
  rwa [show (∫ s in Iic z, deriv η s / wronskian φ η s) =
      ∫ y in Ioi (-z), deriv η (-y) / wronskian φ η (-y) by
    rw [← integral_comp_neg_Iic z (fun y ↦ deriv η (-y) / wronskian φ η (-y))]
    simp only [neg_neg]]

private lemma gittinsAnalyticFormula_mul_alpha_eq_of_pos {σ : ℝ} {μ : ℝ → ℝ} {α α₀ β k K : ℝ}
    {h φ η : ℝ → ℝ} (hσ : 0 < σ) (hμ : ContDiff ℝ 1 μ)
    (hK : SatisfiesKaratzasDriftCondition μ α α₀ β)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (hφ0 : 0 < φ 0) (hη0 : 0 < η 0) (z : ℝ) :
    IntegrableOn (fun s ↦ deriv h s * (-deriv φ s / wronskian φ η s)) (Ioi z) ∧
      α * gittinsAnalyticFormula σ h φ η z = h z + (wronskian φ η z / (-deriv φ z)) *
        ∫ s in Ioi z, deriv h s * (-deriv φ s / wronskian φ η s) := by
  have hα := hadm.1; have hlin := hK.linear_growth (hμ.differentiable one_ne_zero)
  have hφ := hhom.phi_pos_and_deriv_neg hσ hα hφ0
  have hW := wronskian_pos_of_pos hσ hα hhom hφ0 hη0
  let v : ℝ → ℝ := fun s ↦ deriv φ s / wronskian φ η s
  let v' : ℝ → ℝ := fun s ↦ 2 * α * φ s / (σ ^ 2 * wronskian φ η s)
  have huv'0 : IntegrableOn (h * v') (Ioi z) :=
    (upper_kernel_integrable_and_le_of_pos hσ hα hhom hφ0 hη0 z).1.bdd_mul
      hadm.continuous.aestronglyMeasurable
      (Eventually.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact hadm.abs_le s)
  obtain ⟨hint_neg, -⟩ :=
    integral_neg_deriv_phi_div_wronskian_le_of_pos hσ hα hμ hK hhom hφ0 hη0 z
  obtain ⟨M₁, -, hM₁⟩ := abs_deriv_le_of_isAdmissible hadm
  have hdh_int : IntegrableOn (fun s ↦ deriv h s * (-deriv φ s / wronskian φ η s)) (Ioi z) :=
    hint_neg.bdd_mul hadm.2.2.2.2.1.continuous.aestronglyMeasurable
      (Eventually.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact hM₁ s)
  have hv_cont : Continuous v := ((satisfiesHomogeneousBoundaryODE_iff.mp hhom).1.continuous_deriv
    one_le_two).div (continuous_wronskian_of_hom hhom) fun s ↦ (hW s).ne'
  have hibp := integral_Ioi_mul_deriv_eq_deriv_mul (fun s _ ↦ (hadm.2.2.2.1 s).hasDerivAt)
    (fun s _ ↦ hhom.hasDerivAt_deriv_phi_div_wronskian hσ s) huv'0
    (hdh_int.neg.congr_fun (fun s _ ↦ by dsimp [v]; ring) measurableSet_Ioi)
    ((hadm.continuous.mul hv_cont).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
    (tendsto_mul_zero_of_bounded hadm.abs_le (by
      simpa [v, neg_div] using
        (tendsto_neg_deriv_phi_div_wronskian_atTop hσ hα hμ.continuous hlin hhom hφ0 hη0).neg))
  have hleft : ∫ s in Ioi z, h s * v' s = α * resolventIntegralUpper σ h φ η z := by
    rw [resolventIntegralUpper_apply, ← integral_const_mul]
    exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by dsimp [v']; ring
  have hright : ∫ s in Ioi z, deriv h s * v s =
      -∫ s in Ioi z, deriv h s * (-deriv φ s / wronskian φ η s) := by
    rw [← integral_neg]; exact setIntegral_congr_fun measurableSet_Ioi fun s _ ↦ by dsimp [v]; ring
  rw [hleft, hright] at hibp; refine ⟨hdh_int, ?_⟩
  rw [gittinsAnalyticFormula_apply, wronskian_one_right]
  have hibp' : α * resolventIntegralUpper σ h φ η z =
      -(h z * (deriv φ z / wronskian φ η z)) +
        ∫ s in Ioi z, deriv h s * (-deriv φ s / wronskian φ η s) := by
    have hmul_z : (h * v) z = h z * (deriv φ z / wronskian φ η z) := rfl; linarith [hibp, hmul_z]
  have hdne : deriv φ z ≠ 0 := (hφ z).2.ne; have hWne : wronskian φ η z ≠ 0 := (hW z).ne'
  rw [mul_left_comm, hibp']; field_simp [hdne, hWne]; ring

/-- Integration-by-parts representation of $\alpha M_\alpha(z)$ under
`SatisfiesKaratzasDriftCondition`. -/
theorem gittinsAnalyticFormula_mul_alpha_eq {σ : ℝ} {μ : ℝ → ℝ} {α α₀ β k K : ℝ}
    {h φ η : ℝ → ℝ} (hσ : 0 < σ) (hμ : ContDiff ℝ 1 μ)
    (hK : SatisfiesKaratzasDriftCondition μ α α₀ β)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (z : ℝ) :
    IntegrableOn (fun s ↦ deriv h s * (-deriv φ s / wronskian φ η s)) (Ioi z) ∧
      α * gittinsAnalyticFormula σ h φ η z = h z + (wronskian φ η z / (-deriv φ z)) *
        ∫ s in Ioi z, deriv h s * (-deriv φ s / wronskian φ η s) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hφ0, hη0, hhom_s⟩ := exists_pos_scale_signs hadm.1 hhom
  obtain ⟨hint_s, heq_s⟩ :=
    gittinsAnalyticFormula_mul_alpha_eq_of_pos hσ hμ hK hadm hhom_s hφ0 hη0 z
  rw [gittinsAnalyticFormula_scale h φ η hc₁ hc₂ z] at heq_s
  have hker_eq : (fun s ↦ deriv h s *
      (-deriv (fun y ↦ c₁ * φ y) s / wronskian (fun y ↦ c₁ * φ y) (fun y ↦ c₂ * η y) s)) =
      fun s ↦ c₂⁻¹ * (deriv h s * (-deriv φ s / wronskian φ η s)) := by
    ext s; rw [deriv_const_mul_field, wronskian_const_mul]
    by_cases hWs : wronskian φ η s = 0
    · rw [hWs]; simp
    · field_simp [hc₁, hc₂, hWs]
  rw [hker_eq] at hint_s heq_s
  refine ⟨IntegrableOn.congr_fun (hint_s.const_mul c₂) (fun s _ ↦ by
      rw [← mul_assoc, mul_inv_cancel₀ hc₂, one_mul]) measurableSet_Ioi, ?_⟩
  rw [integral_const_mul, wronskian_const_mul, deriv_const_mul_field] at heq_s
  convert heq_s using 2; field_simp [hc₁, hc₂, hhom.deriv_phi_ne_zero hσ hadm.1 z]

/-- Strict inequality $h(z) < \alpha M_\alpha(z)$ for every admissible strictly increasing reward
structure. -/
theorem reward_lt_alpha_mul_gittinsAnalyticFormula {σ : ℝ} {μ : ℝ → ℝ} {α α₀ β k K : ℝ}
    {h φ η : ℝ → ℝ} (hσ : 0 < σ) (hμ : ContDiff ℝ 1 μ)
    (hK : SatisfiesKaratzasDriftCondition μ α α₀ β)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (z : ℝ) :
    h z < α * gittinsAnalyticFormula σ h φ η z := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hφ0, hη0, hhom_s⟩ := exists_pos_scale_signs hadm.1 hhom
  rw [← gittinsAnalyticFormula_scale h φ η hc₁ hc₂ z]
  obtain ⟨hint_s, heq_s⟩ :=
    gittinsAnalyticFormula_mul_alpha_eq_of_pos hσ hμ hK hadm hhom_s hφ0 hη0 z
  have hφ := hhom_s.phi_pos_and_deriv_neg hσ hadm.1 hφ0
  have hW := wronskian_pos_of_pos hσ hadm.1 hhom_s hφ0 hη0
  let f : ℝ → ℝ := fun s ↦ deriv h s *
    (-deriv (fun y ↦ c₁ * φ y) s / wronskian (fun y ↦ c₁ * φ y) (fun y ↦ c₂ * η y) s)
  have hf_nn : ∀ s, 0 ≤ f s := fun s ↦
    mul_nonneg (hadm.deriv_nonneg s) (div_nonneg (by linarith [(hφ s).2]) (hW s).le)
  have hf_cont : Continuous f := hadm.2.2.2.2.1.continuous.mul
    ((((satisfiesHomogeneousBoundaryODE_iff.mp hhom_s).1.continuous_deriv one_le_two).neg).div
      (continuous_wronskian_of_hom hhom_s) fun s ↦ (hW s).ne')
  obtain ⟨c, hc_mem, hcmvt⟩ := exists_deriv_eq_slope h (by linarith : z < z + 1)
    hadm.continuous.continuousOn hadm.2.2.2.1.differentiableOn
  have hdhc_pos : 0 < deriv h c :=
    hcmvt ▸ div_pos (sub_pos.mpr (hadm.2.2.1 (by linarith : z < z + 1))) (by linarith)
  have hint_pos1 := intervalIntegral.integral_pos (by linarith) hf_cont.continuousOn
    (fun s _ ↦ hf_nn s) ⟨c, ⟨hc_mem.1.le, hc_mem.2.le⟩,
      mul_pos hdhc_pos (div_pos (by linarith [(hφ c).2]) (hW c))⟩
  have hint_pos : 0 < ∫ s in Ioi z, f s := by
    rw [← intervalIntegral.integral_interval_add_Ioi' (hf_cont.intervalIntegrable z (z + 1))
      (hint_s.mono_set (Ioi_subset_Ioi (by linarith)))]
    exact add_pos_of_pos_of_nonneg hint_pos1
      (setIntegral_nonneg measurableSet_Ioi fun s _ ↦ hf_nn s)
  have hfac : 0 < wronskian (fun x ↦ c₁ * φ x) (fun x ↦ c₂ * η x) z /
      (-deriv (fun x ↦ c₁ * φ x) z) * ∫ s in Ioi z, f s :=
    mul_pos (div_pos (hW z) (by linarith [(hφ z).2])) hint_pos
  linarith [heq_s]

/-- Exact derivative of `gittinsAnalyticFormula`:
$M_\alpha'(z) = \frac{2 \varphi(z)}{\sigma^2 (-\varphi'(z))} (\alpha M_\alpha(z) - h(z))$. -/
theorem hasDerivAt_gittinsAnalyticFormula {σ : ℝ} {μ : ℝ → ℝ} {α k K : ℝ} {h φ η : ℝ → ℝ}
    (hσ : 0 < σ) (hadm : IsAdmissibleRewardStructure h α k K)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (z : ℝ) :
    HasDerivAt (gittinsAnalyticFormula σ h φ η)
      ((2 * φ z / (σ ^ 2 * (-deriv φ z))) * (α * gittinsAnalyticFormula σ h φ η z - h z)) z := by
  obtain ⟨c₁, c₂, hc₁, hc₂, _, _, hhom_s⟩ := exists_pos_scale_signs hadm.1 hhom
  let φs : ℝ → ℝ := fun y ↦ c₁ * φ y; let ηs : ℝ → ℝ := fun y ↦ c₂ * η y
  rw [show gittinsAnalyticFormula σ h φ η = gittinsAnalyticFormula σ h φs ηs from
    funext fun y ↦ (gittinsAnalyticFormula_scale h φ η hc₁ hc₂ y).symm]
  have hfac_eq : (2 * φ z / (σ ^ 2 * (-deriv φ z))) = 2 * φs z / (σ ^ 2 * (-deriv φs z)) := by
    dsimp [φs]; rw [deriv_const_mul_field]
    field_simp [hc₁, hhom.deriv_phi_ne_zero hσ hadm.1 z, pow_ne_zero 2 hσ.ne']
  rw [hfac_eq]
  have hiff := satisfiesHomogeneousBoundaryODE_iff.mp hhom_s
  have hdφ_ne : deriv φs z ≠ 0 := hhom_s.deriv_phi_ne_zero hσ hadm.1 z
  have hWne : wronskian φs ηs z ≠ 0 := hiff.2.2.2.2.1 z
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ.ne'
  have hd_neg : HasDerivAt (fun y ↦ -deriv φs y)
      (-(2 * α / σ ^ 2 * φs z - 2 * μ z / σ ^ 2 * deriv φs z)) z := by
    have h1 := (hiff.1.differentiable_deriv_two z).hasDerivAt.neg
    rwa [discountedGenerator_eq_zero_deriv2 hσ hiff.2.2.1 z] at h1
  have hd_g : HasDerivAt (fun y ↦ wronskian φs ηs y / (-deriv φs y))
      (2 * α * wronskian φs ηs z * φs z / (σ ^ 2 * (-deriv φs z) ^ 2)) z :=
    ((hhom_s.hasDerivAt_wronskian hσ z).div hd_neg (neg_ne_zero.mpr hdφ_ne)).congr_deriv
      (by field_simp [hσ2, hdφ_ne]; ring)
  refine ((hd_g.mul (hasDerivAt_resolventIntegralUpper hσ hadm hhom_s z)).congr_of_eventuallyEq
    (Eventually.of_forall fun y ↦ by rw [gittinsAnalyticFormula_apply, wronskian_one_right]; rfl)
    |>.congr_deriv ?_)
  rw [gittinsAnalyticFormula_apply, wronskian_one_right]
  change 2 * α * wronskian φs ηs z * φs z / (σ ^ 2 * (-deriv φs z) ^ 2) *
      resolventIntegralUpper σ h φs ηs z +
      wronskian φs ηs z / -deriv φs z * -(2 * h z * φs z / (σ ^ 2 * wronskian φs ηs z)) =
    2 * φs z / (σ ^ 2 * -deriv φs z) *
      (α * (wronskian φs ηs z / -deriv φs z * resolventIntegralUpper σ h φs ηs z) - h z)
  field_simp [hσ2, hdφ_ne, hWne]; ring

/-- Strict monotonicity of the Gittins index $M_\alpha$ on $\mathbb{R}$ under
`SatisfiesKaratzasDriftCondition`. -/
theorem strictMono_gittinsAnalyticFormula {σ : ℝ} {μ : ℝ → ℝ} {α α₀ β k K : ℝ}
    {h φ η : ℝ → ℝ} (hσ : 0 < σ) (hμ : ContDiff ℝ 1 μ)
    (hK : SatisfiesKaratzasDriftCondition μ α α₀ β)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) :
    StrictMono (gittinsAnalyticFormula σ h φ η) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hφ0, -, hhom_s⟩ := exists_pos_scale_signs hadm.1 hhom
  rw [show gittinsAnalyticFormula σ h φ η =
      gittinsAnalyticFormula σ h (fun y ↦ c₁ * φ y) (fun y ↦ c₂ * η y) from
    funext fun y ↦ (gittinsAnalyticFormula_scale h φ η hc₁ hc₂ y).symm]
  have hφ := hhom_s.phi_pos_and_deriv_neg hσ hadm.1 hφ0
  refine strictMono_of_deriv_pos fun z ↦ ?_
  rw [(hasDerivAt_gittinsAnalyticFormula hσ hadm hhom_s z).deriv]
  exact mul_pos (div_pos (mul_pos zero_lt_two (hφ z).1)
    (mul_pos (sq_pos_of_pos hσ) (by linarith [(hφ z).2])))
    (by linarith [reward_lt_alpha_mul_gittinsAnalyticFormula hσ hμ hK hadm hhom_s z])

/-- **Errata Counterexample 1** (`arXiv:2311.13461v1`, `BAND_MR.tex:455, 502, 514`): on driftless
Brownian motion ($\mu = 0$, $\sigma = 1$, $\alpha = 1$) with `tanhReward 1 1 2`,
`paperSignedResolventCandidate` fails $\mathcal{L}_1[q](0) = h(0)$ because
$\mathcal{L}_1[q](0) = -\frac{\sqrt{2}}{2} h'(0) \le 0 < \frac{3}{2} = h(0)$. -/
theorem errata_paperSignedResolventCandidate_bm_ne :
    discountedGenerator 1 0 1
        (paperSignedResolventCandidate 1 (tanhReward 1 1 2)
          (fun x ↦ Real.exp (-Real.sqrt 2 * x))
          (fun x ↦ Real.exp (Real.sqrt 2 * x))) 0 ≠
      tanhReward 1 1 2 0 := by
  have hadm := isAdmissibleRewardStructure_tanhReward zero_lt_one (by norm_num : (1 : ℝ) < 2)
  let h := tanhReward 1 1 2; let r := Real.sqrt 2
  let φ : ℝ → ℝ := fun x ↦ Real.exp (-r * x); let η : ℝ → ℝ := fun x ↦ Real.exp (r * x)
  let p := resolventSolution 1 h φ η; let q := paperSignedResolventCandidate 1 h φ η
  obtain ⟨hhom, hW, -⟩ :=
    bm_satisfiesHomogeneousBoundaryODE (σ₁ := 1) (α := 1) zero_lt_one zero_lt_one
  simp only [show Real.sqrt (2 * 1) / 1 = r by simp [r]] at hhom hW
  have hr2 : r ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr_pos : 0 < r := Real.sqrt_pos.mpr (by norm_num)
  have hd : ∀ (c : ℝ) x, HasDerivAt (fun y ↦ Real.exp (c * y)) (c * Real.exp (c * x)) x :=
    fun c x ↦ by simpa [mul_comm] using ((hasDerivAt_id x).const_mul c).exp
  have hφη : ∀ x, φ x * η x = 1 := fun x ↦ by
    dsimp [φ, η]; rw [← Real.exp_add, show -r * x + r * x = 0 by ring, Real.exp_zero]
  have hdq : ∀ x, HasDerivAt q (r * p x - r * h x) x := fun x ↦ by
    rw [show q = fun y ↦ -φ y * resolventIntegralLower 1 h φ η y +
        η y * resolventIntegralUpper 1 h φ η y from
      funext (paperSignedResolventCandidate_apply 1 h φ η)]
    refine (((hd (-r) x).neg.mul (hasDerivAt_resolventIntegralLower zero_lt_one hadm hhom x)).add
      ((hd r x).mul (hasDerivAt_resolventIntegralUpper zero_lt_one hadm hhom x))).congr_deriv ?_
    rw [hW x, one_pow, one_mul, show p x = resolventSolution 1 h φ η x from rfl,
      resolventSolution_apply]
    have h2r : (2 : ℝ) / r = r := by rw [div_eq_iff hr_pos.ne', ← sq, hr2]
    dsimp only [Pi.neg_apply, φ, η]
    calc -(-r * Real.exp (-r * x)) * resolventIntegralLower 1 h φ η x +
            -Real.exp (-r * x) * (2 * h x * Real.exp (r * x) / (2 * r)) +
            (r * Real.exp (r * x) * resolventIntegralUpper 1 h φ η x +
              Real.exp (r * x) * -(2 * h x * Real.exp (-r * x) / (2 * r)))
        = r * (φ x * resolventIntegralLower 1 h φ η x +
              η x * resolventIntegralUpper 1 h φ η x) - (2 / r) * (φ x * η x) * h x := by
          dsimp [φ, η]; field_simp [hr_pos.ne']; ring
      _ = _ := by rw [hφη x, mul_one, h2r]
  have hdp_eq : deriv p 0 = r * q 0 := by
    change deriv (resolventSolution 1 h φ η) 0 = r * paperSignedResolventCandidate 1 h φ η 0
    rw [(resolventSolution_isBounded_and_solves zero_lt_one hadm hhom).2.1 0,
      (hd (-r) 0).deriv, (hd r 0).deriv, paperSignedResolventCandidate_apply]; ring
  have hd2q_0 : deriv (deriv q) 0 = 2 * q 0 - r * deriv h 0 := by
    have hd' := (((resolventSolution_isBounded_and_solves zero_lt_one hadm hhom).1.differentiable
      two_ne_zero 0).hasDerivAt.const_mul r).sub ((hadm.2.2.2.1 0).hasDerivAt.const_mul r)
    rw [show deriv q = fun x ↦ r * p x - r * h x from funext fun x ↦ (hdq x).deriv,
      show (fun x ↦ r * p x - r * h x) =
        (fun y ↦ r * resolventSolution 1 h φ η y) - fun y ↦ r * h y from rfl,
      hd'.deriv, hdp_eq, show r * (r * q 0) = r ^ 2 * q 0 by ring, hr2]
  have hh0 : h 0 = 3 / 2 := by simp [h, tanhReward_apply, Real.tanh_zero]; norm_num
  have hgen0 : discountedGenerator 1 0 1 q 0 = -(r / 2) * deriv h 0 := by
    rw [discountedGenerator_apply, hd2q_0]; simp only [Pi.zero_apply, zero_mul, add_zero]; ring
  have hgen_nonpos : discountedGenerator 1 0 1 q 0 ≤ 0 := by
    rw [hgen0]; nlinarith [hadm.deriv_nonneg 0]
  change discountedGenerator 1 0 1 q 0 ≠ h 0; linarith

/-- **Errata Counterexample 2** (`arXiv:2311.13461v1`, `BAND_MR.tex:445, 455, 472`): for the
unique bounded $C^2$ solution $q = -p_\alpha$ of $\mathcal{L}_1[q] = +h$ on driftless Brownian
motion with `tanhReward 1 1 2`,
`gittinsWronskianFormula q φ 0 < 0 < gittinsAnalyticFormula 1 h φ η 0`. -/
theorem errata_neg_resolventSolution_bm_wronskian_neg :
    let h := tanhReward 1 1 2
    let φ := fun x : ℝ ↦ Real.exp (-Real.sqrt 2 * x)
    let η := fun x : ℝ ↦ Real.exp (Real.sqrt 2 * x)
    let q := -resolventSolution 1 h φ η
    ContDiff ℝ 2 q ∧ Bornology.IsBounded (range q) ∧
      (∀ x, discountedGenerator 1 0 1 q x = h x) ∧
      0 < gittinsAnalyticFormula 1 h φ η 0 ∧ gittinsWronskianFormula q φ 0 < 0 := by
  dsimp only; let h := tanhReward 1 1 2
  let φ : ℝ → ℝ := fun x ↦ Real.exp (-Real.sqrt 2 * x)
  let η : ℝ → ℝ := fun x ↦ Real.exp (Real.sqrt 2 * x); let p := resolventSolution 1 h φ η
  have hadm := isAdmissibleRewardStructure_tanhReward zero_lt_one (by norm_num : (1 : ℝ) < 2)
  have hK : SatisfiesKaratzasDriftCondition (0 : ℝ → ℝ) 1 1 1 := ⟨zero_lt_one, zero_lt_one, by simp⟩
  obtain ⟨hhom, -⟩ :=
    bm_satisfiesHomogeneousBoundaryODE (σ₁ := 1) (α := 1) zero_lt_one zero_lt_one
  simp only [show Real.sqrt (2 * 1) / 1 = Real.sqrt 2 by simp] at hhom
  obtain ⟨hp_cd, -, hp_gen, hp_bdd⟩ :=
    resolventSolution_isBounded_and_solves zero_lt_one hadm hhom
  have hlt := reward_lt_alpha_mul_gittinsAnalyticFormula zero_lt_one contDiff_const hK hadm hhom 0
  have hh0 : h 0 = 3 / 2 := by simp [h, tanhReward_apply, Real.tanh_zero]; norm_num
  have hwr_eq : gittinsWronskianFormula (-p) φ 0 = -gittinsAnalyticFormula 1 h φ η 0 := by
    have heq := (gittinsWronskianFormula_resolventSolution_eq zero_lt_one hadm hhom 0).2
    rw [← heq, gittinsWronskianFormula_apply, gittinsWronskianFormula_apply,
      wronskian_one_left, wronskian_apply, wronskian_apply, Pi.neg_apply, deriv.neg]; ring
  exact ⟨hp_cd.neg, isBounded_range_of_abs_le (B := max |(1 : ℝ)| |2|) fun x ↦ by
      rw [Pi.neg_apply, abs_neg]; exact hp_bdd x,
    fun x ↦ by rw [discountedGenerator_neg, hp_gen x, neg_neg], by linarith,
    by rw [hwr_eq]; linarith⟩

private lemma abs_sub_le_of_abs_deriv_le {f : ℝ → ℝ} {M a₀ b₀ : ℝ}
    (hfd : ∀ z, DifferentiableAt ℝ f z) (hfM : ∀ z, |deriv f z| ≤ M) (hab : a₀ ≤ b₀) :
    |f a₀ - f b₀| ≤ M * (b₀ - a₀) := by
  have hm := Convex.norm_image_sub_le_of_norm_deriv_le (fun z _ ↦ hfd z)
    (fun z _ ↦ by rw [Real.norm_eq_abs]; exact hfM z) convex_univ (mem_univ a₀) (mem_univ b₀)
  rwa [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hab)] at hm

/-- Uniform global derivative bound $|p_\alpha'(z)| \le M_{h'} / \alpha_0$ under
`SatisfiesKaratzasDriftCondition`. -/
theorem deriv_resolventSolution_abs_le {σ : ℝ} {μ : ℝ → ℝ} {α α₀ β k K : ℝ} {h φ η : ℝ → ℝ}
    (hσ : 0 < σ) (hμ : ContDiff ℝ 1 μ) (hK : SatisfiesKaratzasDriftCondition μ α α₀ β)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) :
    ∃ M₁ : ℝ, 0 ≤ M₁ ∧ ∀ z, |deriv (resolventSolution σ h φ η) z| ≤ M₁ := by
  obtain ⟨Mdh, hMdh0, hMdh⟩ := abs_deriv_le_of_isAdmissible hadm
  refine ⟨Mdh / α₀, div_nonneg hMdh0 hK.1.le, fun z ↦ ?_⟩
  obtain ⟨c₁, c₂, hc₁, hc₂, hφ0, hη0, hhom_s⟩ := exists_pos_scale_signs hadm.1 hhom
  rw [show resolventSolution σ h φ η =
      resolventSolution σ h (fun y ↦ c₁ * φ y) (fun y ↦ c₂ * η y) from
    funext fun y ↦ (resolventSolution_scale h φ η hc₁ hc₂ y).symm]
  let φs : ℝ → ℝ := fun y ↦ c₁ * φ y; let ηs : ℝ → ℝ := fun y ↦ c₂ * η y
  have hα := hadm.1; have hlin := hK.linear_growth (hμ.differentiable one_ne_zero)
  have hφ := hhom_s.phi_pos_and_deriv_neg hσ hα hφ0
  have hη := hhom_s.eta_pos_and_deriv_pos hσ hα hη0
  have hW := wronskian_pos_of_pos hσ hα hhom_s hφ0 hη0
  have hiff := satisfiesHomogeneousBoundaryODE_iff.mp hhom_s
  obtain ⟨hint_u, hle_u⟩ :=
    integral_neg_deriv_phi_div_wronskian_le_of_pos hσ hα hμ hK hhom_s hφ0 hη0 z
  obtain ⟨hint_l, hle_l⟩ :=
    integral_deriv_eta_div_wronskian_le_of_pos hσ hα hμ hK hhom_s hφ0 hη0 z
  obtain ⟨hint_dhφ, heq_u⟩ :=
    gittinsAnalyticFormula_mul_alpha_eq_of_pos hσ hμ hK hadm hhom_s hφ0 hη0 z
  rw [gittinsAnalyticFormula_apply, wronskian_one_right] at heq_u
  have hPi2 : α * resolventIntegralUpper σ h φs ηs z = h z * (-deriv φs z / wronskian φs ηs z) +
      ∫ s in Ioi z, deriv h s * (-deriv φs s / wronskian φs ηs s) := by
    have h1 := congrArg (· * (-deriv φs z / wronskian φs ηs z)) heq_u
    dsimp only [φs, ηs] at h1 ⊢
    set Wz := wronskian (fun x ↦ c₁ * φ x) (fun x ↦ c₂ * η x) z
    set dφz := deriv (fun x ↦ c₁ * φ x) z
    set Iu := resolventIntegralUpper σ h (fun x ↦ c₁ * φ x) (fun x ↦ c₂ * η x) z
    set J := ∫ s in Ioi z, deriv h s *
      (-deriv (fun x ↦ c₁ * φ x) s / wronskian (fun x ↦ c₁ * φ x) (fun x ↦ c₂ * η x) s)
    change α * (Wz / -dφz * Iu) * (-dφz / Wz) = (h z + Wz / -dφz * J) * (-dφz / Wz) at h1
    have hdφne : dφz ≠ 0 := (hφ z).2.ne; have hWne : Wz ≠ 0 := (hW z).ne'
    field_simp [hdφne, hWne] at h1 ⊢; linarith
  let w : ℝ → ℝ := fun s ↦ deriv ηs s / wronskian φs ηs s
  let w' : ℝ → ℝ := fun s ↦ 2 * α * ηs s / (σ ^ 2 * wronskian φs ηs s)
  have huw' : IntegrableOn (h * w') (Iic z) :=
    (lower_kernel_integrable_and_le_of_pos hσ hα hhom_s hφ0 hη0 z).1.bdd_mul
      hadm.continuous.aestronglyMeasurable
      (Eventually.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact hadm.abs_le s)
  have hdhη_int : IntegrableOn (fun s ↦ deriv h s * (deriv ηs s / wronskian φs ηs s)) (Iic z) :=
    hint_l.bdd_mul (hadm.2.2.2.2.1.continuous).aestronglyMeasurable
      (Eventually.of_forall fun s ↦ by rw [Real.norm_eq_abs]; exact hMdh s)
  have hw_bot : Tendsto w atBot (𝓝 0) := by
    refine squeeze_zero_norm (fun s ↦ ?_)
      (hhom_s.tendsto_abs_phi_atBot hσ hα hμ.continuous hlin).inv_tendsto_atTop
    have hdηs := (hη s).2; rw [Real.norm_eq_abs, abs_of_pos (div_pos hdηs (hW s))]
    change deriv ηs s / wronskian φs ηs s ≤ |φs s|⁻¹; rw [abs_of_pos (hφ s).1]
    exact (div_le_div_of_nonneg_left hdηs.le (mul_pos (hφ s).1 hdηs)
      (by rw [wronskian_apply]; nlinarith [(hφ s).2, (hη s).1])).trans_eq
      (by field_simp [hdηs.ne', (hφ s).1.ne'])
  have hibp_lo := integral_Iic_mul_deriv_eq_deriv_mul (fun s _ ↦ (hadm.2.2.2.1 s).hasDerivAt)
    (fun s _ ↦ hhom_s.hasDerivAt_deriv_eta_div_wronskian hσ s) huw'
    (hdhη_int.congr_fun (fun _ _ ↦ rfl) measurableSet_Iic)
    ((((hadm.continuous.mul ((hiff.2.1.continuous_deriv one_le_two).div
      (continuous_wronskian_of_hom hhom_s) fun s ↦ (hW s).ne')).continuousAt).tendsto).mono_left
      nhdsWithin_le_nhds) (tendsto_mul_zero_of_bounded hadm.abs_le hw_bot)
  have hPi1 : α * resolventIntegralLower σ h φs ηs z = h z * (deriv ηs z / wronskian φs ηs z) -
      ∫ s in Iic z, deriv h s * (deriv ηs s / wronskian φs ηs s) := by
    have hleft : ∫ s in Iic z, h s * w' s = α * resolventIntegralLower σ h φs ηs z := by
      rw [resolventIntegralLower_apply, ← integral_const_mul]
      exact setIntegral_congr_fun measurableSet_Iic fun s _ ↦ by dsimp [w']; ring
    have hwz : (h * w) z = h z * (deriv ηs z / wronskian φs ηs z) := rfl
    change ∫ s in Iic z, h s * w' s = (h * w) z - 0 -
      ∫ s in Iic z, deriv h s * (deriv ηs s / wronskian φs ηs s) at hibp_lo
    linarith [hibp_lo, hleft, hwz]
  have hαdp : α * deriv (resolventSolution σ h φs ηs) z =
      (-deriv φs z * ∫ s in Iic z, deriv h s * (deriv ηs s / wronskian φs ηs s)) +
        deriv ηs z * ∫ s in Ioi z, deriv h s * (-deriv φs s / wronskian φs ηs s) := by
    rw [(resolventSolution_isBounded_and_solves hσ hadm hhom_s).2.1 z]
    calc _ = deriv φs z * (α * resolventIntegralLower σ h φs ηs z) +
              deriv ηs z * (α * resolventIntegralUpper σ h φs ηs z) := by ring
      _ = _ := by rw [hPi1, hPi2]; ring
  have hI₁ := abs_setIntegral_mul_le hMdh (fun s ↦ div_nonneg (hη s).2.le (hW s).le)
    hdhη_int hint_l
  have hI₂ := abs_setIntegral_mul_le hMdh (fun s ↦ div_nonneg (by linarith [(hφ s).2]) (hW s).le)
    hint_dhφ hint_u
  have hWd2 : deriv (deriv φs) z * deriv ηs z - deriv φs z * deriv (deriv ηs) z =
      (2 * α / σ ^ 2) * wronskian φs ηs z := by
    rw [discountedGenerator_eq_zero_deriv2 hσ hiff.2.2.1 z,
      discountedGenerator_eq_zero_deriv2 hσ hiff.2.2.2.1 z, wronskian_apply]; ring
  have hcomb : α * |deriv (resolventSolution σ h φs ηs) z| ≤ Mdh * (α / α₀) := by
    let I₁ := ∫ s in Iic z, deriv h s * (deriv ηs s / wronskian φs ηs s)
    let I₂ := ∫ s in Ioi z, deriv h s * (-deriv φs s / wronskian φs ηs s)
    have h1 : α * |deriv (resolventSolution σ h φs ηs) z| =
        |(-deriv φs z) * I₁ + deriv ηs z * I₂| := by rw [← abs_of_pos hα, ← abs_mul, hαdp]
    have h2 : |(-deriv φs z) * I₁ + deriv ηs z * I₂| ≤ (-deriv φs z) * |I₁| + deriv ηs z * |I₂| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul,
        abs_of_pos (by linarith [(hφ z).2]), abs_of_pos (hη z).2])
    have h3 : (-deriv φs z) * |I₁| + deriv ηs z * |I₂| ≤ (-deriv φs z) *
        (Mdh * ((σ ^ 2 / (2 * α₀)) * (deriv (deriv ηs) z / wronskian φs ηs z))) +
        deriv ηs z * (Mdh * ((σ ^ 2 / (2 * α₀)) * (deriv (deriv φs) z / wronskian φs ηs z))) := by
      gcongr; exacts [by linarith [(hφ z).2], hI₁.trans (mul_le_mul_of_nonneg_left hle_l hMdh0),
        (hη z).2.le, hI₂.trans (mul_le_mul_of_nonneg_left hle_u hMdh0)]
    calc α * |deriv (resolventSolution σ h φs ηs) z|
        ≤ (-deriv φs z) * (Mdh * ((σ ^ 2 / (2 * α₀)) *
              (deriv (deriv ηs) z / wronskian φs ηs z))) +
            deriv ηs z * (Mdh * ((σ ^ 2 / (2 * α₀)) *
              (deriv (deriv φs) z / wronskian φs ηs z))) := h1 ▸ h2.trans h3
      _ = Mdh * (σ ^ 2 / (2 * α₀)) * ((deriv (deriv φs) z * deriv ηs z -
            deriv φs z * deriv (deriv ηs) z) / wronskian φs ηs z) := by ring
      _ = Mdh * (α / α₀) := by
          rw [hWd2, mul_div_cancel_right₀ _ (hW z).ne']; field_simp [hσ.ne', hK.1.ne', hα.ne']
  dsimp only [φs, ηs] at hcomb
  exact (le_div_iff₀' hK.1).mpr ((mul_le_mul_of_nonneg_left hcomb
    (div_nonneg hK.1.le hα.le)).trans_eq' (by field_simp [hα.ne', hK.1.ne']) |>.trans_eq
    (by field_simp [hα.ne', hK.1.ne']))

/-- Piecewise-$C^1$ smooth-fit barrier $V(y) = (p_\alpha(y) - M_\alpha(x) -
\frac{p_\alpha'(x)}{\varphi_\alpha'(x)} \varphi_\alpha(y)) \mathbf{1}_{\{y > x\}}$. -/
noncomputable def smoothFitBarrier (σ : ℝ) (h φ η : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if y ≤ x then 0 else resolventSolution σ h φ η y - gittinsAnalyticFormula σ h φ η x -
    (deriv (resolventSolution σ h φ η) x / deriv φ x) * φ y
/-- Definitional unfolding of `smoothFitBarrier`. -/
theorem smoothFitBarrier_def (σ : ℝ) (h φ η : ℝ → ℝ) (x : ℝ) :
    smoothFitBarrier σ h φ η x = fun y ↦ if y ≤ x then 0 else resolventSolution σ h φ η y -
      gittinsAnalyticFormula σ h φ η x -
        (deriv (resolventSolution σ h φ η) x / deriv φ x) * φ y := by rfl

/-- Pointwise evaluation of `smoothFitBarrier`. -/
@[simp, grind =] theorem smoothFitBarrier_apply (σ : ℝ) (h φ η : ℝ → ℝ) (x y : ℝ) :
    smoothFitBarrier σ h φ η x y = if y ≤ x then 0 else resolventSolution σ h φ η y -
      gittinsAnalyticFormula σ h φ η x -
        (deriv (resolventSolution σ h φ η) x / deriv φ x) * φ y := by rfl

/-- Regularized $C^2$ smooth-fit barrier $V_\varepsilon(y) =
\varepsilon^{-1} \int_0^\varepsilon V(y + u)\,\mathrm{d}u$. -/
noncomputable def smoothFitBarrierReg (σ : ℝ) (h φ η : ℝ → ℝ) (x ε y : ℝ) : ℝ :=
  ε⁻¹ * ∫ u in (0 : ℝ)..ε, smoothFitBarrier σ h φ η x (y + u)

/-- Definitional unfolding of `smoothFitBarrierReg`. -/
theorem smoothFitBarrierReg_def (σ : ℝ) (h φ η : ℝ → ℝ) (x ε : ℝ) :
    smoothFitBarrierReg σ h φ η x ε =
      fun y ↦ ε⁻¹ * ∫ u in (0 : ℝ)..ε, smoothFitBarrier σ h φ η x (y + u) := by rfl

/-- Pointwise evaluation of `smoothFitBarrierReg`. -/
@[simp, grind =] theorem smoothFitBarrierReg_apply (σ : ℝ) (h φ η : ℝ → ℝ) (x ε y : ℝ) :
    smoothFitBarrierReg σ h φ η x ε y =
      ε⁻¹ * ∫ u in (0 : ℝ)..ε, smoothFitBarrier σ h φ η x (y + u) := by rfl

private noncomputable def smoothFitTail (σ : ℝ) (h φ η : ℝ → ℝ) (x y : ℝ) : ℝ :=
  resolventSolution σ h φ η y - gittinsAnalyticFormula σ h φ η x -
    (deriv (resolventSolution σ h φ η) x / deriv φ x) * φ y
private noncomputable def smoothFitD1 (σ : ℝ) (h φ η : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if y ≤ x then 0 else deriv (smoothFitTail σ h φ η x) y
private noncomputable def smoothFitD2 (σ : ℝ) (h φ η : ℝ → ℝ) (x y : ℝ) : ℝ :=
  if y ≤ x then 0 else deriv (deriv (smoothFitTail σ h φ η x)) y

private lemma smoothFitBarrier_properties {σ : ℝ} {μ : ℝ → ℝ} {α α₀ β k K : ℝ}
    {h φ η : ℝ → ℝ} (hσ : 0 < σ) (hμ : ContDiff ℝ 1 μ)
    (hK : SatisfiesKaratzasDriftCondition μ α α₀ β) (hadm : IsAdmissibleRewardStructure h α k K)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (x : ℝ) :
    Continuous (smoothFitBarrier σ h φ η x) ∧ Continuous (smoothFitD1 σ h φ η x) ∧
      (∀ y, HasDerivAt (smoothFitBarrier σ h φ η x) (smoothFitD1 σ h φ η x y) y) ∧
      (∀ y, 0 ≤ smoothFitBarrier σ h φ η x y) ∧
      (∀ a b, a ≤ b → ∫ z in a..b, smoothFitD2 σ h φ η x z =
        smoothFitD1 σ h φ η x b - smoothFitD1 σ h φ η x a) ∧
      (∀ a b, IntervalIntegrable (smoothFitD2 σ h φ η x) volume a b) ∧
      (∃ BV BdV : ℝ, 0 ≤ BV ∧ 0 ≤ BdV ∧ (∀ y, |smoothFitBarrier σ h φ η x y| ≤ BV) ∧
        (∀ y, |smoothFitD1 σ h φ η x y| ≤ BdV)) ∧
      (∀ z, (σ ^ 2 / 2) * smoothFitD2 σ h φ η x z + μ z * smoothFitD1 σ h φ η x z -
        α * smoothFitBarrier σ h φ η x z + h z - α * gittinsAnalyticFormula σ h φ η x ≤ 0) := by
  obtain ⟨c₁, c₂, hc₁, hc₂, hφ0, -, hhom_s⟩ := exists_pos_scale_signs hadm.1 hhom
  let φs : ℝ → ℝ := fun y ↦ c₁ * φ y; let ηs : ℝ → ℝ := fun y ↦ c₂ * η y
  have hWx_sc : smoothFitTail σ h φs ηs x = smoothFitTail σ h φ η x := by
    ext y; simp only [smoothFitTail]; rw [resolventSolution_scale h φ η hc₁ hc₂ y,
      gittinsAnalyticFormula_scale h φ η hc₁ hc₂ x, show resolventSolution σ h φs ηs =
        resolventSolution σ h φ η from funext fun t ↦ resolventSolution_scale h φ η hc₁ hc₂ t,
      show φs = fun t ↦ c₁ * φ t from rfl, deriv_const_mul_field]
    field_simp [hc₁, hhom.deriv_phi_ne_zero hσ hadm.1 x]
  have hV_sc : smoothFitBarrier σ h φs ηs x = smoothFitBarrier σ h φ η x := by
    ext y; simp only [smoothFitBarrier_apply]; split_ifs <;> [rfl; exact congrFun hWx_sc y]
  rw [← hV_sc, ← show smoothFitD1 σ h φs ηs x = smoothFitD1 σ h φ η x from funext fun y ↦ by
      simp only [smoothFitD1, hWx_sc], ← show smoothFitD2 σ h φs ηs x = smoothFitD2 σ h φ η x from
      funext fun y ↦ by simp only [smoothFitD2, hWx_sc],
    ← gittinsAnalyticFormula_scale h φ η hc₁ hc₂ x]
  obtain ⟨hp_cd, -, hp_gen, hp_bdd⟩ := resolventSolution_isBounded_and_solves hσ hadm hhom_s
  have hiff := satisfiesHomogeneousBoundaryODE_iff.mp hhom_s
  have hφ := hhom_s.phi_pos_and_deriv_neg hσ hadm.1 hφ0
  let p := resolventSolution σ h φs ηs; let m := gittinsAnalyticFormula σ h φs ηs
  let c := deriv p x / deriv φs x; let Wx := smoothFitTail σ h φs ηs x
  have hWx_cd : ContDiff ℝ 2 Wx := (hp_cd.sub contDiff_const).sub (contDiff_const.mul hiff.1)
  have hm_eq : ∀ z, m z = (deriv p z * φs z - deriv φs z * p z) / (-deriv φs z) := fun z ↦
    ((gittinsWronskianFormula_resolventSolution_eq hσ hadm hhom_s z).1.trans
      (gittinsWronskianFormula_resolventSolution_eq hσ hadm hhom_s z).2).symm
  have hWx_x : Wx x = 0 := by
    have hdφx : deriv φs x ≠ 0 := (hφ x).2.ne
    change p x - m x - deriv p x / deriv φs x * φs x = 0
    rw [hm_eq x]; field_simp [hdφx]; ring
  have hdWx_y : ∀ y, HasDerivAt Wx (deriv p y - c * deriv φs y) y := fun y ↦
    (((hp_cd.differentiable two_ne_zero y).hasDerivAt.sub (hasDerivAt_const y (m x))).sub
      ((hiff.1.differentiable two_ne_zero y).hasDerivAt.const_mul c)).congr_deriv (by ring)
  have hdWx_x : deriv Wx x = 0 := by
    rw [(hdWx_y x).deriv]; dsimp [c]; rw [div_mul_cancel₀ _ (hφ x).2.ne, sub_self]
  have hVd : ∀ y, HasDerivAt (smoothFitBarrier σ h φs ηs x) (smoothFitD1 σ h φs ηs x y) y := by
    have hVdx : HasDerivAt (smoothFitBarrier σ h φs ηs x) 0 x := by
      have hl : HasDerivWithinAt (smoothFitBarrier σ h φs ηs x) 0 (Iic x) x :=
        (hasDerivWithinAt_const x (Iic x) (0 : ℝ)).congr (fun z hz ↦ by rw [smoothFitBarrier_apply,
          ite_eq_left_iff.mpr fun h ↦ absurd (mem_Iic.mp hz) h])
          (by rw [smoothFitBarrier_apply, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h])
      have hr : HasDerivWithinAt (smoothFitBarrier σ h φs ηs x) 0 (Ici x) x := by
        refine (hdWx_x ▸ (hWx_cd.differentiable two_ne_zero x).hasDerivAt.hasDerivWithinAt).congr
          (fun z hz ↦ ?_) (by rw [smoothFitBarrier_apply,
            ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]; exact hWx_x.symm)
        rcases eq_or_lt_of_le (mem_Ici.mp hz) with rfl | hgt
        · rw [smoothFitBarrier_apply, ite_eq_left_iff.mpr fun h ↦ absurd le_rfl h]
          exact hWx_x.symm
        · rw [smoothFitBarrier_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hgt)]; rfl
      have hu := hl.union hr; rwa [Iic_union_Ici, hasDerivWithinAt_univ] at hu
    intro y; rcases lt_trichotomy y x with hy | rfl | hy
    · simpa [smoothFitD1, hy.le] using (hasDerivAt_const y (0 : ℝ)).congr_of_eventuallyEq
        (by filter_upwards [Iio_mem_nhds hy] with z hz; simp [smoothFitBarrier_apply, hz.out.le])
    · simpa [smoothFitD1] using hVdx
    · simpa [smoothFitD1, not_le.mpr hy] using
        (hWx_cd.differentiable two_ne_zero y).hasDerivAt.congr_of_eventuallyEq (by
          filter_upwards [Ioi_mem_nhds hy] with z hz
          rw [smoothFitBarrier_apply, ite_eq_right_iff.mpr fun h ↦ absurd h (not_le.mpr hz.out)]
          rfl)
  have hVnn : ∀ y, 0 ≤ smoothFitBarrier σ h φs ηs x y := fun y ↦ by
    rw [smoothFitBarrier_apply]; split_ifs with hy; · exact le_rfl
    have hrm : MonotoneOn (fun z ↦ Wx z / φs z) (Ici x) :=
      monotoneOn_of_deriv_nonneg (convex_Ici x) (hWx_cd.continuous.continuousOn.div
          hiff.1.continuous.continuousOn fun z _ ↦ (hφ z).1.ne')
        ((hWx_cd.differentiable two_ne_zero).differentiableOn.div
          (hiff.1.differentiable two_ne_zero).differentiableOn fun z _ ↦ (hφ z).1.ne')
        fun z hz ↦ by
          have hdz : HasDerivAt (fun t ↦ Wx t / φs t)
              ((-deriv φs z / φs z ^ 2) * (m z - m x)) z := by
            refine (((hWx_cd.differentiable two_ne_zero z).hasDerivAt).div
              ((hiff.1.differentiable two_ne_zero z).hasDerivAt) (hφ z).1.ne').congr_deriv ?_
            change (deriv Wx z * φs z - Wx z * deriv φs z) / φs z ^ 2 = _
            rw [(hdWx_y z).deriv, hm_eq z]
            have hnum : (deriv p z - c * deriv φs z) * φs z - Wx z * deriv φs z = (-deriv φs z) *
                ((deriv p z * φs z - deriv φs z * p z) / (-deriv φs z) - m x) := by
              rw [mul_sub, mul_div_cancel₀ _ (neg_ne_zero.mpr (hφ z).2.ne)]
              change (deriv p z - c * deriv φs z) * φs z - (p z - m x - c * φs z) * deriv φs z =
                deriv p z * φs z - deriv φs z * p z - -deriv φs z * m x; ring
            rw [hnum]; ring
          rw [hdz.deriv]; exact mul_nonneg (div_nonneg (by linarith [(hφ z).2])
            (sq_pos_of_pos (hφ z).1).le) (sub_nonneg.mpr ((strictMono_gittinsAnalyticFormula
            hσ hμ hK hadm hhom_s).monotone (by rw [interior_Ici] at hz; exact hz.out.le)))
    have h0 := hrm self_mem_Ici (not_le.mp hy).le (not_le.mp hy).le
    dsimp only at h0; rw [hWx_x, zero_div] at h0; change 0 ≤ Wx y
    exact (div_nonneg_iff.mp h0).elim (·.1) fun h2 ↦ absurd (hφ y).1 (not_lt.mpr h2.2)
  have hd2c : Continuous (deriv (deriv Wx)) :=
    (contDiff_succ_iff_deriv.mp (show ContDiff ℝ (1 + 1) Wx from hWx_cd)).2.2.continuous_deriv
      le_rfl
  have hd2i : ∀ a b, IntervalIntegrable (smoothFitD2 σ h φs ηs x) volume a b := fun a b ↦ by
    wlog hab : a ≤ b generalizing a b; · exact (this b a (le_of_not_ge hab)).symm
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
    exact ((hd2c.intervalIntegrable a b).1.indicator (measurableSet_Ioi (a := x))).congr_fun
      (fun z _ ↦ by simp only [smoothFitD2, Set.indicator_apply, mem_Ioi]; by_cases hz : z ≤ x <;>
        simp [hz, Wx]) measurableSet_Ioc
  have hftc : ∀ a b, a ≤ b → ∫ z in a..b, smoothFitD2 σ h φs ηs x z =
      smoothFitD1 σ h φs ηs x b - smoothFitD1 σ h φs ηs x a := by
    have hside : ∀ a b, a ≤ b → (b ≤ x ∨ x ≤ a) → ∫ z in a..b, smoothFitD2 σ h φs ηs x z =
        smoothFitD1 σ h φs ηs x b - smoothFitD1 σ h φs ηs x a := fun a b hab hs ↦ by
      rcases hs with hbx | hxa
      · rw [intervalIntegral.integral_of_le hab, setIntegral_eq_zero_of_forall_eq_zero fun z hz ↦
          by simp [smoothFitD2, hz.2.trans hbx]]; simp [smoothFitD1, hab.trans hbx, hbx]
      · have heq : ∫ z in a..b, smoothFitD2 σ h φs ηs x z = ∫ z in a..b, deriv (deriv Wx) z := by
          rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab]
          exact setIntegral_congr_fun measurableSet_Ioc fun z hz ↦ by
            simp [smoothFitD2, not_le.mpr (hxa.trans_lt hz.1), Wx]
        rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦
          (hWx_cd.differentiable_deriv_two z).hasDerivAt) (hd2c.intervalIntegrable a b)]
        have hs' : ∀ t ≥ x, smoothFitD1 σ h φs ηs x t = deriv Wx t := fun t ht ↦ by
          dsimp [smoothFitD1]; split_ifs with htx
          · exact (le_antisymm htx ht ▸ hdWx_x).symm
          · rfl
        rw [hs' a hxa, hs' b (hxa.trans hab)]
    intro a b hab; by_cases hbx : b ≤ x; · exact hside a b hab (Or.inl hbx)
    · by_cases hxa : x ≤ a; · exact hside a b hab (Or.inr hxa)
      · rw [← intervalIntegral.integral_add_adjacent_intervals (hd2i a x) (hd2i x b),
          hside a x (le_of_not_ge hxa) (Or.inl le_rfl),
          hside x b (le_of_not_ge hbx) (Or.inr le_rfl)]; ring
  obtain ⟨Mdp, hMdp0, hMdp⟩ := deriv_resolventSolution_abs_le hσ hμ hK hadm hhom_s
  obtain ⟨hψc, -, hψa, -⟩ := phi_deriv2_ode_and_sign_of_pos hσ hadm.1 hμ hK hhom_s hφ0
  have hφa := antitone_of_deriv_nonpos (hiff.1.differentiable two_ne_zero) fun y ↦ (hφ y).2.le
  have hψt := antitone_of_deriv_nonpos (hψc.differentiable two_ne_zero) hψa
  let BV : ℝ := max |k| |K| + |m x| + |c| * φs x; let BdV : ℝ := Mdp + |c| * (-deriv φs x)
  have hBV0 : 0 ≤ BV := by positivity [(hφ x).1.le]
  have hBdV0 : 0 ≤ BdV := add_nonneg hMdp0 (mul_nonneg (abs_nonneg c) (by linarith [(hφ x).2]))
  refine ⟨Continuous.if_le continuous_const hWx_cd.continuous continuous_id continuous_const
      fun y hy ↦ by subst hy; exact hWx_x.symm, Continuous.if_le continuous_const
      (hWx_cd.continuous_deriv one_le_two) continuous_id continuous_const
      fun y hy ↦ by subst hy; exact hdWx_x.symm,
    hVd, hVnn, hftc, hd2i, ⟨BV, BdV, hBV0, hBdV0, fun y ↦ ?_, fun y ↦ ?_⟩, fun z ↦ ?_⟩
  · rw [smoothFitBarrier_apply]; split_ifs with hy; · simpa [abs_zero] using hBV0
    have hφb : |φs y| ≤ φs x := by rw [abs_of_pos (hφ y).1]; exact hφa (not_le.mp hy).le
    have hsub := (abs_sub (p y - m x) (c * φs y)).trans
      (add_le_add (abs_sub _ _) (abs_mul c (φs y)).le)
    have hbd2 := mul_le_mul_of_nonneg_left hφb (abs_nonneg c)
    change |p y - m x - c * φs y| ≤ BV; dsimp only [BV]; linarith [hp_bdd y]
  · dsimp [smoothFitD1]; split_ifs with hy; · simpa [abs_zero] using hBdV0
    have hdφb : |deriv φs y| ≤ -deriv φs x := by
      rw [abs_of_neg (hφ y).2]; exact hψt (not_le.mp hy).le
    rw [(hdWx_y y).deriv]
    have hsub := (abs_sub (deriv p y) (c * deriv φs y)).trans
      (add_le_add le_rfl (abs_mul c (deriv φs y)).le)
    have hbd2 := mul_le_mul_of_nonneg_left hdφb (abs_nonneg c); dsimp [BdV]; linarith [hMdp y]
  · dsimp [smoothFitD2, smoothFitD1, smoothFitBarrier]; split_ifs with hz
    · simp only [mul_zero, add_zero, sub_zero]; have hzx := hadm.2.2.1.monotone hz
      have hmlt := reward_lt_alpha_mul_gittinsAnalyticFormula hσ hμ hK hadm hhom_s x
      change 0 + h z - α * m x ≤ 0; linarith
    · have hgen_Wx : discountedGenerator σ μ α Wx z = -h z + α * m x := by
        rw [show Wx = (fun y ↦ p y - m x) - fun y ↦ c * φs y from rfl,
          discountedGenerator_sub (hp_cd.sub contDiff_const) (contDiff_const.mul hiff.1) z,
          show (fun y ↦ p y - m x) = p - fun _ ↦ m x from rfl,
          discountedGenerator_sub hp_cd contDiff_const z, discountedGenerator_const_mul,
          discountedGenerator_const, hp_gen z, hiff.2.2.1 z]; ring
      rw [discountedGenerator_apply] at hgen_Wx; change _ + _ - α * Wx z + h z - α * m x ≤ 0
      linarith

private lemma hasDerivAt_avg_of_ftc {F G : ℝ → ℝ} {ε : ℝ} (hF : Continuous F)
    (hftc : ∀ y, ∫ u in (0 : ℝ)..ε, G (y + u) = F (y + ε) - F y) (y : ℝ) :
    HasDerivAt (fun t ↦ ε⁻¹ * ∫ u in (0 : ℝ)..ε, F (t + u))
      (ε⁻¹ * ∫ u in (0 : ℝ)..ε, G (y + u)) y := by
  have heq : (fun t ↦ ε⁻¹ * ∫ u in (0 : ℝ)..ε, F (t + u)) =
      fun t ↦ ε⁻¹ * ((∫ z in (0 : ℝ)..(t + ε), F z) - ∫ z in (0 : ℝ)..t, F z) := funext fun t ↦ by
    rw [intervalIntegral.integral_comp_add_left F t, add_zero]; congr 1
    exact (intervalIntegral.integral_interval_sub_left
      (hF.intervalIntegrable 0 (t + ε)) (hF.intervalIntegrable 0 t)).symm
  rw [heq, hftc y]; exact (((hF.integral_hasStrictDerivAt 0 (y + ε)).hasDerivAt.comp_add_const
    y ε).sub (hF.integral_hasStrictDerivAt 0 y).hasDerivAt).const_mul ε⁻¹

private lemma avg_abs_le {f : ℝ → ℝ} {ε B y : ℝ} (hε : 0 < ε) (hc : Continuous f)
    (hf : ∀ z, |f z| ≤ B) : ε⁻¹ * |∫ u in (0 : ℝ)..ε, f (y + u)| ≤ B := by
  have h1 := (intervalIntegral.abs_integral_le_integral_abs hε.le).trans
    (intervalIntegral.integral_mono_on hε.le
      ((hc.comp (continuous_const.add continuous_id)).abs.intervalIntegrable 0 ε)
      (intervalIntegrable_const : IntervalIntegrable (fun _ ↦ B) volume 0 ε) fun u _ ↦ hf (y + u))
  rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm] at h1
  exact (mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hε.le)).trans_eq (by field_simp [hε.ne'])

private lemma smoothFitBarrierReg_deriv_formulas {σ : ℝ} {μ : ℝ → ℝ} {α α₀ β k K : ℝ}
    {h φ η : ℝ → ℝ} (hσ : 0 < σ) (hμ : ContDiff ℝ 1 μ)
    (hK : SatisfiesKaratzasDriftCondition μ α α₀ β) (hadm : IsAdmissibleRewardStructure h α k K)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    (∀ y, HasDerivAt (smoothFitBarrierReg σ h φ η x ε)
        (ε⁻¹ * ∫ u in (0 : ℝ)..ε, smoothFitD1 σ h φ η x (y + u)) y) ∧
      (∀ y, HasDerivAt (deriv (smoothFitBarrierReg σ h φ η x ε))
        (ε⁻¹ * ∫ u in (0 : ℝ)..ε, smoothFitD2 σ h φ η x (y + u)) y) ∧
      ContDiff ℝ 2 (smoothFitBarrierReg σ h φ η x ε) := by
  obtain ⟨hV_c, hdV_c, hVd, -, hftc, -, -, -⟩ := smoothFitBarrier_properties hσ hμ hK hadm hhom x
  let V := smoothFitBarrier σ h φ η x; let dV := smoothFitD1 σ h φ η x
  let d2V := smoothFitD2 σ h φ η x
  have h1 : ∀ y, ∫ u in (0 : ℝ)..ε, dV (y + u) = V (y + ε) - V y := fun y ↦ by
    rw [intervalIntegral.integral_comp_add_left dV y, add_zero,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun z _ ↦ hVd z)
        (hdV_c.intervalIntegrable y (y + ε))]
  have h2 : ∀ y, ∫ u in (0 : ℝ)..ε, d2V (y + u) = dV (y + ε) - dV y := fun y ↦ by
    rw [intervalIntegral.integral_comp_add_left d2V y, add_zero, hftc y (y + ε) (by linarith)]
  let D1 : ℝ → ℝ := fun t ↦ ε⁻¹ * ∫ u in (0 : ℝ)..ε, dV (t + u)
  let D2 : ℝ → ℝ := fun t ↦ ε⁻¹ * ∫ u in (0 : ℝ)..ε, d2V (t + u)
  have hd1 : ∀ y, HasDerivAt (smoothFitBarrierReg σ h φ η x ε) (D1 y) y := fun y ↦ by
    rw [smoothFitBarrierReg_def]; exact hasDerivAt_avg_of_ftc hV_c h1 y
  have hd2 : ∀ y, HasDerivAt D1 (D2 y) y := fun y ↦ hasDerivAt_avg_of_ftc hdV_c h2 y
  have hc2 : Continuous D2 := by
    rw [show D2 = fun y ↦ ε⁻¹ * (dV (y + ε) - dV y) from funext fun y ↦ by dsimp [D2]; rw [h2 y]]
    exact continuous_const.mul ((hdV_c.comp (continuous_id.add continuous_const)).sub hdV_c)
  exact ⟨hd1, (funext fun t ↦ (hd1 t).deriv) ▸ hd2, contDiff2_of_deriv2 hd1 hd2 hc2⟩

/-- Combined verification bundle for `smoothFitBarrierReg` exported for Karatzas's theorem. -/
theorem smoothFitBarrierReg_spec {σ : ℝ} {μ : ℝ → ℝ} {α α₀ β k K : ℝ} {h φ η : ℝ → ℝ}
    (hσ : 0 < σ) (hμ : ContDiff ℝ 1 μ) (hK : SatisfiesKaratzasDriftCondition μ α α₀ β)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (x : ℝ) :
    (∀ ε > 0, ContDiff ℝ 2 (smoothFitBarrierReg σ h φ η x ε)) ∧
      (∀ ε > 0, ∀ y, 0 ≤ smoothFitBarrierReg σ h φ η x ε y) ∧
      (∀ ε > 0, ∃ B₀ : ℝ, ∀ y, |smoothFitBarrierReg σ h φ η x ε y| ≤ B₀ ∧
        |deriv (smoothFitBarrierReg σ h φ η x ε) y| ≤ B₀ ∧
        |deriv (deriv (smoothFitBarrierReg σ h φ η x ε)) y| ≤ B₀) ∧
      (∃ C ≥ 0, (∀ ε > 0, smoothFitBarrierReg σ h φ η x ε x ≤ C * ε) ∧
        (∀ ε > 0, ∀ y, discountedGenerator σ μ α (smoothFitBarrierReg σ h φ η x ε) y +
          h y - α * gittinsAnalyticFormula σ h φ η x ≤ C * ε)) := by
  obtain ⟨hVc, hdVc, hVd, hVnn, hftc, hd2Vi, ⟨BV, BdV, _, hBdV0, hBV, hBdV⟩, hpt⟩ :=
    smoothFitBarrier_properties hσ hμ hK hadm hhom x
  have hdrv : ∀ {ε : ℝ}, 0 < ε → _ :=
    fun hε ↦ smoothFitBarrierReg_deriv_formulas hσ hμ hK hadm hhom x hε
  refine ⟨fun _ hε ↦ (hdrv hε).2.2,
    fun _ hε _ ↦ mul_nonneg (inv_nonneg.mpr hε.le)
      (intervalIntegral.integral_nonneg hε.le fun _ _ ↦ hVnn _), fun ε hε ↦ ?_, ?_⟩
  · obtain ⟨hd1, hd2, -⟩ := hdrv hε
    refine ⟨max BV (max BdV (ε⁻¹ * (2 * BdV))), fun y ↦ ⟨?_, ?_, ?_⟩⟩
    · rw [smoothFitBarrierReg_apply, abs_mul, abs_of_pos (inv_pos.mpr hε)]
      exact (avg_abs_le hε hVc hBV).trans (le_max_left _ _)
    · rw [(hd1 y).deriv, abs_mul, abs_of_pos (inv_pos.mpr hε)]
      exact (avg_abs_le hε hdVc hBdV).trans ((le_max_left _ _).trans (le_max_right _ _))
    · rw [(hd2 y).deriv, intervalIntegral.integral_comp_add_left (smoothFitD2 σ h φ η x) y,
        add_zero, hftc y (y + ε) (by linarith), abs_mul, abs_of_pos (inv_pos.mpr hε)]
      have hsub : |smoothFitD1 σ h φ η x (y + ε) - smoothFitD1 σ h φ η x y| ≤ 2 * BdV := by
        linarith [abs_sub (smoothFitD1 σ h φ η x (y + ε)) (smoothFitD1 σ h φ η x y),
          hBdV (y + ε), hBdV y]
      exact (mul_le_mul_of_nonneg_left hsub (inv_nonneg.mpr hε.le)).trans
        ((le_max_right _ _).trans (le_max_right _ _))
  · obtain ⟨Lμ, hLipμ⟩ := hK.exists_lipschitzWith (hμ.differentiable one_ne_zero)
    obtain ⟨Mdh, hMdh0, hMdh⟩ := abs_deriv_le_of_isAdmissible hadm
    let V := smoothFitBarrier σ h φ η x; let dV := smoothFitD1 σ h φ η x
    let d2V := smoothFitD2 σ h φ η x; let C : ℝ := BdV + (Lμ : ℝ) * BdV + Mdh + (α + 1) * BdV
    have hC0 : 0 ≤ C := by have := hadm.1.le; dsimp [C]; positivity
    refine ⟨C, hC0, fun ε hε ↦ ?_, fun ε hε y ↦ ?_⟩
    · have hl := intervalIntegral.integral_mono_on hε.le
        ((hVc.comp (continuous_const.add continuous_id)).intervalIntegrable 0 ε)
        (intervalIntegrable_const (μ := volume)) fun u hu ↦ by
          have hb := abs_sub_le_of_abs_deriv_le (fun z ↦ (hVd z).differentiableAt)
            (fun z ↦ (hVd z).deriv ▸ hBdV z) (by linarith [hu.1] : x ≤ x + u)
          change |V x - V (x + u)| ≤ BdV * (x + u - x) at hb
          rw [show V x = 0 by simp [V, smoothFitBarrier_apply], zero_sub, abs_neg,
            add_sub_cancel_left] at hb
          exact (le_abs_self _).trans (hb.trans (mul_le_mul_of_nonneg_left hu.2 hBdV0))
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hl
      rw [smoothFitBarrierReg_apply]
      calc ε⁻¹ * ∫ u in (0 : ℝ)..ε, V (x + u) ≤ ε⁻¹ * (ε * (BdV * ε)) :=
            mul_le_mul_of_nonneg_left hl (inv_nonneg.mpr hε.le)
        _ = BdV * ε := by field_simp [hε.ne']
        _ ≤ C * ε := mul_le_mul_of_nonneg_right
            (by dsimp [C]; nlinarith [Lμ.coe_nonneg, hBdV0, hadm.1]) hε.le
    · obtain ⟨hd1, hd2, -⟩ := hdrv hε; rw [discountedGenerator_apply, (hd2 y).deriv, (hd1 y).deriv,
        smoothFitBarrierReg_apply]
      let hm := gittinsAnalyticFormula σ h φ η x
      let F : ℝ → ℝ := fun u ↦ (σ ^ 2 / 2) * d2V (y + u) + μ (y + u) * dV (y + u) -
        α * V (y + u) + h (y + u) - α * hm
      let G : ℝ → ℝ := fun u ↦ (μ y - μ (y + u)) * dV (y + u) + (h y - h (y + u))
      have hGle : ∀ u ∈ Icc 0 ε, G u ≤ ((Lμ : ℝ) * BdV + Mdh) * ε := fun u hu ↦ by
        have hμd : |μ y - μ (y + u)| ≤ (Lμ : ℝ) * ε := by
          have h1 := hLipμ.dist_le_mul y (y + u)
          rw [Real.dist_eq, Real.dist_eq, show y - (y + u) = -u by ring, abs_neg,
            abs_of_nonneg hu.1] at h1
          exact h1.trans (mul_le_mul_of_nonneg_left hu.2 Lμ.coe_nonneg)
        have hhd : |h y - h (y + u)| ≤ Mdh * ε := (abs_sub_le_of_abs_deriv_le
          (fun z ↦ hadm.2.2.2.1 z) hMdh (by linarith [hu.1] : y ≤ y + u)).trans
          (by nlinarith [hu.2, hMdh0])
        calc G u ≤ |(μ y - μ (y + u)) * dV (y + u)| + |h y - h (y + u)| :=
              (le_abs_self _).trans (abs_add_le _ _)
          _ ≤ ((Lμ : ℝ) * ε) * BdV + Mdh * ε := by rw [abs_mul]; gcongr; exact hBdV (y + u)
          _ = ((Lμ : ℝ) * BdV + Mdh) * ε := by ring
      have hcomp : IntervalIntegrable (fun u ↦ d2V (y + u)) volume 0 ε := by
        have h0 : IntervalIntegrable (fun u ↦ d2V (u + y)) volume 0 ε := by
          simpa [add_sub_cancel_right] using
            (hd2Vi y (ε + y)).comp_add_right (f := d2V) (a := y) (b := ε + y) y
        simpa [add_comm] using h0
      have hd2i := hcomp.const_mul (σ ^ 2 / 2)
      have hadd : Continuous (fun u : ℝ ↦ y + u) := continuous_const.add continuous_id
      have hdVi : IntervalIntegrable (fun u ↦ dV (y + u)) volume 0 ε :=
        (hdVc.comp hadd).intervalIntegrable 0 ε
      have hVi : IntervalIntegrable (fun u ↦ V (y + u)) volume 0 ε :=
        (hVc.comp hadd).intervalIntegrable 0 ε
      have hFG : (fun u ↦ F u + G u) = fun u ↦ (σ ^ 2 / 2) * d2V (y + u) +
          (μ y * dV (y + u) - α * V (y + u) + (h y - α * hm)) :=
        funext fun u ↦ by dsimp [F, G]; ring
      have hFGi : IntervalIntegrable (fun u ↦ F u + G u) volume 0 ε := by
        rw [hFG]; exact hd2i.add (((hdVi.const_mul _).sub (hVi.const_mul _)).add
          (intervalIntegrable_const (μ := volume)))
      have havg : ε⁻¹ * ∫ u in (0 : ℝ)..ε, (F u + G u) =
          (σ ^ 2 / 2) * (ε⁻¹ * ∫ u in (0 : ℝ)..ε, d2V (y + u)) +
            μ y * (ε⁻¹ * ∫ u in (0 : ℝ)..ε, dV (y + u)) -
            α * (ε⁻¹ * ∫ u in (0 : ℝ)..ε, V (y + u)) + h y - α * hm := by
        rw [hFG, intervalIntegral.integral_add hd2i (((hdVi.const_mul _).sub
            (hVi.const_mul _)).add (intervalIntegrable_const (μ := volume))),
          intervalIntegral.integral_add ((hdVi.const_mul _).sub (hVi.const_mul _))
            (intervalIntegrable_const (μ := volume)),
          intervalIntegral.integral_sub (hdVi.const_mul _) (hVi.const_mul _),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const,
          smul_eq_mul, sub_zero]; field_simp [hε.ne']; ring
      change (σ ^ 2 / 2) * (ε⁻¹ * ∫ u in (0 : ℝ)..ε, d2V (y + u)) +
          μ y * (ε⁻¹ * ∫ u in (0 : ℝ)..ε, dV (y + u)) -
          α * (ε⁻¹ * ∫ u in (0 : ℝ)..ε, V (y + u)) + h y - α * hm ≤ C * ε
      rw [← havg]
      have hub := intervalIntegral.integral_mono_on hε.le hFGi
        (intervalIntegrable_const (μ := volume) (c := ((Lμ : ℝ) * BdV + Mdh) * ε))
        fun u hu ↦ by have h1 : F u ≤ 0 := hpt (y + u); have h2 := hGle u hu; linarith
      rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hub
      calc ε⁻¹ * ∫ u in (0 : ℝ)..ε, (F u + G u) ≤ ε⁻¹ * (ε * (((Lμ : ℝ) * BdV + Mdh) * ε)) :=
            mul_le_mul_of_nonneg_left hub (inv_nonneg.mpr hε.le)
        _ = ((Lμ : ℝ) * BdV + Mdh) * ε := by field_simp [hε.ne']
        _ ≤ C * ε := mul_le_mul_of_nonneg_right
            (by dsimp [C]; linarith [mul_nonneg (by linarith [hadm.1] : 0 ≤ α + 1) hBdV0]) hε.le

/-- $C^2$ regularity of `smoothFitBarrierReg` for any $\varepsilon > 0$. -/
theorem contDiff_smoothFitBarrierReg {σ : ℝ} {μ : ℝ → ℝ} {α α₀ β k K : ℝ} {h φ η : ℝ → ℝ}
    (hσ : 0 < σ) (hμ : ContDiff ℝ 1 μ) (hK : SatisfiesKaratzasDriftCondition μ α α₀ β)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ 2 (smoothFitBarrierReg σ h φ η x ε) :=
  (smoothFitBarrierReg_spec hσ hμ hK hadm hhom x).1 ε hε

/-- Nonnegativity of `smoothFitBarrierReg` for any $\varepsilon > 0$. -/
theorem smoothFitBarrierReg_nonneg {σ : ℝ} {μ : ℝ → ℝ} {α α₀ β k K : ℝ} {h φ η : ℝ → ℝ}
    (hσ : 0 < σ) (hμ : ContDiff ℝ 1 μ) (hK : SatisfiesKaratzasDriftCondition μ α α₀ β)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (x : ℝ) {ε : ℝ} (hε : 0 < ε) (y : ℝ) :
    0 ≤ smoothFitBarrierReg σ h φ η x ε y :=
  (smoothFitBarrierReg_spec hσ hμ hK hadm hhom x).2.1 ε hε y

/-- Global $C^2$ uniform boundedness of `smoothFitBarrierReg` for any $\varepsilon > 0$. -/
theorem exists_c2_bound_smoothFitBarrierReg {σ : ℝ} {μ : ℝ → ℝ} {α α₀ β k K : ℝ} {h φ η : ℝ → ℝ}
    (hσ : 0 < σ) (hμ : ContDiff ℝ 1 μ) (hK : SatisfiesKaratzasDriftCondition μ α α₀ β)
    (hadm : IsAdmissibleRewardStructure h α k K)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (x : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B₀ : ℝ, ∀ y, |smoothFitBarrierReg σ h φ η x ε y| ≤ B₀ ∧
      |deriv (smoothFitBarrierReg σ h φ η x ε) y| ≤ B₀ ∧
      |deriv (deriv (smoothFitBarrierReg σ h φ η x ε)) y| ≤ B₀ :=
  (smoothFitBarrierReg_spec hσ hμ hK hadm hhom x).2.2.1 ε hε

/-- Uniform $O(\varepsilon)$ boundary value at $x$ and global generator superharmonicity bound for
`smoothFitBarrierReg`. -/
theorem exists_generator_bound_smoothFitBarrierReg {σ : ℝ} {μ : ℝ → ℝ} {α α₀ β k K : ℝ}
    {h φ η : ℝ → ℝ} (hσ : 0 < σ) (hμ : ContDiff ℝ 1 μ)
    (hK : SatisfiesKaratzasDriftCondition μ α α₀ β) (hadm : IsAdmissibleRewardStructure h α k K)
    (hhom : SatisfiesHomogeneousBoundaryODE σ μ α φ η) (x : ℝ) :
    ∃ C ≥ 0, (∀ ε > 0, smoothFitBarrierReg σ h φ η x ε x ≤ C * ε) ∧
      (∀ ε > 0, ∀ y, discountedGenerator σ μ α (smoothFitBarrierReg σ h φ η x ε) y +
        h y - α * gittinsAnalyticFormula σ h φ η x ≤ C * ε) :=
  (smoothFitBarrierReg_spec hσ hμ hK hadm hhom x).2.2.2

end Papers.arxiv_2311_13461
