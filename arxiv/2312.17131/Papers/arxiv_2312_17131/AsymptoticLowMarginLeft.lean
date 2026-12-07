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

public import Papers.arxiv_2312_17131.AsymptoticLowMargin
public import Papers.arxiv_2312_17131.NonCheapLowMarginLowGammaSol
public import Papers.arxiv_2312_17131.NonCheapLowMarginLowGammaProps

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Left-Side Critical Asymptotics for Low-Margin Non-Cheap Reinsurance (`\gamma \uparrow \gamma_1`)

This module completes the left-side critical asymptotic analysis of Subsection 4.1.2 of Kelbert,
Moreno-Franco, and Pogorelov, *Optimal Risk Policies and Periodic Dividend Strategies for an
Insurance Company* (`arXiv:2312.17131v2`), under standard Lean axioms.

## Main results

* `c23Coeff_at_xBarThreshold_eq_c32Coeff`: critical coefficient identity
  `c_{2,3}(\bar{x}) = c_{3,2}(1)` at `\gamma = \gamma_1` (L983).
* `tendsto_lowMarginBarrierLow_nhdsLT_gamma1`:
  `\lim_{\gamma \uparrow \gamma_1} b_\gamma = \bar{x}` (L993).
* `tendsto_lowMarginRetentionLow_nhdsLT_gamma1`:
  `\lim_{\gamma \uparrow \gamma_1} x_\gamma = \bar{x}` (L993).
* `tendsto_lowMarginLowGammaSol_nhdsLT_gamma1`: pointwise value-function convergence
  `v_{\gamma, b_\gamma}(x) \to v_{\gamma_1, \bar{x}}(x)` as `\gamma \uparrow \gamma_1` for every
  `x \ge 0` (L993).

## Source correspondence

`OPR_one_barrier_claims_12_12_23.tex`: Sub-subsection `\ref{SS2}`
(lines 983–994).
-/

public section

noncomputable section

open Filter Set Real
open scoped Topology

namespace Papers.arxiv_2312_17131

private lemma lowMarginLeftBranch_shift_left {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (M x : ℝ) :
    lowMarginLeftBranch δ σ μ η M x = Real.exp M * lowMarginLeftBranch δ σ μ η 0 x := by
  have heq : eqxoParamInv δ σ μ η M x = eqxoParamInv δ σ μ η 0 x - M := by
    refine eq_sub_of_add_eq ((strictMono_eqxoParam hδ hσ hη hημ 0).injective ?_)
    have hs : ∀ z, eqxoParam δ σ μ η M z = eqxoParam δ σ μ η 0 (z + M) := fun _ ↦ by
      simp only [eqxoParam_apply, add_zero]; ring
    rw [← hs, eqxoParam_eqxoParamInv hδ hσ hη hημ M x, eqxoParam_eqxoParamInv hδ hσ hη hημ 0 x]
  rw [lowMarginLeftBranch_apply, lowMarginLeftBranch_apply, heq, zero_add,
    show M + (eqxoParamInv δ σ μ η 0 x - M) = eqxoParamInv δ σ μ η 0 x by ring,
    show -(eqxoParamInv δ σ μ η 0 x - M) = M + -eqxoParamInv δ σ μ η 0 x by ring,
    Real.exp_add]; ring

private lemma continuous_lambdaGamma_at {δ σ η : ℝ} : Continuous (lambdaGamma δ σ η) := by
  rw [show lambdaGamma δ σ η = fun γ ↦ (-η - Real.sqrt (η ^ 2 + 2 * σ ^ 2 * (δ + γ))) / σ ^ 2
    from funext (lambdaGamma_def δ σ η)]
  fun_prop

private lemma continuous_lowMarginLeftBranch_zero {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) : Continuous (lowMarginLeftBranch δ σ μ η 0) :=
  continuous_iff_continuousAt.mpr fun x ↦
    (hasDerivAt_lowMarginLeftBranch hδ hσ hη hημ 0 x).continuousAt

private lemma lowMarginM2_at_barrierLow_eq_zero {δ σ μ η γ : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η)
    (hγ : γ ∈ Set.Ioo (gamma2Threshold δ σ μ η) (gamma1Threshold δ σ μ η)) :
    lowMarginM2 δ σ μ η γ (lowMarginBarrierLow δ σ μ η γ) = 0 := by
  obtain ⟨hγ₂_mem, _, _, _, hE12_all⟩ := rem3_13 hδ hσ hη hημ hμ2η
  have hγ_pos : 0 < γ := hγ₂_mem.1.trans hγ.1
  have hα_gt1 := one_lt_alphaGamma_of_lt_gamma1Threshold hδ hσ hη hημ hμ2η hγ_pos hγ.2
  have hb_pos : 0 < lowMarginBarrierLow δ σ μ η γ := (T3_mid hδ hσ hη hημ hμ2η hγ).1
  obtain ⟨hM₂_mem, hpos_iff, _⟩ := lowMarginM2_spec hδ hσ hη hημ hμ2η hγ_pos hα_gt1.le
    (hE12_all γ hγ).1 ⟨hb_pos, (lowMarginBarrierLow_apply δ σ μ η γ).le⟩
  rw [lowMarginBarrierLow_apply] at hpos_iff hM₂_mem ⊢
  exact le_antisymm (not_lt.mp (fun hlt ↦ lt_irrefl _ (hpos_iff.mp hlt))) hM₂_mem.1

private lemma lowMarginCriticalSol_at_xBar {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) :
    lowMarginCriticalSol δ σ μ η (xBarThreshold δ σ μ η) =
      lowMarginLeftBranch δ σ μ η (lowMarginCriticalM δ σ μ η) (xBarThreshold δ σ μ η) := by
  set xBar := xBarThreshold δ σ μ η; set mCrit := lowMarginCriticalM δ σ μ η
  have hxBar := xBarThreshold_pos hδ hσ hη hημ hμ2η
  have hcont := (lowMarginCriticalSol_isHjbSolution hδ hσ hη hημ hμ2η).2.2.1
  have hL1 : Tendsto (lowMarginCriticalSol δ σ μ η) (𝓝[<] xBar)
      (𝓝 (lowMarginCriticalSol δ σ μ η xBar)) :=
    (hcont xBar hxBar.le).tendsto.mono_left
      (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hxBar)
        fun _ ht ↦ ht.1.le))
  have hL2 : Tendsto (lowMarginCriticalSol δ σ μ η) (𝓝[<] xBar)
      (𝓝 (lowMarginLeftBranch δ σ μ η mCrit xBar)) := by
    have hcontL := ((hasDerivAt_lowMarginLeftBranch hδ hσ hη hημ mCrit
      xBar).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Iio xBar)))
    refine hcontL.congr' (Eventually.mono (Ioo_mem_nhdsLT hxBar) fun y hy ↦ ?_)
    rw [lowMarginCriticalSol_apply, ite_eq_right hy.1.not_ge, ite_eq_left hy.2]
  exact tendsto_nhds_unique hL1 hL2

/-- Critical coefficient identity `c_{2,3}(\bar{x}) = c_{3,2}(1)` at `\gamma = \gamma_1` (L983). -/
theorem c23Coeff_at_xBarThreshold_eq_c32Coeff {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ) (hη : 0 < η)
    (hημ : η < μ) (hμ2η : μ < 2 * η) :
    c23Coeff δ σ μ η (gamma1Threshold δ σ μ η) (xBarThreshold δ σ μ η) =
      -μ / (σ ^ 2 * 1 * (lambdaGamma δ σ η (gamma1Threshold δ σ μ η)) ^ 2) := by
  rw [c23Coeff_at_xBarThreshold hδ hσ hη hημ hμ2η]; ring

/-- Left limit `\lim_{\gamma \uparrow \gamma_1} b_\gamma = \bar{x}` for the optimal periodic
dividend barrier `lowMarginBarrierLow` (L993). -/
theorem tendsto_lowMarginBarrierLow_nhdsLT_gamma1 {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) :
    Tendsto (lowMarginBarrierLow δ σ μ η) (𝓝[<] (gamma1Threshold δ σ μ η))
      (𝓝 (xBarThreshold δ σ μ η)) := by
  rw [lowMarginBarrierLow_def]
  exact tendsto_lowMarginBMax_gamma1 hδ hσ hη hημ hμ2η

/-- Left limit `\lim_{\gamma \uparrow \gamma_1} x_\gamma = \bar{x}` for the optimal full
risk-retention threshold `lowMarginRetentionLow` (L993). -/
theorem tendsto_lowMarginRetentionLow_nhdsLT_gamma1 {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) :
    Tendsto (lowMarginRetentionLow δ σ μ η) (𝓝[<] (gamma1Threshold δ σ μ η))
      (𝓝 (xBarThreshold δ σ μ η)) := by
  rw [lowMarginRetentionLow_def]
  simpa only [zero_add] using (tendsto_fBarFunc_alphaGamma_gamma1 hδ hσ hη hημ hμ2η).add
    (tendsto_lowMarginBarrierLow_nhdsLT_gamma1 hδ hσ hη hημ hμ2η)

/-- Left-side pointwise value-function convergence
`v_{\gamma, b_\gamma}(x) \to v_{\gamma_1, \bar{x}}(x)` as `\gamma \uparrow \gamma_1` for every
`x \ge 0` (Section 4.1.2, L993). -/
theorem tendsto_lowMarginLowGammaSol_nhdsLT_gamma1 {δ σ μ η : ℝ} (hδ : 0 < δ) (hσ : 0 < σ)
    (hη : 0 < η) (hημ : η < μ) (hμ2η : μ < 2 * η) :
    ∀ x ≥ 0, Tendsto (fun γ ↦ lowMarginLowGammaSol δ σ μ η γ (lowMarginBarrierLow δ σ μ η γ) x)
      (𝓝[<] (gamma1Threshold δ σ μ η)) (𝓝 (lowMarginCriticalSol δ σ μ η x)) := by
  intro x hx; have hμ := hη.trans hημ
  set xBar := xBarThreshold δ σ μ η; set g1 := gamma1Threshold δ σ μ η
  set g2 := gamma2Threshold δ σ μ η; set mCrit := lowMarginCriticalM δ σ μ η
  have hxBar := xBarThreshold_pos hδ hσ hη hημ hμ2η
  have hg1 := gamma1Threshold_pos hδ hσ hμ hμ2η
  have hg2_lt : g2 < g1 := (rem3_13 hδ hσ hη hημ hμ2η).1.2
  have hM := tendsto_lowMarginZeroGammaM_gamma1 hδ hσ hη hημ hμ2η
  have hexpM : Tendsto (fun γ ↦ Real.exp (lowMarginZeroGammaM δ σ μ η γ)) (𝓝[<] g1)
      (𝓝 (Real.exp mCrit)) := Real.continuous_exp.continuousAt.tendsto.comp hM
  have hb := tendsto_lowMarginBarrierLow_nhdsLT_gamma1 hδ hσ hη hημ hμ2η
  have hxγ := tendsto_lowMarginRetentionLow_nhdsLT_gamma1 hδ hσ hη hημ hμ2η
  have hα : Tendsto (alphaGamma δ σ μ η) (𝓝[<] g1) (𝓝 1) := by
    rw [show alphaGamma δ σ μ η = f2Func δ σ μ η from funext fun γ ↦ (f2Func_apply _ _ _ _ γ).symm]
    exact (l4 hδ hσ hη hημ hμ2η).2.2.1
  have hlam : Tendsto (lambdaGamma δ σ η) (𝓝[<] g1) (𝓝 (lambdaGamma δ σ η g1)) :=
    continuous_lambdaGamma_at.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hvAtB_tend : Tendsto (fun γ ↦ lowMarginLeftBranch δ σ μ η (lowMarginZeroGammaM δ σ μ η γ)
      (lowMarginBarrierLow δ σ μ η γ)) (𝓝[<] g1)
      (𝓝 (lowMarginLeftBranch δ σ μ η mCrit xBar)) := by
    rw [lowMarginLeftBranch_shift_left hδ hσ hη hημ mCrit xBar]
    have hL0 := ((continuous_lowMarginLeftBranch_zero hδ hσ hη hημ).continuousAt.tendsto).comp hb
    refine (hexpM.mul hL0).congr fun γ ↦ ?_
    dsimp only [Function.comp_def]
    exact (lowMarginLeftBranch_shift_left hδ hσ hη hημ _ _).symm
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [lowMarginCriticalSol_apply, ite_eq_left le_rfl]
    exact tendsto_const_nhds.congr fun γ ↦ by rw [lowMarginLowGammaSol_apply, ite_eq_left le_rfl]
  · rcases lt_trichotomy x xBar with hlt | rfl | hgt
    · rw [lowMarginCriticalSol_apply, ite_eq_right hx_pos.not_ge, ite_eq_left hlt,
        lowMarginLeftBranch_shift_left hδ hσ hη hημ mCrit x]
      refine (hexpM.mul tendsto_const_nhds).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hg2_lt, hb.eventually (Ioi_mem_nhds hlt)] with γ hγ hxb
      rw [lowMarginLowGammaSol_apply, ite_eq_right hx_pos.not_ge, ite_eq_left hxb,
        lowMarginM2_at_barrierLow_eq_zero hδ hσ hη hημ hμ2η hγ, lowMarginMCoeff_zero]
      exact (lowMarginLeftBranch_shift_left hδ hσ hη hημ _ x).symm
    · rw [lowMarginCriticalSol_at_xBar hδ hσ hη hημ hμ2η]
      have hvb_eq : ∀ γ ∈ Set.Ioo g2 g1,
          lowMarginLowGammaSol δ σ μ η γ (lowMarginBarrierLow δ σ μ η γ)
            (lowMarginBarrierLow δ σ μ η γ) =
          lowMarginLeftBranch δ σ μ η (lowMarginZeroGammaM δ σ μ η γ)
            (lowMarginBarrierLow δ σ μ η γ) := by
        intro γ hγ
        set bγ := lowMarginBarrierLow δ σ μ η γ; set vγ := lowMarginLowGammaSol δ σ μ η γ bγ
        have hb_pos := (T3_mid hδ hσ hη hημ hμ2η hγ).1
        have hcont := (T3_mid hδ hσ hη hημ hμ2η hγ).2.2.2.2.2.1
        have hL1 : Tendsto vγ (𝓝[<] bγ) (𝓝 (vγ bγ)) :=
          (hcont bγ hb_pos.le).tendsto.mono_left
            (nhdsWithin_le_iff.mpr (Filter.mem_of_superset (Ioo_mem_nhdsLT hb_pos)
              fun _ ht ↦ ht.1.le))
        have hL2 : Tendsto vγ (𝓝[<] bγ)
            (𝓝 (lowMarginLeftBranch δ σ μ η (lowMarginZeroGammaM δ σ μ η γ) bγ)) := by
          have hcontL := (hasDerivAt_lowMarginLeftBranch hδ hσ hη hημ
            (lowMarginZeroGammaM δ σ μ η γ) bγ).continuousAt.tendsto.mono_left
            (nhdsWithin_le_nhds (s := Set.Iio bγ))
          refine hcontL.congr' (Eventually.mono (Ioo_mem_nhdsLT hb_pos) fun y hy ↦ ?_)
          dsimp only [vγ]
          rw [lowMarginLowGammaSol_apply, ite_eq_right hy.1.not_ge, ite_eq_left hy.2,
            lowMarginM2_at_barrierLow_eq_zero hδ hσ hη hημ hμ2η hγ, lowMarginMCoeff_zero]
        exact tendsto_nhds_unique hL1 hL2
      have hvb_tend : Tendsto (fun γ ↦ lowMarginLowGammaSol δ σ μ η γ
          (lowMarginBarrierLow δ σ μ η γ) (lowMarginBarrierLow δ σ μ η γ)) (𝓝[<] g1)
          (𝓝 (lowMarginLeftBranch δ σ μ η mCrit xBar)) :=
        hvAtB_tend.congr' (Eventually.mono (Ioo_mem_nhdsLT hg2_lt) fun γ hγ ↦ (hvb_eq γ hγ).symm)
      set K : ℝ := (Real.exp mCrit + 1) * deriv (lowMarginLeftBranch δ σ μ η 0) (xBar / 2)
      have hd0_pos : 0 < deriv (lowMarginLeftBranch δ σ μ η 0) (xBar / 2) := by
        rw [deriv_lowMarginLeftBranch hδ hσ hη hημ]; exact Real.exp_pos _
      have hbound := (tendsto_const_nhds (x := K)).mul ((tendsto_const_nhds (x := xBar)).sub hb).abs
      rw [sub_self, abs_zero, mul_zero] at hbound
      have hdiff_zero : Tendsto (fun γ ↦ lowMarginLowGammaSol δ σ μ η γ
          (lowMarginBarrierLow δ σ μ η γ) xBar -
          lowMarginLowGammaSol δ σ μ η γ (lowMarginBarrierLow δ σ μ η γ)
            (lowMarginBarrierLow δ σ μ η γ)) (𝓝[<] g1) (𝓝 0) := by
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (tendsto_of_tendsto_of_tendsto_of_le_of_le'
          tendsto_const_nhds hbound (.of_forall fun _ ↦ norm_nonneg _) ?_)
        filter_upwards [Ioo_mem_nhdsLT hg2_lt,
          hb.eventually (Ioo_mem_nhds (half_lt_self hxBar) (lt_two_mul_self hxBar)),
          hexpM.eventually (Iio_mem_nhds (lt_add_one (Real.exp mCrit)))]
          with γ hγ hb_bd hexp_bd
        set bγ := lowMarginBarrierLow δ σ μ η γ; set vγ := lowMarginLowGammaSol δ σ μ η γ bγ
        obtain ⟨_, _, _, _, hc2, _, hmono, hconc, _⟩ := T3_mid hδ hσ hη hημ hμ2η hγ
        have hdc2 := hc2.deriv_of_isOpen (m := 1) isOpen_Ioi (by norm_num)
        have hdv_anti : AntitoneOn (deriv vγ) (Set.Ioi 0) := antitoneOn_of_deriv_nonpos
          (convex_Ioi 0) hdc2.continuousOn (fun t ht ↦ ((hdc2.differentiableOn
            (by norm_num)).differentiableAt (isOpen_Ioi.mem_nhds
              (interior_subset ht))).differentiableWithinAt) fun t ht ↦
          (hconc t (interior_subset ht)).le
        have hdv_half : deriv vγ (xBar / 2) ≤ K := by
          have hx2 := half_pos hxBar
          have hev_left : vγ =ᶠ[𝓝 (xBar / 2)] fun t ↦ Real.exp (lowMarginZeroGammaM δ σ μ η γ) *
              lowMarginLeftBranch δ σ μ η 0 t :=
            Eventually.mono (Ioo_mem_nhds hx2 hb_bd.1) fun t ht ↦ by
              dsimp only [vγ]
              rw [lowMarginLowGammaSol_apply, ite_eq_right ht.1.not_ge, ite_eq_left ht.2,
                lowMarginM2_at_barrierLow_eq_zero hδ hσ hη hημ hμ2η hγ, lowMarginMCoeff_zero,
                lowMarginLeftBranch_shift_left hδ hσ hη hημ]
          have hd := ((hasDerivAt_lowMarginLeftBranch hδ hσ hη hημ 0 (xBar / 2)).const_mul
            (Real.exp (lowMarginZeroGammaM δ σ μ η γ))).congr_of_eventuallyEq hev_left
          rw [hd.deriv, ← deriv_lowMarginLeftBranch hδ hσ hη hημ]
          exact mul_le_mul_of_nonneg_right hexp_bd.le hd0_pos.le
        have hlo_ge := lt_min hb_bd.1 (half_lt_self hxBar)
        have hmvt := Convex.norm_image_sub_le_of_norm_deriv_le (𝕜 := ℝ)
          (fun t (ht : t ∈ Set.Icc (min bγ xBar) (max bγ xBar)) ↦
            (hc2.differentiableOn (by norm_num)).differentiableAt
              (isOpen_Ioi.mem_nhds ((half_pos hxBar).trans (hlo_ge.trans_le ht.1))))
          (fun t ht ↦ by
            have ht_pos := (half_pos hxBar).trans (hlo_ge.trans_le ht.1)
            have hdv_nn : 0 ≤ deriv vγ t := by
              have := hmono.monotoneOn.derivWithin_nonneg (x := t)
              rwa [derivWithin_of_isOpen isOpen_Ioi ht_pos] at this
            rw [Real.norm_eq_abs, abs_of_nonneg hdv_nn]
            exact (hdv_anti (half_pos hxBar) ht_pos (hlo_ge.le.trans ht.1)).trans hdv_half)
          (convex_Icc _ _) ⟨min_le_right _ _, le_max_right _ _⟩ ⟨min_le_left _ _, le_max_left _ _⟩
        rw [norm_sub_rev (vγ bγ), norm_sub_rev bγ] at hmvt
        simpa only [Real.norm_eq_abs] using hmvt
      simpa only [zero_add, sub_add_cancel] using hdiff_zero.add hvb_tend
    · rw [lowMarginCriticalSol_apply, ite_eq_right (hxBar.trans hgt).not_ge,
        ite_eq_right hgt.not_gt]
      have hc32 : Tendsto (c32Coeff δ σ μ η) (𝓝[<] g1) (𝓝 (c23Coeff δ σ μ η g1 xBar)) := by
        rw [c23Coeff_at_xBarThreshold_eq_c32Coeff hδ hσ hη hημ hμ2η, c32Coeff_def]
        exact tendsto_const_nhds.div (((tendsto_const_nhds (x := σ ^ 2)).mul hα).mul (hlam.pow 2))
          (mul_ne_zero (mul_ne_zero (sq_pos_of_pos hσ).ne' one_ne_zero)
            (sq_pos_of_neg (lambdaGamma_neg hδ.le hσ hη hg1)).ne')
      have hγ_div : Tendsto (fun γ : ℝ ↦ γ / (γ + δ)) (𝓝[<] g1) (𝓝 (g1 / (g1 + δ))) :=
        (continuousAt_id.div (continuousAt_id.add continuousAt_const)
          (add_pos hg1 hδ).ne').continuousWithinAt
      have hη_div : Tendsto (fun γ : ℝ ↦ η / (δ + γ)) (𝓝[<] g1) (𝓝 (η / (δ + g1))) :=
        (continuousAt_const.div (continuousAt_const.add continuousAt_id)
          (add_pos hδ hg1).ne').continuousWithinAt
      have hmid := (((tendsto_const_nhds (x := x)).sub hb).add hvAtB_tend).add hη_div
      refine ((hc32.mul (Real.continuous_exp.continuousAt.tendsto.comp
        (hlam.mul ((tendsto_const_nhds (x := x)).sub hxγ)))).add (hγ_div.mul hmid)).congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hg2_lt, hxγ.eventually (Iio_mem_nhds hgt)] with γ hγ hxx
      have hM₂ := lowMarginM2_at_barrierLow_eq_zero hδ hσ hη hημ hμ2η hγ
      have hxb_eq : lowMarginXB δ σ μ η γ (lowMarginBarrierLow δ σ μ η γ) =
          lowMarginRetentionLow δ σ μ η γ := by
        rw [lowMarginXB_apply, hM₂, lowMarginRetentionLow_apply]
      have hbx : lowMarginBarrierLow δ σ μ η γ < x :=
        (T3_mid hδ hσ hη hημ hμ2η hγ).2.1.trans hxx
      dsimp only [Function.comp_def]
      rw [lowMarginLowGammaSol_apply, ite_eq_right (hxBar.trans hgt).not_ge,
        ite_eq_right hbx.not_gt, hxb_eq, ite_eq_right hxx.not_gt, hM₂, lowMarginMCoeff_zero]

end Papers.arxiv_2312_17131

end
