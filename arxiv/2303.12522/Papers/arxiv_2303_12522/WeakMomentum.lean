module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Piotr Michał Bies, Tomasz Cieślak,
   "Global-in-time regular unique solutions with positive temperature to the 1d
   thermoelasticity", arXiv:2303.12522, https://arxiv.org/abs/2303.12522. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_12522.WeakLimitHelpers

import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Momentum Equation Limit for Half-Galerkin Approximations (`arXiv:2303.12522`)

This module passes to the weak-$^*$ limit in the Dirichlet sine-mode ODEs of half-Galerkin
approximations to prove the pointwise almost-everywhere momentum equation
`u_{tt} - u_{xx} = μ θ_x` for the lifted weak limits `(u, u_{tt}, θ)`.

## Main declarations

* `Papers.«arxiv-2303.12522».weak_solution_momentum_eq`: pointwise a.e. momentum equation
  `u_{tt} - u_{xx} = μ θ_x` for the lifted weak limit `(u, u_{tt}, θ)`.

## Source correspondence

* `main.tex`:
  * Section 4.2, proof of Theorem 4.4 (`\label{weakex}`), passage to the limit in the momentum
    equation.

-/

public section

noncomputable section

namespace Papers.arxiv_2303_12522

open Filter MeasureTheory Set TopologicalSpace intervalIntegral TauCeti TauCeti.PDE
open scoped ContDiff ENNReal InnerProductSpace Interval Real Topology

attribute [local instance] W1p0.instNormedAddCommGroup W1p0.instInnerProductSpace

private lemma isFiniteMeasure_Ioo_wm (a b : ℝ) :
    IsFiniteMeasure (volume.restrict (Ioo a b)) :=
  isFiniteMeasure_restrict.2 (by simp)

private lemma integrable_inner_indicator_const_wm {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] {T : ℝ} {f : ℝ → H}
    (hf : Integrable f (volume.restrict (Ioo 0 T))) {S : Set ℝ} (hS : MeasurableSet S) (e : H) :
    Integrable (fun t ↦ ⟪f t, S.indicator (fun _ ↦ e) t⟫_ℝ) (volume.restrict (Ioo 0 T)) := by
  refine (hf.norm.const_mul ‖e‖).mono'
    (hf.aestronglyMeasurable.inner
      (integrable_indicator_const_Ioo_wl S hS e).aestronglyMeasurable)
    (.of_forall fun t ↦ ?_)
  rw [Real.norm_eq_abs, mul_comm]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
  by_cases ht : t ∈ S
  · rw [Set.indicator_of_mem ht]
  · rw [Set.indicator_of_notMem ht, norm_zero]; exact norm_nonneg _

private lemma integrable_utt_seq_wm {a b T μ C : ℝ} (hab : a < b)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {ord : ℕ} {c : ℝ → Fin ord → ℝ}
    {θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (happrox : IsApproxSolution1D a b T μ hab ord u₀ v₀ θ₀ c θ_n θ_nt)
    (hbd : ∀ t ∈ Icc 0 T,
      ‖W1p0.valueL (intervalSineGalerkinW1p0 hab
        (fun j ↦ iteratedDeriv 2 (fun s ↦ c s j) t))‖ ≤ C) :
    Integrable (fun t ↦ W1p0.valueL (intervalSineGalerkinW1p0 hab
        (fun j ↦ iteratedDeriv 2 (fun s ↦ c s j) t))) (volume.restrict (Ioo 0 T)) := by
  have := isFiniteMeasure_Ioo_wm 0 T
  refine MemLp.integrable one_le_two (MemLp.of_bound ?_ C ?_)
  · have hc2 : Continuous (fun t (j : Fin ord) ↦ iteratedDeriv 2 (fun s ↦ c s j) t) :=
      continuous_pi fun j ↦ ((contDiff_pi.mp happrox.1 j).continuous_iteratedDeriv 2 (by norm_num))
    have hcont : Continuous (fun t ↦ W1p0.valueL (intervalSineGalerkinW1p0 hab
        (fun j ↦ iteratedDeriv 2 (fun s ↦ c s j) t))) := by
      refine W1p0.valueL.continuous.comp ?_
      simp_rw [intervalSineGalerkinW1p0_def]
      exact continuous_finsetSum Finset.univ fun j _ ↦
        ((continuous_apply j).comp hc2).smul continuous_const
    exact hcont.aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    exact hbd t (Ioo_subset_Icc_self ht)

private lemma integrable_evalOne_u2_seq_wm {a b T μ C : ℝ} (hab : a < b)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {ord : ℕ} {c : ℝ → Fin ord → ℝ}
    {θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (happrox : IsApproxSolution1D a b T μ hab ord u₀ v₀ θ₀ c θ_n θ_nt)
    (hbd : ∀ t ∈ Icc 0 T, ‖intervalSineGalerkinWkpTwo hab (c t)‖ ≤ C) :
    Integrable (fun t ↦ evalOneCLM.compLp
        (Wkp.iteratedGradient 1 (intervalSineGalerkinWkpTwo hab (c t))))
      (volume.restrict (Ioo 0 T)) := by
  have := isFiniteMeasure_Ioo_wm 0 T
  let Lu2 : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    (evalOneCLM.compLpL (2 : ℝ≥0∞) (volume.restrict (Ioo a b))).comp (Wkp.iteratedGradientL 1)
  have hLu2 : ∀ w, Lu2 w = evalOneCLM.compLp (Wkp.iteratedGradient 1 w) := fun w ↦ by
    dsimp only [Lu2]; rw [ContinuousLinearMap.comp_apply, Wkp.iteratedGradientL_apply]; rfl
  have hc2 : Continuous (fun t ↦ Lu2 (intervalSineGalerkinWkpTwo hab (c t))) := by
    refine Lu2.continuous.comp ?_
    simp_rw [intervalSineGalerkinWkpTwo_def]
    exact continuous_finsetSum Finset.univ fun j _ ↦
      ((continuous_apply j).comp happrox.1.continuous).smul continuous_const
  refine MemLp.integrable one_le_two (MemLp.of_bound
    (((hc2.continuousOn.aestronglyMeasurable measurableSet_Icc).mono_set Ioo_subset_Icc_self).congr
      (.of_forall fun _ ↦ hLu2 _)) C ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  rw [norm_evalOneCLM_compLp]
  exact (Wkp.norm_iteratedGradient_le 1 _).trans (hbd t (Ioo_subset_Icc_self ht))

private lemma integrable_evalOne_u_wm {a b T C : ℝ}
    {u_raw u : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    (hu_raw : AEStronglyMeasurable u_raw (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖u_raw t‖ ≤ C)
    (hu_ae : u =ᵐ[volume.restrict (Ioo 0 T)] u_raw) :
    Integrable (fun t ↦ evalOneCLM.compLp (Wkp.iteratedGradient 1 (u t)))
      (volume.restrict (Ioo 0 T)) := by
  have := isFiniteMeasure_Ioo_wm 0 T
  let Lu2 : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    (evalOneCLM.compLpL (2 : ℝ≥0∞) (volume.restrict (Ioo a b))).comp (Wkp.iteratedGradientL 1)
  have hLu2 : ∀ w, Lu2 w = evalOneCLM.compLp (Wkp.iteratedGradient 1 w) := fun w ↦ by
    dsimp only [Lu2]; rw [ContinuousLinearMap.comp_apply, Wkp.iteratedGradientL_apply]; rfl
  refine MemLp.integrable one_le_two (MemLp.of_bound
    (((Lu2.continuous.comp_aestronglyMeasurable hu_raw.1).congr
      (hu_ae.symm.mono fun t ht ↦ by dsimp only; rw [ht, hLu2])).congr
      (.of_forall fun _ ↦ rfl)) C ?_)
  filter_upwards [hu_raw.2, hu_ae] with t ht hae
  rw [norm_evalOneCLM_compLp, hae]
  exact (Wkp.norm_iteratedGradient_le 1 _).trans ht

private lemma momentum_hlhs_lim {a b T μ C : ℝ} (hab : a < b)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (ord : ℕ → ℕ) (φ : ℕ → ℕ) (c : ∀ n, ℝ → Fin (ord n) → ℝ)
    (θ_n : ℕ → ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (θ_nt : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)))
    (happrox : ∀ n, IsApproxSolution1D a b T μ hab (ord n) u₀ v₀ θ₀ (c n) (θ_n n) (θ_nt n))
    (hbd : ∀ n, ∀ t ∈ Icc 0 T,
      ‖intervalSineGalerkinWkpTwo hab (c n t)‖ ≤ C ∧
      ‖W1p0.valueL (intervalSineGalerkinW1p0 hab
        (fun k ↦ iteratedDeriv 2 (fun s ↦ c n s k) t))‖ ≤ C)
    {u_raw u : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {u_tt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (hu_raw : AEStronglyMeasurable u_raw (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖u_raw t‖ ≤ C)
    (hu_tt_int : Integrable u_tt (volume.restrict (Ioo 0 T)))
    (hz_ws : ∀ ψ : ℝ → H2Hilb a b, Integrable ψ (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T,
        ⟪toH2Hilb a b (intervalSineGalerkinWkpTwo hab (c (φ k) t)), ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪toH2Hilb a b (u_raw t), ψ t⟫_ℝ)))
    (hutt_ws : ∀ ψ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)),
      Integrable ψ (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T,
        ⟪W1p0.valueL (intervalSineGalerkinW1p0 hab
          (fun j ↦ iteratedDeriv 2 (fun s ↦ c (φ k) s j) t)), ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪u_tt t, ψ t⟫_ℝ)))
    (hu_ae : u =ᵐ[volume.restrict (Ioo 0 T)] u_raw)
    {S : Set ℝ} (hS : MeasurableSet S) (e_m : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    Tendsto (fun k ↦ ∫ t in Ioo 0 T,
        ⟪W1p0.valueL (intervalSineGalerkinW1p0 hab
            (fun j ↦ iteratedDeriv 2 (fun s ↦ c (φ k) s j) t)) -
          evalOneCLM.compLp (Wkp.iteratedGradient 1 (intervalSineGalerkinWkpTwo hab (c (φ k) t))),
          S.indicator (fun _ ↦ e_m) t⟫_ℝ) atTop
      (𝓝 (∫ t in Ioo 0 T,
        ⟪u_tt t - evalOneCLM.compLp (Wkp.iteratedGradient 1 (u t)),
          S.indicator (fun _ ↦ e_m) t⟫_ℝ)) := by
  have := isFiniteMeasure_Ioo_wm 0 T
  have h1 := hutt_ws (S.indicator (fun _ ↦ e_m)) (integrable_indicator_const_Ioo_wl S hS e_m)
  let ψ_H : ℝ → H2Hilb a b := fun t ↦
    WithLp.toLp 2 ((0 : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2), S.indicator (fun _ ↦ e_m) t)
  have hψ_H_int : Integrable ψ_H (volume.restrict (Ioo 0 T)) :=
    ((h2InrL a b).integrable_comp (integrable_indicator_const_Ioo_wl S hS e_m)).congr
      (.of_forall fun _ ↦ h2InrL_apply a b _)
  have h2 : Tendsto (fun k ↦ ∫ t in Ioo 0 T,
        ⟪evalOneCLM.compLp (Wkp.iteratedGradient 1 (intervalSineGalerkinWkpTwo hab (c (φ k) t))),
          S.indicator (fun _ ↦ e_m) t⟫_ℝ) atTop
      (𝓝 (∫ t in Ioo 0 T,
        ⟪evalOneCLM.compLp (Wkp.iteratedGradient 1 (u t)),
          S.indicator (fun _ ↦ e_m) t⟫_ℝ)) := by
    refine (hz_ws ψ_H hψ_H_int).congr' (Eventually.of_forall fun k ↦ ?_) |>.trans_eq
      (congrArg 𝓝 ?_)
    · refine integral_congr_ae (.of_forall fun t ↦ ?_)
      dsimp only [ψ_H]
      rw [toH2Hilb_apply, WithLp.prod_inner_apply, inner_zero_right, zero_add]
    · refine integral_congr_ae (hu_ae.mono fun t ht ↦ ?_)
      dsimp only [ψ_H]
      rw [toH2Hilb_apply, WithLp.prod_inner_apply, inner_zero_right, zero_add, ht]
  refine (h1.sub h2).congr' (Eventually.of_forall fun k ↦ ?_) |>.trans_eq (congrArg 𝓝 ?_)
  · have hi1 := integrable_inner_indicator_const_wm
      (integrable_utt_seq_wm hab (happrox (φ k)) fun t ht ↦ (hbd (φ k) t ht).2) hS e_m
    have hi2 := integrable_inner_indicator_const_wm
      (integrable_evalOne_u2_seq_wm hab (happrox (φ k)) fun t ht ↦ (hbd (φ k) t ht).1) hS e_m
    rw [← integral_sub hi1 hi2]
    exact integral_congr_ae (.of_forall fun t ↦ (inner_sub_left _ _ _).symm)
  · have hi1 := integrable_inner_indicator_const_wm hu_tt_int hS e_m
    have hi2 := integrable_inner_indicator_const_wm (integrable_evalOne_u_wm hu_raw hu_ae) hS e_m
    rw [← integral_sub hi1 hi2]
    exact integral_congr_ae (.of_forall fun t ↦ (inner_sub_left _ _ _).symm)

private lemma momentum_hrhs_lim {a b T : ℝ} (μ : ℝ) (φ : ℕ → ℕ)
    (θ_n : ℕ → ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    {θ_raw θ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hθ_ws : ∀ ψ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      Integrable ψ (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T, ⟪θ_n (φ k) t, ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪θ_raw t, ψ t⟫_ℝ)))
    (hθ_ae : θ =ᵐ[volume.restrict (Ioo 0 T)] θ_raw)
    {S : Set ℝ} (hS : MeasurableSet S) (e_m : Lp ℝ 2 (volume.restrict (Ioo a b))) :
    Tendsto (fun k ↦ ∫ t in Ioo 0 T,
        ⟪μ • W1p.gradient (θ_n (φ k) t), S.indicator (fun _ ↦ e_m) t⟫_ℝ) atTop
      (𝓝 (∫ t in Ioo 0 T, ⟪μ • W1p.gradient (θ t), S.indicator (fun _ ↦ e_m) t⟫_ℝ)) := by
  let gradL : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    W1p.gradientL
  let g_adj : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := gradL.adjoint e_m
  let ψ_g : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 := fun t ↦ S.indicator (fun _ ↦ μ • g_adj) t
  have hψ_g_int : Integrable ψ_g (volume.restrict (Ioo 0 T)) :=
    integrable_indicator_const_Ioo_wl S hS _
  have h_pt : ∀ (w : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2) (t : ℝ),
      ⟪w, ψ_g t⟫_ℝ = ⟪μ • W1p.gradient w, S.indicator (fun _ ↦ e_m) t⟫_ℝ := fun w t ↦ by
    dsimp only [ψ_g]
    by_cases ht : t ∈ S
    · have hl : S.indicator (fun _ ↦ μ • g_adj) t = μ • g_adj := Set.indicator_of_mem ht _
      have hr : S.indicator (fun _ ↦ e_m) t = e_m := Set.indicator_of_mem ht _
      rw [hl, hr]
      have hadj : ⟪w, g_adj⟫_ℝ = ⟪W1p.gradient w, e_m⟫_ℝ := by
        dsimp only [g_adj]; rw [gradL.adjoint_inner_right w e_m, W1p.gradientL_apply]
      exact (real_inner_smul_right w g_adj μ).trans
        ((congrArg (μ * ·) hadj).trans (real_inner_smul_left (W1p.gradient w) e_m μ).symm)
    · have hl : S.indicator (fun _ ↦ μ • g_adj) t = 0 := Set.indicator_of_notMem ht _
      have hr : S.indicator (fun _ ↦ e_m) t = 0 := Set.indicator_of_notMem ht _
      rw [hl, hr, inner_zero_right, inner_zero_right]
  refine (hθ_ws ψ_g hψ_g_int).congr' (Eventually.of_forall fun k ↦ ?_) |>.trans_eq
    (congrArg 𝓝 ?_)
  · exact integral_congr_ae (.of_forall fun t ↦ h_pt (θ_n (φ k) t) t)
  · refine integral_congr_ae (hθ_ae.mono fun t ht ↦ ?_)
    dsimp only
    exact (congrArg (fun v ↦ ⟪v, ψ_g t⟫_ℝ) ht.symm).trans (h_pt (θ t) t)

private lemma momentum_mode_ptwise_eq {a b T μ : ℝ} (hab : a < b)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {ord : ℕ} {c : ℝ → Fin ord → ℝ}
    {θ_n : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ_nt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    (happrox : IsApproxSolution1D a b T μ hab ord u₀ v₀ θ₀ c θ_n θ_nt)
    {t : ℝ} (ht : t ∈ Icc 0 T) {m : ℕ} (hm : m < ord) :
    ⟪W1p0.valueL (intervalSineGalerkinW1p0 hab (fun j ↦ iteratedDeriv 2 (fun s ↦ c s j) t)) -
        evalOneCLM.compLp (Wkp.iteratedGradient 1 (intervalSineGalerkinWkpTwo hab (c t))),
        intervalSineHilbertBasis hab m⟫_ℝ =
      ⟪μ • W1p.gradient (θ_n t), intervalSineHilbertBasis hab m⟫_ℝ := by
  let e_m := intervalSineHilbertBasis hab m
  have hode := happrox.2.2.1 t ht ⟨m, hm⟩
  rw [ibp_sineMode_w1p hab (θ_n t) m] at hode
  have h1 : ⟪W1p0.valueL (intervalSineGalerkinW1p0 hab
        (fun j ↦ iteratedDeriv 2 (fun s ↦ c s j) t)), e_m⟫_ℝ =
      iteratedDeriv 2 (fun s ↦ c s ⟨m, hm⟩) t :=
    inner_galerkin_mode_eq hab _ hm
  have h2 : ⟪evalOneCLM.compLp (Wkp.iteratedGradient 1 (intervalSineGalerkinWkpTwo hab (c t))),
        e_m⟫_ℝ = -(intervalSineEigenvalue a b m * c t ⟨m, hm⟩) := by
    dsimp only [e_m]
    rw [evalOneCLM_iteratedGradient_galerkin hab, inner_neg_left, sum_inner]
    have hsum_eq : (∑ j : Fin ord,
        ⟪(intervalSineEigenvalue a b j.1 * c t j) • intervalSineHilbertBasis hab j.1,
          intervalSineHilbertBasis hab m⟫_ℝ) = intervalSineEigenvalue a b m * c t ⟨m, hm⟩ := by
      have horth : ∀ j : Fin ord,
          ⟪intervalSineHilbertBasis hab j.1, intervalSineHilbertBasis hab m⟫_ℝ =
            if j = ⟨m, hm⟩ then 1 else 0 := fun j ↦ by
        rw [(orthonormal_iff_ite.1 (intervalSineHilbertBasis hab).orthonormal) j.1 m]
        by_cases hjm : j = ⟨m, hm⟩
        · subst hjm; simp
        · have hne : j.1 ≠ m := fun h ↦ hjm (Fin.ext h)
          simp [hjm, hne]
      calc ∑ j : Fin ord,
            ⟪(intervalSineEigenvalue a b j.1 * c t j) • intervalSineHilbertBasis hab j.1,
              intervalSineHilbertBasis hab m⟫_ℝ
          = ∑ j : Fin ord,
              (intervalSineEigenvalue a b j.1 * c t j) * (if j = ⟨m, hm⟩ then (1 : ℝ) else 0) :=
            Finset.sum_congr rfl fun j _ ↦ by rw [real_inner_smul_left, horth j]
        _ = ∑ j : Fin ord,
              (if j = ⟨m, hm⟩ then intervalSineEigenvalue a b j.1 * c t j else 0) :=
            Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> ring
        _ = intervalSineEigenvalue a b m * c t ⟨m, hm⟩ := by
            simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [hsum_eq]
  have hsub := inner_sub_left (𝕜 := ℝ) (E := Lp ℝ 2 (volume.restrict (Ioo a b)))
    (W1p0.valueL (intervalSineGalerkinW1p0 hab (fun j ↦ iteratedDeriv 2 (fun s ↦ c s j) t)))
    (evalOneCLM.compLp (Wkp.iteratedGradient 1 (intervalSineGalerkinWkpTwo hab (c t)))) e_m
  have hrhs := real_inner_smul_left (W1p.gradient (θ_n t)) e_m μ
  rw [hsub, h1, h2, hrhs]
  linarith

/-- Pointwise a.e. momentum equation `u_{tt} - u_{xx} = μ θ_x` passed to the weak-$^*$ limit
from Galerkin ODE approximations on any lifted limit trajectories `(u, u_tt, θ)`. -/
theorem weak_solution_momentum_eq {a b T μ C : ℝ} (hab : a < b)
    {u₀ : Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {v₀ : W1p0 volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    {θ₀ : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (ord : ℕ → ℕ) (φ : ℕ → ℕ)
    (hord : Tendsto (fun k ↦ ord (φ k)) atTop atTop)
    (c : ∀ n, ℝ → Fin (ord n) → ℝ)
    (θ_n : ℕ → ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2)
    (θ_nt : ℕ → ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)))
    (happrox : ∀ n, IsApproxSolution1D a b T μ hab (ord n) u₀ v₀ θ₀ (c n) (θ_n n) (θ_nt n))
    (hbd : ∀ n, ∀ t ∈ Icc 0 T,
      ‖intervalSineGalerkinWkpTwo hab (c n t)‖ ≤ C ∧
      ‖W1p0.valueL (intervalSineGalerkinW1p0 hab
        (fun k ↦ iteratedDeriv 2 (fun s ↦ c n s k) t))‖ ≤ C)
    {u_raw u : ℝ → Wkp volume ⟨Ioo a b, isOpen_Ioo⟩ 2 2}
    {u_tt : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b))}
    {θ_raw θ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2}
    (hu_raw : AEStronglyMeasurable u_raw (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖u_raw t‖ ≤ C)
    (hu_tt : AEStronglyMeasurable u_tt (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖u_tt t‖ ≤ C)
    (hθ_raw : AEStronglyMeasurable θ_raw (volume.restrict (Ioo 0 T)) ∧
      ∀ᵐ t ∂volume.restrict (Ioo 0 T), ‖θ_raw t‖ ≤ C)
    (hz_ws : ∀ ψ : ℝ → H2Hilb a b, Integrable ψ (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T,
        ⟪toH2Hilb a b (intervalSineGalerkinWkpTwo hab (c (φ k) t)), ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪toH2Hilb a b (u_raw t), ψ t⟫_ℝ)))
    (hutt_ws : ∀ ψ : ℝ → Lp ℝ 2 (volume.restrict (Ioo a b)),
      Integrable ψ (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T,
        ⟪W1p0.valueL (intervalSineGalerkinW1p0 hab
          (fun j ↦ iteratedDeriv 2 (fun s ↦ c (φ k) s j) t)), ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪u_tt t, ψ t⟫_ℝ)))
    (hθ_ws : ∀ ψ : ℝ → W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2,
      Integrable ψ (volume.restrict (Ioo 0 T)) →
      Tendsto (fun k ↦ ∫ t in Ioo 0 T, ⟪θ_n (φ k) t, ψ t⟫_ℝ) atTop
        (𝓝 (∫ t in Ioo 0 T, ⟪θ_raw t, ψ t⟫_ℝ)))
    (hu_ae : u =ᵐ[volume.restrict (Ioo 0 T)] u_raw)
    (hθ_ae : θ =ᵐ[volume.restrict (Ioo 0 T)] θ_raw) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), ∀ᵐ x ∂volume.restrict (Ioo a b),
      (u_tt t : ℝ → ℝ) x - Wkp.iteratedGradient 1 (u t) x 1 =
        μ * (W1p.gradient (θ t) : ℝ → ℝ) x := by
  classical
  have := isFiniteMeasure_Ioo_wm a b
  have := isFiniteMeasure_Ioo_wm 0 T
  let gradL : W1p volume ⟨Ioo a b, isOpen_Ioo⟩ 2 →L[ℝ] Lp ℝ 2 (volume.restrict (Ioo a b)) :=
    W1p.gradientL
  have hu_tt_int : Integrable u_tt (volume.restrict (Ioo 0 T)) :=
    (MemLp.of_bound hu_tt.1 C hu_tt.2).integrable one_le_two
  have hmom_lp : (fun t ↦ u_tt t - evalOneCLM.compLp (Wkp.iteratedGradient 1 (u t)))
      =ᵐ[volume.restrict (Ioo 0 T)] (fun t ↦ μ • W1p.gradient (θ t)) := by
    have hlhs_int : Integrable
        (fun t ↦ u_tt t - evalOneCLM.compLp (Wkp.iteratedGradient 1 (u t)))
        (volume.restrict (Ioo 0 T)) :=
      hu_tt_int.sub (integrable_evalOne_u_wm hu_raw hu_ae)
    have hrhs_int : Integrable (fun t ↦ μ • W1p.gradient (θ t)) (volume.restrict (Ioo 0 T)) := by
      have h1 : Integrable (fun t ↦ (μ • gradL) (θ_raw t)) (volume.restrict (Ioo 0 T)) := by
        refine MemLp.integrable one_le_two (MemLp.of_bound
          ((μ • gradL).continuous.comp_aestronglyMeasurable hθ_raw.1) (|μ| * C) ?_)
        filter_upwards [hθ_raw.2] with t ht
        change ‖μ • gradL (θ_raw t)‖ ≤ |μ| * C
        rw [show gradL (θ_raw t) = W1p.gradient (θ_raw t) from W1p.gradientL_apply _,
          norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left ((W1p.norm_gradient_le (θ_raw t)).trans ht) (abs_nonneg _)
      exact h1.congr (hθ_ae.symm.mono fun t ht ↦ by
        change μ • gradL (θ_raw t) = μ • W1p.gradient (θ t)
        rw [show gradL (θ_raw t) = W1p.gradient (θ_raw t) from W1p.gradientL_apply _, ht])
    refine ae_eq_of_forall_indicator_inner_basis_eq hab hlhs_int hrhs_int fun S hS m ↦ ?_
    let e_m : Lp ℝ 2 (volume.restrict (Ioo a b)) := intervalSineHilbertBasis hab m
    obtain ⟨K, hK⟩ := eventually_atTop.mp (hord (eventually_gt_atTop m))
    have hlhs_lim := momentum_hlhs_lim hab ord φ c θ_n θ_nt happrox hbd hu_raw hu_tt_int
      hz_ws hutt_ws hu_ae hS e_m
    have hrhs_lim := momentum_hrhs_lim μ φ θ_n hθ_ws hθ_ae hS e_m
    have hev_eq : ∀ k ≥ K,
        (∫ t in Ioo 0 T,
          ⟪W1p0.valueL (intervalSineGalerkinW1p0 hab
              (fun j ↦ iteratedDeriv 2 (fun s ↦ c (φ k) s j) t)) -
            evalOneCLM.compLp (Wkp.iteratedGradient 1 (intervalSineGalerkinWkpTwo hab (c (φ k) t))),
            S.indicator (fun _ ↦ e_m) t⟫_ℝ) =
        ∫ t in Ioo 0 T, ⟪μ • W1p.gradient (θ_n (φ k) t), S.indicator (fun _ ↦ e_m) t⟫_ℝ :=
      fun k hk ↦ integral_congr_ae (ae_restrict_mem measurableSet_Ioo |>.mono fun t ht ↦ by
        dsimp only
        by_cases hts : t ∈ S
        · have h_ind : S.indicator (fun _ ↦ e_m) t = e_m := Set.indicator_of_mem hts _
          rw [h_ind]
          exact momentum_mode_ptwise_eq hab (happrox (φ k)) (Ioo_subset_Icc_self ht) (hK k hk)
        · have h_ind : S.indicator (fun _ ↦ e_m) t = 0 := Set.indicator_of_notMem hts _
          rw [h_ind, inner_zero_right, inner_zero_right])
    exact tendsto_nhds_unique (hlhs_lim.congr' (eventually_atTop.2 ⟨K, hev_eq⟩)) hrhs_lim
  filter_upwards [hmom_lp] with t ht
  filter_upwards [Lp.coeFn_sub (u_tt t) (evalOneCLM.compLp (Wkp.iteratedGradient 1 (u t))),
    evalOneCLM.coeFn_compLp' (Wkp.iteratedGradient 1 (u t)),
    Lp.coeFn_smul μ (W1p.gradient (θ t))] with x hsub hcomp hsmul
  have hpt : ((u_tt t - evalOneCLM.compLp (Wkp.iteratedGradient 1 (u t)) :
      Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ) x =
      ((μ • W1p.gradient (θ t) : Lp ℝ 2 (volume.restrict (Ioo a b))) : ℝ → ℝ) x :=
    congrArg (fun f : Lp ℝ 2 (volume.restrict (Ioo a b)) ↦ (f : ℝ → ℝ) x) ht
  rw [hsub, Pi.sub_apply, hcomp, hsmul, Pi.smul_apply, smul_eq_mul] at hpt
  exact hpt

end Papers.arxiv_2303_12522
