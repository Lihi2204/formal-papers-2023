module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valentin Alleaume, Miroslav Krstic,
   "Ensembles of Hyperbolic PDEs: Stabilization by Backstepping", arXiv:2307.13195 (v1),
   https://arxiv.org/abs/2307.13195, DOI: https://doi.org/10.1109/TAC.2024.3446723. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Papers.arxiv_2307_13195.Defs

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Topology.MetricSpace.Thickening
import Papers.arxiv_2307_13195.CascadeVolterra

/-!
# Backstepping Reduction to the Target Cascade System

This module formalizes Appendix A.2 and the Section 5
cascade reduction (eqs. (60)–(62)) of `arXiv:2307.13195v1`, showing that if $(u, v)$ solves the
closed-loop ensemble plant with feedback law `backsteppingFeedback`, $(k, \tilde{k})$ solves
the operator-valued kernel Goursat PDE `IsKernelPDESolution`, and $(\kappa, \boldsymbol{C})$
satisfies the Volterra cascade equations, then $(u, \beta)$ solves `IsTargetCascadeSystem`.

## Main declarations

* `backstepping_transforms_to_target`: verifies the target cascade PDE system for
  $\alpha = u$ and $\beta = \text{backsteppingBeta}(k, \tilde{k}, u, v)$ under $C^1$ regularity
  on open neighborhoods of $[0, \infty) \times [0, 1]$ and $\mathcal{T}$.
* `exists_cascade_target_of_backstepping`: combines `exists_cascadeKernel_and_cascadeOp` with
  `backstepping_transforms_to_target` to construct jointly continuous, uniformly bounded
  $(\kappa, \boldsymbol{C})$ yielding a target cascade solution.

## Source correspondence

* `JOURNAL-paper-ensemble-backstepping.tex` (`arXiv:2307.13195v1`):
  - Section 5 (eqs. (60)–(62), lines 596–613): `backstepping_transforms_to_target`.
  - Appendix A.2 (`\label{Appendix_kernel_design}`, eq. `\label{end_equation}`, lines
    1364–1404): `backsteppingBeta_pde`.

## Formalization Notes

None.
-/

public section

open Set MeasureTheory intervalIntegral
open scoped InnerProductSpace Interval

namespace Papers.arxiv_2307_13195

/-! ### 1. Open-Neighborhood `C^1` Partial Derivatives and Leibniz Rules -/

section LeibnizHelpers

private lemma exists_Icc_prod_subset_open_left {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    {t a b : ℝ} (hsub : ∀ ξ ∈ Icc a b, (t, ξ) ∈ V) :
    ∃ δ > 0, Icc (t - δ) (t + δ) ×ˢ Icc a b ⊆ V := by
  have hmem : {t} ×ˢ Icc a b ⊆ V := by rintro ⟨τ, ξ⟩ ⟨rfl, hξ⟩; exact hsub ξ hξ
  obtain ⟨ε, hε, hthick⟩ := (isCompact_singleton.prod isCompact_Icc).exists_cthickening_subset_open
    hV hmem
  refine ⟨ε / 2, half_pos hε, fun ⟨τ, ξ⟩ ⟨hτ, hξ⟩ ↦ hthick ?_⟩
  refine Metric.mem_cthickening_of_dist_le (τ, ξ) (t, ξ) ε ({t} ×ˢ Icc a b) ⟨rfl, hξ⟩ ?_
  rw [Prod.dist_eq, Real.dist_eq, dist_self, max_eq_left (abs_nonneg _), abs_le]
  exact ⟨by linarith [hτ.1], by linarith [hτ.2]⟩

private lemma contDiffOn_continuousOn_fderiv_of_isOpen {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : ℝ × ℝ → G}
    (hf : ContDiffOn ℝ 1 f U) : ContinuousOn (fderiv ℝ f) U :=
  (hf.continuousOn_fderivWithin hU.uniqueDiffOn le_rfl).congr
    fun _ hp ↦ (fderivWithin_of_isOpen hU hp).symm

private lemma hasDerivAt_fst_of_isOpen {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : ℝ → ℝ → G}
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ f p.1 p.2) U) {x₀ ξ : ℝ} (hp : (x₀, ξ) ∈ U) :
    HasDerivAt (fun s ↦ f s ξ)
      (fderiv ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2) (x₀, ξ) (1, 0)) x₀ := by
  have h1 := ((hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hp)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ (s, ξ)) ((1 : ℝ), (0 : ℝ)) x₀ :=
    (hasDerivAt_id x₀).prodMk (hasDerivAt_const x₀ ξ)
  simpa [Function.comp_def] using h1.comp_hasDerivAt x₀ hline

private lemma hasDerivAt_snd_of_isOpen {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {f : ℝ → ℝ → G}
    (hf : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ f p.1 p.2) U) {x₀ ξ : ℝ} (hp : (x₀, ξ) ∈ U) :
    HasDerivAt (fun s ↦ f x₀ s)
      (fderiv ℝ (fun p : ℝ × ℝ ↦ f p.1 p.2) (x₀, ξ) (0, 1)) ξ := by
  have h1 := ((hf.differentiableOn one_ne_zero).differentiableAt (hU.mem_nhds hp)).hasFDerivAt
  have hline : HasDerivAt (fun s : ℝ ↦ (x₀, s)) ((0 : ℝ), (1 : ℝ)) ξ :=
    (hasDerivAt_const ξ x₀).prodMk (hasDerivAt_id ξ)
  simpa [Function.comp_def] using h1.comp_hasDerivAt ξ hline

private lemma hasDerivAt_integral_of_continuousOn_deriv (F F' : ℝ → ℝ → ℝ)
    {x₀ a b δ : ℝ} (hδ : 0 < δ) (hab : a ≤ b)
    (hF_cont : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), ContinuousOn (F x) (Icc a b))
    (hF'_cont : ContinuousOn F'.uncurry (Icc (x₀ - δ) (x₀ + δ) ×ˢ Icc a b))
    (hdiff : ∀ ξ ∈ Icc a b, ∀ x ∈ Icc (x₀ - δ) (x₀ + δ),
      HasDerivAt (fun x' ↦ F x' ξ) (F' x ξ) x) :
    HasDerivAt (fun x ↦ ∫ ξ in a..b, F x ξ) (∫ ξ in a..b, F' x₀ ξ) x₀ := by
  have hx₀ : x₀ ∈ Icc (x₀ - δ) (x₀ + δ) := ⟨by linarith, by linarith⟩
  have hs : Icc (x₀ - δ) (x₀ + δ) ∈ nhds x₀ := Icc_mem_nhds (by linarith) (by linarith)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'_cont
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Filter.Eventually.mono hs fun x hx ↦ by
      rw [uIoc_of_le hab]
      exact ((hF_cont x hx).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc)
    ((hF_cont x₀ hx₀).intervalIntegrable_of_Icc hab)
    (by
      rw [uIoc_of_le hab]
      exact (((hF'_cont.comp (continuousOn_const.prodMk continuousOn_id)
        fun ξ hξ ↦ ⟨hx₀, hξ⟩).mono Ioc_subset_Icc_self).aestronglyMeasurable measurableSet_Ioc))
    (Filter.Eventually.of_forall fun ξ hξ x hx ↦
      hM (x, ξ) ⟨hx, Ioc_subset_Icc_self (uIoc_of_le hab ▸ hξ)⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun ξ hξ x hx ↦
      hdiff ξ (Ioc_subset_Icc_self (uIoc_of_le hab ▸ hξ)) x hx)).2

private lemma hasDerivAt_integral_right_of_continuousOn_deriv (F F' : ℝ → ℝ → ℝ)
    {x₀ δ : ℝ} (hδ : 0 < δ) (hx₀ : 0 ≤ x₀)
    (hF_cont : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), ContinuousOn (F x) (Icc 0 x₀))
    (hF_diag : ContinuousOn F.uncurry (Icc (x₀ - δ) (x₀ + δ) ×ˢ Icc (x₀ - δ) (x₀ + δ)))
    (hF'_cont : ContinuousOn F'.uncurry (Icc (x₀ - δ) (x₀ + δ) ×ˢ Icc 0 x₀))
    (hdiff : ∀ ξ ∈ Icc 0 x₀, ∀ x ∈ Icc (x₀ - δ) (x₀ + δ),
      HasDerivAt (fun x' ↦ F x' ξ) (F' x ξ) x) :
    HasDerivAt (fun x ↦ ∫ ξ in (0 : ℝ)..x, F x ξ)
      (F x₀ x₀ + ∫ ξ in (0 : ℝ)..x₀, F' x₀ ξ) x₀ := by
  have h1 := hasDerivAt_integral_of_continuousOn_deriv F F' hδ hx₀ hF_cont hF'_cont hdiff
  have hnhds_sq : Icc (x₀ - δ) (x₀ + δ) ×ˢ Icc (x₀ - δ) (x₀ + δ) ∈ nhds (x₀, x₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Icc_mem_nhds (by linarith) (by linarith))
      (Icc_mem_nhds (by linarith) (by linarith))
  have h2 : HasDerivAt (fun x ↦ ∫ ξ in x₀..x, F x ξ) (F x₀ x₀) x₀ := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨η, hηpos, hη⟩ := Metric.continuousAt_iff.1 (hF_diag.continuousAt hnhds_sq) c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ)
      (lt_min (half_pos hδ) (half_pos hηpos))] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    have hconst : h • F x₀ x₀ = ∫ ξ in x₀..(x₀ + h), F x₀ x₀ := by
      rw [intervalIntegral.integral_const, add_sub_cancel_left]
    rw [integral_same, sub_zero, hconst]
    have hhr : |h| < δ / 2 := hh.trans_le (min_le_left _ _)
    have hx_mem : x₀ + h ∈ Icc (x₀ - δ) (x₀ + δ) :=
      ⟨by linarith [neg_abs_le h], by linarith [le_abs_self h]⟩
    have hint_diag : IntervalIntegrable (F (x₀ + h)) volume x₀ (x₀ + h) :=
      (hF_diag.comp (s := uIcc x₀ (x₀ + h))
        (continuousOn_const.prodMk continuousOn_id)
        fun ξ hξ ↦ ⟨hx_mem, by
          dsimp only [id_eq]
          rcases mem_uIcc.1 hξ with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
          · exact ⟨by linarith, by linarith [le_abs_self h]⟩
          · exact ⟨by linarith [neg_abs_le h], by linarith⟩⟩).intervalIntegrable
    rw [← intervalIntegral.integral_sub hint_diag intervalIntegrable_const]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := c) fun ξ hξ ↦ ?_).trans ?_
    · have hξ_dist : |ξ - x₀| ≤ |h| := by
        rcases mem_uIcc.1 (Set.uIoc_subset_uIcc hξ) with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
        · rw [abs_of_nonneg (sub_nonneg.2 hlo)]; linarith [le_abs_self h]
        · rw [abs_of_nonpos (sub_nonpos.2 hhi)]; linarith [neg_abs_le h]
      have hηh : |h| < η / 2 := hh.trans_le (min_le_right _ _)
      have hp_dist : dist (x₀ + h, ξ) (x₀, x₀) < η := by
        rw [Prod.dist_eq, Real.dist_eq, add_sub_cancel_left, Real.dist_eq]
        exact max_lt (by linarith) (lt_of_le_of_lt hξ_dist (by linarith))
      have hlt := hη hp_dist
      rw [Real.dist_eq] at hlt
      exact hlt.le
    · rw [add_sub_cancel_left, Real.norm_eq_abs]
  have heq : (fun x ↦ ∫ ξ in (0 : ℝ)..x, F x ξ) =ᶠ[nhds x₀]
      fun x ↦ (∫ ξ in (0 : ℝ)..x₀, F x ξ) + (∫ ξ in x₀..x, F x ξ) := by
    refine Filter.Eventually.mono (Ioo_mem_nhds (a := x₀ - δ) (b := x₀ + δ)
      (by linarith) (by linarith)) fun x hx ↦ ?_
    have hx_mem : x ∈ Icc (x₀ - δ) (x₀ + δ) := ⟨hx.1.le, hx.2.le⟩
    exact (intervalIntegral.integral_add_adjacent_intervals
      ((hF_cont x hx_mem).intervalIntegrable_of_Icc hx₀)
      ((hF_diag.comp (s := uIcc x₀ x) (continuousOn_const.prodMk continuousOn_id)
        fun ξ hξ ↦ ⟨hx_mem, by
          dsimp only [id_eq]
          rcases mem_uIcc.1 hξ with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
          · exact ⟨by linarith, hhi.trans hx.2.le⟩
          · exact ⟨hx.1.le.trans hlo, by linarith⟩⟩).intervalIntegrable)).symm
  rw [add_comm (F x₀ x₀)]
  exact (h1.add h2).congr_of_eventuallyEq heq

end LeibnizHelpers

/-! ### 2. Continuous Extensions and Triangular Fubini Exchange -/

section FubiniHelpers

private def projTriDomain (p : ℝ × ℝ) : ℝ × ℝ :=
  let x' := max 0 (min 1 p.1)
  (x', max 0 (min x' p.2))

private lemma exists_extension_triDomain {F : Type*} [TopologicalSpace F] {f : ℝ × ℝ → F}
    (hf : ContinuousOn f triDomain) :
    ∃ g : ℝ × ℝ → F, Continuous g ∧ ∀ p ∈ triDomain, g p = f p := by
  have hcont : Continuous projTriDomain := by
    change Continuous (fun p : ℝ × ℝ ↦ (max 0 (min 1 p.1), max 0 (min (max 0 (min 1 p.1)) p.2)))
    fun_prop
  have hmem : ∀ p, projTriDomain p ∈ triDomain := fun p ↦ mem_triDomain_iff.2
    ⟨le_max_left 0 _, max_le (le_max_left 0 _) (min_le_left _ p.2),
      max_le zero_le_one (min_le_left 1 p.1)⟩
  refine ⟨f ∘ projTriDomain, hf.comp_continuous hcont hmem, fun p hp ↦ ?_⟩
  rw [mem_triDomain_iff] at hp
  have hx' : max 0 (min 1 p.1) = p.1 := by
    rw [min_eq_right hp.2.2, max_eq_right (hp.1.trans hp.2.1)]
  simp [projTriDomain, hx', min_eq_right hp.2.1, max_eq_right hp.1]

private lemma exists_extension_unitIcc {F : Type*} [TopologicalSpace F] {f : ℝ → F}
    (hf : ContinuousOn f unitIcc) :
    ∃ g : ℝ → F, Continuous g ∧ ∀ x ∈ unitIcc, g x = f x := by
  let proj := Set.projIcc (0 : ℝ) 1 zero_le_one
  refine ⟨fun x ↦ f (proj x),
    hf.comp_continuous (continuous_subtype_val.comp continuous_projIcc) fun x ↦ (proj x).2,
    fun x hx ↦ by simp [proj, Set.projIcc_of_mem zero_le_one hx]⟩

private lemma continuous_parametric_intervalIntegral {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : ℝ → ℝ → ℝ → F)
    (hg : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ g q.1.1 q.1.2 q.2)) :
    Continuous (fun p : ℝ × ℝ ↦ ∫ s in p.2..p.1, g p.1 p.2 s) := by
  have h1 : Continuous (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.1, g p.1 p.2 s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hg continuous_fst
  have h2 : Continuous (fun p : ℝ × ℝ ↦ ∫ s in (0 : ℝ)..p.2, g p.1 p.2 s) :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hg continuous_snd
  have heq : (fun p : ℝ × ℝ ↦ ∫ s in p.2..p.1, g p.1 p.2 s) =
      fun p : ℝ × ℝ ↦ (∫ s in (0 : ℝ)..p.1, g p.1 p.2 s) -
        (∫ s in (0 : ℝ)..p.2, g p.1 p.2 s) := by
    ext p
    have hi_0_p2 : IntervalIntegrable (fun s ↦ g p.1 p.2 s) volume 0 p.2 :=
      (hg.comp ((continuous_const (y := p)).prodMk continuous_id)).intervalIntegrable _ _
    have hi_p2_p1 : IntervalIntegrable (fun s ↦ g p.1 p.2 s) volume p.2 p.1 :=
      (hg.comp ((continuous_const (y := p)).prodMk continuous_id)).intervalIntegrable _ _
    rw [← intervalIntegral.integral_add_adjacent_intervals hi_0_p2 hi_p2_p1,
      add_sub_cancel_left]
  exact heq ▸ h1.sub h2

private lemma intervalIntegral_triangular_swap_zero {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {x : ℝ} (hx : 0 ≤ x) (g : ℝ → ℝ → F)
    (hg : ContinuousOn g.uncurry (Icc 0 x ×ˢ Icc 0 x)) :
    (∫ ξ in (0 : ℝ)..x, ∫ s in (0 : ℝ)..ξ, g ξ s) =
      ∫ s in (0 : ℝ)..x, ∫ ξ in s..x, g ξ s := by
  classical
  let H : ℝ → ℝ → F := fun ξ s ↦ if s ≤ ξ then g ξ s else 0
  have hH_meas : AEStronglyMeasurable H.uncurry (volume.restrict (uIoc 0 x ×ˢ uIoc 0 x)) := by
    have hint_on : IntegrableOn g.uncurry (uIoc 0 x ×ˢ uIoc 0 x) volume :=
      (hg.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
        (Set.prod_mono (uIoc_of_le hx ▸ Ioc_subset_Icc_self)
          (uIoc_of_le hx ▸ Ioc_subset_Icc_self))
    have h_eq : H.uncurry = Set.indicator {p : ℝ × ℝ | p.2 ≤ p.1} g.uncurry := by
      ext ⟨ξ, s⟩; simp [H, Set.indicator_apply]
    exact h_eq ▸ hint_on.aestronglyMeasurable.indicator
      (isClosed_le continuous_snd continuous_fst).measurableSet
  obtain ⟨B, hB⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hg
  have hH_int : IntegrableOn H.uncurry (uIoc 0 x ×ˢ uIoc 0 x) volume := by
    have hfin : volume (uIoc 0 x ×ˢ uIoc 0 x) < ⊤ :=
      lt_of_le_of_lt (measure_mono (Set.prod_mono uIoc_subset_uIcc uIoc_subset_uIcc))
        (isCompact_uIcc.prod isCompact_uIcc).measure_lt_top
    refine Integrable.mono' (integrableOn_const (hs := hfin.ne) (C := max B 0)) hH_meas ?_
    refine ae_restrict_of_forall_mem (measurableSet_uIoc.prod measurableSet_uIoc)
      fun ⟨ξ, s⟩ hmem ↦ ?_
    rw [uIoc_of_le hx] at hmem; dsimp [H, Function.uncurry]; split_ifs
    · exact (hB (ξ, s) ⟨Ioc_subset_Icc_self hmem.1, Ioc_subset_Icc_self hmem.2⟩).trans
        (le_max_left _ _)
    · simp
  have hL : (∫ ξ in (0 : ℝ)..x, ∫ s in (0 : ℝ)..x, H ξ s) =
      ∫ ξ in (0 : ℝ)..x, ∫ s in (0 : ℝ)..ξ, g ξ s := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun ξ hξ ↦ ?_)
    rw [uIoc_of_le hx] at hξ
    rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hξ.1.le,
      ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_right hξ.2),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc (Filter.Eventually.of_forall fun s hs ↦ ?_)
    simp only [H, Set.indicator_apply, mem_Ioc]; by_cases hle : s ≤ ξ <;> simp [hle, hs.1]
  have hR : (∫ s in (0 : ℝ)..x, ∫ ξ in (0 : ℝ)..x, H ξ s) =
      ∫ s in (0 : ℝ)..x, ∫ ξ in s..x, g ξ s := by
    refine intervalIntegral.integral_congr_ae (ae_of_all _ fun s hs ↦ ?_)
    rw [uIoc_of_le hx] at hs
    rw [intervalIntegral.integral_of_le hx, intervalIntegral.integral_of_le hs.2,
      ← Set.inter_eq_self_of_subset_right (Ioc_subset_Ioc_left hs.1.le),
      ← setIntegral_indicator measurableSet_Ioc]
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [ae_iff.2 (by simp : volume {ξ : ℝ | ¬ ξ ≠ s} = 0)] with ξ hξne hξ
    simp only [H, Set.indicator_apply, mem_Ioc]; by_cases hle : s ≤ ξ
    · simp [hle, lt_of_le_of_ne hle (Ne.symm hξne), hξ.2]
    · simp [hle, not_lt.2 (le_of_not_ge hle)]
  rw [← hL, ← hR, intervalIntegral_intervalIntegral_swap (F := H) (a := 0) (b := x) (c := 0)
    (d := x) hH_int]

end FubiniHelpers

/-! ### 3. Target $\beta$-PDE Derivation (Appendix A.2) -/

private lemma backsteppingBeta_pde
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {L_op L_deriv Theta Theta_t : ℝ → E →L[ℝ] E} {W Xi : ℝ → E}
    {mu mu_deriv : ℝ → ℝ} {q : E}
    {k : ℝ → ℝ → E} {kTilde : ℝ → ℝ → ℝ} {u : ℝ → ℝ → E} {v : ℝ → ℝ → ℝ}
    {V U : Set (ℝ × ℝ)}
    (hV : IsOpen V) (hV_sub : Ici (0 : ℝ) ×ˢ unitIcc ⊆ V)
    (hU : IsOpen U) (hU_sub : triDomain ⊆ U)
    (h_orig : IsOriginalEnsembleSystem L_op Theta W Xi mu q
      (backsteppingFeedback k kTilde u v) u v)
    (hu_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ u p.1 p.2) V)
    (hv_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ v p.1 p.2) V)
    (h_kern : IsKernelPDESolution L_op L_deriv Theta_t W Xi mu mu_deriv q k kTilde)
    (hk_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ k p.1 p.2) U)
    (hkTilde_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ kTilde p.1 p.2) U)
    (hL_sa : ∀ x ∈ unitIcc, ∀ a b : E, ⟪a, L_op x b⟫_ℝ = ⟪L_op x a, b⟫_ℝ)
    (hL_deriv : ∀ x ∈ unitIcc, HasDerivAt L_op (L_deriv x) x)
    (hTheta_adj : ∀ x ∈ unitIcc, ∀ a b : E, ⟪a, Theta x b⟫_ℝ = ⟪Theta_t x a, b⟫_ℝ)
    (hmu_deriv : ∀ x ∈ unitIcc, HasDerivAt mu (mu_deriv x) x)
    {t x : ℝ} (ht : 0 ≤ t) (hx : x ∈ unitIcc) :
    ∃ bt bx,
      HasDerivAt (fun τ ↦ backsteppingBeta k kTilde u v τ x) bt t ∧
      HasDerivAt (fun ξ ↦ backsteppingBeta k kTilde u v t ξ) bx x ∧
      bt - mu x * bx = 0 := by
  rcases (isOriginalEnsembleSystem_iff _ _ _ _ _ _ _ _ _).1 h_orig with ⟨h_orig_pde, h_orig_bc⟩
  rcases (isKernelPDESolution_iff _ _ _ _ _ _ _ _ _ _).1 h_kern with ⟨h_kern_pde, h_kern_bc⟩
  let utFn : ℝ → ℝ → E := fun τ ξ ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ u p.1 p.2) (τ, ξ) (1, 0)
  let uxFn : ℝ → ℝ → E := fun τ ξ ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ u p.1 p.2) (τ, ξ) (0, 1)
  let vtFn : ℝ → ℝ → ℝ := fun τ ξ ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ v p.1 p.2) (τ, ξ) (1, 0)
  let vxFn : ℝ → ℝ → ℝ := fun τ ξ ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ v p.1 p.2) (τ, ξ) (0, 1)
  let kxFn : ℝ → ℝ → E := fun x' ξ ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ k p.1 p.2) (x', ξ) (1, 0)
  let kxiFn : ℝ → ℝ → E := fun x' ξ ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ k p.1 p.2) (x', ξ) (0, 1)
  let kTxFn : ℝ → ℝ → ℝ := fun x' ξ ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ kTilde p.1 p.2) (x', ξ) (1, 0)
  let kTxiFn : ℝ → ℝ → ℝ := fun x' ξ ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ kTilde p.1 p.2) (x', ξ) (0, 1)
  have hV_Icc : ∀ ξ ∈ Icc 0 x, (t, ξ) ∈ V := fun ξ hξ ↦
    hV_sub ⟨ht, mem_unitIcc_iff.2 ⟨hξ.1, hξ.2.trans hx.2⟩⟩
  have hU_Icc : ∀ ξ ∈ Icc 0 x, (x, ξ) ∈ U := fun ξ hξ ↦
    hU_sub (mem_triDomain_iff.2 ⟨hξ.1, hξ.2, hx.2⟩)
  -- Time derivative bt
  obtain ⟨δ1, hδ1, hδ1_sub⟩ := exists_Icc_prod_subset_open_left hV hV_Icc
  let F_t : ℝ → ℝ → ℝ := fun τ ξ ↦ ⟪k x ξ, u τ ξ⟫_ℝ + kTilde x ξ * v τ ξ
  let F_t' : ℝ → ℝ → ℝ := fun τ ξ ↦ ⟪k x ξ, utFn τ ξ⟫_ℝ + kTilde x ξ * vtFn τ ξ
  have hkx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ k x p.2) (Icc (t - δ1) (t + δ1) ×ˢ Icc 0 x) :=
    hk_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_snd)
      fun p hp ↦ hU_Icc p.2 hp.2
  have hkTx_cont : ContinuousOn (fun p : ℝ × ℝ ↦ kTilde x p.2)
      (Icc (t - δ1) (t + δ1) ×ˢ Icc 0 x) :=
    hkTilde_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_snd)
      fun p hp ↦ hU_Icc p.2 hp.2
  have hFt'_cont : ContinuousOn F_t'.uncurry (Icc (t - δ1) (t + δ1) ×ˢ Icc 0 x) :=
    (hkx_cont.inner
      (((contDiffOn_continuousOn_fderiv_of_isOpen hV hu_c1).clm_apply
        continuousOn_const).mono hδ1_sub)).add
      (hkTx_cont.mul
        (((contDiffOn_continuousOn_fderiv_of_isOpen hV hv_c1).clm_apply
          continuousOn_const).mono hδ1_sub))
  have h_int_t := hasDerivAt_integral_of_continuousOn_deriv F_t F_t' hδ1 hx.1
    (fun τ hτ ↦
      ((hk_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hU_Icc).inner
        (hu_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          fun ξ hξ ↦ hδ1_sub ⟨hτ, hξ⟩)).add
        ((hkTilde_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hU_Icc).mul
          (hv_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
            fun ξ hξ ↦ hδ1_sub ⟨hτ, hξ⟩)))
    hFt'_cont fun ξ hξ τ hτ ↦ by
      have hi := (hasDerivAt_const τ (k x ξ)).inner ℝ
        (hasDerivAt_fst_of_isOpen hV hu_c1 (hδ1_sub ⟨hτ, hξ⟩))
      simp only [inner_zero_left, add_zero] at hi
      exact hi.add ((hasDerivAt_fst_of_isOpen hV hv_c1 (hδ1_sub ⟨hτ, hξ⟩)).const_mul
        (kTilde x ξ))
  have hβ_t : HasDerivAt (fun τ ↦ backsteppingBeta k kTilde u v τ x)
      (vtFn t x - ∫ ξ in (0 : ℝ)..x, F_t' t ξ) t := by
    have hsub : HasDerivAt (fun τ ↦ v τ x - ∫ ξ in (0 : ℝ)..x, F_t τ ξ)
        (vtFn t x - ∫ ξ in (0 : ℝ)..x, F_t' t ξ) t :=
      (hasDerivAt_fst_of_isOpen hV hv_c1 (hV_Icc x ⟨hx.1, le_rfl⟩)).sub h_int_t
    simpa only [backsteppingBeta_apply] using hsub
  -- Spatial derivative bx
  obtain ⟨δ2, hδ2, hδ2_sub⟩ := exists_Icc_prod_subset_open_left hU hU_Icc
  obtain ⟨εU, hεU, hballU⟩ := Metric.isOpen_iff.1 hU (x, x) (hU_Icc x ⟨hx.1, le_rfl⟩)
  obtain ⟨εV, hεV, hballV⟩ := Metric.isOpen_iff.1 hV (t, x) (hV_Icc x ⟨hx.1, le_rfl⟩)
  let δ := min δ2 (min (εU / 2) (εV / 2))
  have hδ : 0 < δ := lt_min hδ2 (lt_min (half_pos hεU) (half_pos hεV))
  have hδ_U_Icc : Icc (x - δ) (x + δ) ×ˢ Icc 0 x ⊆ U := fun p hp ↦ hδ2_sub
    ⟨⟨by linarith [hp.1.1, min_le_left δ2 (min (εU / 2) (εV / 2))],
      by linarith [hp.1.2, min_le_left δ2 (min (εU / 2) (εV / 2))]⟩, hp.2⟩
  have hδ_U_sq : Icc (x - δ) (x + δ) ×ˢ Icc (x - δ) (x + δ) ⊆ U := by
    rintro ⟨x', ξ⟩ ⟨hx', hξ⟩
    have hδU : δ ≤ εU / 2 := (min_le_right _ _).trans (min_le_left _ _)
    refine hballU (Metric.mem_ball.2 ?_)
    rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
    exact ⟨abs_lt.2 ⟨by linarith [hx'.1], by linarith [hx'.2]⟩,
      abs_lt.2 ⟨by linarith [hξ.1], by linarith [hξ.2]⟩⟩
  have hδ_V_diag : ∀ ξ ∈ Icc (x - δ) (x + δ), (t, ξ) ∈ V := fun ξ hξ ↦ hballV <| by
    have hδV : δ ≤ εV / 2 := (min_le_right _ _).trans (min_le_right _ _)
    rw [Metric.mem_ball, Prod.dist_eq, dist_self, Real.dist_eq, max_lt_iff]
    exact ⟨hεV, abs_lt.2 ⟨by linarith [hξ.1], by linarith [hξ.2]⟩⟩
  let G_x : ℝ → ℝ → ℝ := fun x' ξ ↦ ⟪k x' ξ, u t ξ⟫_ℝ + kTilde x' ξ * v t ξ
  let G_x' : ℝ → ℝ → ℝ := fun x' ξ ↦ ⟪kxFn x' ξ, u t ξ⟫_ℝ + kTxFn x' ξ * v t ξ
  have hGx'_cont : ContinuousOn G_x'.uncurry (Icc (x - δ) (x + δ) ×ˢ Icc 0 x) :=
    ((((contDiffOn_continuousOn_fderiv_of_isOpen hU hk_c1).clm_apply
        continuousOn_const).mono hδ_U_Icc).inner
      (hu_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_snd)
        fun p hp ↦ hV_Icc p.2 hp.2)).add
      ((((contDiffOn_continuousOn_fderiv_of_isOpen hU hkTilde_c1).clm_apply
          continuousOn_const).mono hδ_U_Icc).mul
        (hv_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_snd)
          fun p hp ↦ hV_Icc p.2 hp.2))
  have h_int_x := hasDerivAt_integral_right_of_continuousOn_deriv G_x G_x' hδ hx.1
    (fun x' hx' ↦
      ((hk_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
        fun ξ hξ ↦ hδ_U_Icc ⟨hx', hξ⟩).inner
        (hu_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hV_Icc)).add
        ((hkTilde_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id)
          fun ξ hξ ↦ hδ_U_Icc ⟨hx', hξ⟩).mul
          (hv_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) hV_Icc)))
    (((hk_c1.continuousOn.mono hδ_U_sq).inner
      (hu_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_snd)
        fun p hp ↦ hδ_V_diag p.2 hp.2)).add
      ((hkTilde_c1.continuousOn.mono hδ_U_sq).mul
        (hv_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_snd)
          fun p hp ↦ hδ_V_diag p.2 hp.2)))
    hGx'_cont fun ξ hξ x' hx' ↦ by
      have hi := (hasDerivAt_fst_of_isOpen hU hk_c1 (hδ_U_Icc ⟨hx', hξ⟩)).inner ℝ
        (hasDerivAt_const x' (u t ξ))
      simp only [inner_zero_right, zero_add] at hi
      exact hi.add ((hasDerivAt_fst_of_isOpen hU hkTilde_c1 (hδ_U_Icc ⟨hx', hξ⟩)).mul_const
        (v t ξ))
  have hβ_x : HasDerivAt (fun ξ ↦ backsteppingBeta k kTilde u v t ξ)
      (vxFn t x - (G_x x x + ∫ ξ in (0 : ℝ)..x, G_x' x ξ)) x := by
    have hsub : HasDerivAt (fun ξ ↦ v t ξ - ∫ s in (0 : ℝ)..ξ, G_x ξ s)
        (vxFn t x - (G_x x x + ∫ ξ in (0 : ℝ)..x, G_x' x ξ)) x :=
      (hasDerivAt_snd_of_isOpen hV hv_c1 (hV_Icc x ⟨hx.1, le_rfl⟩)).sub h_int_x
    simpa only [backsteppingBeta_apply] using hsub
  -- Integration by parts on [0, x]
  have horig_pt : ∀ ξ ∈ unitIcc,
      utFn t ξ + L_op ξ (uxFn t ξ) = Theta ξ (u t ξ) + v t ξ • W ξ ∧
      vtFn t ξ - mu ξ * vxFn t ξ = ⟪Xi ξ, u t ξ⟫_ℝ := by
    intro ξ hξ
    obtain ⟨ut, ux, vt, vx, hut, hux, hvt, hvx, heq1, heq2⟩ := h_orig_pde t ht ξ hξ
    have hmem : (t, ξ) ∈ V := hV_sub ⟨ht, hξ⟩
    rw [← (hasDerivAt_fst_of_isOpen hV hu_c1 hmem).unique hut,
      ← (hasDerivAt_snd_of_isOpen hV hu_c1 hmem).unique hux] at heq1
    rw [← (hasDerivAt_fst_of_isOpen hV hv_c1 hmem).unique hvt,
      ← (hasDerivAt_snd_of_isOpen hV hv_c1 hmem).unique hvx] at heq2
    exact ⟨heq1, heq2⟩
  let I_fun : ℝ → ℝ := fun ξ ↦ F_t' t ξ - mu x * G_x' x ξ
  let g_ibp : ℝ → ℝ := fun ξ ↦ kTilde x ξ * mu ξ * v t ξ - ⟪L_op ξ (k x ξ), u t ξ⟫_ℝ
  have hg_deriv : ∀ ξ ∈ uIcc 0 x, HasDerivAt g_ibp (I_fun ξ) ξ := by
    intro ξ hξ
    rw [uIcc_of_le hx.1] at hξ
    have hξ_unit : ξ ∈ unitIcc := mem_unitIcc_iff.2 ⟨hξ.1, hξ.2.trans hx.2⟩
    have hd_sub :=
      (((hasDerivAt_snd_of_isOpen hU hkTilde_c1 (hU_Icc ξ hξ)).mul
          (hmu_deriv ξ hξ_unit)).mul
        (hasDerivAt_snd_of_isOpen hV hv_c1 (hV_Icc ξ hξ))).sub
      (((hL_deriv ξ hξ_unit).clm_apply
          (hasDerivAt_snd_of_isOpen hU hk_c1 (hU_Icc ξ hξ))).inner ℝ
        (hasDerivAt_snd_of_isOpen hV hu_c1 (hV_Icc ξ hξ)))
    rcases horig_pt ξ hξ_unit with ⟨hu_pde, hv_pde⟩
    obtain ⟨kx, kxi, kTx, kTxi, hkx, hkxi, hkTx, hkTxi, hk_pde, hkT_pde⟩ :=
      h_kern_pde (x, ξ) (mem_triDomain_iff.2 ⟨hξ.1, hξ.2, hx.2⟩)
    dsimp only at hk_pde hkT_pde
    rw [← (hasDerivAt_fst_of_isOpen hU hk_c1 (hU_Icc ξ hξ)).unique hkx,
      ← (hasDerivAt_snd_of_isOpen hU hk_c1 (hU_Icc ξ hξ)).unique hkxi] at hk_pde
    rw [← (hasDerivAt_fst_of_isOpen hU hkTilde_c1 (hU_Icc ξ hξ)).unique hkTx,
      ← (hasDerivAt_snd_of_isOpen hU hkTilde_c1 (hU_Icc ξ hξ)).unique hkTxi] at hkT_pde
    have hut_eq : utFn t ξ = -L_op ξ (uxFn t ξ) + Theta ξ (u t ξ) + v t ξ • W ξ := by
      calc utFn t ξ
          = (utFn t ξ + L_op ξ (uxFn t ξ)) - L_op ξ (uxFn t ξ) := by abel
        _ = _ := by rw [hu_pde]; abel
    have hvt_eq : vtFn t ξ = mu ξ * vxFn t ξ + ⟪Xi ξ, u t ξ⟫_ℝ := by linarith [hv_pde]
    have hkx_eq : L_op ξ (kxiFn x ξ) + L_deriv ξ (k x ξ) =
        mu x • kxFn x ξ - Theta_t ξ (k x ξ) - kTilde x ξ • Xi ξ := by
      have h1 : mu x • kxFn x ξ - L_op ξ (kxiFn x ξ) =
          L_deriv ξ (k x ξ) + Theta_t ξ (k x ξ) + kTilde x ξ • Xi ξ := by
        simpa [add_apply] using hk_pde
      calc L_op ξ (kxiFn x ξ) + L_deriv ξ (k x ξ)
          = (L_deriv ξ (k x ξ) + Theta_t ξ (k x ξ) + kTilde x ξ • Xi ξ +
              L_op ξ (kxiFn x ξ)) - Theta_t ξ (k x ξ) - kTilde x ξ • Xi ξ := by abel
        _ = _ := by rw [← h1]; abel
    have hkTx_eq : mu ξ * kTxiFn x ξ + mu_deriv ξ * kTilde x ξ =
        ⟪W ξ, k x ξ⟫_ℝ - mu x * kTxFn x ξ := by linarith
    have h_eq : (kTxiFn x ξ * mu ξ + kTilde x ξ * mu_deriv ξ) * v t ξ +
        kTilde x ξ * mu ξ * vxFn t ξ - (⟪L_op ξ (k x ξ), uxFn t ξ⟫_ℝ +
          ⟪L_deriv ξ (k x ξ) + L_op ξ (kxiFn x ξ), u t ξ⟫_ℝ) = I_fun ξ := by
      dsimp only [I_fun, F_t', G_x']
      rw [hut_eq, hvt_eq, add_comm (L_deriv ξ (k x ξ)) (L_op ξ (kxiFn x ξ)), hkx_eq]
      have hmul : (kTxiFn x ξ * mu ξ + kTilde x ξ * mu_deriv ξ) * v t ξ =
          (mu ξ * kTxiFn x ξ + mu_deriv ξ * kTilde x ξ) * v t ξ := by ring
      rw [hmul, hkTx_eq]
      simp only [inner_add_right, inner_neg_right, inner_smul_right, inner_sub_left,
        inner_smul_left, starRingEnd_apply, star_trivial]
      rw [← hL_sa ξ hξ_unit (k x ξ) (uxFn t ξ), hTheta_adj ξ hξ_unit (k x ξ) (u t ξ),
        real_inner_comm (k x ξ) (W ξ)]
      ring
    convert hd_sub using 1
    exact h_eq.symm
  have hi_Ft : IntervalIntegrable (F_t' t) volume 0 x :=
    (hFt'_cont.comp (continuousOn_const.prodMk continuousOn_id) fun ξ hξ ↦
      ⟨⟨by linarith, by linarith⟩, hξ⟩).intervalIntegrable_of_Icc hx.1
  have hi_Gx : IntervalIntegrable (G_x' x) volume 0 x :=
    (hGx'_cont.comp (continuousOn_const.prodMk continuousOn_id) fun ξ hξ ↦
      ⟨⟨by linarith, by linarith⟩, hξ⟩).intervalIntegrable_of_Icc hx.1
  have hcomb_int : (∫ ξ in (0 : ℝ)..x, F_t' t ξ) - mu x * (∫ ξ in (0 : ℝ)..x, G_x' x ξ) =
      g_ibp x - g_ibp 0 := by
    rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_sub hi_Ft
      (hi_Gx.const_mul (mu x)),
      intervalIntegral.integral_eq_sub_of_hasDerivAt hg_deriv (hi_Ft.sub (hi_Gx.const_mul (mu x)))]
  rcases h_orig_bc t ht with ⟨hu0, _⟩
  rcases h_kern_bc x hx with ⟨hdiag, hk0⟩
  have hg0 : g_ibp 0 = 0 := by
    dsimp only [g_ibp]
    rw [hu0, inner_smul_right, mul_comm (kTilde x 0) (mu 0), hk0,
      real_inner_comm (L_op 0 (k x 0)) q]; ring
  have hdiag_inner : ⟪L_op x (k x x), u t x⟫_ℝ + mu x * ⟪k x x, u t x⟫_ℝ = -⟪Xi x, u t x⟫_ℝ := by
    have h1 : L_op x (k x x) + mu x • k x x = -Xi x := by
      simpa [add_apply] using hdiag
    calc ⟪L_op x (k x x), u t x⟫_ℝ + mu x * ⟪k x x, u t x⟫_ℝ
        = ⟪L_op x (k x x) + mu x • k x x, u t x⟫_ℝ := by
            simp only [inner_add_left, inner_smul_left, starRingEnd_apply, star_trivial]
      _ = -⟪Xi x, u t x⟫_ℝ := by rw [h1, inner_neg_left]
  refine ⟨_, _, hβ_t, hβ_x, ?_⟩
  dsimp only [G_x]
  calc (vtFn t x - ∫ ξ in (0 : ℝ)..x, F_t' t ξ) -
        mu x * (vxFn t x - ((⟪k x x, u t x⟫_ℝ + kTilde x x * v t x) +
          ∫ ξ in (0 : ℝ)..x, G_x' x ξ))
      = (vtFn t x - mu x * vxFn t x) + mu x * ⟪k x x, u t x⟫_ℝ +
          mu x * (kTilde x x * v t x) -
          ((∫ ξ in (0 : ℝ)..x, F_t' t ξ) - mu x * ∫ ξ in (0 : ℝ)..x, G_x' x ξ) := by ring
    _ = ⟪Xi x, u t x⟫_ℝ + mu x * ⟪k x x, u t x⟫_ℝ + mu x * (kTilde x x * v t x) -
          (g_ibp x - g_ibp 0) := by rw [(horig_pt x hx).2, hcomb_int]
    _ = (⟪Xi x, u t x⟫_ℝ + (⟪L_op x (k x x), u t x⟫_ℝ + mu x * ⟪k x x, u t x⟫_ℝ)) +
          g_ibp 0 := by dsimp only [g_ibp]; ring
    _ = 0 := by rw [hdiag_inner, hg0]; ring

/-! ### 4. Main Cascade Reduction Theorems (Section 5, Eqs. (60)–(62)) -/

private lemma alpha_cascade_rhs_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {W : ℝ → E} {k : ℝ → ℝ → E} {kTilde : ℝ → ℝ → ℝ}
    {kappa : ℝ → ℝ → E} {C_op : ℝ → ℝ → E →L[ℝ] E} {u : ℝ → ℝ → E} {v : ℝ → ℝ → ℝ}
    (hk_cont : ContinuousOn (fun p : ℝ × ℝ ↦ k p.1 p.2) triDomain)
    (hkT_cont : ContinuousOn (fun p : ℝ × ℝ ↦ kTilde p.1 p.2) triDomain)
    (hkappa_cont : ContinuousOn (fun p : ℝ × ℝ ↦ kappa p.1 p.2) triDomain)
    (hkappa_eq : ∀ p ∈ triDomain, kappa p.1 p.2 =
      kTilde p.1 p.2 • W p.1 + ∫ s in p.2..p.1, kTilde s p.2 • kappa p.1 s)
    (hC_eq : ∀ p ∈ triDomain, ∀ a : E, C_op p.1 p.2 a =
      ⟪k p.1 p.2, a⟫_ℝ • W p.1 + ∫ s in p.2..p.1, ⟪k s p.2, a⟫_ℝ • kappa p.1 s)
    {t x : ℝ} (hx : x ∈ unitIcc)
    (hu_t : ContinuousOn (fun ξ ↦ u t ξ) unitIcc)
    (hv_t : ContinuousOn (fun ξ ↦ v t ξ) unitIcc) :
    v t x • W x =
      backsteppingBeta k kTilde u v t x • W x +
        (∫ ξ in (0 : ℝ)..x, backsteppingBeta k kTilde u v t ξ • kappa x ξ) +
        (∫ ξ in (0 : ℝ)..x, C_op x ξ (u t ξ)) := by
  obtain ⟨kExt, hkExt, hkExt_eq⟩ := exists_extension_triDomain hk_cont
  obtain ⟨kTExt, hkTExt, hkTExt_eq⟩ := exists_extension_triDomain hkT_cont
  obtain ⟨kapExt, hkapExt, hkapExt_eq⟩ := exists_extension_triDomain hkappa_cont
  obtain ⟨uExt, huExt, huExt_eq⟩ := exists_extension_unitIcc hu_t
  obtain ⟨vExt, hvExt, hvExt_eq⟩ := exists_extension_unitIcc hv_t
  let β := backsteppingBeta k kTilde u v
  have hβ_ext : ∀ ξ ∈ Icc 0 x, β t ξ =
      vExt ξ - ∫ s in (0 : ℝ)..ξ, (⟪kExt (ξ, s), uExt s⟫_ℝ + kTExt (ξ, s) * vExt s) := by
    intro ξ hξ
    have hξ1 : ξ ∈ unitIcc := mem_unitIcc_iff.2 ⟨hξ.1, hξ.2.trans hx.2⟩
    simp only [β, backsteppingBeta_apply, hvExt_eq ξ hξ1]
    congr 1
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    rw [uIcc_of_le hξ.1] at hs
    have hs1 : s ∈ unitIcc := mem_unitIcc_iff.2 ⟨hs.1, hs.2.trans hξ1.2⟩
    have hξs : (ξ, s) ∈ triDomain := mem_triDomain_iff.2 ⟨hs.1, hs.2, hξ1.2⟩
    rw [hkExt_eq (ξ, s) hξs, hkTExt_eq (ξ, s) hξs, huExt_eq s hs1, hvExt_eq s hs1]
  have h_int1_split : (∫ ξ in (0 : ℝ)..x, β t ξ • kappa x ξ) =
      (∫ ξ in (0 : ℝ)..x, vExt ξ • kapExt (x, ξ)) -
        ((∫ ξ in (0 : ℝ)..x, ∫ s in (0 : ℝ)..ξ, ⟪kExt (ξ, s), uExt s⟫_ℝ • kapExt (x, ξ)) +
          ∫ ξ in (0 : ℝ)..x, ∫ s in (0 : ℝ)..ξ, (kTExt (ξ, s) * vExt s) • kapExt (x, ξ)) := by
    have hcongr : (∫ ξ in (0 : ℝ)..x, β t ξ • kappa x ξ) =
        ∫ ξ in (0 : ℝ)..x, (vExt ξ • kapExt (x, ξ) -
          ((∫ s in (0 : ℝ)..ξ, ⟪kExt (ξ, s), uExt s⟫_ℝ • kapExt (x, ξ)) +
            ∫ s in (0 : ℝ)..ξ, (kTExt (ξ, s) * vExt s) • kapExt (x, ξ))) := by
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le hx.1] at hξ
      have hxξ : (x, ξ) ∈ triDomain := mem_triDomain_iff.2 ⟨hξ.1, hξ.2, hx.2⟩
      rw [hβ_ext ξ hξ, hkapExt_eq (x, ξ) hxξ, sub_smul]
      congr 1
      have hia : IntervalIntegrable (fun s ↦ ⟪kExt (ξ, s), uExt s⟫_ℝ) volume 0 ξ :=
        ((hkExt.comp (Continuous.prodMk_right ξ)).inner huExt).intervalIntegrable _ _
      have hib : IntervalIntegrable (fun s ↦ kTExt (ξ, s) * vExt s) volume 0 ξ :=
        ((hkTExt.comp (Continuous.prodMk_right ξ)).mul hvExt).intervalIntegrable _ _
      rw [intervalIntegral.integral_add hia hib, add_smul,
        ← intervalIntegral.integral_smul_const, ← intervalIntegral.integral_smul_const]
    have hi_ku : IntervalIntegrable
        (fun ξ ↦ ∫ s in (0 : ℝ)..ξ, ⟪kExt (ξ, s), uExt s⟫_ℝ • kapExt (x, ξ)) volume 0 x :=
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun ξ s ↦ ⟪kExt (ξ, s), uExt s⟫_ℝ • kapExt (x, ξ))
        (by fun_prop) continuous_id).continuousOn).intervalIntegrable_of_Icc hx.1
    have hi_kv : IntervalIntegrable
        (fun ξ ↦ ∫ s in (0 : ℝ)..ξ, (kTExt (ξ, s) * vExt s) • kapExt (x, ξ)) volume 0 x :=
      ((intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
        (f := fun ξ s ↦ (kTExt (ξ, s) * vExt s) • kapExt (x, ξ))
        (by fun_prop) continuous_id).continuousOn).intervalIntegrable_of_Icc hx.1
    have hi_vk : IntervalIntegrable (fun ξ ↦ vExt ξ • kapExt (x, ξ)) volume 0 x :=
      (hvExt.smul (hkapExt.comp
        ((continuous_const (y := x)).prodMk continuous_id))).intervalIntegrable _ _
    rw [hcongr, intervalIntegral.integral_sub hi_vk (hi_ku.add hi_kv),
      intervalIntegral.integral_add hi_ku hi_kv]
  have h_vkap_expand : (∫ ξ in (0 : ℝ)..x, vExt ξ • kapExt (x, ξ)) =
      (∫ ξ in (0 : ℝ)..x, (kTExt (x, ξ) * vExt ξ) • W x) +
        ∫ ξ in (0 : ℝ)..x, ∫ s in ξ..x, (kTExt (s, ξ) * vExt ξ) • kapExt (x, s) := by
    have hcongr : (∫ ξ in (0 : ℝ)..x, vExt ξ • kapExt (x, ξ)) =
        ∫ ξ in (0 : ℝ)..x, ((kTExt (x, ξ) * vExt ξ) • W x +
          ∫ s in ξ..x, (kTExt (s, ξ) * vExt ξ) • kapExt (x, s)) := by
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le hx.1] at hξ
      have hxξ : (x, ξ) ∈ triDomain := mem_triDomain_iff.2 ⟨hξ.1, hξ.2, hx.2⟩
      rw [hkapExt_eq (x, ξ) hxξ, hkappa_eq (x, ξ) hxξ, smul_add, smul_smul, mul_comm (vExt ξ),
        ← hkTExt_eq (x, ξ) hxξ, ← intervalIntegral.integral_smul]
      refine congrArg (_ + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
      rw [uIcc_of_le hξ.2] at hs
      have hseg := seg_mem_triDomain hxξ hs.1 hs.2
      rw [smul_smul, mul_comm (vExt ξ), hkTExt_eq (s, ξ) hseg.2, hkapExt_eq (x, s) hseg.1]
    have hi_W : IntervalIntegrable (fun ξ ↦ (kTExt (x, ξ) * vExt ξ) • W x) volume 0 x :=
      (((hkTExt.comp ((continuous_const (y := x)).prodMk continuous_id)).mul hvExt).smul
        continuous_const).intervalIntegrable _ _
    have hi_int : IntervalIntegrable
        (fun ξ ↦ ∫ s in ξ..x, (kTExt (s, ξ) * vExt ξ) • kapExt (x, s)) volume 0 x :=
      ((continuous_parametric_intervalIntegral
        (fun y ξ s ↦ (kTExt (s, ξ) * vExt ξ) • kapExt (y, s)) (by fun_prop)).comp
        ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable _ _
    rw [hcongr, intervalIntegral.integral_add hi_W hi_int]
  have h_C_expand : (∫ ξ in (0 : ℝ)..x, C_op x ξ (u t ξ)) =
      (∫ ξ in (0 : ℝ)..x, ⟪kExt (x, ξ), uExt ξ⟫_ℝ • W x) +
        ∫ ξ in (0 : ℝ)..x, ∫ s in ξ..x, ⟪kExt (s, ξ), uExt ξ⟫_ℝ • kapExt (x, s) := by
    have hcongr : (∫ ξ in (0 : ℝ)..x, C_op x ξ (u t ξ)) =
        ∫ ξ in (0 : ℝ)..x, (⟪kExt (x, ξ), uExt ξ⟫_ℝ • W x +
          ∫ s in ξ..x, ⟪kExt (s, ξ), uExt ξ⟫_ℝ • kapExt (x, s)) := by
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le hx.1] at hξ
      have hξ1 : ξ ∈ unitIcc := mem_unitIcc_iff.2 ⟨hξ.1, hξ.2.trans hx.2⟩
      have hxξ : (x, ξ) ∈ triDomain := mem_triDomain_iff.2 ⟨hξ.1, hξ.2, hx.2⟩
      rw [hC_eq (x, ξ) hxξ (u t ξ), hkExt_eq (x, ξ) hxξ, huExt_eq ξ hξ1]
      refine congrArg (_ + ·) (intervalIntegral.integral_congr fun s hs ↦ ?_)
      rw [uIcc_of_le hξ.2] at hs
      have hseg := seg_mem_triDomain hxξ hs.1 hs.2
      rw [hkExt_eq (s, ξ) hseg.2, hkapExt_eq (x, s) hseg.1]
    have hi_W : IntervalIntegrable (fun ξ ↦ ⟪kExt (x, ξ), uExt ξ⟫_ℝ • W x) volume 0 x :=
      (((hkExt.comp ((continuous_const (y := x)).prodMk continuous_id)).inner huExt).smul
        continuous_const).intervalIntegrable _ _
    have hi_int : IntervalIntegrable
        (fun ξ ↦ ∫ s in ξ..x, ⟪kExt (s, ξ), uExt ξ⟫_ℝ • kapExt (x, s)) volume 0 x :=
      ((continuous_parametric_intervalIntegral
        (fun y ξ s ↦ ⟪kExt (s, ξ), uExt ξ⟫_ℝ • kapExt (y, s)) (by fun_prop)).comp
        ((continuous_const (y := x)).prodMk continuous_id)).intervalIntegrable _ _
    rw [hcongr, intervalIntegral.integral_add hi_W hi_int]
  have hswap1 :
      (∫ ξ in (0 : ℝ)..x, ∫ s in (0 : ℝ)..ξ, (kTExt (ξ, s) * vExt s) • kapExt (x, ξ)) =
        ∫ s in (0 : ℝ)..x, ∫ ξ in s..x, (kTExt (ξ, s) * vExt s) • kapExt (x, ξ) :=
    intervalIntegral_triangular_swap_zero hx.1 _ (by fun_prop)
  have hswap2 :
      (∫ ξ in (0 : ℝ)..x, ∫ s in (0 : ℝ)..ξ, ⟪kExt (ξ, s), uExt s⟫_ℝ • kapExt (x, ξ)) =
        ∫ s in (0 : ℝ)..x, ∫ ξ in s..x, ⟪kExt (ξ, s), uExt s⟫_ℝ • kapExt (x, ξ) :=
    intervalIntegral_triangular_swap_zero hx.1 _ (by fun_prop)
  have h_W_diff : v t x • W x - β t x • W x =
      (∫ ξ in (0 : ℝ)..x, ⟪kExt (x, ξ), uExt ξ⟫_ℝ • W x) +
        (∫ ξ in (0 : ℝ)..x, (kTExt (x, ξ) * vExt ξ) • W x) := by
    have hdiff_sc : v t x - β t x =
        ∫ ξ in (0 : ℝ)..x, (⟪kExt (x, ξ), uExt ξ⟫_ℝ + kTExt (x, ξ) * vExt ξ) := by
      dsimp only [β]
      rw [backsteppingBeta_apply, sub_sub_cancel]
      refine intervalIntegral.integral_congr fun ξ hξ ↦ ?_
      rw [uIcc_of_le hx.1] at hξ
      have hξ1 : ξ ∈ unitIcc := mem_unitIcc_iff.2 ⟨hξ.1, hξ.2.trans hx.2⟩
      have hxξ : (x, ξ) ∈ triDomain := mem_triDomain_iff.2 ⟨hξ.1, hξ.2, hx.2⟩
      rw [hkExt_eq (x, ξ) hxξ, hkTExt_eq (x, ξ) hxξ, huExt_eq ξ hξ1, hvExt_eq ξ hξ1]
    have hia : IntervalIntegrable (fun ξ ↦ ⟪kExt (x, ξ), uExt ξ⟫_ℝ) volume 0 x :=
      ((hkExt.comp (Continuous.prodMk_right x)).inner huExt).intervalIntegrable _ _
    have hib : IntervalIntegrable (fun ξ ↦ kTExt (x, ξ) * vExt ξ) volume 0 x :=
      ((hkTExt.comp (Continuous.prodMk_right x)).mul hvExt).intervalIntegrable _ _
    rw [← sub_smul, hdiff_sc, intervalIntegral.integral_add hia hib, add_smul,
      ← intervalIntegral.integral_smul_const, ← intervalIntegral.integral_smul_const]
  rw [h_int1_split, h_vkap_expand, h_C_expand, hswap1, hswap2, eq_add_of_sub_eq' h_W_diff]
  abel

/-- **Appendix A.2** and **Section 5 (eqs. (60)–(62))** of
`arXiv:2307.13195v1`: if $(u, v)$ is a $C^1$ classical solution of the closed-loop original
ensemble system with feedback law `backsteppingFeedback`, $(k, \tilde{k})$ is a $C^1$ solution
of `IsKernelPDESolution`, and $(\kappa, \boldsymbol{C})$ satisfies the Volterra cascade
equations, then $(u, \beta)$ solves `IsTargetCascadeSystem`. -/
theorem backstepping_transforms_to_target
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L_op L_deriv Theta Theta_t : ℝ → E →L[ℝ] E} {W Xi : ℝ → E}
    {mu mu_deriv : ℝ → ℝ} {q : E}
    {k : ℝ → ℝ → E} {kTilde : ℝ → ℝ → ℝ}
    {kappa : ℝ → ℝ → E} {C_op : ℝ → ℝ → E →L[ℝ] E}
    {u : ℝ → ℝ → E} {v : ℝ → ℝ → ℝ}
    {V U : Set (ℝ × ℝ)}
    (hV : IsOpen V) (hV_sub : Ici (0 : ℝ) ×ˢ unitIcc ⊆ V)
    (hU : IsOpen U) (hU_sub : triDomain ⊆ U)
    (h_orig : IsOriginalEnsembleSystem L_op Theta W Xi mu q
      (backsteppingFeedback k kTilde u v) u v)
    (hu_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ u p.1 p.2) V)
    (hv_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ v p.1 p.2) V)
    (h_kern : IsKernelPDESolution L_op L_deriv Theta_t W Xi mu mu_deriv q k kTilde)
    (hk_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ k p.1 p.2) U)
    (hkTilde_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ kTilde p.1 p.2) U)
    (hL_sa : ∀ x ∈ unitIcc, ∀ a b : E, ⟪a, L_op x b⟫_ℝ = ⟪L_op x a, b⟫_ℝ)
    (hL_deriv : ∀ x ∈ unitIcc, HasDerivAt L_op (L_deriv x) x)
    (hTheta_adj : ∀ x ∈ unitIcc, ∀ a b : E, ⟪a, Theta x b⟫_ℝ = ⟪Theta_t x a, b⟫_ℝ)
    (hmu_deriv : ∀ x ∈ unitIcc, HasDerivAt mu (mu_deriv x) x)
    (hkappa_cont : ContinuousOn (fun p : ℝ × ℝ ↦ kappa p.1 p.2) triDomain)
    (hkappa_eq : ∀ p ∈ triDomain, kappa p.1 p.2 =
      kTilde p.1 p.2 • W p.1 + ∫ s in p.2..p.1, kTilde s p.2 • kappa p.1 s)
    (hC_eq : ∀ p ∈ triDomain, ∀ a : E, C_op p.1 p.2 a =
      ⟪k p.1 p.2, a⟫_ℝ • W p.1 + ∫ s in p.2..p.1, ⟪k s p.2, a⟫_ℝ • kappa p.1 s) :
    IsTargetCascadeSystem L_op Theta W mu q kappa C_op u (backsteppingBeta k kTilde u v) := by
  rcases (isOriginalEnsembleSystem_iff _ _ _ _ _ _ _ _ _).1 h_orig with ⟨h_orig_pde, h_orig_bc⟩
  rw [isTargetCascadeSystem_iff]
  refine ⟨?_, fun t ht ↦ ?_⟩
  · intro t ht x hx
    obtain ⟨ut, ux, _, _, hut, hux, _, _, hu_eq, _⟩ := h_orig_pde t ht x hx
    obtain ⟨bt, bx, hbt, hbx, hβ_pde⟩ := backsteppingBeta_pde hV hV_sub hU hU_sub h_orig hu_c1
      hv_c1 h_kern hk_c1 hkTilde_c1 hL_sa hL_deriv hTheta_adj hmu_deriv ht hx
    have hu_t : ContinuousOn (fun ξ ↦ u t ξ) unitIcc :=
      hu_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun ξ hξ ↦ hV_sub ⟨ht, hξ⟩
    have hv_t : ContinuousOn (fun ξ ↦ v t ξ) unitIcc :=
      hv_c1.continuousOn.comp (continuousOn_const.prodMk continuousOn_id) fun ξ hξ ↦ hV_sub ⟨ht, hξ⟩
    have h_rhs := alpha_cascade_rhs_eq (hk_c1.continuousOn.mono hU_sub)
      (hkTilde_c1.continuousOn.mono hU_sub) hkappa_cont hkappa_eq hC_eq hx hu_t hv_t
    exact ⟨ut, ux, bt, bx, hut, hux, hbt, hbx, by rw [hu_eq, h_rhs]; abel, hβ_pde⟩
  · rcases h_orig_bc t ht with ⟨hu0, hv1⟩
    exact ⟨by rw [hu0, backsteppingBeta_zero], backsteppingBeta_one_eq_zero_of_feedback hv1⟩

/-- **Existence of target cascade kernels under backstepping**: combining
`exists_cascadeKernel_and_cascadeOp` with `backstepping_transforms_to_target`, produces jointly
continuous and uniformly bounded $(\kappa, \boldsymbol{C})$ on $\mathcal{T}$ realizing the
target cascade PDE system for $(u, \beta)$. -/
theorem exists_cascade_target_of_backstepping
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {L_op L_deriv Theta Theta_t : ℝ → E →L[ℝ] E} {W Xi : ℝ → E}
    {mu mu_deriv : ℝ → ℝ} {q : E}
    {k : ℝ → ℝ → E} {kTilde : ℝ → ℝ → ℝ} {u : ℝ → ℝ → E} {v : ℝ → ℝ → ℝ}
    {V U : Set (ℝ × ℝ)}
    (hV : IsOpen V) (hV_sub : Ici (0 : ℝ) ×ˢ unitIcc ⊆ V)
    (hU : IsOpen U) (hU_sub : triDomain ⊆ U)
    (h_orig : IsOriginalEnsembleSystem L_op Theta W Xi mu q
      (backsteppingFeedback k kTilde u v) u v)
    (hu_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ u p.1 p.2) V)
    (hv_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ v p.1 p.2) V)
    (h_kern : IsKernelPDESolution L_op L_deriv Theta_t W Xi mu mu_deriv q k kTilde)
    (hk_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ k p.1 p.2) U)
    (hkTilde_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ kTilde p.1 p.2) U)
    (hL_sa : ∀ x ∈ unitIcc, ∀ a b : E, ⟪a, L_op x b⟫_ℝ = ⟪L_op x a, b⟫_ℝ)
    (hL_deriv : ∀ x ∈ unitIcc, HasDerivAt L_op (L_deriv x) x)
    (hTheta_adj : ∀ x ∈ unitIcc, ∀ a b : E, ⟪a, Theta x b⟫_ℝ = ⟪Theta_t x a, b⟫_ℝ)
    (hmu_deriv : ∀ x ∈ unitIcc, HasDerivAt mu (mu_deriv x) x)
    (hW_cont : ContinuousOn W unitIcc) :
    ∃ (kappa : ℝ → ℝ → E) (C_op : ℝ → ℝ → E →L[ℝ] E),
      ContinuousOn (fun p : ℝ × ℝ ↦ kappa p.1 p.2) triDomain ∧
      ContinuousOn (fun p : ℝ × ℝ ↦ C_op p.1 p.2) triDomain ∧
      (∃ M_kappa ≥ 0, ∀ p ∈ triDomain, ‖kappa p.1 p.2‖ ≤ M_kappa) ∧
      (∃ M_C ≥ 0, ∀ p ∈ triDomain, ‖C_op p.1 p.2‖ ≤ M_C) ∧
      IsTargetCascadeSystem L_op Theta W mu q kappa C_op u (backsteppingBeta k kTilde u v) := by
  obtain ⟨kappa, C_op, hkap_cont, hC_cont, hkap_eq, hC_eq, hM_kap, hM_C⟩ :=
    exists_cascadeKernel_and_cascadeOp (hk_c1.continuousOn.mono hU_sub)
      (hkTilde_c1.continuousOn.mono hU_sub) hW_cont
  exact ⟨kappa, C_op, hkap_cont, hC_cont, hM_kap, hM_C,
    backstepping_transforms_to_target hV hV_sub hU hU_sub h_orig hu_c1 hv_c1 h_kern hk_c1
      hkTilde_c1 hL_sa hL_deriv hTheta_adj hmu_deriv hkap_cont hkap_eq hC_eq⟩

/-! ### 5. Open-Neighborhood $C^1$ Regularity of the Backstepping Transformation -/

section OpenContDiffHelpers

private lemma hasDerivAt_integral_of_continuousOn_deriv_Icc (F F' : ℝ → ℝ → ℝ)
    {x₀ z lo hi δ : ℝ} (hδ : 0 < δ) (h0 : (0 : ℝ) ∈ Icc lo hi) (hz : z ∈ Icc lo hi)
    (hF_cont : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), ContinuousOn (F x) (Icc lo hi))
    (hF'_cont : ContinuousOn F'.uncurry (Icc (x₀ - δ) (x₀ + δ) ×ˢ Icc lo hi))
    (hdiff : ∀ ξ ∈ Icc lo hi, ∀ x ∈ Icc (x₀ - δ) (x₀ + δ),
      HasDerivAt (fun x' ↦ F x' ξ) (F' x ξ) x) :
    HasDerivAt (fun x ↦ ∫ ξ in (0 : ℝ)..z, F x ξ) (∫ ξ in (0 : ℝ)..z, F' x₀ ξ) x₀ := by
  have hx₀ : x₀ ∈ Icc (x₀ - δ) (x₀ + δ) := ⟨by linarith, by linarith⟩
  have hs : Icc (x₀ - δ) (x₀ + δ) ∈ nhds x₀ := Icc_mem_nhds (by linarith) (by linarith)
  have hsub : uIoc 0 z ⊆ Icc lo hi := Set.uIoc_subset_uIcc.trans (uIcc_subset_Icc h0 hz)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).exists_bound_of_continuousOn hF'_cont
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le hs
    (Filter.Eventually.mono hs fun x hx ↦
      ((hF_cont x hx).mono hsub).aestronglyMeasurable measurableSet_uIoc)
    ((hF_cont x₀ hx₀).mono (uIcc_subset_Icc h0 hz)).intervalIntegrable
    ((((hF'_cont.comp (continuousOn_const.prodMk continuousOn_id)
      fun ξ hξ ↦ ⟨hx₀, hξ⟩).mono hsub)).aestronglyMeasurable measurableSet_uIoc)
    (Filter.Eventually.of_forall fun ξ hξ x hx ↦ hM (x, ξ) ⟨hx, hsub hξ⟩)
    intervalIntegrable_const
    (Filter.Eventually.of_forall fun ξ hξ x hx ↦ hdiff ξ (hsub hξ) x hx)).2

private lemma hasDerivAt_integral_right_of_continuousOn_deriv_Icc (F F' : ℝ → ℝ → ℝ)
    {x₀ lo hi δ : ℝ} (hδ : 0 < δ) (h0 : (0 : ℝ) ∈ Icc lo hi) (hx₀ : x₀ ∈ Icc lo hi)
    (hF_cont : ∀ x ∈ Icc (x₀ - δ) (x₀ + δ), ContinuousOn (F x) (Icc lo hi))
    (hF_diag : ContinuousOn F.uncurry (Icc (x₀ - δ) (x₀ + δ) ×ˢ Icc (x₀ - δ) (x₀ + δ)))
    (hF'_cont : ContinuousOn F'.uncurry (Icc (x₀ - δ) (x₀ + δ) ×ˢ Icc lo hi))
    (hdiff : ∀ ξ ∈ Icc lo hi, ∀ x ∈ Icc (x₀ - δ) (x₀ + δ),
      HasDerivAt (fun x' ↦ F x' ξ) (F' x ξ) x) :
    HasDerivAt (fun x ↦ ∫ ξ in (0 : ℝ)..x, F x ξ)
      (F x₀ x₀ + ∫ ξ in (0 : ℝ)..x₀, F' x₀ ξ) x₀ := by
  have h1 := hasDerivAt_integral_of_continuousOn_deriv_Icc F F' hδ h0 hx₀ hF_cont hF'_cont hdiff
  have hnhds_sq : Icc (x₀ - δ) (x₀ + δ) ×ˢ Icc (x₀ - δ) (x₀ + δ) ∈ nhds (x₀, x₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (Icc_mem_nhds (by linarith) (by linarith))
      (Icc_mem_nhds (by linarith) (by linarith))
  have h2 : HasDerivAt (fun x ↦ ∫ ξ in x₀..x, F x ξ) (F x₀ x₀) x₀ := by
    rw [hasDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨η, hηpos, hη⟩ := Metric.continuousAt_iff.1 (hF_diag.continuousAt hnhds_sq) c hc
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ)
      (lt_min (half_pos hδ) (half_pos hηpos))] with h hh
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hh
    have hconst : h • F x₀ x₀ = ∫ ξ in x₀..(x₀ + h), F x₀ x₀ := by
      rw [intervalIntegral.integral_const, add_sub_cancel_left]
    rw [integral_same, sub_zero, hconst]
    have hhr : |h| < δ / 2 := hh.trans_le (min_le_left _ _)
    have hx_mem : x₀ + h ∈ Icc (x₀ - δ) (x₀ + δ) :=
      ⟨by linarith [neg_abs_le h], by linarith [le_abs_self h]⟩
    have hint_diag : IntervalIntegrable (F (x₀ + h)) volume x₀ (x₀ + h) :=
      (hF_diag.comp (s := uIcc x₀ (x₀ + h))
        (continuousOn_const.prodMk continuousOn_id)
        fun ξ hξ ↦ ⟨hx_mem, by
          dsimp only [id_eq]
          rcases mem_uIcc.1 hξ with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
          · exact ⟨by linarith, by linarith [le_abs_self h]⟩
          · exact ⟨by linarith [neg_abs_le h], by linarith⟩⟩).intervalIntegrable
    rw [← intervalIntegral.integral_sub hint_diag intervalIntegrable_const]
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := c) fun ξ hξ ↦ ?_).trans ?_
    · have hξ_dist : |ξ - x₀| ≤ |h| := by
        rcases mem_uIcc.1 (Set.uIoc_subset_uIcc hξ) with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
        · rw [abs_of_nonneg (sub_nonneg.2 hlo)]; linarith [le_abs_self h]
        · rw [abs_of_nonpos (sub_nonpos.2 hhi)]; linarith [neg_abs_le h]
      have hηh : |h| < η / 2 := hh.trans_le (min_le_right _ _)
      have hp_dist : dist (x₀ + h, ξ) (x₀, x₀) < η := by
        rw [Prod.dist_eq, Real.dist_eq, add_sub_cancel_left, Real.dist_eq]
        exact max_lt (by linarith) (lt_of_le_of_lt hξ_dist (by linarith))
      have hlt := hη hp_dist
      rw [Real.dist_eq] at hlt
      exact hlt.le
    · rw [add_sub_cancel_left, Real.norm_eq_abs]
  have heq : (fun x ↦ ∫ ξ in (0 : ℝ)..x, F x ξ) =ᶠ[nhds x₀]
      fun x ↦ (∫ ξ in (0 : ℝ)..x₀, F x ξ) + (∫ ξ in x₀..x, F x ξ) := by
    refine Filter.Eventually.mono (Ioo_mem_nhds (a := x₀ - δ) (b := x₀ + δ)
      (by linarith) (by linarith)) fun x hx ↦ ?_
    have hx_mem : x ∈ Icc (x₀ - δ) (x₀ + δ) := ⟨hx.1.le, hx.2.le⟩
    exact (intervalIntegral.integral_add_adjacent_intervals
      (((hF_cont x hx_mem).mono (uIcc_subset_Icc h0 hx₀)).intervalIntegrable)
      ((hF_diag.comp (s := uIcc x₀ x) (continuousOn_const.prodMk continuousOn_id)
        fun ξ hξ ↦ ⟨hx_mem, by
          dsimp only [id_eq]
          rcases mem_uIcc.1 hξ with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
          · exact ⟨by linarith, hhi.trans hx.2.le⟩
          · exact ⟨hx.1.le.trans hlo, by linarith⟩⟩).intervalIntegrable)).symm
  rw [add_comm (F x₀ x₀)]
  exact (h1.add h2).congr_of_eventuallyEq heq

private lemma contDiffOn_one_of_continuousOn_partialDeriv
    {B : Set (ℝ × ℝ)} (hB : IsOpen B) {G Gt Gx : ℝ × ℝ → ℝ}
    (hGt_cont : ContinuousOn Gt B) (hGx_cont : ContinuousOn Gx B)
    (hGt_deriv : ∀ p ∈ B, HasDerivAt (fun τ ↦ G (τ, p.2)) (Gt p) p.1)
    (hGx_deriv : ∀ p ∈ B, HasDerivAt (fun y ↦ G (p.1, y)) (Gx p) p.2) :
    ContDiffOn ℝ 1 G B := by
  let L : ℝ × ℝ → (ℝ × ℝ) →L[ℝ] ℝ := fun p ↦
    Gt p • ContinuousLinearMap.fst ℝ ℝ ℝ + Gx p • ContinuousLinearMap.snd ℝ ℝ ℝ
  have hL_cont : ContinuousOn L B :=
    (hGt_cont.smul continuousOn_const).add (hGx_cont.smul continuousOn_const)
  have hL_deriv : ∀ p ∈ B, HasFDerivWithinAt G (L p) B p := by
    intro p₀ hp₀
    refine HasFDerivAt.hasFDerivWithinAt ?_
    rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
    intro c hc
    obtain ⟨r₀, hr₀, hball₀⟩ := Metric.isOpen_iff.1 hB p₀ hp₀
    obtain ⟨r₁, hr₁, hball₁⟩ := Metric.continuousAt_iff.1
      (hGt_cont.continuousAt (hB.mem_nhds hp₀)) (c / 2) (half_pos hc)
    obtain ⟨r₂, hr₂, hball₂⟩ := Metric.continuousAt_iff.1
      (hGx_cont.continuousAt (hB.mem_nhds hp₀)) (c / 2) (half_pos hc)
    let r : ℝ := min r₀ (min r₁ r₂)
    have hr : 0 < r := lt_min hr₀ (lt_min hr₁ hr₂)
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ × ℝ) hr] with h hh
    rw [Metric.mem_ball, dist_zero_right, Prod.norm_def, max_lt_iff] at hh
    have hp_mem₁ : ∀ τ ∈ uIcc p₀.1 (p₀.1 + h.1), (τ, p₀.2 + h.2) ∈ B := fun τ hτ ↦
      hball₀ (Metric.mem_ball.2 <| by
        rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, add_sub_cancel_left]
        have hτ_le : |τ - p₀.1| ≤ |h.1| := by
          rcases mem_uIcc.1 hτ with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
          · rw [abs_of_nonneg (sub_nonneg.2 hlo)]; linarith [le_abs_self h.1]
          · rw [abs_of_nonpos (sub_nonpos.2 hhi)]; linarith [neg_abs_le h.1]
        exact ⟨lt_of_le_of_lt hτ_le (hh.1.trans_le (min_le_left _ _)),
          hh.2.trans_le (min_le_left _ _)⟩)
    have hp_mem₂ : ∀ y ∈ uIcc p₀.2 (p₀.2 + h.2), (p₀.1, y) ∈ B := fun y hy ↦
      hball₀ (Metric.mem_ball.2 <| by
        rw [Prod.dist_eq, dist_self, Real.dist_eq, max_lt_iff]
        have hy_le : |y - p₀.2| ≤ |h.2| := by
          rcases mem_uIcc.1 hy with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
          · rw [abs_of_nonneg (sub_nonneg.2 hlo)]; linarith [le_abs_self h.2]
          · rw [abs_of_nonpos (sub_nonpos.2 hhi)]; linarith [neg_abs_le h.2]
        exact ⟨hr₀, lt_of_le_of_lt hy_le (hh.2.trans_le (min_le_left _ _))⟩)
    let φ₁ : ℝ → ℝ := fun τ ↦ G (τ, p₀.2 + h.2) - τ * Gt p₀
    have hφ₁_deriv : ∀ τ ∈ uIcc p₀.1 (p₀.1 + h.1),
        HasDerivWithinAt φ₁ (Gt (τ, p₀.2 + h.2) - Gt p₀) (uIcc p₀.1 (p₀.1 + h.1)) τ :=
      fun τ hτ ↦ ((hGt_deriv (τ, p₀.2 + h.2) (hp_mem₁ τ hτ)).sub
        (by simpa using (hasDerivAt_id τ).mul_const (Gt p₀))).hasDerivWithinAt
    have hφ₁_bound : ∀ τ ∈ uIcc p₀.1 (p₀.1 + h.1), ‖Gt (τ, p₀.2 + h.2) - Gt p₀‖ ≤ c / 2 :=
      fun τ hτ ↦ by
        have hdist : dist (τ, p₀.2 + h.2) p₀ < r₁ := by
          rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff, add_sub_cancel_left]
          have hτ_le : |τ - p₀.1| ≤ |h.1| := by
            rcases mem_uIcc.1 hτ with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
            · rw [abs_of_nonneg (sub_nonneg.2 hlo)]; linarith [le_abs_self h.1]
            · rw [abs_of_nonpos (sub_nonpos.2 hhi)]; linarith [neg_abs_le h.1]
          exact ⟨lt_of_le_of_lt hτ_le
              (hh.1.trans_le ((min_le_right _ _).trans (min_le_left _ _))),
            hh.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
        have hlt := hball₁ hdist
        rw [Real.dist_eq] at hlt
        exact hlt.le
    have hmvt₁ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ₁_deriv hφ₁_bound
      (convex_uIcc p₀.1 (p₀.1 + h.1)) left_mem_uIcc right_mem_uIcc
    let φ₂ : ℝ → ℝ := fun y ↦ G (p₀.1, y) - y * Gx p₀
    have hφ₂_deriv : ∀ y ∈ uIcc p₀.2 (p₀.2 + h.2),
        HasDerivWithinAt φ₂ (Gx (p₀.1, y) - Gx p₀) (uIcc p₀.2 (p₀.2 + h.2)) y :=
      fun y hy ↦ ((hGx_deriv (p₀.1, y) (hp_mem₂ y hy)).sub
        (by simpa using (hasDerivAt_id y).mul_const (Gx p₀))).hasDerivWithinAt
    have hφ₂_bound : ∀ y ∈ uIcc p₀.2 (p₀.2 + h.2), ‖Gx (p₀.1, y) - Gx p₀‖ ≤ c / 2 :=
      fun y hy ↦ by
        have hdist : dist (p₀.1, y) p₀ < r₂ := by
          rw [Prod.dist_eq, dist_self, Real.dist_eq, max_lt_iff]
          have hy_le : |y - p₀.2| ≤ |h.2| := by
            rcases mem_uIcc.1 hy with ⟨hlo, hhi⟩ | ⟨hlo, hhi⟩
            · rw [abs_of_nonneg (sub_nonneg.2 hlo)]; linarith [le_abs_self h.2]
            · rw [abs_of_nonpos (sub_nonpos.2 hhi)]; linarith [neg_abs_le h.2]
          exact ⟨hr₂, lt_of_le_of_lt hy_le
            (hh.2.trans_le ((min_le_right _ _).trans (min_le_right _ _)))⟩
        have hlt := hball₂ hdist
        rw [Real.dist_eq] at hlt
        exact hlt.le
    have hmvt₂ := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le hφ₂_deriv hφ₂_bound
      (convex_uIcc p₀.2 (p₀.2 + h.2)) left_mem_uIcc right_mem_uIcc
    rw [add_sub_cancel_left] at hmvt₁ hmvt₂
    have hL_eq : G (p₀ + h) - G p₀ - L p₀ h =
        (φ₁ (p₀.1 + h.1) - φ₁ p₀.1) + (φ₂ (p₀.2 + h.2) - φ₂ p₀.2) := by
      dsimp [φ₁, φ₂, L]
      simp only [add_apply, smul_apply, ContinuousLinearMap.coe_fst',
        ContinuousLinearMap.coe_snd', smul_eq_mul]
      change G (p₀.1 + h.1, p₀.2 + h.2) - G (p₀.1, p₀.2) - (Gt p₀ * h.1 + Gx p₀ * h.2) = _
      ring
    rw [hL_eq]
    calc ‖(φ₁ (p₀.1 + h.1) - φ₁ p₀.1) + (φ₂ (p₀.2 + h.2) - φ₂ p₀.2)‖
        ≤ ‖φ₁ (p₀.1 + h.1) - φ₁ p₀.1‖ + ‖φ₂ (p₀.2 + h.2) - φ₂ p₀.2‖ := norm_add_le _ _
      _ ≤ (c / 2) * ‖h.1‖ + (c / 2) * ‖h.2‖ := add_le_add hmvt₁ hmvt₂
      _ ≤ (c / 2) * ‖h‖ + (c / 2) * ‖h‖ := add_le_add
          (mul_le_mul_of_nonneg_left (norm_fst_le h) (half_pos hc).le)
          (mul_le_mul_of_nonneg_left (norm_snd_le h) (half_pos hc).le)
      _ = c * ‖h‖ := by ring
  refine (contDiffOn_succ_iff_hasFDerivWithinAt_of_uniqueDiffOn hB.uniqueDiffOn).2
    ⟨fun h0 ↦ absurd h0 (by simp), L, contDiffOn_zero.2 hL_cont, hL_deriv⟩

private lemma exists_extension_box3 {a b c d e f : ℝ} (hab : a ≤ b) (hcd : c ≤ d) (hef : e ≤ f)
    {φ : ℝ → ℝ → ℝ → ℝ}
    (hφ : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ φ q.1.1 q.1.2 q.2)
      ((Icc a b ×ˢ Icc c d) ×ˢ Icc e f)) :
    ∃ ψ : (ℝ × ℝ) → ℝ → ℝ, Continuous (Function.uncurry ψ) ∧
      ∀ t ∈ Icc a b, ∀ x ∈ Icc c d, ∀ ξ ∈ Icc e f, ψ (t, x) ξ = φ t x ξ := by
  let pt := Set.projIcc a b hab
  let px := Set.projIcc c d hcd
  let pξ := Set.projIcc e f hef
  refine ⟨fun p ξ ↦ φ (pt p.1) (px p.2) (pξ ξ), ?_, fun t ht x hx ξ hξ ↦ ?_⟩
  · have hmap : Continuous (fun q : (ℝ × ℝ) × ℝ ↦ (((pt q.1.1 : ℝ), (px q.1.2 : ℝ)),
        (pξ q.2 : ℝ))) :=
      ((continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst.fst)).prodMk
        (continuous_subtype_val.comp (continuous_projIcc.comp continuous_fst.snd))).prodMk
        (continuous_subtype_val.comp (continuous_projIcc.comp continuous_snd))
    exact hφ.comp_continuous hmap fun q ↦ ⟨⟨(pt q.1.1).2, (px q.1.2).2⟩, (pξ q.2).2⟩
  · simp [pt, px, pξ, Set.projIcc_of_mem hab ht, Set.projIcc_of_mem hcd hx,
      Set.projIcc_of_mem hef hξ]

private lemma exists_box_subset_open_of_Icc {V : Set (ℝ × ℝ)} (hV : IsOpen V)
    {t₀ x₀ : ℝ} (hx₀ : 0 ≤ x₀) (hsub : ∀ ξ ∈ Icc 0 x₀, (t₀, ξ) ∈ V) :
    ∃ r > 0, Icc (t₀ - r) (t₀ + r) ×ˢ Icc (-r) (x₀ + r) ⊆ V := by
  have hmem : {t₀} ×ˢ Icc 0 x₀ ⊆ V := by rintro ⟨τ, ξ⟩ ⟨rfl, hξ⟩; exact hsub ξ hξ
  obtain ⟨ε, hε, hthick⟩ := (isCompact_singleton.prod isCompact_Icc).exists_cthickening_subset_open
    hV hmem
  refine ⟨ε / 2, half_pos hε, fun ⟨t, ξ⟩ ⟨ht, hξ⟩ ↦ hthick ?_⟩
  let ξ' : ℝ := max 0 (min x₀ ξ)
  have hξ' : ξ' ∈ Icc 0 x₀ := ⟨le_max_left _ _, max_le hx₀ (min_le_left _ _)⟩
  refine Metric.mem_cthickening_of_dist_le (t, ξ) (t₀, ξ') ε ({t₀} ×ˢ Icc 0 x₀) ⟨rfl, hξ'⟩ ?_
  rw [Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  refine max_le (abs_le.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩) ?_
  rw [abs_le]
  rcases le_total ξ 0 with hle0 | hge0
  · have hm : ξ' = 0 := by dsimp [ξ']; rw [min_eq_right (hle0.trans hx₀), max_eq_left hle0]
    rw [hm, sub_zero]; exact ⟨by linarith [hξ.1], by linarith⟩
  · rcases le_total ξ x₀ with hlex | hgex
    · have hm : ξ' = ξ := by dsimp [ξ']; rw [min_eq_right hlex, max_eq_right hge0]
      rw [hm, sub_self]; exact ⟨by linarith, by linarith⟩
    · have hm : ξ' = x₀ := by dsimp [ξ']; rw [min_eq_left hgex, max_eq_right hx₀]
      rw [hm]; exact ⟨by linarith, by linarith [hξ.2]⟩

private lemma local_contDiffOn_backsteppingBeta
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℝ → ℝ → E} {kTilde : ℝ → ℝ → ℝ} {u : ℝ → ℝ → E} {v : ℝ → ℝ → ℝ}
    {V U : Set (ℝ × ℝ)}
    (hV : IsOpen V) (hV_sub : Ici (0 : ℝ) ×ˢ unitIcc ⊆ V)
    (hU : IsOpen U) (hU_sub : triDomain ⊆ U)
    (hu_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ u p.1 p.2) V)
    (hv_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ v p.1 p.2) V)
    (hk_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ k p.1 p.2) U)
    (hkTilde_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ kTilde p.1 p.2) U)
    {t₀ x₀ : ℝ} (ht₀ : 0 ≤ t₀) (hx₀ : x₀ ∈ unitIcc) :
    ∃ B : Set (ℝ × ℝ), IsOpen B ∧ (t₀, x₀) ∈ B ∧ B ⊆ V ∧
      ContDiffOn ℝ 1 (Function.uncurry (backsteppingBeta k kTilde u v)) B := by
  obtain ⟨r₁, hr₁, hboxV⟩ := exists_box_subset_open_of_Icc hV hx₀.1 fun ξ hξ ↦
    hV_sub ⟨ht₀, mem_unitIcc_iff.2 ⟨hξ.1, hξ.2.trans hx₀.2⟩⟩
  obtain ⟨r₂, hr₂, hboxU⟩ := exists_box_subset_open_of_Icc hU hx₀.1 fun ξ hξ ↦
    hU_sub (mem_triDomain_iff.2 ⟨hξ.1, hξ.2, hx₀.2⟩)
  set r : ℝ := min r₁ r₂
  have hr : 0 < r := lt_min hr₁ hr₂
  let I_t : Set ℝ := Icc (t₀ - r) (t₀ + r)
  let I_x : Set ℝ := Icc (x₀ - r) (x₀ + r)
  let I_ξ : Set ℝ := Icc (-r) (x₀ + r)
  have hIt_le : t₀ - r ≤ t₀ + r := by linarith
  have hIx_le : x₀ - r ≤ x₀ + r := by linarith
  have hIξ_le : -r ≤ x₀ + r := by linarith [hx₀.1]
  have h0_Iξ : (0 : ℝ) ∈ I_ξ := ⟨by linarith, by linarith [hx₀.1]⟩
  have hIx_Iξ : I_x ⊆ I_ξ := fun x hx ↦ ⟨by linarith [hx.1, hx₀.1], hx.2⟩
  have hV_sub_box : I_t ×ˢ I_ξ ⊆ V := fun ⟨t, ξ⟩ ⟨ht, hξ⟩ ↦ hboxV
    ⟨⟨by linarith [ht.1, min_le_left r₁ r₂], by linarith [ht.2, min_le_left r₁ r₂]⟩,
      ⟨by linarith [hξ.1, min_le_left r₁ r₂], by linarith [hξ.2, min_le_left r₁ r₂]⟩⟩
  have hU_sub_box : I_x ×ˢ I_ξ ⊆ U := fun ⟨x, ξ⟩ ⟨hx, hξ⟩ ↦ hboxU
    ⟨⟨by linarith [hx.1, min_le_right r₁ r₂], by linarith [hx.2, min_le_right r₁ r₂]⟩,
      ⟨by linarith [hξ.1, min_le_right r₁ r₂], by linarith [hξ.2, min_le_right r₁ r₂]⟩⟩
  let B : Set (ℝ × ℝ) := Ioo (t₀ - r) (t₀ + r) ×ˢ Ioo (x₀ - r) (x₀ + r)
  have hB_open : IsOpen B := isOpen_Ioo.prod isOpen_Ioo
  have hp₀_B : (t₀, x₀) ∈ B := ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  have hB_sub_Ix : B ⊆ I_t ×ˢ I_x := fun p hp ↦ ⟨⟨hp.1.1.le, hp.1.2.le⟩, ⟨hp.2.1.le, hp.2.2.le⟩⟩
  have hB_sub_V : B ⊆ V := fun p hp ↦ hV_sub_box ⟨(hB_sub_Ix hp).1, hIx_Iξ (hB_sub_Ix hp).2⟩
  let utFn : ℝ → ℝ → E := fun τ ξ ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ u p.1 p.2) (τ, ξ) (1, 0)
  let vtFn : ℝ → ℝ → ℝ := fun τ ξ ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ v p.1 p.2) (τ, ξ) (1, 0)
  let kxFn : ℝ → ℝ → E := fun x' ξ ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ k p.1 p.2) (x', ξ) (1, 0)
  let kTxFn : ℝ → ℝ → ℝ := fun x' ξ ↦ fderiv ℝ (fun p : ℝ × ℝ ↦ kTilde p.1 p.2) (x', ξ) (1, 0)
  let F : ℝ → ℝ → ℝ → ℝ := fun t x ξ ↦ ⟪k x ξ, u t ξ⟫_ℝ + kTilde x ξ * v t ξ
  let Ft : ℝ → ℝ → ℝ → ℝ := fun t x ξ ↦ ⟪k x ξ, utFn t ξ⟫_ℝ + kTilde x ξ * vtFn t ξ
  let Fx : ℝ → ℝ → ℝ → ℝ := fun t x ξ ↦ ⟪kxFn x ξ, u t ξ⟫_ℝ + kTxFn x ξ * v t ξ
  let G : ℝ × ℝ → ℝ := fun p ↦ ∫ ξ in (0 : ℝ)..p.2, F p.1 p.2 ξ
  let Gt : ℝ × ℝ → ℝ := fun p ↦ ∫ ξ in (0 : ℝ)..p.2, Ft p.1 p.2 ξ
  let Gx : ℝ × ℝ → ℝ := fun p ↦ F p.1 p.2 p.2 + ∫ ξ in (0 : ℝ)..p.2, Fx p.1 p.2 ξ
  let K3 : Set ((ℝ × ℝ) × ℝ) := (I_t ×ˢ I_x) ×ˢ I_ξ
  have hk_box : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ k q.1.2 q.2) K3 :=
    hk_c1.continuousOn.comp
      (continuous_snd.comp continuous_fst |>.prodMk continuous_snd).continuousOn
      fun q hq ↦ hU_sub_box ⟨hq.1.2, hq.2⟩
  have hkT_box : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ kTilde q.1.2 q.2) K3 :=
    hkTilde_c1.continuousOn.comp
      (continuous_snd.comp continuous_fst |>.prodMk continuous_snd).continuousOn
      fun q hq ↦ hU_sub_box ⟨hq.1.2, hq.2⟩
  have hu_box : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ u q.1.1 q.2) K3 :=
    hu_c1.continuousOn.comp
      (continuous_fst.comp continuous_fst |>.prodMk continuous_snd).continuousOn
      fun q hq ↦ hV_sub_box ⟨hq.1.1, hq.2⟩
  have hv_box : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ v q.1.1 q.2) K3 :=
    hv_c1.continuousOn.comp
      (continuous_fst.comp continuous_fst |>.prodMk continuous_snd).continuousOn
      fun q hq ↦ hV_sub_box ⟨hq.1.1, hq.2⟩
  have hut_box : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ utFn q.1.1 q.2) K3 :=
    ((contDiffOn_continuousOn_fderiv_of_isOpen hV hu_c1).clm_apply continuousOn_const).comp
      (continuous_fst.comp continuous_fst |>.prodMk continuous_snd).continuousOn
      fun q hq ↦ hV_sub_box ⟨hq.1.1, hq.2⟩
  have hvt_box : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ vtFn q.1.1 q.2) K3 :=
    ((contDiffOn_continuousOn_fderiv_of_isOpen hV hv_c1).clm_apply continuousOn_const).comp
      (continuous_fst.comp continuous_fst |>.prodMk continuous_snd).continuousOn
      fun q hq ↦ hV_sub_box ⟨hq.1.1, hq.2⟩
  have hkx_box : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ kxFn q.1.2 q.2) K3 :=
    ((contDiffOn_continuousOn_fderiv_of_isOpen hU hk_c1).clm_apply continuousOn_const).comp
      (continuous_snd.comp continuous_fst |>.prodMk continuous_snd).continuousOn
      fun q hq ↦ hU_sub_box ⟨hq.1.2, hq.2⟩
  have hkTx_box : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ kTxFn q.1.2 q.2) K3 :=
    ((contDiffOn_continuousOn_fderiv_of_isOpen hU hkTilde_c1).clm_apply continuousOn_const).comp
      (continuous_snd.comp continuous_fst |>.prodMk continuous_snd).continuousOn
      fun q hq ↦ hU_sub_box ⟨hq.1.2, hq.2⟩
  have hF_box : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ F q.1.1 q.1.2 q.2) K3 :=
    (hk_box.inner hu_box).add (hkT_box.mul hv_box)
  have hFt_box : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ Ft q.1.1 q.1.2 q.2) K3 :=
    (hk_box.inner hut_box).add (hkT_box.mul hvt_box)
  have hFx_box : ContinuousOn (fun q : (ℝ × ℝ) × ℝ ↦ Fx q.1.1 q.1.2 q.2) K3 :=
    (hkx_box.inner hu_box).add (hkTx_box.mul hv_box)
  obtain ⟨Ft_ext, hFt_ext_c, hFt_ext_eq⟩ := exists_extension_box3 hIt_le hIx_le hIξ_le hFt_box
  obtain ⟨Fx_ext, hFx_ext_c, hFx_ext_eq⟩ := exists_extension_box3 hIt_le hIx_le hIξ_le hFx_box
  have hGt_cont : ContinuousOn Gt B := by
    have hc : Continuous (fun p : ℝ × ℝ ↦ ∫ ξ in (0 : ℝ)..p.2, Ft_ext p ξ) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hFt_ext_c continuous_snd
    refine hc.continuousOn.congr fun p hp ↦ intervalIntegral.integral_congr fun ξ hξ ↦ ?_
    have hx_Iξ := hIx_Iξ (hB_sub_Ix hp).2
    exact (hFt_ext_eq p.1 (hB_sub_Ix hp).1 p.2 (hB_sub_Ix hp).2 ξ
      (uIcc_subset_Icc h0_Iξ hx_Iξ hξ)).symm
  have hGx_cont : ContinuousOn Gx B := by
    have hF_diag : ContinuousOn (fun p : ℝ × ℝ ↦ F p.1 p.2 p.2) B :=
      hF_box.comp (continuous_id.prodMk continuous_snd).continuousOn
        fun p hp ↦ ⟨hB_sub_Ix hp, hIx_Iξ (hB_sub_Ix hp).2⟩
    have hc : Continuous (fun p : ℝ × ℝ ↦ ∫ ξ in (0 : ℝ)..p.2, Fx_ext p ξ) :=
      intervalIntegral.continuous_parametric_intervalIntegral_of_continuous hFx_ext_c continuous_snd
    refine hF_diag.add (hc.continuousOn.congr fun p hp ↦
      intervalIntegral.integral_congr fun ξ hξ ↦ ?_)
    have hx_Iξ := hIx_Iξ (hB_sub_Ix hp).2
    exact (hFx_ext_eq p.1 (hB_sub_Ix hp).1 p.2 (hB_sub_Ix hp).2 ξ
      (uIcc_subset_Icc h0_Iξ hx_Iξ hξ)).symm
  have hGt_deriv : ∀ p ∈ B, HasDerivAt (fun τ ↦ G (τ, p.2)) (Gt p) p.1 := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    set δ : ℝ := min (t - (t₀ - r)) ((t₀ + r) - t) / 2
    have hm_nn : 0 ≤ min (t - (t₀ - r)) ((t₀ + r) - t) :=
      le_min (sub_pos.2 ht.1).le (sub_pos.2 ht.2).le
    have hδ : 0 < δ := half_pos (lt_min (sub_pos.2 ht.1) (sub_pos.2 ht.2))
    have hδ1 : δ ≤ t - (t₀ - r) := (half_le_self hm_nn).trans (min_le_left _ _)
    have hδ2 : δ ≤ (t₀ + r) - t := (half_le_self hm_nn).trans (min_le_right _ _)
    have hIcc_It : Icc (t - δ) (t + δ) ⊆ I_t := fun τ hτ ↦
      ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
    have hx_Ix : x ∈ I_x := ⟨hx.1.le, hx.2.le⟩
    refine hasDerivAt_integral_of_continuousOn_deriv_Icc (fun τ ξ ↦ F τ x ξ)
      (fun τ ξ ↦ Ft τ x ξ) hδ h0_Iξ (hIx_Iξ hx_Ix)
      (fun τ hτ ↦ hF_box.comp ((continuousOn_const (c := (τ, x))).prodMk continuousOn_id)
        fun ξ hξ ↦ ⟨⟨hIcc_It hτ, hx_Ix⟩, hξ⟩)
      (hFt_box.comp
        ((continuous_fst.prodMk (continuous_const (y := x))).prodMk continuous_snd).continuousOn
        fun q hq ↦ ⟨⟨hIcc_It hq.1, hx_Ix⟩, hq.2⟩)
      fun ξ hξ τ hτ ↦ ?_
    have hV_mem : (τ, ξ) ∈ V := hV_sub_box ⟨hIcc_It hτ, hξ⟩
    have hi := (hasDerivAt_const τ (k x ξ)).inner ℝ (hasDerivAt_fst_of_isOpen hV hu_c1 hV_mem)
    simp only [inner_zero_left, add_zero] at hi
    exact hi.add ((hasDerivAt_fst_of_isOpen hV hv_c1 hV_mem).const_mul (kTilde x ξ))
  have hGx_deriv : ∀ p ∈ B, HasDerivAt (fun y ↦ G (p.1, y)) (Gx p) p.2 := by
    rintro ⟨t, x⟩ ⟨ht, hx⟩
    set δ : ℝ := min (x - (x₀ - r)) ((x₀ + r) - x) / 2
    have hm_nn : 0 ≤ min (x - (x₀ - r)) ((x₀ + r) - x) :=
      le_min (sub_pos.2 hx.1).le (sub_pos.2 hx.2).le
    have hδ : 0 < δ := half_pos (lt_min (sub_pos.2 hx.1) (sub_pos.2 hx.2))
    have hδ1 : δ ≤ x - (x₀ - r) := (half_le_self hm_nn).trans (min_le_left _ _)
    have hδ2 : δ ≤ (x₀ + r) - x := (half_le_self hm_nn).trans (min_le_right _ _)
    have hIcc_Ix : Icc (x - δ) (x + δ) ⊆ I_x := fun y hy ↦
      ⟨by linarith [hy.1], by linarith [hy.2]⟩
    have ht_It : t ∈ I_t := ⟨ht.1.le, ht.2.le⟩
    refine hasDerivAt_integral_right_of_continuousOn_deriv_Icc (fun y ξ ↦ F t y ξ)
      (fun y ξ ↦ Fx t y ξ) hδ h0_Iξ (hIx_Iξ ⟨hx.1.le, hx.2.le⟩)
      (fun y hy ↦ hF_box.comp ((continuousOn_const (c := (t, y))).prodMk continuousOn_id)
        fun ξ hξ ↦ ⟨⟨ht_It, hIcc_Ix hy⟩, hξ⟩)
      (hF_box.comp
        (((continuous_const (y := t)).prodMk continuous_fst).prodMk continuous_snd).continuousOn
        fun q hq ↦ ⟨⟨ht_It, hIcc_Ix hq.1⟩, hIx_Iξ (hIcc_Ix hq.2)⟩)
      (hFx_box.comp
        (((continuous_const (y := t)).prodMk continuous_fst).prodMk continuous_snd).continuousOn
        fun q hq ↦ ⟨⟨ht_It, hIcc_Ix hq.1⟩, hq.2⟩)
      fun ξ hξ y hy ↦ ?_
    have hU_mem : (y, ξ) ∈ U := hU_sub_box ⟨hIcc_Ix hy, hξ⟩
    have hi := (hasDerivAt_fst_of_isOpen hU hk_c1 hU_mem).inner ℝ (hasDerivAt_const y (u t ξ))
    simp only [inner_zero_right, zero_add] at hi
    exact hi.add ((hasDerivAt_fst_of_isOpen hU hkTilde_c1 hU_mem).mul_const (v t ξ))
  have hG_cd : ContDiffOn ℝ 1 G B :=
    contDiffOn_one_of_continuousOn_partialDeriv hB_open hGt_cont hGx_cont hGt_deriv hGx_deriv
  have hbeta_eq : Function.uncurry (backsteppingBeta k kTilde u v) =
      (fun p : ℝ × ℝ ↦ v p.1 p.2) - G := by
    ext ⟨t, x⟩; simp [backsteppingBeta_apply, G, F]
  refine ⟨B, hB_open, hp₀_B, hB_sub_V, ?_⟩
  rw [hbeta_eq]
  exact (hv_c1.mono hB_sub_V).sub hG_cd

end OpenContDiffHelpers

/-- Open-neighborhood $C^1$ regularity of `backsteppingBeta`: if $(u, v)$ is $C^1$ on an open
neighborhood $V \supseteq [0, \infty) \times [0, 1]$ and $(k, \tilde{k})$ is $C^1$ on an open
neighborhood $U \supseteq \mathcal{T}$, then $\beta = \text{backsteppingBeta}(k, \tilde{k}, u, v)$
is $C^1$ on an open set $V_{\mathrm{dom}}$ satisfying $[0, \infty) \times [0, 1] \subseteq
V_{\mathrm{dom}} \subseteq V$. -/
theorem exists_open_contDiffOn_backsteppingBeta
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {k : ℝ → ℝ → E} {kTilde : ℝ → ℝ → ℝ} {u : ℝ → ℝ → E} {v : ℝ → ℝ → ℝ}
    {V U : Set (ℝ × ℝ)}
    (hV : IsOpen V) (hV_sub : Ici (0 : ℝ) ×ˢ unitIcc ⊆ V)
    (hU : IsOpen U) (hU_sub : triDomain ⊆ U)
    (hu_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ u p.1 p.2) V)
    (hv_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ v p.1 p.2) V)
    (hk_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ k p.1 p.2) U)
    (hkTilde_c1 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ kTilde p.1 p.2) U) :
    ∃ V_dom : Set (ℝ × ℝ), IsOpen V_dom ∧ Ici (0 : ℝ) ×ˢ unitIcc ⊆ V_dom ∧ V_dom ⊆ V ∧
      ContDiffOn ℝ 1 (Function.uncurry (backsteppingBeta k kTilde u v)) V_dom := by
  have hlocal : ∀ p₀ : ↥(Ici (0 : ℝ) ×ˢ unitIcc), ∃ B : Set (ℝ × ℝ),
      IsOpen B ∧ p₀.1 ∈ B ∧ B ⊆ V ∧
        ContDiffOn ℝ 1 (Function.uncurry (backsteppingBeta k kTilde u v)) B :=
    fun p₀ ↦ local_contDiffOn_backsteppingBeta hV hV_sub hU hU_sub hu_c1 hv_c1 hk_c1 hkTilde_c1
      p₀.2.1 p₀.2.2
  choose B hB_open hmem hB_sub hB_cd using hlocal
  refine ⟨⋃ p : ↥(Ici (0 : ℝ) ×ˢ unitIcc), B p, isOpen_iUnion hB_open, ?_, iUnion_subset hB_sub,
    (contDiffOn_iUnion_iff_of_isOpen hB_open).2 hB_cd⟩
  intro p hp
  exact mem_iUnion.2 ⟨⟨p, hp⟩, hmem ⟨p, hp⟩⟩

end Papers.arxiv_2307_13195
