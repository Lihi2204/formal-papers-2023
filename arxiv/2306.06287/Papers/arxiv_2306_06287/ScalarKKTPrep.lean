module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guosheng Fu, Stanley Osher, Will Pazner,
   Wuchen Li, "Generalized optimal transport and mean field control problems for
   reaction-diffusion systems with high-order finite element computation", arXiv:2306.06287,
   https://arxiv.org/abs/2306.06287v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06287.ScalarMFC

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Scalar MFC KKT Calculus, Integration by Parts, and Lagrangian Definitions (§2.2)

Shared space-time calculus, bump-function vanishing, Gauss–Green integration-by-parts, and
scalar KKT Lagrangian / `(SBPI)` / critical-point definitions for `arXiv:2306.06287v1`,
under standard Lean axioms.

## Source correspondence

* `arXiv:2306.06287v1`, Section 2.2 (`smfcKKT`, `(SBPI)`) and Appendix
  (`Proof of Proposition smfcKKT`).
* Main declarations: `eq_zero_of_integral_contDiff_tsupport_space`,
  `eq_zero_of_integral_contDiff_tsupport_time_space`, `scalarKKTLagrangian`,
  `scalarKKTLagrangian_ibp`, `IsScalarMFCSBPI`, and `IsScalarKKTCriticalPoint`.
-/

public section

noncomputable section

namespace Papers.arxiv_2306_06287

open Filter MeasureTheory Metric Set TopologicalSpace
open scoped ContDiff ENNReal Gradient InnerProductSpace RealInnerProductSpace Topology

/-! ### Space-Time Calculus, Integral, and Bump-Function Identities -/

theorem isFiniteMeasure_restrict_bdd {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩ : Bornology.IsBounded Ω) : IsFiniteMeasure (volume.restrict Ω) :=
  ⟨by rw [Measure.restrict_apply_univ]
      exact (measure_mono subset_closure).trans_lt hΩ.isCompact_closure.measure_lt_top⟩

theorem continuousOn_slice_kkt {E F : Type*} [TopologicalSpace E] [TopologicalSpace F]
    {a b : ℝ} {S : Set E} {H : ℝ → E → F}
    (hH : ContinuousOn (Function.uncurry H) (Icc a b ×ˢ S)) {t : ℝ} (ht : t ∈ Icc a b) :
    ContinuousOn (H t) S :=
  hH.comp (continuousOn_const.prodMk continuousOn_id) fun _ hx ↦ ⟨ht, hx⟩

theorem integrableOn_closure_kkt {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn f (closure Ω)) : IntegrableOn f Ω volume := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict_bdd hΩb
  obtain ⟨C, hC⟩ := hΩb.isCompact_closure.exists_bound_of_continuousOn hf
  refine Integrable.mono' (integrable_const C) ((hf.aestronglyMeasurable
    isClosed_closure.measurableSet).mono_measure (Measure.restrict_mono subset_closure le_rfl)) ?_
  filter_upwards [ae_restrict_mem hΩm] with x hx using hC x (subset_closure hx)

theorem continuousOn_setIntegral_kkt {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {a b : ℝ}
    {H : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : ContinuousOn (Function.uncurry H) (Icc a b ×ˢ closure Ω)) :
    ContinuousOn (fun t ↦ ∫ x in Ω, H t x) (Icc a b) := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict_bdd hΩb
  obtain ⟨C, hC⟩ := (isCompact_Icc.prod hΩb.isCompact_closure).exists_bound_of_continuousOn hH
  refine MeasureTheory.continuousOn_of_dominated (bound := fun _ ↦ C)
    (fun t ht ↦ ((continuousOn_slice_kkt hH ht).aestronglyMeasurable
      isClosed_closure.measurableSet).mono_measure (Measure.restrict_mono subset_closure le_rfl))
    (fun t ht ↦ ?_) (integrable_const C) ?_
  · filter_upwards [ae_restrict_mem hΩm] with x hx using hC (t, x) ⟨ht, subset_closure hx⟩
  · filter_upwards [ae_restrict_mem hΩm] with x hx
    exact hH.comp (continuousOn_id.prodMk continuousOn_const) fun t ht ↦ ⟨ht, subset_closure hx⟩

theorem intervalIntegrable_setIntegral_kkt {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {T : ℝ} (hT : 0 ≤ T)
    {H : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hH : ContinuousOn (Function.uncurry H) (Icc 0 T ×ˢ closure Ω)) :
    IntervalIntegrable (fun t ↦ ∫ x in Ω, H t x) volume 0 T :=
  (continuousOn_setIntegral_kkt hΩm hΩb hH).intervalIntegrable_of_Icc hT

theorem hasDerivAt_uncurry_time_kkt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : ℝ → E → ℝ} (hρ : ContDiff ℝ 1 (Function.uncurry ρ)) (t : ℝ) (x : E) :
    HasDerivAt (fun u ↦ ρ u x) (fderiv ℝ (Function.uncurry ρ) (t, x) (1, 0)) t := by
  have hdiff := (hρ.differentiable one_ne_zero (t, x)).hasFDerivAt
  have hmk : HasFDerivAt (fun u : ℝ ↦ (u, x)) ((ContinuousLinearMap.id ℝ ℝ).prod 0) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
  refine (hdiff.comp t hmk).hasDerivAt.congr_deriv ?_; simp

theorem continuous_deriv_time_kkt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {ρ : ℝ → E → ℝ} (hρ : ContDiff ℝ 1 (Function.uncurry ρ)) :
    Continuous (fun p : ℝ × E ↦ deriv (fun u ↦ ρ u p.2) p.1) := by
  rw [show (fun p : ℝ × E ↦ deriv (fun u ↦ ρ u p.2) p.1) =
      fun p ↦ fderiv ℝ (Function.uncurry ρ) p (1, 0) from
    funext fun p ↦ (hasDerivAt_uncurry_time_kkt hρ p.1 p.2).deriv]
  exact (hρ.continuous_fderiv one_ne_zero).clm_apply continuous_const

theorem contDiff_slice_snd_kkt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : WithTop ℕ∞} {g : ℝ → E → F}
    (hg : ContDiff ℝ n (Function.uncurry g)) (t : ℝ) : ContDiff ℝ n (g t) :=
  hg.comp (contDiff_const.prodMk contDiff_id)

theorem continuous_space_gradient_kkt {d : ℕ} {φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradient (φ p.1) p.2) := by
  let J : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
    (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)
  let R : (ℝ × EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm.toContinuousLinearMap.comp
      ((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin d))
        (ℝ × EuclideanSpace ℝ (Fin d)) ℝ).flip J)
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ gradient (φ p.1) p.2) =
      fun p ↦ R (fderiv ℝ (Function.uncurry φ) p) := by
    ext ⟨t, x⟩ j; dsimp only
    have hcomp : HasFDerivAt (φ t) ((fderiv ℝ (Function.uncurry φ) (t, x)).comp J) x :=
      (hφ.differentiable one_ne_zero (t, x)).hasFDerivAt.comp x
        ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    rw [(hasFDerivAt_iff_hasGradientAt.mp hcomp).gradient]; rfl
  rw [heq]; exact R.continuous.comp (hφ.continuous_fderiv one_ne_zero)

theorem continuous_space_fderivDivergence_kkt {d : ℕ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hm : ContDiff ℝ 1 (Function.uncurry m)) :
    Continuous (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderivDivergence (m p.1) p.2) := by
  let J : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin d) :=
    (0 : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ _)
  have heq : (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ fderivDivergence (m p.1) p.2) =
      fun p ↦ ∑ j : Fin d, fderiv ℝ ((EuclideanSpace.proj j) ∘ Function.uncurry m) p
        (0, EuclideanSpace.single j 1) := by
    funext ⟨t, x⟩; dsimp only; rw [fderivDivergence_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
    have hcomp : HasFDerivAt (fun y ↦ (m t y).ofLp j)
        ((fderiv ℝ (pj ∘ Function.uncurry m) (t, x)).comp J) x :=
      ((pj.contDiff.comp hm).differentiable one_ne_zero (t, x)).hasFDerivAt.comp x
        ((hasFDerivAt_const t x).prodMk (hasFDerivAt_id x))
    rw [hcomp.fderiv]; rfl
  rw [heq]
  exact continuous_finsetSum _ fun j _ ↦
    (((EuclideanSpace.proj j).contDiff.comp hm).continuous_fderiv one_ne_zero).clm_apply
      continuous_const

theorem fderivDivergence_add_smul_kkt {d : ℕ}
    {F G : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} {x : EuclideanSpace ℝ (Fin d)}
    (hF : DifferentiableAt ℝ F x) (hG : DifferentiableAt ℝ G x) (c : ℝ) :
    fderivDivergence (fun y ↦ F y + c • G y) x =
      fderivDivergence F x + c * fderivDivergence G x := by
  rw [fderivDivergence_apply, fderivDivergence_apply, fderivDivergence_apply, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let pj : EuclideanSpace ℝ (Fin d) →L[ℝ] ℝ := EuclideanSpace.proj j
  have hFj : HasFDerivAt (fun y ↦ (F y).ofLp j) (fderiv ℝ (pj ∘ F) x) x :=
    (pj.differentiableAt.comp x hF).hasFDerivAt
  have hGj : HasFDerivAt (fun y ↦ (G y).ofLp j) (fderiv ℝ (pj ∘ G) x) x :=
    (pj.differentiableAt.comp x hG).hasFDerivAt
  have hadd : HasFDerivAt (fun y ↦ (F y).ofLp j + c * (G y).ofLp j)
      (fderiv ℝ (pj ∘ F) x + c • fderiv ℝ (pj ∘ G) x) x := hFj.add (hGj.const_smul c)
  change fderiv ℝ (fun y ↦ (F y).ofLp j + c * (G y).ofLp j) x (EuclideanSpace.single j 1) = _
  rw [hadd.fderiv, FunLike.coe_add, FunLike.coe_smul,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul, hFj.fderiv, hGj.fderiv]

theorem hasDerivAt_integral_time_add_smul {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {T r : ℝ} (hT : 0 ≤ T) (hr : 0 < r)
    {F F' : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hF_cont : ∀ ε ∈ Icc (-r) r, ContinuousOn (Function.uncurry (F ε)) (Icc 0 T ×ˢ closure Ω))
    (hF'_cont : ContinuousOn (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦ F' q.1 q.2.1 q.2.2)
      (Icc (-r) r ×ˢ (Icc 0 T ×ˢ closure Ω)))
    (hdiff : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, ∀ ε ∈ ball (0 : ℝ) r, HasDerivAt (F · t x) (F' ε t x) ε) :
    HasDerivAt (fun ε ↦ ∫ t in (0 : ℝ)..T, ∫ x in Ω, F ε t x)
      (∫ t in (0 : ℝ)..T, ∫ x in Ω, F' 0 t x) 0 := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict_bdd hΩb
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc.prod (isCompact_Icc.prod hΩb.isCompact_closure)).exists_bound_of_continuousOn
      hF'_cont
  let G : ℝ → ℝ → ℝ := fun ε t ↦ ∫ x in Ω, F ε t x
  let G' : ℝ → ℝ → ℝ := fun ε t ↦ ∫ x in Ω, F' ε t x
  have hF'ε_cont : ∀ ε ∈ Icc (-r) r,
      ContinuousOn (Function.uncurry (F' ε)) (Icc 0 T ×ˢ closure Ω) := fun ε hε ↦
    hF'_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨hε, hp⟩
  have hG_meas : ∀ᶠ ε in 𝓝 (0 : ℝ),
      AEStronglyMeasurable (G ε) (volume.restrict (uIoc 0 T)) :=
    Eventually.mono (Icc_mem_nhds (neg_lt_zero.mpr hr) hr) fun ε hε ↦
      ((continuousOn_setIntegral_kkt hΩm hΩb (hF_cont ε hε)).aestronglyMeasurable
        measurableSet_Icc).mono_measure (Measure.restrict_mono (by
          rw [Set.uIoc_of_le hT]; exact Ioc_subset_Icc_self) le_rfl)
  have hG_int :=
    intervalIntegrable_setIntegral_kkt hΩm hΩb hT (hF_cont 0 ⟨neg_nonpos.mpr hr.le, hr.le⟩)
  have hG'_meas : AEStronglyMeasurable (G' 0) (volume.restrict (uIoc 0 T)) :=
    ((continuousOn_setIntegral_kkt hΩm hΩb (hF'ε_cont 0 ⟨neg_nonpos.mpr hr.le, hr.le⟩))
      |>.aestronglyMeasurable measurableSet_Icc).mono_measure
        (Measure.restrict_mono (by rw [Set.uIoc_of_le hT]; exact Ioc_subset_Icc_self) le_rfl)
  let B : ℝ := C * (volume Ω).toReal
  have h_bound : ∀ᵐ t ∂volume, t ∈ uIoc 0 T → ∀ ε ∈ ball (0 : ℝ) r, ‖G' ε t‖ ≤ B := by
    refine ae_of_all _ fun t ht ε hε ↦ ?_
    rw [Set.uIoc_of_le hT] at ht; have ht' : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt] at hε
    have hε' : ε ∈ Icc (-r) r := ⟨hε.1.le, hε.2.le⟩
    calc ‖G' ε t‖ ≤ ∫ x in Ω, ‖F' ε t x‖ := norm_integral_le_integral_norm _
      _ ≤ ∫ _ in Ω, C := setIntegral_mono_on
          (integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt (hF'ε_cont ε hε') ht')).norm
          (integrable_const C) hΩm fun x hx ↦ hC (ε, t, x) ⟨hε', ht', subset_closure hx⟩
      _ = B := by rw [setIntegral_const, smul_eq_mul, Measure.real, mul_comm]
  have h_diff_t : ∀ᵐ t ∂volume, t ∈ uIoc 0 T → ∀ ε ∈ ball (0 : ℝ) r,
      HasDerivAt (G · t) (G' ε t) ε := by
    refine ae_of_all _ fun t ht ε hε ↦ ?_
    rw [Set.uIoc_of_le hT] at ht; have ht' : t ∈ Icc 0 T := Ioc_subset_Icc_self ht
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt] at hε
    have hε' : ε ∈ Icc (-r) r := ⟨hε.1.le, hε.2.le⟩
    have hε_int := integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt (hF_cont ε hε') ht')
    have hε'_meas : AEStronglyMeasurable (fun x ↦ F' ε t x) (volume.restrict Ω) :=
      ((continuousOn_slice_kkt (hF'ε_cont ε hε') ht').aestronglyMeasurable
        isClosed_closure.measurableSet).mono_measure (Measure.restrict_mono subset_closure le_rfl)
    have h_meas_all : ∀ᶠ δ in 𝓝 ε, AEStronglyMeasurable (fun x ↦ F δ t x) (volume.restrict Ω) :=
      Eventually.mono (IsOpen.mem_nhds isOpen_Ioo ⟨hε.1, hε.2⟩) fun δ hδ ↦
        ((continuousOn_slice_kkt (hF_cont δ ⟨hδ.1.le, hδ.2.le⟩) ht').aestronglyMeasurable
          isClosed_closure.measurableSet).mono_measure (Measure.restrict_mono subset_closure le_rfl)
    have h_bd_x : ∀ᵐ x ∂volume.restrict Ω, ∀ δ ∈ ball ε (r - |ε|), ‖F' δ t x‖ ≤ C := by
      filter_upwards [ae_restrict_mem hΩm] with x hx δ hδ
      rw [mem_ball, Real.dist_eq] at hδ
      exact hC (δ, t, x) ⟨⟨by linarith [abs_sub_le_iff.mp hδ.le, neg_le_abs ε],
        by linarith [abs_sub_le_iff.mp hδ.le, le_abs_self ε]⟩, ht', subset_closure hx⟩
    have h_df_x : ∀ᵐ x ∂volume.restrict Ω, ∀ δ ∈ ball ε (r - |ε|),
        HasDerivAt (F · t x) (F' δ t x) δ := by
      filter_upwards [ae_restrict_mem hΩm] with x hx δ hδ
      rw [mem_ball, Real.dist_eq] at hδ
      refine hdiff t ht' x hx δ ?_
      rw [mem_ball, Real.dist_eq, sub_zero, abs_lt]
      exact ⟨by linarith [abs_sub_lt_iff.mp hδ, neg_le_abs ε],
        by linarith [abs_sub_lt_iff.mp hδ, le_abs_self ε]⟩
    exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := fun δ x ↦ F δ t x)
      (F' := fun δ x ↦ F' δ t x) (ball_mem_nhds ε (by linarith [abs_lt.mpr hε]))
      h_meas_all hε_int hε'_meas h_bd_x (integrable_const C) h_df_x).2
  exact (_root_.intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := G)
    (F' := G') (ball_mem_nhds 0 hr) hG_meas hG_int hG'_meas h_bound
    intervalIntegrable_const h_diff_t).2

/-- A continuous function on an open set `Ω ⊆ ℝ^d` orthogonal to all smooth compactly
supported test functions vanishes identically on `Ω`. -/
theorem eq_zero_of_integral_contDiff_tsupport_space {d : ℕ}
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {f : EuclideanSpace ℝ (Fin d) → ℝ} (hf : ContinuousOn f Ω)
    (hzero : ∀ ψ : EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ ψ → HasCompactSupport ψ → tsupport ψ ⊆ Ω → ∫ x in Ω, f x * ψ x = 0) :
    ∀ x ∈ Ω, f x = 0 := by
  intro x hx; by_contra hfx
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hΩ x hx
  have hcont : ContinuousAt (fun y ↦ f x * f y) x :=
    continuousAt_const.mul (hf.continuousAt (hΩ.mem_nhds hx))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont (|f x| ^ 2 / 2) (by positivity)
  let δ := min (δ₁ / 2) (r / 2)
  have hδ_pos : 0 < δ := lt_min (half_pos hδ₁_pos) (half_pos hr_pos)
  have hδ_lt : δ < r := (min_le_right _ _).trans_lt (half_lt_self hr_pos)
  have hδ_sign : ∀ y ∈ ball x δ, 0 < f x * f y := fun y hy ↦ by
    have hdist := hδ₁
      ((mem_ball.mp hy).trans_le ((min_le_left _ _).trans (half_lt_self hδ₁_pos).le))
    rw [Real.dist_eq, abs_lt] at hdist
    have hsq : f x * f x = |f x| ^ 2 := by rw [← sq, sq_abs]
    nlinarith [sq_pos_of_ne_zero hfx]
  let b : ContDiffBump x := ⟨δ / 2, δ, half_pos hδ_pos, half_lt_self hδ_pos⟩
  have hsupp : tsupport (b : EuclideanSpace ℝ (Fin d) → ℝ) ⊆ Ω := by
    rw [b.tsupport_eq]; exact (closedBall_subset_ball hδ_lt).trans hr_sub
  let g : EuclideanSpace ℝ (Fin d) → ℝ := fun y ↦ f x * (f y * b y)
  have hg_zero : ∫ y in Ω, g y = 0 := by
    change ∫ y in Ω, f x * (f y * b y) = 0
    rw [integral_const_mul, hzero b b.contDiff b.hasCompactSupport hsupp, mul_zero]
  have hg_cont : ContinuousOn g (closedBall x δ) :=
    continuousOn_const.mul ((hf.mono ((closedBall_subset_ball hδ_lt).trans hr_sub)).mul
      b.continuous.continuousOn)
  have hg_tsupp : ∀ y, y ∉ closedBall x δ → g y = 0 := fun y hy ↦ by
    have hb0 : b y = 0 := Function.notMem_support.mp (by
      rw [b.support_eq]; exact fun hmem ↦ hy (ball_subset_closedBall hmem))
    simp [g, hb0]
  have hg_nn : ∀ y ∈ Ω, 0 ≤ g y := fun y _ ↦ by
    by_cases hy : y ∈ ball x δ
    · change 0 ≤ f x * (f y * b y); rw [← mul_assoc]
      exact mul_nonneg (hδ_sign y hy).le b.nonneg
    · simp [g, Function.notMem_support.mp (by rw [b.support_eq]; exact hy)]
  have hg_int_Ω : IntegrableOn g Ω volume := by
    rw [← show (closedBall x δ).indicator g = g from by
      ext y; by_cases hy : y ∈ closedBall x δ <;> simp [hy, hg_tsupp]]
    exact ((hg_cont.integrableOn_compact (isCompact_closedBall x δ)).integrable_indicator
      isClosed_closedBall.measurableSet).integrableOn
  have hg_pos : 0 < ∫ y in Ω, g y := by
    rw [setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' hΩ.measurableSet).mpr (ae_of_all _ hg_nn)) hg_int_Ω]
    refine lt_of_lt_of_le (Metric.measure_ball_pos volume x (half_pos hδ_pos)) (measure_mono ?_)
    intro y hy
    have hyδ : y ∈ ball x δ := ball_subset_ball (half_lt_self hδ_pos).le hy
    exact ⟨by change f x * (f y * b y) ≠ 0; rw [← mul_assoc]
              exact mul_ne_zero (hδ_sign y hyδ).ne' (b.pos_of_mem_ball hyδ).ne',
      hr_sub (ball_subset_ball hδ_lt.le hyδ)⟩
  linarith

/-- A continuous function on `[0, T] × Ω` orthogonal to all smooth space-time test functions
compactly supported in `(0, T) × Ω` vanishes identically on `(0, T) × Ω`. -/
theorem eq_zero_of_integral_contDiff_tsupport_time_space {d : ℕ} {T : ℝ} (hT : 0 < T)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : ContinuousOn (Function.uncurry f) (Icc 0 T ×ˢ Ω))
    (hzero : ∀ ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
      ContDiff ℝ ∞ (Function.uncurry ψ) →
      (∃ K_t : Set ℝ, IsCompact K_t ∧ K_t ⊆ Ioo 0 T ∧ ∀ t x, t ∉ K_t → ψ t x = 0) →
      (∃ K_x : Set (EuclideanSpace ℝ (Fin d)),
        IsCompact K_x ∧ K_x ⊆ Ω ∧ ∀ t x, x ∉ K_x → ψ t x = 0) →
      ∫ t in (0 : ℝ)..T, ∫ x in Ω, f t x * ψ t x = 0) :
    ∀ t ∈ Ioo 0 T, ∀ x ∈ Ω, f t x = 0 := by
  intro t ht x hx; by_contra hfx
  obtain ⟨r_t, hr_t_pos, hr_t_sub⟩ := Metric.isOpen_iff.mp isOpen_Ioo t ht
  obtain ⟨r_x, hr_x_pos, hr_x_sub⟩ := Metric.isOpen_iff.mp hΩ x hx
  have hcont : ContinuousAt (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ f t x * f p.1 p.2) (t, x) :=
    continuousAt_const.mul ((hf.mono (Set.prod_mono Ioo_subset_Icc_self Subset.rfl)).continuousAt
      ((isOpen_Ioo.prod hΩ).mem_nhds (⟨ht, hx⟩ : (t, x) ∈ Ioo 0 T ×ˢ Ω)))
  obtain ⟨δ₁, hδ₁_pos, hδ₁⟩ := Metric.continuousAt_iff.mp hcont (|f t x| ^ 2 / 2) (by positivity)
  let δt := min (δ₁ / 4) (r_t / 2); let δx := min (δ₁ / 4) (r_x / 2)
  have hδt_pos : 0 < δt := lt_min (by positivity) (half_pos hr_t_pos)
  have hδx_pos : 0 < δx := lt_min (by positivity) (half_pos hr_x_pos)
  have hδt_lt : δt < r_t := (min_le_right _ _).trans_lt (half_lt_self hr_t_pos)
  have hδx_lt : δx < r_x := (min_le_right _ _).trans_lt (half_lt_self hr_x_pos)
  have hsign : ∀ s ∈ ball t δt, ∀ y ∈ ball x δx, 0 < f t x * f s y := fun s hs y hy ↦ by
    have hdist_p : dist (s, y) (t, x) < δ₁ :=
      (Prod.dist_eq.trans_lt (max_lt ((mem_ball.mp hs).trans_le (min_le_left _ _))
        ((mem_ball.mp hy).trans_le (min_le_left _ _)))).trans_le (by linarith)
    have hval := hδ₁ hdist_p; rw [Real.dist_eq, abs_lt] at hval
    have hsq : f t x * f t x = |f t x| ^ 2 := by rw [← sq, sq_abs]
    nlinarith [sq_pos_of_ne_zero hfx]
  let bt : ContDiffBump t := ⟨δt / 2, δt, half_pos hδt_pos, half_lt_self hδt_pos⟩
  let bx : ContDiffBump x := ⟨δx / 2, δx, half_pos hδx_pos, half_lt_self hδx_pos⟩
  let ψ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s y ↦ bt s * bx y
  have hψ_cd : ContDiff ℝ ∞ (Function.uncurry ψ) :=
    (bt.contDiff.comp contDiff_fst).mul (bx.contDiff.comp contDiff_snd)
  have hcb_sub : closedBall t δt ⊆ Icc 0 T :=
    (closedBall_subset_ball hδt_lt).trans (hr_t_sub.trans Ioo_subset_Icc_self)
  have hcbx_sub : closedBall x δx ⊆ Ω := (closedBall_subset_ball hδx_lt).trans hr_x_sub
  have hint0 := hzero ψ hψ_cd
    ⟨closedBall t δt, isCompact_closedBall t δt, (closedBall_subset_ball hδt_lt).trans hr_t_sub,
      fun s y hs ↦ by
        simp [ψ, Function.notMem_support.mp (by
          rw [bt.support_eq]; exact fun h ↦ hs (ball_subset_closedBall h))]⟩
    ⟨closedBall x δx, isCompact_closedBall x δx, hcbx_sub,
      fun s y hy ↦ by
        simp [ψ, Function.notMem_support.mp (by
          rw [bx.support_eq]; exact fun h ↦ hy (ball_subset_closedBall h))]⟩
  let g : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun s y ↦ f t x * (f s y * ψ s y)
  have hg_zero : (∫ s in (0 : ℝ)..T, ∫ y in Ω, g s y) = 0 := by
    rw [show (fun s ↦ ∫ y in Ω, g s y) = fun s ↦ f t x * ∫ y in Ω, f s y * ψ s y from
      funext fun s ↦ integral_const_mul _ _, intervalIntegral.integral_const_mul, hint0, mul_zero]
  have hg_cont : ContinuousOn (Function.uncurry g) (Icc 0 T ×ˢ closedBall x δx) :=
    continuousOn_const.mul ((hf.mono (Set.prod_mono Subset.rfl hcbx_sub)).mul
      hψ_cd.continuous.continuousOn)
  have hg_nn : ∀ s ∈ Icc 0 T, ∀ y ∈ Ω, 0 ≤ g s y := fun s _ y _ ↦ by
    by_cases hs : s ∈ ball t δt
    · by_cases hy : y ∈ ball x δx
      · change 0 ≤ f t x * (f s y * (bt s * bx y)); rw [← mul_assoc]
        exact mul_nonneg (hsign s hs y hy).le (mul_nonneg bt.nonneg bx.nonneg)
      · simp [g, ψ, Function.notMem_support.mp (by rw [bx.support_eq]; exact hy)]
    · simp [g, ψ, Function.notMem_support.mp (by rw [bt.support_eq]; exact hs)]
  have hswap : ∀ s, (∫ y in Ω, g s y) = ∫ y in closedBall x δx, g s y := fun s ↦ by
    have h0 : ∀ y, y ∉ closedBall x δx → g s y = 0 := fun y hy ↦ by
      simp [g, ψ, Function.notMem_support.mp (by
        rw [bx.support_eq]; exact fun h ↦ hy (ball_subset_closedBall h))]
    exact (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy ↦
      h0 y fun h ↦ hy (hcbx_sub h)).trans (setIntegral_eq_integral_of_forall_compl_eq_zero h0).symm
  have hspatial_cont : ContinuousOn (fun s ↦ ∫ y in Ω, g s y) (Icc 0 T) := by
    simp_rw [hswap]
    exact continuousOn_setIntegral_kkt isClosed_closedBall.measurableSet isBounded_closedBall
      (by rwa [isClosed_closedBall.closure_eq])
  have hspatial_pos : 0 < ∫ y in Ω, g t y := by
    rw [hswap t, setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' isClosed_closedBall.measurableSet).mpr (ae_of_all _ fun y _ ↦
        hg_nn t (Ioo_subset_Icc_self ht) y (hcbx_sub (by assumption))))
      ((continuousOn_slice_kkt hg_cont (Ioo_subset_Icc_self ht)).integrableOn_compact
        (isCompact_closedBall x δx))]
    refine lt_of_lt_of_le (Metric.measure_ball_pos volume x (half_pos hδx_pos)) (measure_mono ?_)
    intro y hy
    have hyδ : y ∈ ball x δx := ball_subset_ball (half_lt_self hδx_pos).le hy
    exact ⟨by change f t x * (f t y * (bt t * bx y)) ≠ 0; rw [← mul_assoc]
              exact mul_ne_zero (hsign t (mem_ball_self hδt_pos) y hyδ).ne'
                (mul_ne_zero (bt.pos_of_mem_ball (mem_ball_self hδt_pos)).ne'
                  (bx.pos_of_mem_ball hyδ).ne'), ball_subset_closedBall hyδ⟩
  obtain ⟨η₁, hη₁_pos, hη₁⟩ := Metric.continuousWithinAt_iff.mp
    (hspatial_cont.continuousWithinAt (Ioo_subset_Icc_self ht))
    ((∫ y in Ω, g t y) / 2) (half_pos hspatial_pos)
  let η := min (η₁ / 2) (δt / 2)
  have hη_pos : 0 < η := lt_min (half_pos hη₁_pos) (half_pos hδt_pos)
  have hint_pos : 0 < ∫ s in (0 : ℝ)..T, ∫ y in Ω, g s y := by
    rw [intervalIntegral.integral_of_le hT.le, setIntegral_pos_iff_support_of_nonneg_ae
      ((ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun s hs ↦
        setIntegral_nonneg hΩ.measurableSet (hg_nn s (Ioc_subset_Icc_self hs))))
      (hspatial_cont.integrableOn_Icc.mono_set Ioc_subset_Icc_self)]
    refine lt_of_lt_of_le (Metric.measure_ball_pos volume t hη_pos) (measure_mono fun s hs ↦ ?_)
    have hs_cb : s ∈ closedBall t δt :=
      closedBall_subset_closedBall ((min_le_right _ _).trans (half_lt_self hδt_pos).le)
        (ball_subset_closedBall hs)
    have hlt_η₁ : dist s t < η₁ :=
      lt_of_lt_of_le (mem_ball.mp hs) ((min_le_left _ _).trans (half_lt_self hη₁_pos).le)
    have hdist := hη₁ (hcb_sub hs_cb) hlt_η₁
    rw [Real.dist_eq, abs_lt] at hdist
    exact ⟨ne_of_gt (by linarith [hdist.1]),
      Ioo_subset_Ioc_self (hr_t_sub (closedBall_subset_ball hδt_lt hs_cb))⟩
  linarith

/-! ### 1. Scalar KKT Saddle-Point Lagrangian, Integration by Parts, and `(SBPI)` Equivalence -/

section ScalarKKTSystem

section LagrangianDefs
variable {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (V₁ V₂ : ℝ → ℝ)
  (E_ener F_pot G_term : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
  (varE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) (T β : ℝ)
  (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (ρT : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Saddle-point Lagrangian for the scalar reaction-diffusion MFC optimization problem. -/
def scalarKKTLagrangian : ℝ :=
  (∫ t in (0 : ℝ)..T, ∫ x in Ω,
    (‖m t x‖ ^ 2 / (2 * V₁ (ρ t x)) + |s t x| ^ 2 / (2 * V₂ (ρ t x)) +
      φ t x * (deriv (fun u ↦ ρ u x) t + fderivDivergence (m t) x - s t x))) +
  (∫ t in (0 : ℝ)..T,
    ((β ^ 2 / 2) * scalarFisherInfo Ω V₁ V₂ (ρ t) (gradient (varE (ρ t))) (varE (ρ t)) -
      F_pot (ρ t))) +
  G_term ρT + β * E_ener ρT

/-- Definitional unfolding of `scalarKKTLagrangian`. -/
theorem scalarKKTLagrangian_def :
    scalarKKTLagrangian Ω V₁ V₂ E_ener F_pot G_term varE T β ρ m s ρT φ =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (‖m t x‖ ^ 2 / (2 * V₁ (ρ t x)) + |s t x| ^ 2 / (2 * V₂ (ρ t x)) +
          φ t x * (deriv (fun u ↦ ρ u x) t + fderivDivergence (m t) x - s t x))) +
      (∫ t in (0 : ℝ)..T,
        ((β ^ 2 / 2) * scalarFisherInfo Ω V₁ V₂ (ρ t) (gradient (varE (ρ t))) (varE (ρ t)) -
          F_pot (ρ t))) +
      G_term ρT + β * E_ener ρT := by rfl

/-- Pointwise evaluation formula for `scalarKKTLagrangian`. -/
@[simp, grind =] theorem scalarKKTLagrangian_apply :
    scalarKKTLagrangian Ω V₁ V₂ E_ener F_pot G_term varE T β ρ m s ρT φ =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (‖m t x‖ ^ 2 / (2 * V₁ (ρ t x)) + |s t x| ^ 2 / (2 * V₂ (ρ t x)) +
          φ t x * (deriv (fun u ↦ ρ u x) t + fderivDivergence (m t) x - s t x))) +
      (∫ t in (0 : ℝ)..T,
        ((β ^ 2 / 2) * scalarFisherInfo Ω V₁ V₂ (ρ t) (gradient (varE (ρ t))) (varE (ρ t)) -
          F_pot (ρ t))) +
      G_term ρT + β * E_ener ρT := by rfl
end LagrangianDefs

/-- Integration-by-parts identity for the multiplier pairing in `scalarKKTLagrangian` under
no-flux Neumann boundary condition `⟪m t x, D.outwardNormal x⟫ = 0` and endpoint values
`ρ(0, x) = ρ₀(x)`, `ρ(T, x) = ρT(x)` on `Ω`. -/
theorem scalarKKTLagrangian_ibp {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {D : GaussGreenBundle d}
    (hD : IsGaussGreenBoundaryDomain Ω D) {T : ℝ} (hT : 0 < T)
    {ρ₀ ρT : EuclideanSpace ℝ (Fin d) → ℝ} {ρ φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ContDiff ℝ 1 (Function.uncurry ρ)) (hm : ContDiff ℝ 1 (Function.uncurry m))
    (hs : ContDiff ℝ 1 (Function.uncurry s)) (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hbc : ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪m t x, D.outwardNormal x⟫_ℝ = 0)
    (hinit : ∀ x ∈ Ω, ρ 0 x = ρ₀ x) (hterm : ∀ x ∈ Ω, ρ T x = ρT x) :
    (∫ t in (0 : ℝ)..T, ∫ x in Ω,
      φ t x * (deriv (fun u ↦ ρ u x) t + fderivDivergence (m t) x - s t x)) =
      (∫ x in Ω, (φ T x * ρT x - φ 0 x * ρ₀ x)) -
      ∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (deriv (fun u ↦ φ u x) t * ρ t x + ⟪m t x, gradient (φ t) x⟫_ℝ + s t x * φ t x) := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict_bdd hΩb
  have hρt_cont := continuous_deriv_time_kkt hρ
  have hφt_cont := continuous_deriv_time_kkt hφ
  have hdiv_cont := continuous_space_fderivDivergence_kkt hm
  have hgrad_cont := continuous_space_gradient_kkt hφ
  let A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    φ t x * deriv (fun u ↦ ρ u x) t + deriv (fun u ↦ φ u x) t * ρ t x
  let B : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    φ t x * fderivDivergence (m t) x + ⟪m t x, gradient (φ t) x⟫_ℝ
  have hA_cont : ContinuousOn (Function.uncurry A) (Icc 0 T ×ˢ closure Ω) :=
    ((hφ.continuous.mul hρt_cont).add (hφt_cont.mul hρ.continuous)).continuousOn
  have hB_cont : ContinuousOn (Function.uncurry B) (Icc 0 T ×ˢ closure Ω) :=
    ((hφ.continuous.mul hdiv_cont).add (hm.continuous.inner hgrad_cont)).continuousOn
  have hint_A := intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hA_cont
  have hint_B := intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hB_cont
  have hB_zero : ∀ t ∈ Icc 0 T, (∫ x in Ω, B t x) = 0 := fun t ht ↦ by
    have hφt := contDiff_slice_snd_kkt hφ t
    have hmt := contDiff_slice_snd_kkt hm t
    have hibp := integral_mul_fderivDivergence_eq_neg_integral_inner_gradient hD hφt hmt (hbc t ht)
    have h1 : IntegrableOn (fun x ↦ φ t x * fderivDivergence (m t) x) Ω volume :=
      integrableOn_closure_kkt hΩm hΩb
        (hφt.continuous.mul (hdiv_cont.comp ((continuous_const (y := t)).prodMk
          continuous_id))).continuousOn
    have h2 : IntegrableOn (fun x ↦ ⟪m t x, gradient (φ t) x⟫_ℝ) Ω volume :=
      integrableOn_closure_kkt hΩm hΩb
        (hmt.continuous.inner (hgrad_cont.comp ((continuous_const (y := t)).prodMk
          continuous_id))).continuousOn
    dsimp only [B]
    rw [integral_add h1 h2,
      show (∫ x in Ω, ⟪m t x, gradient (φ t) x⟫_ℝ) = ∫ x in Ω, ⟪gradient (φ t) x, m t x⟫_ℝ from
        integral_congr_ae (ae_of_all _ fun x ↦ real_inner_comm _ _), hibp]
    ring
  have hftc : (∫ t in (0 : ℝ)..T, ∫ x in Ω, A t x) =
      ∫ x in Ω, (φ T x * ρT x - φ 0 x * ρ₀ x) := by
    have hderiv : ∀ t : ℝ,
        HasDerivAt (fun u ↦ ∫ x in Ω, φ u x * ρ u x) (∫ x in Ω, A t x) t := fun t ↦ by
      let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun u x ↦ φ u x * ρ u x
      have hF_cont : Continuous (Function.uncurry F) := hφ.continuous.mul hρ.continuous
      have hF'_cont : Continuous (Function.uncurry A) :=
        (hφ.continuous.mul hρt_cont).add (hφt_cont.mul hρ.continuous)
      obtain ⟨M, hM⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod
        hΩb.isCompact_closure).exists_bound_of_continuousOn hF'_cont.continuousOn
      have hF_int : IntegrableOn (fun x ↦ F t x) Ω volume := integrableOn_closure_kkt hΩm hΩb
        (hF_cont.comp (continuous_const.prodMk continuous_id)).continuousOn
      have hbd : ∀ᵐ x ∂volume.restrict Ω, ∀ u ∈ ball t 1, ‖A u x‖ ≤ M := by
        filter_upwards [ae_restrict_mem hΩm] with x hx u hu
        rw [mem_ball, Real.dist_eq, abs_sub_lt_iff] at hu
        exact hM (u, x) ⟨⟨by linarith, by linarith⟩, subset_closure hx⟩
      have hdf : ∀ᵐ x ∂volume.restrict Ω, ∀ u ∈ ball t 1, HasDerivAt (F · x) (A u x) u :=
        ae_of_all _ fun x u _ ↦ by
          have h1 := hasDerivAt_uncurry_time_kkt hφ u x
          have h2 := hasDerivAt_uncurry_time_kkt hρ u x
          exact (h1.mul h2).congr_deriv (by dsimp only [A]; rw [h1.deriv, h2.deriv]; ring)
      change HasDerivAt (fun u ↦ ∫ x in Ω, F u x) (∫ x in Ω, A t x) t
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := A)
        (ball_mem_nhds t zero_lt_one) (Eventually.of_forall fun u ↦
          (hF_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        hF_int (hF'_cont.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        hbd (integrable_const M) hdf).2
    have h1 : IntegrableOn (fun x ↦ φ T x * ρ T x) Ω volume := integrableOn_closure_kkt hΩm hΩb
      ((contDiff_slice_snd_kkt hφ T).continuous.mul
        (contDiff_slice_snd_kkt hρ T).continuous).continuousOn
    have h2 : IntegrableOn (fun x ↦ φ 0 x * ρ 0 x) Ω volume := integrableOn_closure_kkt hΩm hΩb
      ((contDiff_slice_snd_kkt hφ 0).continuous.mul
        (contDiff_slice_snd_kkt hρ 0).continuous).continuousOn
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint_A,
      ← integral_sub h1 h2]
    exact setIntegral_congr_fun hΩm fun x hx ↦ by simp only [hterm x hx, hinit x hx]
  let LHS_f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    φ t x * (deriv (fun u ↦ ρ u x) t + fderivDivergence (m t) x - s t x)
  let RHS_f : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    deriv (fun u ↦ φ u x) t * ρ t x + ⟪m t x, gradient (φ t) x⟫_ℝ + s t x * φ t x
  have hLHS_cont : ContinuousOn (Function.uncurry LHS_f) (Icc 0 T ×ˢ closure Ω) :=
    (hφ.continuous.mul ((hρt_cont.add hdiv_cont).sub hs.continuous)).continuousOn
  have hRHS_cont : ContinuousOn (Function.uncurry RHS_f) (Icc 0 T ×ˢ closure Ω) :=
    (((hφt_cont.mul hρ.continuous).add (hm.continuous.inner hgrad_cont)).add
      (hs.continuous.mul hφ.continuous)).continuousOn
  have hsum_t : ∀ t ∈ Icc 0 T,
      (∫ x in Ω, LHS_f t x) + (∫ x in Ω, RHS_f t x) =
        (∫ x in Ω, A t x) + (∫ x in Ω, B t x) := fun t ht ↦ by
    rw [← integral_add (integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hLHS_cont ht))
        (integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hRHS_cont ht)),
      ← integral_add (integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hA_cont ht))
        (integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hB_cont ht))]
    exact setIntegral_congr_fun hΩm fun x _ ↦ by dsimp only [LHS_f, RHS_f, A, B]; ring
  have hsum_int : (∫ t in (0 : ℝ)..T, ∫ x in Ω, LHS_f t x) +
      (∫ t in (0 : ℝ)..T, ∫ x in Ω, RHS_f t x) =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω, A t x) + ∫ t in (0 : ℝ)..T, ∫ x in Ω, B t x := by
    rw [← intervalIntegral.integral_add (intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hLHS_cont)
        (intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hRHS_cont),
      ← intervalIntegral.integral_add hint_A hint_B]
    exact intervalIntegral.integral_congr fun t ht ↦ hsum_t t (Set.uIcc_of_le hT.le ▸ ht)
  have hB_int0 : (∫ t in (0 : ℝ)..T, ∫ x in Ω, B t x) = 0 := by
    rw [intervalIntegral.integral_congr fun t ht ↦ hB_zero t (Set.uIcc_of_le hT.le ▸ ht)]; simp
  change (∫ t in (0 : ℝ)..T, ∫ x in Ω, LHS_f t x) =
    (∫ x in Ω, (φ T x * ρT x - φ 0 x * ρ₀ x)) - ∫ t in (0 : ℝ)..T, ∫ x in Ω, RHS_f t x
  linarith

section SBPIDefs
variable {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (D : GaussGreenBundle d)
  (V₁ V₂ : ℝ → ℝ) (T β : ℝ) (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ)
  (varE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
  (varG : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
  (varFI : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
  (ρ φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Forward-backward reaction-diffusion Hamilton–Jacobi / Schrödinger-bridge KKT system
`(SBPI)` for the scalar reaction-diffusion mean field control problem. -/
def IsScalarMFCSBPI : Prop :=
  (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, m t x = V₁ (ρ t x) • gradient (φ t) x) ∧
  (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, s t x = V₂ (ρ t x) * φ t x) ∧
  (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪V₁ (ρ t x) • gradient (φ t) x, D.outwardNormal x⟫_ℝ = 0) ∧
  (∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
    deriv (fun u ↦ ρ u x) t +
      fderivDivergence (fun y ↦ V₁ (ρ t y) • gradient (φ t) y) x - V₂ (ρ t x) * φ t x = 0) ∧
  (∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
    deriv (fun u ↦ φ u x) t + (1 / 2 : ℝ) * ‖gradient (φ t) x‖ ^ 2 * deriv V₁ (ρ t x) +
      (1 / 2 : ℝ) * |φ t x| ^ 2 * deriv V₂ (ρ t x) + varFI (ρ t) x = 0) ∧
  (∀ x ∈ Ω, ρ 0 x = ρ₀ x) ∧
  (∀ x ∈ Ω, φ T x = - (varG (ρ T) x + β * varE (ρ T) x))

/-- Definitional unfolding of `IsScalarMFCSBPI`. -/
theorem isScalarMFCSBPI_def :
    IsScalarMFCSBPI Ω D V₁ V₂ T β ρ₀ varE varG varFI ρ φ m s =
      ((∀ t ∈ Icc 0 T, ∀ x ∈ Ω, m t x = V₁ (ρ t x) • gradient (φ t) x) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, s t x = V₂ (ρ t x) * φ t x) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω,
        ⟪V₁ (ρ t x) • gradient (φ t) x, D.outwardNormal x⟫_ℝ = 0) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
        deriv (fun u ↦ ρ u x) t +
          fderivDivergence (fun y ↦ V₁ (ρ t y) • gradient (φ t) y) x - V₂ (ρ t x) * φ t x = 0) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
        deriv (fun u ↦ φ u x) t + (1 / 2 : ℝ) * ‖gradient (φ t) x‖ ^ 2 * deriv V₁ (ρ t x) +
          (1 / 2 : ℝ) * |φ t x| ^ 2 * deriv V₂ (ρ t x) + varFI (ρ t) x = 0) ∧
      (∀ x ∈ Ω, ρ 0 x = ρ₀ x) ∧
      (∀ x ∈ Ω, φ T x = - (varG (ρ T) x + β * varE (ρ T) x))) := by rfl

/-- Equivalence characterization for `IsScalarMFCSBPI`. -/
@[simp, grind =] theorem isScalarMFCSBPI_iff :
    IsScalarMFCSBPI Ω D V₁ V₂ T β ρ₀ varE varG varFI ρ φ m s ↔
      (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, m t x = V₁ (ρ t x) • gradient (φ t) x) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ Ω, s t x = V₂ (ρ t x) * φ t x) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω,
        ⟪V₁ (ρ t x) • gradient (φ t) x, D.outwardNormal x⟫_ℝ = 0) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
        deriv (fun u ↦ ρ u x) t +
          fderivDivergence (fun y ↦ V₁ (ρ t y) • gradient (φ t) y) x - V₂ (ρ t x) * φ t x = 0) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ Ω,
        deriv (fun u ↦ φ u x) t + (1 / 2 : ℝ) * ‖gradient (φ t) x‖ ^ 2 * deriv V₁ (ρ t x) +
          (1 / 2 : ℝ) * |φ t x| ^ 2 * deriv V₂ (ρ t x) + varFI (ρ t) x = 0) ∧
      (∀ x ∈ Ω, ρ 0 x = ρ₀ x) ∧
      (∀ x ∈ Ω, φ T x = - (varG (ρ T) x + β * varE (ρ T) x)) := by rfl
end SBPIDefs

section CriticalPointDefs
variable {d : ℕ} (Ω : Set (EuclideanSpace ℝ (Fin d))) (D : GaussGreenBundle d)
  (V₁ V₂ : ℝ → ℝ) (E_ener F_pot G_term : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
  (varE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ) (T β : ℝ)
  (ρ₀ : EuclideanSpace ℝ (Fin d) → ℝ) (ρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
  (s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
  (ρT : EuclideanSpace ℝ (Fin d) → ℝ) (φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)

/-- Directional Gâteaux critical-point stationarity of `scalarKKTLagrangian` at `(ρ, m, s, ρT, φ)`
with respect to all smooth admissible perturbations `(δm, δs, δρ, δρT, δφ)` preserving the
boundary/initial conditions `ρ(0,·) = ρ₀`, `ρ(T,·) = ρT`, and `m·ν|_{∂Ω} = 0`. -/
def IsScalarKKTCriticalPoint : Prop :=
  (∀ x ∈ Ω, ρ 0 x = ρ₀ x) ∧
  (∀ x ∈ Ω, ρ T x = ρT x) ∧
  (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪m t x, D.outwardNormal x⟫_ℝ = 0) ∧
  (∀ δm : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
    ContDiff ℝ ∞ (Function.uncurry δm) →
    (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪δm t x, D.outwardNormal x⟫_ℝ = 0) →
    HasDerivAt (fun ε : ℝ ↦ scalarKKTLagrangian Ω V₁ V₂ E_ener F_pot G_term varE T β ρ
      (fun t x ↦ m t x + ε • δm t x) s ρT φ) 0 0) ∧
  (∀ δs : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ ∞ (Function.uncurry δs) →
    HasDerivAt (fun ε ↦ scalarKKTLagrangian Ω V₁ V₂ E_ener F_pot G_term varE T β ρ
      m (fun t x ↦ s t x + ε * δs t x) ρT φ) 0 0) ∧
  (∀ δρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ ∞ (Function.uncurry δρ) →
    (∃ K_t : Set ℝ, IsCompact K_t ∧ K_t ⊆ Ioo 0 T ∧ ∀ t x, t ∉ K_t → δρ t x = 0) →
    (∃ K_x : Set (EuclideanSpace ℝ (Fin d)),
      IsCompact K_x ∧ K_x ⊆ Ω ∧ ∀ t x, x ∉ K_x → δρ t x = 0) →
    HasDerivAt (fun ε ↦ scalarKKTLagrangian Ω V₁ V₂ E_ener F_pot G_term varE T β
      (fun t x ↦ ρ t x + ε * δρ t x) m s ρT φ) 0 0) ∧
  (∀ δφ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ ∞ (Function.uncurry δφ) →
    HasDerivAt (fun ε ↦ scalarKKTLagrangian Ω V₁ V₂ E_ener F_pot G_term varE T β
      ρ m s ρT (fun t x ↦ φ t x + ε * δφ t x)) 0 0) ∧
  (∀ δρT : EuclideanSpace ℝ (Fin d) → ℝ,
    ContDiff ℝ ∞ δρT → HasCompactSupport δρT → tsupport δρT ⊆ Ω →
    HasDerivAt (fun ε ↦ scalarKKTLagrangian Ω V₁ V₂ E_ener F_pot G_term varE T β
      (fun t x ↦ ρ t x + (ε * (t / T)) * δρT x) m s (fun x ↦ ρT x + ε * δρT x) φ) 0 0)

/-- Definitional unfolding of `IsScalarKKTCriticalPoint`. -/
theorem isScalarKKTCriticalPoint_def :
    IsScalarKKTCriticalPoint Ω D V₁ V₂ E_ener F_pot G_term varE T β ρ₀ ρ m s ρT φ =
      ((∀ x ∈ Ω, ρ 0 x = ρ₀ x) ∧
      (∀ x ∈ Ω, ρ T x = ρT x) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪m t x, D.outwardNormal x⟫_ℝ = 0) ∧
      (∀ δm : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        ContDiff ℝ ∞ (Function.uncurry δm) →
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪δm t x, D.outwardNormal x⟫_ℝ = 0) →
        HasDerivAt (fun ε : ℝ ↦ scalarKKTLagrangian Ω V₁ V₂ E_ener F_pot G_term varE T β ρ
          (fun t x ↦ m t x + ε • δm t x) s ρT φ) 0 0) ∧
      (∀ δs : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ (Function.uncurry δs) →
        HasDerivAt (fun ε ↦ scalarKKTLagrangian Ω V₁ V₂ E_ener F_pot G_term varE T β ρ
          m (fun t x ↦ s t x + ε * δs t x) ρT φ) 0 0) ∧
      (∀ δρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ (Function.uncurry δρ) →
        (∃ K_t : Set ℝ, IsCompact K_t ∧ K_t ⊆ Ioo 0 T ∧ ∀ t x, t ∉ K_t → δρ t x = 0) →
        (∃ K_x : Set (EuclideanSpace ℝ (Fin d)),
          IsCompact K_x ∧ K_x ⊆ Ω ∧ ∀ t x, x ∉ K_x → δρ t x = 0) →
        HasDerivAt (fun ε ↦ scalarKKTLagrangian Ω V₁ V₂ E_ener F_pot G_term varE T β
          (fun t x ↦ ρ t x + ε * δρ t x) m s ρT φ) 0 0) ∧
      (∀ δφ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ (Function.uncurry δφ) →
        HasDerivAt (fun ε ↦ scalarKKTLagrangian Ω V₁ V₂ E_ener F_pot G_term varE T β
          ρ m s ρT (fun t x ↦ φ t x + ε * δφ t x)) 0 0) ∧
      (∀ δρT : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ δρT → HasCompactSupport δρT → tsupport δρT ⊆ Ω →
        HasDerivAt (fun ε ↦ scalarKKTLagrangian Ω V₁ V₂ E_ener F_pot G_term varE T β
          (fun t x ↦ ρ t x + (ε * (t / T)) * δρT x) m s (fun x ↦ ρT x + ε * δρT x) φ) 0 0)) := by
  rfl

/-- Characterization of `IsScalarKKTCriticalPoint`. -/
@[simp, grind =] theorem isScalarKKTCriticalPoint_iff :
    IsScalarKKTCriticalPoint Ω D V₁ V₂ E_ener F_pot G_term varE T β ρ₀ ρ m s ρT φ ↔
      (∀ x ∈ Ω, ρ 0 x = ρ₀ x) ∧
      (∀ x ∈ Ω, ρ T x = ρT x) ∧
      (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪m t x, D.outwardNormal x⟫_ℝ = 0) ∧
      (∀ δm : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d),
        ContDiff ℝ ∞ (Function.uncurry δm) →
        (∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪δm t x, D.outwardNormal x⟫_ℝ = 0) →
        HasDerivAt (fun ε : ℝ ↦ scalarKKTLagrangian Ω V₁ V₂ E_ener F_pot G_term varE T β ρ
          (fun t x ↦ m t x + ε • δm t x) s ρT φ) 0 0) ∧
      (∀ δs : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ (Function.uncurry δs) →
        HasDerivAt (fun ε ↦ scalarKKTLagrangian Ω V₁ V₂ E_ener F_pot G_term varE T β ρ
          m (fun t x ↦ s t x + ε * δs t x) ρT φ) 0 0) ∧
      (∀ δρ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ (Function.uncurry δρ) →
        (∃ K_t : Set ℝ, IsCompact K_t ∧ K_t ⊆ Ioo 0 T ∧ ∀ t x, t ∉ K_t → δρ t x = 0) →
        (∃ K_x : Set (EuclideanSpace ℝ (Fin d)),
          IsCompact K_x ∧ K_x ⊆ Ω ∧ ∀ t x, x ∉ K_x → δρ t x = 0) →
        HasDerivAt (fun ε ↦ scalarKKTLagrangian Ω V₁ V₂ E_ener F_pot G_term varE T β
          (fun t x ↦ ρ t x + ε * δρ t x) m s ρT φ) 0 0) ∧
      (∀ δφ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ (Function.uncurry δφ) →
        HasDerivAt (fun ε ↦ scalarKKTLagrangian Ω V₁ V₂ E_ener F_pot G_term varE T β
          ρ m s ρT (fun t x ↦ φ t x + ε * δφ t x)) 0 0) ∧
      (∀ δρT : EuclideanSpace ℝ (Fin d) → ℝ,
        ContDiff ℝ ∞ δρT → HasCompactSupport δρT → tsupport δρT ⊆ Ω →
        HasDerivAt (fun ε ↦ scalarKKTLagrangian Ω V₁ V₂ E_ener F_pot G_term varE T β
          (fun t x ↦ ρ t x + (ε * (t / T)) * δρT x) m s (fun x ↦ ρT x + ε * δρT x) φ) 0 0) := by rfl
end CriticalPointDefs

private lemma continuousOn_lagrangian_a0_kkt {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    {V₁ V₂ : ℝ → ℝ} (hV₁ : ContinuousOn V₁ (Ioi 0)) (hV₂ : ContinuousOn V₂ (Ioi 0))
    {T : ℝ} {ρ φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ContDiff ℝ 1 (Function.uncurry ρ)) (hm : ContDiff ℝ 1 (Function.uncurry m))
    (hs : ContDiff ℝ 1 (Function.uncurry s)) (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, 0 < ρ t x ∧ 0 < V₁ (ρ t x) ∧ 0 < V₂ (ρ t x)) :
    ContinuousOn (Function.uncurry fun t x ↦
      ‖m t x‖ ^ 2 / (2 * V₁ (ρ t x)) + |s t x| ^ 2 / (2 * V₂ (ρ t x)) +
        φ t x * (deriv (fun u ↦ ρ u x) t + fderivDivergence (m t) x - s t x))
      (Icc 0 T ×ˢ closure Ω) := by
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc 0 T ×ˢ closure Ω
  have hρm : MapsTo (Function.uncurry ρ) K (Ioi 0) := fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (hpos t ht x hx).1
  have hV₁ne : ∀ p ∈ K, 2 * V₁ (ρ p.1 p.2) ≠ 0 := fun ⟨t, x⟩ ⟨ht, hx⟩ ↦
    (mul_pos two_pos (hpos t ht x hx).2.1).ne'
  have hV₂ne : ∀ p ∈ K, 2 * V₂ (ρ p.1 p.2) ≠ 0 := fun ⟨t, x⟩ ⟨ht, hx⟩ ↦
    (mul_pos two_pos (hpos t ht x hx).2.2).ne'
  exact (((hm.continuous.norm.pow 2).continuousOn.div
      (continuousOn_const.mul (hV₁.comp hρ.continuous.continuousOn hρm)) hV₁ne).add
    (((hs.continuous.abs).pow 2).continuousOn.div
      (continuousOn_const.mul (hV₂.comp hρ.continuous.continuousOn hρm)) hV₂ne)).add
    (hφ.continuous.mul (((continuous_deriv_time_kkt hρ).add
      (continuous_space_fderivDivergence_kkt hm)).sub hs.continuous)).continuousOn

theorem hasDerivAt_double_integral_poly2_kkt {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {T : ℝ} (hT : 0 < T)
    (tail : ℝ) (L : ℝ → ℝ) (a0 a1 a2 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ)
    (ha0 : ContinuousOn (Function.uncurry a0) (Icc 0 T ×ˢ closure Ω))
    (ha1 : ContinuousOn (Function.uncurry a1) (Icc 0 T ×ˢ closure Ω))
    (ha2 : ContinuousOn (Function.uncurry a2) (Icc 0 T ×ˢ closure Ω))
    (hL : ∀ ε : ℝ, L ε = ((∫ t in (0 : ℝ)..T, ∫ x in Ω, (a0 t x + ε * a1 t x + ε ^ 2 * a2 t x)) +
      tail)) :
    HasDerivAt L (∫ t in (0 : ℝ)..T, ∫ x in Ω, a1 t x) 0 := by
  have h0i := intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le ha0
  have h1i := intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le ha1
  have h2i := intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le ha2
  have hEq : L = fun ε : ℝ ↦ ((∫ t in (0 : ℝ)..T, ∫ x in Ω, a0 t x) + tail) +
      ε * (∫ t in (0 : ℝ)..T, ∫ x in Ω, a1 t x) +
      ε ^ 2 * (∫ t in (0 : ℝ)..T, ∫ x in Ω, a2 t x) := funext fun ε ↦ by
    have hcongr : (∫ t in (0 : ℝ)..T, ∫ x in Ω, (a0 t x + ε * a1 t x + ε ^ 2 * a2 t x)) =
        ∫ t in (0 : ℝ)..T, ((∫ x in Ω, a0 t x) + ε * (∫ x in Ω, a1 t x) +
          ε ^ 2 * (∫ x in Ω, a2 t x)) := intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hT.le] at ht
      have hi0 := integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt ha0 ht)
      have hi1 := integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt ha1 ht)
      have hi2 := integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt ha2 ht)
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (f := fun x ↦ a0 t x) (g := fun x ↦ ε * a1 t x) hi0 (hi1.const_mul ε),
        ← integral_add (f := fun x ↦ a0 t x + ε * a1 t x) (g := fun x ↦ ε ^ 2 * a2 t x)
          (hi0.add (hi1.const_mul ε)) (hi2.const_mul (ε ^ 2))]
    rw [hL, hcongr,
      intervalIntegral.integral_add (h0i.add (h1i.const_mul ε)) (h2i.const_mul (ε ^ 2)),
      intervalIntegral.integral_add h0i (h1i.const_mul ε), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul]
    ring
  rw [hEq]
  have h01 : HasDerivAt (fun ε : ℝ ↦ ((∫ t in (0 : ℝ)..T, ∫ x in Ω, a0 t x) + tail) +
      ε * (∫ t in (0 : ℝ)..T, ∫ x in Ω, a1 t x)) (∫ t in (0 : ℝ)..T, ∫ x in Ω, a1 t x) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const
      (∫ t in (0 : ℝ)..T, ∫ x in Ω, a1 t x)).const_add
      ((∫ t in (0 : ℝ)..T, ∫ x in Ω, a0 t x) + tail)
  have h2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * (∫ t in (0 : ℝ)..T, ∫ x in Ω, a2 t x)) 0 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).mul_const (∫ t in (0 : ℝ)..T, ∫ x in Ω, a2 t x)
  simpa using h01.fun_add h2

theorem hasDerivAt_lagrangian_m_kkt {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {D : GaussGreenBundle d}
    (hD : IsGaussGreenBoundaryDomain Ω D) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContinuousOn V₁ (Ioi 0)) (hV₂ : ContinuousOn V₂ (Ioi 0))
    (E_ener F_pot G_term : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (varE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    {T β : ℝ} (hT : 0 < T) {ρ φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ContDiff ℝ 1 (Function.uncurry ρ)) (hm : ContDiff ℝ 1 (Function.uncurry m))
    (hs : ContDiff ℝ 1 (Function.uncurry s)) (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, 0 < ρ t x ∧ 0 < V₁ (ρ t x) ∧ 0 < V₂ (ρ t x))
    {δm : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hδm : ContDiff ℝ ∞ (Function.uncurry δm))
    (hδm_bc : ∀ t ∈ Icc 0 T, ∀ x ∈ frontier Ω, ⟪δm t x, D.outwardNormal x⟫_ℝ = 0) :
    HasDerivAt (fun ε : ℝ ↦ scalarKKTLagrangian Ω V₁ V₂ E_ener F_pot G_term varE T β ρ
        (fun t x ↦ m t x + ε • δm t x) s (ρ T) φ)
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        ⟪(1 / V₁ (ρ t x)) • m t x - gradient (φ t) x, δm t x⟫_ℝ) 0 := by
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc 0 T ×ˢ closure Ω
  have hρm : MapsTo (Function.uncurry ρ) K (Ioi 0) := fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (hpos t ht x hx).1
  have hV₁c := hV₁.comp hρ.continuous.continuousOn hρm
  have δm1 : ContDiff ℝ 1 (Function.uncurry δm) := hδm.of_le (by simp)
  let a0 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    ‖m t x‖ ^ 2 / (2 * V₁ (ρ t x)) + |s t x| ^ 2 / (2 * V₂ (ρ t x)) +
      φ t x * (deriv (fun u ↦ ρ u x) t + fderivDivergence (m t) x - s t x)
  let a1 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    ⟪m t x, δm t x⟫_ℝ / V₁ (ρ t x) + φ t x * fderivDivergence (δm t) x
  let a2 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ ‖δm t x‖ ^ 2 / (2 * V₁ (ρ t x))
  have ha1c : ContinuousOn (Function.uncurry a1) K :=
    ((hm.continuous.inner δm1.continuous).continuousOn.div hV₁c fun ⟨t, x⟩ ⟨ht, hx⟩ ↦
      (hpos t ht x hx).2.1.ne').add
      (hφ.continuous.mul (continuous_space_fderivDivergence_kkt δm1)).continuousOn
  have ha2c : ContinuousOn (Function.uncurry a2) K :=
    (δm1.continuous.norm.pow 2).continuousOn.div (continuousOn_const.mul hV₁c)
      fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (mul_pos two_pos (hpos t ht x hx).2.1).ne'
  have hdiff := hasDerivAt_double_integral_poly2_kkt hΩm hΩb hT
    ((∫ t in (0 : ℝ)..T, ((β ^ 2 / 2) *
      scalarFisherInfo Ω V₁ V₂ (ρ t) (gradient (varE (ρ t))) (varE (ρ t)) - F_pot (ρ t))) +
      (G_term (ρ T) + β * E_ener (ρ T)))
    (fun ε ↦ scalarKKTLagrangian Ω V₁ V₂ E_ener F_pot G_term varE T β ρ
      (fun t x ↦ m t x + ε • δm t x) s (ρ T) φ)
    a0 a1 a2 (continuousOn_lagrangian_a0_kkt hV₁ hV₂ hρ hm hs hφ hpos) ha1c ha2c fun ε ↦ by
    rw [scalarKKTLagrangian_apply, add_assoc, add_assoc]
    refine congrArg (· + _) (intervalIntegral.integral_congr fun t ht ↦ ?_)
    rw [Set.uIcc_of_le hT.le] at ht
    refine setIntegral_congr_fun hΩm fun x hx ↦ ?_
    rw [fderivDivergence_add_smul_kkt ((contDiff_slice_snd_kkt hm t).differentiable one_ne_zero x)
      ((contDiff_slice_snd_kkt δm1 t).differentiable one_ne_zero x) ε,
      norm_add_sq_real, real_inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
    have hV1 := (hpos t ht x (subset_closure hx)).2.1.ne'
    dsimp only [a0, a1, a2]; field_simp [hV1]; ring
  refine hdiff.congr_deriv (intervalIntegral.integral_congr fun t ht ↦ ?_)
  rw [Set.uIcc_of_le hT.le] at ht
  have hφt := contDiff_slice_snd_kkt hφ t
  have hδmt := contDiff_slice_snd_kkt δm1 t
  have hibp :=
    integral_mul_fderivDivergence_eq_neg_integral_inner_gradient hD hφt hδmt (hδm_bc t ht)
  have hi1 : IntegrableOn (fun x ↦ ⟪m t x, δm t x⟫_ℝ / V₁ (ρ t x)) Ω volume :=
    integrableOn_closure_kkt hΩm hΩb
      (((contDiff_slice_snd_kkt hm t).continuous.inner hδmt.continuous).continuousOn.div
        (continuousOn_slice_kkt (H := fun t x ↦ V₁ (ρ t x)) hV₁c ht)
        fun x hx ↦ (hpos t ht x hx).2.1.ne')
  have hi2 : IntegrableOn (fun x ↦ φ t x * fderivDivergence (δm t) x) Ω volume :=
    integrableOn_closure_kkt hΩm hΩb
      (hφt.continuous.mul ((continuous_space_fderivDivergence_kkt δm1).comp
        ((continuous_const (y := t)).prodMk continuous_id))).continuousOn
  have hi3 : IntegrableOn (fun x ↦ ⟪gradient (φ t) x, δm t x⟫_ℝ) Ω volume :=
    integrableOn_closure_kkt hΩm hΩb
      (((continuous_space_gradient_kkt hφ).comp
        ((continuous_const (y := t)).prodMk continuous_id)).inner hδmt.continuous).continuousOn
  dsimp only [a1]
  rw [integral_add hi1 hi2, hibp, ← sub_eq_add_neg, ← integral_sub hi1 hi3]
  refine setIntegral_congr_fun hΩm fun x _ ↦ ?_
  rw [inner_sub_left, real_inner_smul_left]; simp only [div_eq_mul_inv]; ring

theorem hasDerivAt_lagrangian_s_kkt {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContinuousOn V₁ (Ioi 0)) (hV₂ : ContinuousOn V₂ (Ioi 0))
    (E_ener F_pot G_term : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (varE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    {T β : ℝ} (hT : 0 < T) {ρ φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ContDiff ℝ 1 (Function.uncurry ρ)) (hm : ContDiff ℝ 1 (Function.uncurry m))
    (hs : ContDiff ℝ 1 (Function.uncurry s)) (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, 0 < ρ t x ∧ 0 < V₁ (ρ t x) ∧ 0 < V₂ (ρ t x))
    {δs : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hδs : ContDiff ℝ ∞ (Function.uncurry δs)) :
    HasDerivAt (fun ε : ℝ ↦ scalarKKTLagrangian Ω V₁ V₂ E_ener F_pot G_term varE T β ρ m
        (fun t x ↦ s t x + ε * δs t x) (ρ T) φ)
      (∫ t in (0 : ℝ)..T, ∫ x in Ω, (s t x / V₂ (ρ t x) - φ t x) * δs t x) 0 := by
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc 0 T ×ˢ closure Ω
  have hρm : MapsTo (Function.uncurry ρ) K (Ioi 0) := fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (hpos t ht x hx).1
  have hV₂c := hV₂.comp hρ.continuous.continuousOn hρm
  have δs1 : ContDiff ℝ 1 (Function.uncurry δs) := hδs.of_le (by simp)
  let a0 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    ‖m t x‖ ^ 2 / (2 * V₁ (ρ t x)) + |s t x| ^ 2 / (2 * V₂ (ρ t x)) +
      φ t x * (deriv (fun u ↦ ρ u x) t + fderivDivergence (m t) x - s t x)
  let a1 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ (s t x / V₂ (ρ t x) - φ t x) * δs t x
  let a2 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ (δs t x) ^ 2 / (2 * V₂ (ρ t x))
  refine hasDerivAt_double_integral_poly2_kkt hΩm hΩb hT
    ((∫ t in (0 : ℝ)..T, ((β ^ 2 / 2) *
      scalarFisherInfo Ω V₁ V₂ (ρ t) (gradient (varE (ρ t))) (varE (ρ t)) - F_pot (ρ t))) +
      (G_term (ρ T) + β * E_ener (ρ T)))
    (fun ε ↦ scalarKKTLagrangian Ω V₁ V₂ E_ener F_pot G_term varE T β ρ m
      (fun t x ↦ s t x + ε * δs t x) (ρ T) φ)
    a0 a1 a2 (continuousOn_lagrangian_a0_kkt hV₁ hV₂ hρ hm hs hφ hpos)
    (((hs.continuous.continuousOn.div hV₂c fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (hpos t ht x hx).2.2.ne').sub
      hφ.continuous.continuousOn).mul δs1.continuous.continuousOn)
    ((δs1.continuous.pow 2).continuousOn.div (continuousOn_const.mul hV₂c)
      fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (mul_pos two_pos (hpos t ht x hx).2.2).ne') fun ε ↦ by
    rw [scalarKKTLagrangian_apply, add_assoc, add_assoc]
    refine congrArg (· + _) (intervalIntegral.integral_congr fun t ht ↦ ?_)
    rw [Set.uIcc_of_le hT.le] at ht
    refine setIntegral_congr_fun hΩm fun x hx ↦ ?_
    have hV2 := (hpos t ht x (subset_closure hx)).2.2.ne'
    dsimp only [a0, a1, a2]; rw [sq_abs, sq_abs]; field_simp [hV2]; ring

theorem hasDerivAt_lagrangian_phi_kkt {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContinuousOn V₁ (Ioi 0)) (hV₂ : ContinuousOn V₂ (Ioi 0))
    (E_ener F_pot G_term : (EuclideanSpace ℝ (Fin d) → ℝ) → ℝ)
    (varE : (EuclideanSpace ℝ (Fin d) → ℝ) → EuclideanSpace ℝ (Fin d) → ℝ)
    {T β : ℝ} (hT : 0 < T) {ρ φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ContDiff ℝ 1 (Function.uncurry ρ)) (hm : ContDiff ℝ 1 (Function.uncurry m))
    (hs : ContDiff ℝ 1 (Function.uncurry s)) (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, 0 < ρ t x ∧ 0 < V₁ (ρ t x) ∧ 0 < V₂ (ρ t x))
    {δφ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hδφ : ContDiff ℝ ∞ (Function.uncurry δφ)) :
    HasDerivAt (fun ε : ℝ ↦ scalarKKTLagrangian Ω V₁ V₂ E_ener F_pot G_term varE T β ρ m s
        (ρ T) (fun t x ↦ φ t x + ε * δφ t x))
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (deriv (fun u ↦ ρ u x) t + fderivDivergence (m t) x - s t x) * δφ t x) 0 := by
  have δφ1 : ContDiff ℝ 1 (Function.uncurry δφ) := hδφ.of_le (by simp)
  let a0 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    ‖m t x‖ ^ 2 / (2 * V₁ (ρ t x)) + |s t x| ^ 2 / (2 * V₂ (ρ t x)) +
      φ t x * (deriv (fun u ↦ ρ u x) t + fderivDivergence (m t) x - s t x)
  let a1 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    (deriv (fun u ↦ ρ u x) t + fderivDivergence (m t) x - s t x) * δφ t x
  refine hasDerivAt_double_integral_poly2_kkt hΩm hΩb hT
    ((∫ t in (0 : ℝ)..T, ((β ^ 2 / 2) *
      scalarFisherInfo Ω V₁ V₂ (ρ t) (gradient (varE (ρ t))) (varE (ρ t)) - F_pot (ρ t))) +
      (G_term (ρ T) + β * E_ener (ρ T)))
    (fun ε ↦ scalarKKTLagrangian Ω V₁ V₂ E_ener F_pot G_term varE T β ρ m s
      (ρ T) (fun t x ↦ φ t x + ε * δφ t x))
    a0 a1 (fun _ _ ↦ 0) (continuousOn_lagrangian_a0_kkt hV₁ hV₂ hρ hm hs hφ hpos)
    ((((continuous_deriv_time_kkt hρ).add (continuous_space_fderivDivergence_kkt hm)).sub
      hs.continuous).mul δφ1.continuous |>.continuousOn) continuousOn_const fun ε ↦ by
    rw [scalarKKTLagrangian_apply, add_assoc, add_assoc]
    refine congrArg (· + _) (intervalIntegral.integral_congr fun t _ ↦
      setIntegral_congr_fun hΩm fun x _ ↦ ?_)
    dsimp only [a0, a1]; ring

theorem contDiffOn_pos_radius_kkt {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩb : Bornology.IsBounded Ω) {T : ℝ} {ρ η : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : Continuous (Function.uncurry ρ)) (hη : Continuous (Function.uncurry η))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, 0 < ρ t x)
    {V : ℝ → ℝ} (hV : ContinuousOn V (Ioi 0))
    (hVpos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, 0 < V (ρ t x)) :
    ∃ r > 0, ∀ ε ∈ Icc (-r) r, ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
      0 < ρ t x + ε * η t x ∧ 0 < V (ρ t x + ε * η t x) := by
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc 0 T ×ˢ closure Ω
  have hKc : IsCompact K := isCompact_Icc.prod hΩb.isCompact_closure
  rcases K.eq_empty_or_nonempty with hEmpty | hne
  · refine ⟨1, zero_lt_one, fun _ _ t ht x hx ↦ ?_⟩
    exact False.elim (by simpa [hEmpty] using show (t, x) ∈ K from ⟨ht, hx⟩)
  · obtain ⟨p₀, hp₀, hminρ⟩ := hKc.exists_isMinOn hne hρ.continuousOn
    obtain ⟨p₁, hp₁, hmaxρ⟩ := hKc.exists_isMaxOn hne hρ.continuousOn
    have hVK : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦ V (ρ p.1 p.2)) K :=
      hV.comp hρ.continuousOn fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ hpos t ht x hx
    obtain ⟨p₂, hp₂, hminV⟩ := hKc.exists_isMinOn hne hVK
    let a : ℝ := ρ p₀.1 p₀.2 / 2
    let b : ℝ := ρ p₁.1 p₁.2 + a
    have ha_pos : 0 < a := half_pos (hpos p₀.1 hp₀.1 p₀.2 hp₀.2)
    have hVunif := isCompact_Icc.uniformContinuousOn_of_continuous
      (hV.mono fun y hy ↦ mem_Ioi.mpr (lt_of_lt_of_le ha_pos hy.1) : ContinuousOn V (Icc a b))
    have hmV_pos : 0 < V (ρ p₂.1 p₂.2) := hVpos p₂.1 hp₂.1 p₂.2 hp₂.2
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.uniformContinuousOn_iff.mp hVunif (V (ρ p₂.1 p₂.2) / 2) (half_pos hmV_pos)
    obtain ⟨M, hM⟩ := hKc.exists_bound_of_continuousOn hη.continuousOn
    have hMnn : 0 ≤ M := (abs_nonneg _).trans (hM p₀ hp₀)
    let r : ℝ := min (a / (M + 1)) (δ / (2 * (M + 1)))
    refine ⟨r, lt_min (by positivity) (by positivity), fun ε hε t ht x hx ↦ ?_⟩
    have h1 : ρ p₀.1 p₀.2 ≤ ρ t x := hminρ (show (t, x) ∈ K from ⟨ht, hx⟩)
    have h2 : ρ t x ≤ ρ p₁.1 p₁.2 := hmaxρ (show (t, x) ∈ K from ⟨ht, hx⟩)
    have h3 : |η t x| ≤ M := hM (t, x) ⟨ht, hx⟩
    have hpert1 : |ε * η t x| ≤ a := by
      rw [abs_mul]
      calc |ε| * |η t x| ≤ (a / (M + 1)) * M :=
            mul_le_mul ((abs_le.mpr hε).trans (min_le_left _ _)) h3 (abs_nonneg _) (by positivity)
        _ ≤ a := by rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]; nlinarith
    have hpert2 : |ε * η t x| < δ := by
      rw [abs_mul]
      calc |ε| * |η t x| ≤ (δ / (2 * (M + 1))) * M :=
            mul_le_mul ((abs_le.mpr hε).trans (min_le_right _ _)) h3 (abs_nonneg _) (by positivity)
        _ < δ := by rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
    have ha2 : 2 * a ≤ ρ t x := by change 2 * (ρ p₀.1 p₀.2 / 2) ≤ ρ t x; linarith
    have h_ab1 : ρ t x ∈ Icc a b := ⟨by linarith, by change ρ t x ≤ ρ p₁.1 p₁.2 + a; linarith⟩
    have h_ab2 : ρ t x + ε * η t x ∈ Icc a b :=
      ⟨by linarith [(abs_le.mp hpert1).1, ha2],
       by change ρ t x + ε * η t x ≤ ρ p₁.1 p₁.2 + a; linarith [(abs_le.mp hpert1).2, h2]⟩
    have hVdist := hδ (ρ t x + ε * η t x) h_ab2 (ρ t x) h_ab1 (by simpa [Real.dist_eq] using hpert2)
    rw [Real.dist_eq, abs_lt] at hVdist
    have hVmin : V (ρ p₂.1 p₂.2) ≤ V (ρ t x) := hminV (show (t, x) ∈ K from ⟨ht, hx⟩)
    exact ⟨lt_of_lt_of_le ha_pos h_ab2.1, by linarith⟩

private lemma contDiffOn_pos_radius2_kkt {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩb : Bornology.IsBounded Ω) {T : ℝ} {ρ η : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : Continuous (Function.uncurry ρ)) (hη : Continuous (Function.uncurry η))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, 0 < ρ t x)
    {V₁ V₂ : ℝ → ℝ} (hV₁ : ContinuousOn V₁ (Ioi 0)) (hV₂ : ContinuousOn V₂ (Ioi 0))
    (hVpos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, 0 < V₁ (ρ t x) ∧ 0 < V₂ (ρ t x)) :
    ∃ r > 0, ∀ ε ∈ Icc (-r) r, ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω,
      0 < ρ t x + ε * η t x ∧ 0 < V₁ (ρ t x + ε * η t x) ∧ 0 < V₂ (ρ t x + ε * η t x) := by
  obtain ⟨r₁, hr₁, h1⟩ := contDiffOn_pos_radius_kkt hΩb hρ hη hpos hV₁
    fun t ht x hx ↦ (hVpos t ht x hx).1
  obtain ⟨r₂, hr₂, h2⟩ := contDiffOn_pos_radius_kkt hΩb hρ hη hpos hV₂
    fun t ht x hx ↦ (hVpos t ht x hx).2
  refine ⟨min r₁ r₂, lt_min hr₁ hr₂, fun ε hε t ht x hx ↦ ?_⟩
  have h1' := h1 ε ⟨(neg_le_neg (min_le_left r₁ r₂)).trans hε.1, hε.2.trans (min_le_left r₁ r₂)⟩
    t ht x hx
  have h2' := h2 ε ⟨(neg_le_neg (min_le_right r₁ r₂)).trans hε.1, hε.2.trans (min_le_right r₁ r₂)⟩
    t ht x hx
  exact ⟨h1'.1, h1'.2, h2'.2⟩

theorem hasDerivAt_lagrangian_eta_kkt {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {V₁ V₂ : ℝ → ℝ}
    (hV₁ : ContDiffOn ℝ 1 V₁ (Ioi 0)) (hV₂ : ContDiffOn ℝ 1 V₂ (Ioi 0))
    {T : ℝ} (hT : 0 < T) {ρ φ : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    {m : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {s : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hρ : ContDiff ℝ 1 (Function.uncurry ρ)) (hm : ContDiff ℝ 1 (Function.uncurry m))
    (hs : ContDiff ℝ 1 (Function.uncurry s)) (hφ : ContDiff ℝ 1 (Function.uncurry φ))
    (hpos : ∀ t ∈ Icc 0 T, ∀ x ∈ closure Ω, 0 < ρ t x ∧ 0 < V₁ (ρ t x) ∧ 0 < V₂ (ρ t x))
    {η : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hη : ContDiff ℝ 1 (Function.uncurry η)) :
    HasDerivAt (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..T, ∫ x in Ω,
        (‖m t x‖ ^ 2 / (2 * V₁ (ρ t x + ε * η t x)) + |s t x| ^ 2 / (2 * V₂ (ρ t x + ε * η t x)) +
          φ t x * (deriv (fun u ↦ ρ u x + ε * η u x) t + fderivDivergence (m t) x - s t x)))
      (∫ t in (0 : ℝ)..T, ∫ x in Ω,
        ((- (‖m t x‖ ^ 2 / (2 * V₁ (ρ t x) ^ 2)) * deriv V₁ (ρ t x) -
          |s t x| ^ 2 / (2 * V₂ (ρ t x) ^ 2) * deriv V₂ (ρ t x)) * η t x +
          φ t x * deriv (fun u ↦ η u x) t)) 0 := by
  obtain ⟨r, hr, hpos_r⟩ := contDiffOn_pos_radius2_kkt hΩb hρ.continuous hη.continuous
    (fun t ht x hx ↦ (hpos t ht x hx).1) hV₁.continuousOn hV₂.continuousOn
    (fun t ht x hx ↦ (hpos t ht x hx).2)
  let K : Set (ℝ × EuclideanSpace ℝ (Fin d)) := Icc 0 T ×ˢ closure Ω
  let S : Set (ℝ × ℝ × EuclideanSpace ℝ (Fin d)) := Icc (-r) r ×ˢ K
  have hmaps : MapsTo (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦
      ρ q.2.1 q.2.2 + q.1 * η q.2.1 q.2.2) S (Ioi 0) :=
    fun ⟨ε, t, x⟩ ⟨hε, ht, hx⟩ ↦ (hpos_r ε hε t ht x hx).1
  have hlin_c : Continuous (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦
      ρ q.2.1 q.2.2 + q.1 * η q.2.1 q.2.2) :=
    (hρ.continuous.comp continuous_snd).add (continuous_fst.mul (hη.continuous.comp continuous_snd))
  have hV₁_c := hV₁.continuousOn.comp hlin_c.continuousOn hmaps
  have hV₂_c := hV₂.continuousOn.comp hlin_c.continuousOn hmaps
  have hdV₁_q := (hV₁.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).comp hlin_c.continuousOn hmaps
  have hdV₂_q := (hV₂.continuousOn_deriv_of_isOpen isOpen_Ioi le_rfl).comp hlin_c.continuousOn hmaps
  let F : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun ε t x ↦
    ‖m t x‖ ^ 2 / (2 * V₁ (ρ t x + ε * η t x)) + |s t x| ^ 2 / (2 * V₂ (ρ t x + ε * η t x)) +
      φ t x * (deriv (fun u ↦ ρ u x + ε * η u x) t + fderivDivergence (m t) x - s t x)
  let F' : ℝ → ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun ε t x ↦
    (- (‖m t x‖ ^ 2 / (2 * V₁ (ρ t x + ε * η t x) ^ 2)) * deriv V₁ (ρ t x + ε * η t x) -
      |s t x| ^ 2 / (2 * V₂ (ρ t x + ε * η t x) ^ 2) * deriv V₂ (ρ t x + ε * η t x)) * η t x +
      φ t x * deriv (fun u ↦ η u x) t
  have hdt_add : ∀ ε t x, deriv (fun u ↦ ρ u x + ε * η u x) t =
      deriv (fun u ↦ ρ u x) t + ε * deriv (fun u ↦ η u x) t := fun ε t x ↦
    ((hasDerivAt_uncurry_time_kkt hρ t x).add
      ((hasDerivAt_uncurry_time_kkt hη t x).const_mul ε)).deriv.trans (by
        rw [(hasDerivAt_uncurry_time_kkt hρ t x).deriv,
          (hasDerivAt_uncurry_time_kkt hη t x).deriv])
  have hF_c : ∀ ε ∈ Icc (-r) r, ContinuousOn (Function.uncurry (F ε)) K := fun ε hε ↦ by
    have hV1e := hV₁_c.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨hε, hp⟩
    have hV2e := hV₂_c.comp (continuousOn_const.prodMk continuousOn_id) fun _ hp ↦ ⟨hε, hp⟩
    have h1 := (hm.continuous.norm.pow 2).continuousOn.div (continuousOn_const.mul hV1e)
      fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (mul_pos two_pos (hpos_r ε hε t ht x hx).2.1).ne'
    have h2 := ((hs.continuous.abs).pow 2).continuousOn.div (continuousOn_const.mul hV2e)
      fun ⟨t, x⟩ ⟨ht, hx⟩ ↦ (mul_pos two_pos (hpos_r ε hε t ht x hx).2.2).ne'
    have h3 : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin d) ↦
        φ p.1 p.2 * (deriv (fun u ↦ ρ u p.2) p.1 + ε * deriv (fun u ↦ η u p.2) p.1 +
          fderivDivergence (m p.1) p.2 - s p.1 p.2)) K :=
      (hφ.continuous.mul ((((continuous_deriv_time_kkt hρ).add
        ((continuous_const (y := ε)).mul (continuous_deriv_time_kkt hη))).add
        (continuous_space_fderivDivergence_kkt hm)).sub hs.continuous)).continuousOn
    exact ((h1.add h2).add h3).congr fun ⟨t, x⟩ _ ↦ by
      change F ε t x = _; dsimp [F]; rw [hdt_add]
  have hF'_c : ContinuousOn (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦ F' q.1 q.2.1 q.2.2) S := by
    have hm_q : ContinuousOn (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦ ‖m q.2.1 q.2.2‖ ^ 2) S :=
      ((hm.continuous.comp continuous_snd).norm.pow 2).continuousOn
    have hs_q : ContinuousOn (fun q : ℝ × ℝ × EuclideanSpace ℝ (Fin d) ↦ |s q.2.1 q.2.2| ^ 2) S :=
      ((continuous_abs.comp (hs.continuous.comp continuous_snd)).pow 2).continuousOn
    have h1 := (hm_q.div (continuousOn_const.mul (hV₁_c.pow 2)) fun ⟨ε, t, x⟩ ⟨hε, ht, hx⟩ ↦
      (mul_pos two_pos (sq_pos_of_pos (hpos_r ε hε t ht x hx).2.1)).ne').neg.mul hdV₁_q
    have h2 := (hs_q.div (continuousOn_const.mul (hV₂_c.pow 2)) fun ⟨ε, t, x⟩ ⟨hε, ht, hx⟩ ↦
      (mul_pos two_pos (sq_pos_of_pos (hpos_r ε hε t ht x hx).2.2)).ne').mul hdV₂_q
    exact (((h1.sub h2).mul (hη.continuous.comp continuous_snd).continuousOn).add
      ((hφ.continuous.comp continuous_snd).mul
        ((continuous_deriv_time_kkt hη).comp continuous_snd)).continuousOn)
  have hdiff : ∀ t ∈ Icc 0 T, ∀ x ∈ Ω, ∀ ε ∈ ball (0 : ℝ) r,
      HasDerivAt (F · t x) (F' ε t x) ε := fun t ht x hx ε hε ↦ by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_lt] at hε
    have hpos_e := hpos_r ε ⟨hε.1.le, hε.2.le⟩ t ht x (subset_closure hx)
    have hlin : HasDerivAt (fun δ ↦ ρ t x + δ * η t x) (η t x) ε := by
      simpa using ((hasDerivAt_id ε).mul_const (η t x)).const_add (ρ t x)
    have hdV1 := ((hV₁.differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioi.mem_nhds hpos_e.1)).hasDerivAt.comp ε hlin
    have hdV2 := ((hV₂.differentiableOn one_ne_zero).differentiableAt
      (isOpen_Ioi.mem_nhds hpos_e.1)).hasDerivAt.comp ε hlin
    have hq1 : HasDerivAt (fun δ ↦ ‖m t x‖ ^ 2 / (2 * V₁ (ρ t x + δ * η t x)))
        (- (‖m t x‖ ^ 2 / (2 * V₁ (ρ t x + ε * η t x) ^ 2)) *
          deriv V₁ (ρ t x + ε * η t x) * η t x) ε := by
      refine (((hdV1.const_mul (2 : ℝ)).inv (mul_pos two_pos hpos_e.2.1).ne').const_mul
        (‖m t x‖ ^ 2) |>.congr_deriv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun δ ↦ by simp [div_eq_mul_inv])
      change ‖m t x‖ ^ 2 * (-(2 * (deriv V₁ (ρ t x + ε * η t x) * η t x)) /
        (2 * V₁ (ρ t x + ε * η t x)) ^ 2) = _
      field_simp [hpos_e.2.1.ne']
    have hq2 : HasDerivAt (fun δ ↦ |s t x| ^ 2 / (2 * V₂ (ρ t x + δ * η t x)))
        (- (|s t x| ^ 2 / (2 * V₂ (ρ t x + ε * η t x) ^ 2)) *
          deriv V₂ (ρ t x + ε * η t x) * η t x) ε := by
      refine (((hdV2.const_mul (2 : ℝ)).inv (mul_pos two_pos hpos_e.2.2).ne').const_mul
        (|s t x| ^ 2) |>.congr_deriv ?_).congr_of_eventuallyEq
        (Eventually.of_forall fun δ ↦ by simp [div_eq_mul_inv])
      change |s t x| ^ 2 * (-(2 * (deriv V₂ (ρ t x + ε * η t x) * η t x)) /
        (2 * V₂ (ρ t x + ε * η t x)) ^ 2) = _
      field_simp [hpos_e.2.2.ne']
    have hq3 : HasDerivAt (fun δ ↦ φ t x * (deriv (fun u ↦ ρ u x + δ * η u x) t +
        fderivDivergence (m t) x - s t x)) (φ t x * deriv (fun u ↦ η u x) t) ε := by
      have hlin3 : HasDerivAt (fun δ ↦ deriv (fun u ↦ ρ u x) t + δ * deriv (fun u ↦ η u x) t +
          fderivDivergence (m t) x - s t x) (deriv (fun u ↦ η u x) t) ε := by
        have h1 : HasDerivAt (fun δ ↦ deriv (fun u ↦ ρ u x) t + δ * deriv (fun u ↦ η u x) t)
            (deriv (fun u ↦ η u x) t) ε := by
          simpa using ((hasDerivAt_id ε).mul_const (deriv (fun u ↦ η u x) t)).const_add
            (deriv (fun u ↦ ρ u x) t)
        exact (h1.add_const (fderivDivergence (m t) x)).sub_const (s t x)
      exact (hlin3.const_mul (φ t x)).congr_of_eventuallyEq
        (Eventually.of_forall fun δ ↦ by dsimp only; rw [hdt_add])
    exact ((hq1.add hq2).add hq3).congr_deriv (by dsimp only [F']; ring)
  simpa [F, F'] using hasDerivAt_integral_time_add_smul hΩm hΩb hT.le hr hF_c hF'_c hdiff

theorem ibp_time_phi_eta_kkt {d : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin d))}
    (hΩm : MeasurableSet Ω) (hΩb : Bornology.IsBounded Ω) {T : ℝ} (hT : 0 < T)
    {φ η : ℝ → EuclideanSpace ℝ (Fin d) → ℝ}
    (hφ : ContDiff ℝ 1 (Function.uncurry φ)) (hη : ContDiff ℝ 1 (Function.uncurry η)) :
    (∫ t in (0 : ℝ)..T, ∫ x in Ω, φ t x * deriv (fun u ↦ η u x) t) =
      (∫ x in Ω, (φ T x * η T x - φ 0 x * η 0 x)) -
        ∫ t in (0 : ℝ)..T, ∫ x in Ω, deriv (fun u ↦ φ u x) t * η t x := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) := isFiniteMeasure_restrict_bdd hΩb
  have hφt := continuous_deriv_time_kkt hφ
  have hηt := continuous_deriv_time_kkt hη
  let A : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦
    φ t x * deriv (fun u ↦ η u x) t + deriv (fun u ↦ φ u x) t * η t x
  let T1 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ φ t x * deriv (fun u ↦ η u x) t
  let T2 : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun t x ↦ deriv (fun u ↦ φ u x) t * η t x
  have hA_cont : ContinuousOn (Function.uncurry A) (Icc 0 T ×ˢ closure Ω) :=
    ((hφ.continuous.mul hηt).add (hφt.mul hη.continuous)).continuousOn
  have hT1_cont : ContinuousOn (Function.uncurry T1) (Icc 0 T ×ˢ closure Ω) :=
    (hφ.continuous.mul hηt).continuousOn
  have hT2_cont : ContinuousOn (Function.uncurry T2) (Icc 0 T ×ˢ closure Ω) :=
    (hφt.mul hη.continuous).continuousOn
  have hderiv : ∀ t : ℝ, HasDerivAt (fun u ↦ ∫ x in Ω, φ u x * η u x) (∫ x in Ω, A t x) t :=
    fun t ↦ by
      let F : ℝ → EuclideanSpace ℝ (Fin d) → ℝ := fun u x ↦ φ u x * η u x
      have hFc : Continuous (Function.uncurry F) := hφ.continuous.mul hη.continuous
      have hAc : Continuous (Function.uncurry A) :=
        (hφ.continuous.mul hηt).add (hφt.mul hη.continuous)
      obtain ⟨M, hM⟩ := ((isCompact_Icc (a := t - 1) (b := t + 1)).prod
        hΩb.isCompact_closure).exists_bound_of_continuousOn hAc.continuousOn
      have hFi : IntegrableOn (fun x ↦ F t x) Ω volume := integrableOn_closure_kkt hΩm hΩb
        (hFc.comp (continuous_const.prodMk continuous_id)).continuousOn
      have hbd : ∀ᵐ x ∂volume.restrict Ω, ∀ u ∈ ball t 1, ‖A u x‖ ≤ M := by
        filter_upwards [ae_restrict_mem hΩm] with x hx u hu
        rw [mem_ball, Real.dist_eq, abs_sub_lt_iff] at hu
        exact hM (u, x) ⟨⟨by linarith, by linarith⟩, subset_closure hx⟩
      have hdf : ∀ᵐ x ∂volume.restrict Ω, ∀ u ∈ ball t 1, HasDerivAt (F · x) (A u x) u :=
        ae_of_all _ fun x u _ ↦ by
          have h1 := hasDerivAt_uncurry_time_kkt hφ u x
          have h2 := hasDerivAt_uncurry_time_kkt hη u x
          exact (h1.mul h2).congr_deriv (by dsimp only [A]; rw [h1.deriv, h2.deriv]; ring)
      change HasDerivAt (fun u ↦ ∫ x in Ω, F u x) (∫ x in Ω, A t x) t
      exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := A)
        (ball_mem_nhds t zero_lt_one) (Eventually.of_forall fun u ↦
          (hFc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable)
        hFi (hAc.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
        hbd (integrable_const M) hdf).2
  have h1 : IntegrableOn (fun x ↦ φ T x * η T x) Ω volume := integrableOn_closure_kkt hΩm hΩb
    ((contDiff_slice_snd_kkt hφ T).continuous.mul
      (contDiff_slice_snd_kkt hη T).continuous).continuousOn
  have h2 : IntegrableOn (fun x ↦ φ 0 x * η 0 x) Ω volume := integrableOn_closure_kkt hΩm hΩb
    ((contDiff_slice_snd_kkt hφ 0).continuous.mul
      (contDiff_slice_snd_kkt hη 0).continuous).continuousOn
  have hint_A := intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hA_cont
  have hint_1 := intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hT1_cont
  have hint_2 := intervalIntegrable_setIntegral_kkt hΩm hΩb hT.le hT2_cont
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hderiv t) hint_A
  rw [← integral_sub h1 h2] at hftc
  have hsplit : (∫ t in (0 : ℝ)..T, ∫ x in Ω, A t x) =
      (∫ t in (0 : ℝ)..T, ∫ x in Ω, T1 t x) + ∫ t in (0 : ℝ)..T, ∫ x in Ω, T2 t x := by
    rw [← intervalIntegral.integral_add hint_1 hint_2]
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hT.le] at ht
    dsimp only [A]
    exact integral_add (integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hT1_cont ht))
      (integrableOn_closure_kkt hΩm hΩb (continuousOn_slice_kkt hT2_cont ht))
  dsimp only [T1, T2] at hsplit; linarith

end ScalarKKTSystem

end Papers.arxiv_2306_06287
end
end
