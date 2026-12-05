module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amit Acharya, "A Hidden Convexity in
   Continuum Mechanics, with application to classical, continuous-time, rate-(in)dependent
   plasticity", arXiv:2310.03201 (v1), https://arxiv.org/abs/2310.03201v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_03201.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.SpecialFunctions.SmoothTransition

/-!
# Space-Time Integration by Parts and Fundamental Variational Lemmas

This module develops the space-time integration-by-parts identities and fundamental lemmas of the
calculus of variations on bounded Gauss–Green domains $\Omega \subset \mathbb{R}^3$ over $[0, T]$
for Amit Acharya, *A Hidden Convexity in Continuum Mechanics, with application to classical,
continuous-time, rate-(in)dependent plasticity* (`arXiv:2310.03201v1`), formalized under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2310_03201.integral_neg_mul_timePartial`: temporal integration by parts over
  $\Omega \times [0, T]$ when the variation vanishes at $t = T$.
- `Papers.arxiv_2310_03201.integral_neg_sum_mul_spatialPartial`: spatial Gauss–Green integration
  by parts over $\Omega \times [0, T]$ with boundary integral restricted to $s \subseteq
  \partial\Omega$ when the variation vanishes on $(\partial\Omega \setminus s) \times [0, T]$.
- `Papers.arxiv_2310_03201.eq_zero_on_spaceTime_of_integral_eq_zero`: fundamental lemma of the
  calculus of variations recovering pointwise interior PDE residuals on $\Omega \times (0, T)$.
- `Papers.arxiv_2310_03201.eq_zero_on_initial_of_integral_eq_zero`: initial-slice variational
  lemma recovering pointwise initial conditions on $\Omega \times \{0\}$.

## Source correspondence

- `dual_cont_mech_plasticity.tex`, Sec. 2 integration by parts and
  Euler–Lagrange recovery (lines 129–182), Sec. 4 variational recovery (lines 323–362), and Sec. 5
  variational recovery (lines 415–457).

## Source notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2310_03201

open Filter Function MeasureTheory Metric Set
open scoped ContDiff InnerProductSpace Topology

/-- Any continuous scalar function on $\mathbb{R}^3$ is integrable on a measurable subset $s$
contained in a bounded set $B$ whenever $\mu(s) < \infty$. -/
theorem integrableOn_of_continuous_of_isBounded
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} {B s : Set (EuclideanSpace ℝ (Fin 3))}
    (hB : Bornology.IsBounded B) (hs : MeasurableSet s) (hsB : s ⊆ B) (hμs : μ s ≠ ⊤)
    {f : EuclideanSpace ℝ (Fin 3) → ℝ} (hf : Continuous f) :
    IntegrableOn f s μ := by
  obtain ⟨C, hC⟩ := hB.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  have hconst : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 3) ↦ C) s μ :=
    integrableOn_const (hs := hμs)
  refine hconst.mono' hf.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem hs] with x hx
  exact hC x (subset_closure (hsB hx))

/-- Any jointly continuous space-time function is integrable on the product measure
`(μ.restrict s).prod (volume.restrict (Ioc 0 T))` when `s ⊆ B` is bounded and `μ s ≠ ⊤`. -/
theorem integrable_uncurry_on_prod_Ioc
    {μ : Measure (EuclideanSpace ℝ (Fin 3))} [SFinite μ]
    {B s : Set (EuclideanSpace ℝ (Fin 3))}
    (hB : Bornology.IsBounded B) (hs : MeasurableSet s) (hsB : s ⊆ B) (hμs : μ s ≠ ⊤)
    {T : ℝ} {f : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hf : Continuous (uncurry f)) :
    Integrable (uncurry f) ((μ.restrict s).prod (volume.restrict (Ioc 0 T))) := by
  have hK : IsCompact (closure B ×ˢ Icc 0 T) := hB.isCompact_closure.prod isCompact_Icc
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have : IsFiniteMeasure (μ.restrict s) := ⟨by simp [lt_top_iff_ne_top.mpr hμs]⟩
  have : IsFiniteMeasure (volume.restrict (Ioc 0 T)) := ⟨by simp⟩
  refine (integrable_const C).mono' hf.aestronglyMeasurable ?_
  have hmem : ∀ᵐ p ∂((μ.restrict s).prod (volume.restrict (Ioc 0 T))),
      p ∈ s ×ˢ Ioc 0 T := by
    rw [Measure.prod_restrict]
    exact ae_restrict_mem (hs.prod measurableSet_Ioc)
  filter_upwards [hmem] with p hp
  exact hC p ⟨subset_closure (hsB hp.1), Ioc_subset_Icc_self hp.2⟩

/-- Pointwise temporal integration by parts on $[0, T]$ for $C^1$ space-time fields. -/
theorem intervalIntegral_neg_mul_timePartial
    {u d : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (uncurry u)) (hd : ContDiff ℝ 1 (uncurry d))
    (x : EuclideanSpace ℝ (Fin 3)) (T : ℝ) :
    (∫ t in (0 : ℝ)..T, -(u x t * timePartial d x t)) =
      (u x 0 * d x 0 - u x T * d x T) +
        ∫ t in (0 : ℝ)..T, timePartial u x t * d x t := by
  have hux : ContDiff ℝ 1 (fun s ↦ u x s) := contDiff_timeSlice hu x
  have hdx : ContDiff ℝ 1 (fun s ↦ d x s) := contDiff_timeSlice hd x
  have hprod_cont : Continuous (fun s ↦ timePartial u x s * d x s + u x s * timePartial d x s) :=
    ((continuous_uncurry_timePartial hu).comp (continuous_const.prodMk continuous_id)).mul
      hdx.continuous |>.add
      (hux.continuous.mul
        ((continuous_uncurry_timePartial hd).comp (continuous_const.prodMk continuous_id)))
  have hftc : (∫ t in (0 : ℝ)..T, (timePartial u x t * d x t + u x t * timePartial d x t)) =
      u x T * d x T - u x 0 * d x 0 := by
    refine intervalIntegral.integral_deriv_eq_sub' (fun s ↦ u x s * d x s) ?_ ?_
      hprod_cont.continuousOn
    · ext s
      rw [timePartial_apply, timePartial_apply]
      exact deriv_mul (hux.contDiffAt.differentiableAt one_ne_zero)
        (hdx.contDiffAt.differentiableAt one_ne_zero)
    · intro s _
      exact (hux.contDiffAt.differentiableAt one_ne_zero).mul
        (hdx.contDiffAt.differentiableAt one_ne_zero)
  have hi1 : IntervalIntegrable (fun t ↦ timePartial u x t * d x t) volume 0 T :=
    (((continuous_uncurry_timePartial hu).comp (continuous_const.prodMk continuous_id)).mul
      hdx.continuous).intervalIntegrable 0 T
  have hi2 : IntervalIntegrable (fun t ↦ u x t * timePartial d x t) volume 0 T :=
    (hux.continuous.mul
      ((continuous_uncurry_timePartial hd).comp
        (continuous_const.prodMk continuous_id))).intervalIntegrable 0 T
  rw [intervalIntegral.integral_add hi1 hi2] at hftc
  rw [intervalIntegral.integral_neg]
  linarith

/-- Space-time temporal integration by parts over $\Omega \times [0, T]$ for $C^1$ fields when
$d(x, T) = 0$ on $\Omega$. -/
theorem integral_neg_mul_timePartial
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩb : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω)
    {T : ℝ} (hT : 0 ≤ T) {u d : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hu : ContDiff ℝ 1 (uncurry u)) (hd : ContDiff ℝ 1 (uncurry d))
    (hdT : ∀ x ∈ Ω, d x T = 0) :
    (∫ x in Ω, ∫ t in (0 : ℝ)..T, -(u x t * timePartial d x t)) =
      (∫ x in Ω, u x 0 * d x 0) +
        ∫ x in Ω, ∫ t in (0 : ℝ)..T, timePartial u x t * d x t := by
  have hvol : volume Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  have h1 : IntegrableOn (fun x ↦ u x 0 * d x 0) Ω volume :=
    integrableOn_of_continuous_of_isBounded hΩb hΩm Subset.rfl hvol
      ((contDiff_spaceSlice hu 0).continuous.mul (contDiff_spaceSlice hd 0).continuous)
  have h2_prod : Integrable (uncurry fun x t ↦ timePartial u x t * d x t)
      ((volume.restrict Ω).prod (volume.restrict (Ioc 0 T))) :=
    integrable_uncurry_on_prod_Ioc hΩb hΩm Subset.rfl hvol
      ((continuous_uncurry_timePartial hu).mul hd.continuous)
  have h2 : IntegrableOn (fun x ↦ ∫ t in (0 : ℝ)..T, timePartial u x t * d x t) Ω volume := by
    have h2' := h2_prod.integral_prod_left
    simpa [IntegrableOn, intervalIntegral.integral_of_le hT, uncurry] using h2'
  have hcongr : (∫ x in Ω, ∫ t in (0 : ℝ)..T, -(u x t * timePartial d x t)) =
      ∫ x in Ω, (u x 0 * d x 0 + ∫ t in (0 : ℝ)..T, timePartial u x t * d x t) := by
    refine setIntegral_congr_fun hΩm fun x hx ↦ ?_
    rw [intervalIntegral_neg_mul_timePartial hu hd x T, hdT x hx, mul_zero, sub_zero]
  rw [hcongr, integral_add h1 h2]

/-- Spatial Gauss–Green integration by parts at fixed time over a bounded domain
$(\Omega, D_\Omega)$. -/
theorem setIntegral_neg_sum_mul_spatialPartial
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} {DΩ : GaussGreenBundle 3}
    (hDΩ : IsGaussGreenBoundaryDomain Ω DΩ)
    (hΩb : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω)
    {F : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {d : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hF : ContDiff ℝ 1 F) (hd : ContDiff ℝ 1 d) :
    (∫ x in Ω, -(∑ j : Fin 3, F x j * spatialPartial j d x)) =
      -(∫ x in frontier Ω, ⟪F x, DΩ.outwardNormal x⟫_ℝ * d x ∂DΩ.boundaryMeasure) +
        ∫ x in Ω, (∑ j : Fin 3, spatialPartial j (fun y ↦ F y j) x) * d x := by
  have hgg := (isGaussGreenBoundaryDomain_iff.mp hDΩ).2.2.2.2.2.2.2 (fun x ↦ d x • F x) (hd.smul hF)
  let pj : Fin 3 → (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := fun j ↦ EuclideanSpace.proj j
  have hdiv : ∀ x, fderivDivergence (fun y ↦ d y • F y) x =
      (∑ j : Fin 3, F x j * spatialPartial j d x) +
        (∑ j : Fin 3, spatialPartial j (fun y ↦ F y j) x) * d x := by
    intro x
    rw [← sum_spatialPartial_eq_fderivDivergence, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hFj : DifferentiableAt ℝ (fun y ↦ F y j) x :=
      ((pj j).contDiff.comp hF).contDiffAt.differentiableAt one_ne_zero
    have hdj : DifferentiableAt ℝ d x := hd.contDiffAt.differentiableAt one_ne_zero
    change spatialPartial j (fun y ↦ d y * F y j) x = _
    rw [spatialPartial_mul hdj hFj j]
    ring
  have hvol : volume Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  have hcont1 : Continuous (fun x ↦ ∑ j : Fin 3, F x j * spatialPartial j d x) := by
    refine continuous_finsetSum _ fun j _ ↦ ?_
    have hcF : Continuous (fun x ↦ F x j) := (pj j).continuous.comp hF.continuous
    have hcd : Continuous (spatialPartial j d) := by
      rw [spatialPartial_def]
      exact (hd.continuous_fderiv one_ne_zero).clm_apply continuous_const
    exact hcF.mul hcd
  have hcont2 : Continuous (fun x ↦ (∑ j : Fin 3, spatialPartial j (fun y ↦ F y j) x) * d x) := by
    refine (continuous_finsetSum _ fun j _ ↦ ?_).mul hd.continuous
    change Continuous (spatialPartial j fun y ↦ F y j)
    rw [spatialPartial_def]
    exact (((pj j).contDiff.comp hF).continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hi1 : IntegrableOn (fun x ↦ ∑ j : Fin 3, F x j * spatialPartial j d x) Ω volume :=
    integrableOn_of_continuous_of_isBounded hΩb hΩm Subset.rfl hvol hcont1
  have hi2 : IntegrableOn (fun x ↦ (∑ j : Fin 3, spatialPartial j (fun y ↦ F y j) x) * d x)
      Ω volume :=
    integrableOn_of_continuous_of_isBounded hΩb hΩm Subset.rfl hvol hcont2
  have hlhs : (∫ x in Ω, fderivDivergence (fun y ↦ d y • F y) x) =
      (∫ x in Ω, ∑ j : Fin 3, F x j * spatialPartial j d x) +
        ∫ x in Ω, (∑ j : Fin 3, spatialPartial j (fun y ↦ F y j) x) * d x := by
    simp_rw [hdiv]
    exact integral_add hi1 hi2
  have hrhs : (∫ x in frontier Ω, ⟪d x • F x, DΩ.outwardNormal x⟫_ℝ ∂DΩ.boundaryMeasure) =
      ∫ x in frontier Ω, ⟪F x, DΩ.outwardNormal x⟫_ℝ * d x ∂DΩ.boundaryMeasure := by
    refine setIntegral_congr_fun isClosed_frontier.measurableSet fun x _ ↦ ?_
    rw [real_inner_smul_left, mul_comm]
  rw [integral_neg]
  linarith [hgg.2.2, hlhs, hrhs]

/-- Space-time Gauss–Green integration by parts over $\Omega \times [0, T]$ with boundary integral
restricted to $s \subseteq \partial\Omega$ when $d$ vanishes on $(\partial\Omega \setminus s)
\times [0, T]$. -/
theorem integral_neg_sum_mul_spatialPartial
    {Ω s : Set (EuclideanSpace ℝ (Fin 3))} {DΩ : GaussGreenBundle 3}
    (hDΩ : IsGaussGreenBoundaryDomain Ω DΩ)
    (hΩb : Bornology.IsBounded Ω) (hΩm : MeasurableSet Ω)
    (hs : s ⊆ frontier Ω) (hsm : MeasurableSet s)
    {T : ℝ} (hT : 0 ≤ T)
    {F : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3)}
    {d : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ}
    (hF : ContDiff ℝ 1 (uncurry F)) (hd : ContDiff ℝ 1 (uncurry d))
    (hds : ∀ x ∈ frontier Ω, x ∉ s → ∀ t ∈ Icc 0 T, d x t = 0) :
    (∫ x in Ω, ∫ t in (0 : ℝ)..T,
        -(∑ j : Fin 3, F x t j * spatialPartial j (fun y ↦ d y t) x)) =
      -(∫ x in s, (∫ t in (0 : ℝ)..T,
          ⟪F x t, DΩ.outwardNormal x⟫_ℝ * d x t) ∂DΩ.boundaryMeasure) +
        ∫ x in Ω, ∫ t in (0 : ℝ)..T,
          (∑ j : Fin 3, spatialPartial j (fun y ↦ F y t j) x) * d x t := by
  have : IsFiniteMeasure DΩ.boundaryMeasure :=
    (isGaussGreenBoundaryDomain_iff.mp hDΩ).2.2.2.1
  have hmeasN : Measurable DΩ.outwardNormal :=
    (isGaussGreenBoundaryDomain_iff.mp hDΩ).2.2.2.2.2.1
  have hnormN : ∀ x ∈ frontier Ω, ‖DΩ.outwardNormal x‖ = 1 :=
    (isGaussGreenBoundaryDomain_iff.mp hDΩ).2.2.2.2.2.2.1
  have hvol : volume Ω ≠ ⊤ := hΩb.measure_lt_top.ne
  let pj : Fin 3 → (EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) := fun j ↦ EuclideanSpace.proj j
  have hcont_lhs : Continuous (uncurry fun x t ↦
      -(∑ j : Fin 3, F x t j * spatialPartial j (fun y ↦ d y t) x)) := by
    change Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      -(∑ j : Fin 3, F p.1 p.2 j * spatialPartial j (fun y ↦ d y p.2) p.1)
    refine Continuous.neg (continuous_finsetSum _ fun j _ ↦ ?_)
    have hcF : Continuous (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ F p.1 p.2 j) :=
      (pj j).continuous.comp hF.continuous
    exact hcF.mul (continuous_uncurry_spatialPartial hd j)
  have hcont_div : Continuous (uncurry fun x t ↦
      (∑ j : Fin 3, spatialPartial j (fun y ↦ F y t j) x) * d x t) := by
    change Continuous fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
      (∑ j : Fin 3, spatialPartial j (fun y ↦ F y p.2 j) p.1) * d p.1 p.2
    refine (continuous_finsetSum _ fun j _ ↦ ?_).mul hd.continuous
    have hFj : ContDiff ℝ 1 (uncurry fun x t ↦ F x t j) := (pj j).contDiff.comp hF
    exact continuous_uncurry_spatialPartial hFj j
  have hint_lhs := integrable_uncurry_on_prod_Ioc hΩb hΩm Subset.rfl hvol (T := T) hcont_lhs
  have hint_div := integrable_uncurry_on_prod_Ioc hΩb hΩm Subset.rfl hvol (T := T) hcont_div
  have hint_bdry : Integrable (uncurry fun x t ↦ ⟪F x t, DΩ.outwardNormal x⟫_ℝ * d x t)
      ((DΩ.boundaryMeasure.restrict (frontier Ω)).prod (volume.restrict (Ioc 0 T))) := by
    have hK : IsCompact (closure (frontier Ω) ×ˢ Icc 0 T) :=
      (hΩb.closure.subset frontier_subset_closure).isCompact_closure.prod isCompact_Icc
    obtain ⟨CF, hCF⟩ := hK.exists_bound_of_continuousOn hF.continuous.continuousOn
    obtain ⟨Cd, hCd⟩ := hK.exists_bound_of_continuousOn hd.continuous.continuousOn
    have : IsFiniteMeasure (volume.restrict (Ioc 0 T)) := ⟨by simp⟩
    have haesm : AEStronglyMeasurable
        (uncurry fun x t ↦ ⟪F x t, DΩ.outwardNormal x⟫_ℝ * d x t)
        ((DΩ.boundaryMeasure.restrict (frontier Ω)).prod (volume.restrict (Ioc 0 T))) := by
      have hm_in : Measurable fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦
          ⟪F p.1 p.2, DΩ.outwardNormal p.1⟫_ℝ :=
        continuous_inner.measurable.comp
          (hF.continuous.measurable.prodMk (hmeasN.comp measurable_fst))
      exact (hm_in.mul hd.continuous.measurable).aestronglyMeasurable
    refine (integrable_const (|CF| * |Cd|)).mono' haesm ?_
    have hmem : ∀ᵐ p ∂((DΩ.boundaryMeasure.restrict (frontier Ω)).prod
        (volume.restrict (Ioc 0 T))), p ∈ frontier Ω ×ˢ Ioc 0 T := by
      rw [Measure.prod_restrict]
      exact ae_restrict_mem (isClosed_frontier.measurableSet.prod measurableSet_Ioc)
    filter_upwards [hmem] with p hp
    have hpK : p ∈ closure (frontier Ω) ×ˢ Icc 0 T :=
      ⟨subset_closure hp.1, Ioc_subset_Icc_self hp.2⟩
    change |⟪F p.1 p.2, DΩ.outwardNormal p.1⟫_ℝ * d p.1 p.2| ≤ |CF| * |Cd|
    rw [abs_mul]
    have h1 : |⟪F p.1 p.2, DΩ.outwardNormal p.1⟫_ℝ| ≤ |CF| := by
      calc |⟪F p.1 p.2, DΩ.outwardNormal p.1⟫_ℝ|
          ≤ ‖F p.1 p.2‖ * ‖DΩ.outwardNormal p.1‖ := abs_real_inner_le_norm _ _
        _ = ‖F p.1 p.2‖ := by rw [hnormN p.1 hp.1, mul_one]
        _ ≤ CF := hCF p hpK
        _ ≤ |CF| := le_abs_self CF
    have h2 : |d p.1 p.2| ≤ |Cd| := (hCd p hpK).trans (le_abs_self Cd)
    exact mul_le_mul h1 h2 (abs_nonneg _) (abs_nonneg _)
  simp_rw [intervalIntegral.integral_of_le hT]
  rw [integral_integral_swap hint_lhs, integral_integral_swap hint_div]
  have hbdry_restrict :
      (∫ x in s, (∫ t in Ioc 0 T, ⟪F x t, DΩ.outwardNormal x⟫_ℝ * d x t) ∂DΩ.boundaryMeasure) =
        ∫ x in frontier Ω, (∫ t in Ioc 0 T,
          ⟪F x t, DΩ.outwardNormal x⟫_ℝ * d x t) ∂DΩ.boundaryMeasure := by
    rw [← integral_indicator hsm, ← integral_indicator isClosed_frontier.measurableSet]
    congr 1 with x
    by_cases hxf : x ∈ frontier Ω
    · by_cases hxs : x ∈ s
      · simp [hxf, hxs]
      · simp only [hxf, hxs, not_false_eq_true, indicator_of_notMem, indicator_of_mem]
        symm
        refine setIntegral_eq_zero_of_forall_eq_zero fun t ht ↦ ?_
        rw [hds x hxf hxs t (Ioc_subset_Icc_self ht), mul_zero]
    · have hxs : x ∉ s := fun h ↦ hxf (hs h)
      simp [hxf, hxs]
  rw [hbdry_restrict, integral_integral_swap hint_bdry]
  have hslice : ∀ t ∈ Ioc 0 T,
      (∫ x in Ω, -(∑ j : Fin 3, F x t j * spatialPartial j (fun y ↦ d y t) x)) =
        -(∫ x in frontier Ω, ⟪F x t, DΩ.outwardNormal x⟫_ℝ * d x t ∂DΩ.boundaryMeasure) +
          ∫ x in Ω, (∑ j : Fin 3, spatialPartial j (fun y ↦ F y t j) x) * d x t := by
    intro t _
    exact setIntegral_neg_sum_mul_spatialPartial hDΩ hΩb hΩm
      (contDiff_spaceSlice hF t) (contDiff_spaceSlice hd t)
  rw [setIntegral_congr_fun measurableSet_Ioc hslice]
  let fb : ℝ → ℝ := fun t ↦
    ∫ x in frontier Ω, ⟪F x t, DΩ.outwardNormal x⟫_ℝ * d x t ∂DΩ.boundaryMeasure
  let fd : ℝ → ℝ := fun t ↦
    ∫ x in Ω, (∑ j : Fin 3, spatialPartial j (fun y ↦ F y t j) x) * d x t
  have hi_b : IntegrableOn (fun t ↦ -fb t) (Ioc 0 T) volume := hint_bdry.integral_prod_right.neg
  have hi_d : IntegrableOn fd (Ioc 0 T) volume := hint_div.integral_prod_right
  calc (∫ x in Ioc 0 T, -∫ x_1 in frontier Ω,
          ⟪F x_1 x, DΩ.outwardNormal x_1⟫_ℝ * d x_1 x ∂DΩ.boundaryMeasure +
        ∫ x_1 in Ω, (∑ j, spatialPartial j (fun y ↦ F y x j) x_1) * d x_1 x)
      = ∫ t in Ioc 0 T, ((fun s ↦ -fb s) t + fd t) := rfl
    _ = (∫ t in Ioc 0 T, -fb t) + ∫ t in Ioc 0 T, fd t := integral_add hi_b hi_d
    _ = -(∫ t in Ioc 0 T, fb t) + ∫ t in Ioc 0 T, fd t := by rw [integral_neg]

/-- Fundamental lemma of the calculus of variations on $\Omega \times (0, T)$: if a jointly
continuous residual `r` integrates to zero against every smooth compactly supported test field in
$\Omega \times (0, T)$, then `r` vanishes pointwise on $\Omega \times (0, T)$. -/
theorem eq_zero_on_spaceTime_of_integral_eq_zero
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω)
    {T : ℝ} (hT : 0 < T)
    {r : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ} (hr : Continuous (uncurry r))
    (hvar : ∀ φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ,
      ContDiff ℝ ∞ (uncurry φ) → HasCompactSupport (uncurry φ) →
      tsupport (uncurry φ) ⊆ Ω ×ˢ Ioo 0 T →
      (∫ x in Ω, ∫ t in (0 : ℝ)..T, r x t * φ x t) = 0) :
    ∀ x ∈ Ω, ∀ t ∈ Ioo 0 T, r x t = 0 := by
  have hU : IsOpen (Ω ×ˢ Ioo 0 T) := hΩ.prod isOpen_Ioo
  have hae : ∀ᵐ p ∂volume, p ∈ Ω ×ˢ Ioo 0 T → uncurry r p = 0 := by
    refine hU.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hr.locallyIntegrable (μ := volume)).locallyIntegrableOn (Ω ×ˢ Ioo 0 T))
      fun g hg_smooth hg_supp hg_sub ↦ ?_
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦ g (x, t)
    have hzero := hvar φ hg_smooth hg_supp hg_sub
    have hprod_int : Integrable (fun p : EuclideanSpace ℝ (Fin 3) × ℝ ↦ g p • uncurry r p)
        ((volume : Measure (EuclideanSpace ℝ (Fin 3))).prod (volume : Measure ℝ)) := by
      rw [← Measure.volume_eq_prod]
      exact (hr.locallyIntegrable (μ := volume)).integrable_smul_left_of_hasCompactSupport
        hg_smooth.continuous hg_supp
    rw [Measure.volume_eq_prod (EuclideanSpace ℝ (Fin 3)) ℝ,
      MeasureTheory.integral_prod _ hprod_int]
    have hswap : (∫ x, ∫ t, g (x, t) • uncurry r (x, t)) =
        ∫ x in Ω, ∫ t in Ioc 0 T, r x t * φ x t := by
      rw [← integral_indicator hΩ.measurableSet]
      congr 1 with x
      by_cases hx : x ∈ Ω
      · simp only [hx, indicator_of_mem]
        rw [← integral_indicator measurableSet_Ioc]
        congr 1 with t
        by_cases ht : t ∈ Ioc 0 T
        · simp [ht, φ, uncurry, mul_comm]
        · simp only [ht, not_false_eq_true, indicator_of_notMem]
          have hnot : (x, t) ∉ tsupport g := fun hmem ↦
            ht (Ioo_subset_Ioc_self (hg_sub hmem).2)
          rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul]
      · simp only [hx, not_false_eq_true, indicator_of_notMem]
        refine integral_eq_zero_of_ae (Filter.Eventually.of_forall fun t ↦ ?_)
        have hnot : (x, t) ∉ tsupport g := fun hmem ↦ hx (hg_sub hmem).1
        change g (x, t) • uncurry r (x, t) = 0
        rw [image_eq_zero_of_notMem_tsupport hnot, zero_smul]
    rw [hswap]
    simp_rw [← intervalIntegral.integral_of_le hT.le]
    exact hzero
  have hae_res : uncurry r =ᵐ[volume.restrict (Ω ×ˢ Ioo 0 T)] 0 := by
    rw [EventuallyEq, ae_restrict_iff' hU.measurableSet]
    exact hae
  have heq_on : EqOn (uncurry r) 0 (Ω ×ˢ Ioo 0 T) :=
    Measure.eqOn_of_ae_eq hae_res hr.continuousOn continuousOn_const
      (by rw [hU.interior_eq]; exact subset_closure)
  intro x hx t ht
  exact heq_on (mk_mem_prod hx ht)

/-- Initial-slice variational lemma on $\Omega \times \{0\}$: if a continuous initial residual
`r₀` integrates to zero against $\varphi(\cdot, 0)$ for every smooth compactly supported space-time
variation $\varphi$ vanishing at $t = T$ and on $\partial\Omega \times \mathbb{R}$, then `r₀`
vanishes pointwise on $\Omega$. -/
theorem eq_zero_on_initial_of_integral_eq_zero
    {Ω : Set (EuclideanSpace ℝ (Fin 3))} (hΩ : IsOpen Ω)
    {T : ℝ} (hT : 0 < T)
    {r₀ : EuclideanSpace ℝ (Fin 3) → ℝ} (hr₀ : Continuous r₀)
    (hvar : ∀ φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ,
      ContDiff ℝ ∞ (uncurry φ) → HasCompactSupport (uncurry φ) →
      (∀ x, φ x T = 0) → (∀ x ∈ frontier Ω, ∀ t, φ x t = 0) →
      (∫ x in Ω, r₀ x * φ x 0) = 0) :
    ∀ x ∈ Ω, r₀ x = 0 := by
  obtain ⟨ψ, hψ_smooth, _, _, hψ_out, hψ_in, _⟩ :=
    TauCeti.exists_contDiff_plateau (a := -(T / 2)) (b := T / 2) (δ := T / 4) (by linarith)
  have hψ0 : ψ 0 = 1 := hψ_in 0 ⟨by linarith, by linarith⟩
  have hψT : ψ T = 0 := hψ_out T (fun hmem ↦ by linarith [hmem.2])
  have hψ_supp : HasCompactSupport ψ :=
    HasCompactSupport.intro isCompact_Icc fun t ht ↦
      hψ_out t (fun hmem ↦ ht (Ioo_subset_Icc_self hmem))
  have hae : ∀ᵐ x ∂volume, x ∈ Ω → r₀ x = 0 := by
    refine hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero
      ((hr₀.locallyIntegrable (μ := volume)).locallyIntegrableOn Ω)
      fun g hg_smooth hg_supp hg_sub ↦ ?_
    let φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ := fun x t ↦ g x * ψ t
    have hφ_smooth : ContDiff ℝ ∞ (uncurry φ) :=
      (hg_smooth.comp contDiff_fst).mul (hψ_smooth.comp contDiff_snd)
    have hφ_supp : HasCompactSupport (uncurry φ) := by
      refine HasCompactSupport.intro (hg_supp.isCompact.prod hψ_supp.isCompact) fun p hp ↦ ?_
      change g p.1 * ψ p.2 = 0
      by_cases hp1 : p.1 ∈ tsupport g
      · have hp2 : p.2 ∉ tsupport ψ := fun h2 ↦ hp ⟨hp1, h2⟩
        rw [image_eq_zero_of_notMem_tsupport hp2, mul_zero]
      · rw [image_eq_zero_of_notMem_tsupport hp1, zero_mul]
    have hφT : ∀ x, φ x T = 0 := fun x ↦ by simp [φ, hψT]
    have hφ_bdry : ∀ x ∈ frontier Ω, ∀ t, φ x t = 0 := by
      intro x hxf t
      have hxnotΩ : x ∉ Ω := by
        rw [← hΩ.interior_eq]
        exact hxf.2
      have hxnot : x ∉ tsupport g := fun hmem ↦ hxnotΩ (hg_sub hmem)
      simp [φ, image_eq_zero_of_notMem_tsupport hxnot]
    have hzero := hvar φ hφ_smooth hφ_supp hφT hφ_bdry
    have hint_eq : (∫ x, g x • r₀ x) = ∫ x in Ω, r₀ x * φ x 0 := by
      rw [← integral_indicator hΩ.measurableSet]
      congr 1 with x
      by_cases hx : x ∈ Ω
      · simp [hx, φ, hψ0, mul_comm]
      · simp only [hx, not_false_eq_true, indicator_of_notMem]
        have hxnot : x ∉ tsupport g := fun hmem ↦ hx (hg_sub hmem)
        rw [image_eq_zero_of_notMem_tsupport hxnot, zero_smul]
    rw [hint_eq]
    exact hzero
  have hae_res : r₀ =ᵐ[volume.restrict Ω] 0 := by
    rw [EventuallyEq, ae_restrict_iff' hΩ.measurableSet]
    exact hae
  have heq_on : EqOn r₀ 0 Ω :=
    Measure.eqOn_of_ae_eq hae_res hr₀.continuousOn continuousOn_const
      (by rw [hΩ.interior_eq]; exact subset_closure)
  intro x hx
  exact heq_on hx

end Papers.arxiv_2310_03201
