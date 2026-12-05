module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Bessonov, "On rate of convergence for
   universality limits", arXiv:2306.13722v1, https://arxiv.org/abs/2306.13722. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.MeasureTheory.Measure.MeasureTheory.PreciseRepresentative
public import PaperLib.Analysis.OrthogonalPolynomials.SzegoEntropy
public import Papers.arxiv_2306_13722.ContourGeometry
public import Papers.arxiv_2306_13722.SchurWall

import PaperLib.Analysis.OrthogonalPolynomials.CircleFatou
import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.RieszMarkovKakutani.Real
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Topology.Algebra.Polynomial
import TauCeti.Analysis.Complex.Poisson.Integral

/-!
# Radial Poisson Limits, Contour Endpoint Wrappers, and Boundary-Disk Bounds

Develops the measure-theoretic and contour-analytic foundations used in the proof of Theorem 1 of
Roman Bessonov, *On rate of convergence for universality limits*
(`arXiv:2306.13722v1`), proved under standard Lean axioms:

1. **Radial Poisson boundary limits** (`\eqref{eq22}`–`\eqref{eq24}`, Section 1, lines 88–97):
   almost everywhere vanishing of radial Poisson integrals of singular finite Borel measures on
   `Circle`, almost everywhere and pointwise Lebesgue-point radial recovery of `L¹(Circle)`
   densities, and deterministic `szegoEntropy μ (r * ζ) → 0` under `\eqref{eq22}`–`\eqref{eq24}`.
2. **Literal `L¹(Circle)` contour endpoint selection** (Lemma 4, Section 2, lines
   262–329): `hardyOne_contourGamma_bound` for arbitrary `Integrable` functions `h : Circle → ℝ`
   without assuming global pointwise nonnegativity.
3. **Radial Poisson Harnack comparison and entropy supremum guards**: radial comparison
   `poissonKernel_radial_le_of_le`, radial Harnack–Jensen entropy scaling
   `radial_szegoEntropy_scale_le`, and `bddAbove_and_nonempty_sqrt_szegoEntropy_image` for the
   supremum in `\eqref{eq11}`.
4. **Uniform perturbed-polynomial bounds on closed boundary disks** (`closedBall_perturbed_bounds`):
   extending Lemma 6 across `contourGammaStar` and `contourOmega` via reflection
   and the maximum modulus principle to control `opucPerturbedPhiStar` and `perturbedBlaschke` on
   `closedBall ζ ((23 / 25) * (1 - r))`.

## Main declarations

* `Papers.arxiv_2306_13722.ae_tendsto_integral_poissonKernel_of_mutuallySingular`,
  `Papers.arxiv_2306_13722.ae_tendsto_integral_poissonKernel_of_integrable`,
  `Papers.arxiv_2306_13722.tendsto_integral_mul_poissonKernel_radial_of_isLebesguePoint`,
  `Papers.arxiv_2306_13722.tendsto_szegoEntropy_radial_of_poisson_limits`:
  almost everywhere and deterministic Lebesgue-point radial Poisson limits `\eqref{eq22}`–
  `\eqref{eq24}` and pointwise convergence `szegoEntropy μ (r * ζ) → 0`.
* `Papers.arxiv_2306_13722.hardyOne_contourGamma_bound`:
  literal `L¹(Circle)` wrapper for Lemma 4.
* `Papers.arxiv_2306_13722.poissonKernel_radial_le_of_le`,
  `Papers.arxiv_2306_13722.radial_szegoEntropy_scale_le`,
  `Papers.arxiv_2306_13722.bddAbove_and_nonempty_sqrt_szegoEntropy_image`:
  radial Poisson comparison, radial entropy scaling, and `sSup` nonemptiness/`BddAbove` guard.
* `Papers.arxiv_2306_13722.closedBall_perturbed_bounds`:
  uniform nonvanishing and norm bounds on `closedBall ζ ((23 / 25) * (1 - r))` for perturbed
  Szegő polynomials and Blaschke ratios.

## Source correspondence

`RatesArxiv.tex` (`arXiv:2306.13722v1`):
* Section 1, `\eqref{eq22}`–`\eqref{eq24}` (lines 88–97):
  `ae_tendsto_integral_poissonKernel_of_mutuallySingular`,
  `ae_tendsto_integral_poissonKernel_of_integrable`,
  `tendsto_integral_mul_poissonKernel_radial_of_isLebesguePoint`,
  `tendsto_szegoEntropy_radial_of_poisson_limits`.
* Section 1, Theorem 1 (`\label{t1}`, lines 100–106):
  `bddAbove_and_nonempty_sqrt_szegoEntropy_image`, `radial_szegoEntropy_scale_le`.
* Section 2, Lemma 4 (`\label{l1}`, lines 262–329): `hardyOne_contourGamma_bound`.
* Section 2, Lemma 6 and maximum-modulus extension (lines 394–450):
  `closedBall_perturbed_bounds`.

## Formalization Notes

See `ContourGeometry.lean` and `README.md#formalization-notes` for the strict sub-band endpoint
selection giving the
inner-disk inclusion `closedBall ζ ((23 / 25) * (1 - r)) ⊆ contourOmega ξm ξp r`.
-/

public section

noncomputable section

open Complex Filter Finset MeasureTheory Metric Polynomial Real Set Topology
open PaperLib.MeasureTheory
open scoped ComplexConjugate ENNReal

namespace Papers.arxiv_2306_13722

/-! ### 1. Radial Poisson Limits for Singular Measures and `L¹(Circle)` Densities -/

section RadialPoissonLimits

/-- Vanishing of the radial Poisson integral of a finite Borel measure on `Circle` mutually
singular with respect to normalized Haar measure `circleLebesgueMeasure` at `circleLebesgueMeasure`-
almost every point on `Circle`. -/
theorem ae_tendsto_integral_poissonKernel_of_mutuallySingular
    (ν : Measure Circle) [IsFiniteMeasure ν]
    (hν : Measure.MutuallySingular ν circleLebesgueMeasure) :
    ∀ᵐ ζ : Circle ∂circleLebesgueMeasure,
      Tendsto (fun r : ℝ ↦ ∫ ξ : Circle, poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ) ∂ν)
        (𝓝[<] 1) (𝓝 0) := by
  filter_upwards [tendsto_integral_poissonKernel_radial_ae ν,
    Measure.rnDeriv_eq_zero_of_mutuallySingular hν Measure.AbsolutelyContinuous.rfl] with ζ hlim h0
  simpa [h0] using hlim

/-- Almost everywhere radial Poisson recovery of an `L¹(circleLebesgueMeasure)` function on
`Circle`. -/
theorem ae_tendsto_integral_poissonKernel_of_integrable
    {f : Circle → ℝ} (hf : Integrable f circleLebesgueMeasure) :
    ∀ᵐ ζ : Circle ∂circleLebesgueMeasure,
      Tendsto (fun r : ℝ ↦
          ∫ ξ : Circle, f ξ * poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ) ∂circleLebesgueMeasure)
        (𝓝[<] 1) (𝓝 (f ζ)) := by
  obtain ⟨g, hg_meas, hg_ae⟩ := hf.aemeasurable
  have hg_int : Integrable g circleLebesgueMeasure := hf.congr hg_ae
  let g_pos : Circle → ℝ := fun ξ ↦ max (g ξ) 0
  let g_neg : Circle → ℝ := fun ξ ↦ max (-g ξ) 0
  let ν_pos : Measure Circle :=
    circleLebesgueMeasure.withDensity (fun ξ : Circle ↦ ENNReal.ofReal (g_pos ξ))
  let ν_neg : Measure Circle :=
    circleLebesgueMeasure.withDensity (fun ξ : Circle ↦ ENNReal.ofReal (g_neg ξ))
  have hg_pos_meas : Measurable (fun ξ : Circle ↦ ENNReal.ofReal (g_pos ξ)) :=
    (hg_meas.max measurable_const).ennreal_ofReal
  have hg_neg_meas : Measurable (fun ξ : Circle ↦ ENNReal.ofReal (g_neg ξ)) :=
    (hg_meas.neg.max measurable_const).ennreal_ofReal
  have hg_pos_int : Integrable g_pos circleLebesgueMeasure := hg_int.pos_part
  have hg_neg_int : Integrable g_neg circleLebesgueMeasure := hg_int.neg_part
  let _ : IsFiniteMeasure ν_pos := isFiniteMeasure_withDensity_ofReal hg_pos_int.hasFiniteIntegral
  let _ : IsFiniteMeasure ν_neg := isFiniteMeasure_withDensity_ofReal hg_neg_int.hasFiniteIntegral
  filter_upwards [hg_ae, tendsto_integral_poissonKernel_radial_ae ν_pos,
    tendsto_integral_poissonKernel_radial_ae ν_neg,
    Measure.rnDeriv_withDensity circleLebesgueMeasure hg_pos_meas,
    Measure.rnDeriv_withDensity circleLebesgueMeasure hg_neg_meas] with
      ζ hfg hlim_p hlim_n hrn_p hrn_n
  have hp_val : (ν_pos.rnDeriv circleLebesgueMeasure ζ).toReal = g_pos ζ := by
    have h' : ν_pos.rnDeriv circleLebesgueMeasure ζ = ENNReal.ofReal (g_pos ζ) := hrn_p
    rw [h', ENNReal.toReal_ofReal (le_max_right _ _)]
  have hn_val : (ν_neg.rnDeriv circleLebesgueMeasure ζ).toReal = g_neg ζ := by
    have h' : ν_neg.rnDeriv circleLebesgueMeasure ζ = ENNReal.ofReal (g_neg ζ) := hrn_n
    rw [h', ENNReal.toReal_ofReal (le_max_right _ _)]
  rw [hp_val] at hlim_p
  rw [hn_val] at hlim_n
  have hsub := hlim_p.sub hlim_n
  rw [show g_pos ζ - g_neg ζ = f ζ by
    dsimp [g_pos, g_neg]; rw [max_zero_sub_max_neg_zero_eq_self, hfg]] at hsub
  refine hsub.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  have hz : ‖(r : ℂ) * (ζ : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, Circle.norm_coe, mul_one]
    exact hr.2
  have hnot : (r : ℂ) * (ζ : ℂ) ∉ sphere (0 : ℂ) 1 := fun hm ↦ by
    rw [mem_sphere_zero_iff_norm] at hm; exact hz.ne hm
  have hP_cont : Continuous (fun ξ : Circle ↦ poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ)) :=
    (TauCeti.continuousOn_poissonKernel hnot).comp_continuous continuous_subtype_val
      fun ξ ↦ mem_sphere_zero_iff_norm.mpr (Circle.norm_coe ξ)
  obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hP_cont.continuousOn
  have hp_eq : ∫ ξ : Circle, poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ) ∂ν_pos =
      ∫ ξ : Circle, g_pos ξ * poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ)
        ∂circleLebesgueMeasure := by
    rw [integral_withDensity_eq_integral_toReal_smul hg_pos_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    change (ENNReal.ofReal (g_pos ξ)).toReal * _ = _
    rw [ENNReal.toReal_ofReal (le_max_right _ _)]
  have hn_eq : ∫ ξ : Circle, poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ) ∂ν_neg =
      ∫ ξ : Circle, g_neg ξ * poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ)
        ∂circleLebesgueMeasure := by
    rw [integral_withDensity_eq_integral_toReal_smul hg_neg_meas
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    change (ENNReal.ofReal (g_neg ξ)).toReal * _ = _
    rw [ENNReal.toReal_ofReal (le_max_right _ _)]
  have hint_p : Integrable
      (fun ξ : Circle ↦ g_pos ξ * poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ))
      circleLebesgueMeasure := by
    have heq : (fun ξ : Circle ↦ g_pos ξ * poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ)) =
        fun ξ : Circle ↦ poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ) * g_pos ξ := by
      ext ξ; ring
    rw [heq]
    exact hg_pos_int.bdd_mul hP_cont.aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ hB ξ (mem_univ ξ))
  have hint_n : Integrable
      (fun ξ : Circle ↦ g_neg ξ * poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ))
      circleLebesgueMeasure := by
    have heq : (fun ξ : Circle ↦ g_neg ξ * poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ)) =
        fun ξ : Circle ↦ poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ) * g_neg ξ := by
      ext ξ; ring
    rw [heq]
    exact hg_neg_int.bdd_mul hP_cont.aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ hB ξ (mem_univ ξ))
  rw [hp_eq, hn_eq, ← integral_sub hint_p hint_n]
  refine integral_congr_ae ?_
  filter_upwards [hg_ae] with ξ hξ
  dsimp only [g_pos, g_neg]
  rw [← sub_mul, max_zero_sub_max_neg_zero_eq_self, hξ]

/-- Pointwise radial Poisson recovery for an `L¹(circleLebesgueMeasure)` function on `Circle` at
every Lebesgue point `θ₀` of its `Circle.exp` pullback, converging to its precise representative. -/
theorem tendsto_integral_mul_poissonKernel_radial_of_isLebesguePoint
    {f : Circle → ℝ} (hf : Integrable f circleLebesgueMeasure) {θ₀ : ℝ}
    (hx₀ : IsLebesguePoint (volume : Measure ℝ) (fun θ : ℝ ↦ f (Circle.exp θ)) θ₀) :
    let L : ℝ := preciseRep (volume : Measure ℝ) (fun θ : ℝ ↦ f (Circle.exp θ)) θ₀
    Tendsto (fun r : ℝ ↦
        ∫ ξ : Circle, f ξ * poissonKernel 0 ((r : ℂ) * (Circle.exp θ₀ : ℂ)) (ξ : ℂ)
          ∂circleLebesgueMeasure)
      (𝓝[<] 1) (𝓝 L) :=
  MeasureTheory.tendsto_integral_mul_poissonKernel_radial_of_isLebesguePoint hf hx₀

/-- Deterministic radial vanishing of Szegő relative entropy at any point `ζ : Circle` where the
singular Poisson integral vanishes, the density Poisson integral converges to `w ζ > 0`, and the
log-density Poisson integral converges to `log (w ζ)`. -/
theorem tendsto_szegoEntropy_radial_of_poisson_limits
    {μ : Measure Circle} [IsFiniteMeasure μ] {ζ : Circle}
    {w₀ : ℝ} (hw₀_pos : 0 < w₀)
    (hsing : Tendsto (fun r : ℝ ↦
        ∫ ξ : Circle, poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ)
          ∂(μ.singularPart circleLebesgueMeasure))
      (𝓝[<] 1) (𝓝 0))
    (habs : Tendsto (fun r : ℝ ↦
        ∫ ξ : Circle, (μ.rnDeriv circleLebesgueMeasure ξ).toReal *
            poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ) ∂circleLebesgueMeasure)
      (𝓝[<] 1) (𝓝 w₀))
    (hlog : Tendsto (fun r : ℝ ↦
        ∫ ξ : Circle, Real.log (μ.rnDeriv circleLebesgueMeasure ξ).toReal *
            poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ) ∂circleLebesgueMeasure)
      (𝓝[<] 1) (𝓝 (Real.log w₀))) :
    Tendsto (fun r : ℝ ↦ szegoEntropy μ ((r : ℂ) * (ζ : ℂ))) (𝓝[<] 1) (𝓝 0) := by
  let m : Measure Circle := circleLebesgueMeasure
  let μ_s : Measure Circle := μ.singularPart m
  let w : Circle → ℝ := fun ξ ↦ (μ.rnDeriv m ξ).toReal
  have hμ_eq : m.withDensity (μ.rnDeriv m) + μ_s = μ :=
    (add_comm _ _).trans (μ.haveLebesgueDecomposition_add m).symm
  have hμ_tot : Tendsto (fun r : ℝ ↦
      ∫ ξ : Circle, poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ) ∂μ)
      (𝓝[<] 1) (𝓝 w₀) := by
    have hadd := habs.add hsing
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
    have hz : ‖(r : ℂ) * (ζ : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le, Circle.norm_coe ζ, mul_one]
      exact hr.2
    have hnot : (r : ℂ) * (ζ : ℂ) ∉ sphere (0 : ℂ) 1 := fun hm ↦ by
      rw [mem_sphere_zero_iff_norm] at hm; exact hz.ne hm
    have hP_cont : Continuous (fun ξ : Circle ↦ poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ)) :=
      (TauCeti.continuousOn_poissonKernel hnot).comp_continuous continuous_subtype_val
        fun ξ ↦ mem_sphere_zero_iff_norm.mpr (Circle.norm_coe ξ)
    have hP_ac : Integrable (fun ξ : Circle ↦ poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ))
        (m.withDensity (μ.rnDeriv m)) :=
      hP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hP_s : Integrable (fun ξ : Circle ↦ poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ)) μ_s :=
      hP_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h_split : ∫ ξ : Circle, poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ) ∂μ =
        (∫ ξ : Circle, poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ)
          ∂(m.withDensity (μ.rnDeriv m))) +
          ∫ ξ : Circle, poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ) ∂μ_s := by
      conv_lhs => rw [← hμ_eq]
      exact integral_add_measure hP_ac hP_s
    have h_wd : ∫ ξ : Circle, poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ)
          ∂(m.withDensity (μ.rnDeriv m)) =
        ∫ ξ : Circle, w ξ * poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ) ∂m :=
      integral_withDensity_eq_integral_toReal_smul (Measure.measurable_rnDeriv _ _)
        (Measure.rnDeriv_lt_top μ m) (fun ξ : Circle ↦ poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ))
    rw [h_split, h_wd]
  have hlog_tot : Tendsto (fun r : ℝ ↦
      Real.log (∫ ξ : Circle, poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ) ∂μ))
      (𝓝[<] 1) (𝓝 (Real.log w₀)) :=
    (Real.continuousAt_log hw₀_pos.ne').tendsto.comp hμ_tot
  have hdiff := hlog_tot.sub hlog
  rw [sub_self] at hdiff
  refine hdiff.congr' ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one : (0 : ℝ) < 1)] with r hr
  rfl

/-- Deterministic radial vanishing of Szegő relative entropy at a point `Circle.exp θ₀` where the
singular Poisson integral vanishes and `θ₀` is a common Lebesgue point of `w` and `log w` with
positive density representative `w₀ > 0`. -/
theorem tendsto_szegoEntropy_radial_of_isLebesguePoint
    {μ : Measure Circle} [IsFiniteMeasure μ] (hμ : IsSzegoMeasure μ) {θ₀ : ℝ}
    (hw_int : Integrable (fun ξ : Circle ↦ (μ.rnDeriv circleLebesgueMeasure ξ).toReal)
      circleLebesgueMeasure)
    (hw_lp : IsLebesguePoint (volume : Measure ℝ)
      (fun θ : ℝ ↦ (μ.rnDeriv circleLebesgueMeasure (Circle.exp θ)).toReal) θ₀)
    (hlog_lp : IsLebesguePoint (volume : Measure ℝ)
      (fun θ : ℝ ↦ Real.log (μ.rnDeriv circleLebesgueMeasure (Circle.exp θ)).toReal) θ₀)
    (hw₀_pos : 0 < preciseRep (volume : Measure ℝ)
      (fun θ : ℝ ↦ (μ.rnDeriv circleLebesgueMeasure (Circle.exp θ)).toReal) θ₀)
    (hlog_eq : preciseRep (volume : Measure ℝ)
      (fun θ : ℝ ↦ Real.log (μ.rnDeriv circleLebesgueMeasure (Circle.exp θ)).toReal) θ₀ =
      Real.log (preciseRep (volume : Measure ℝ)
        (fun θ : ℝ ↦ (μ.rnDeriv circleLebesgueMeasure (Circle.exp θ)).toReal) θ₀))
    (hsing : Tendsto (fun r : ℝ ↦
        ∫ ξ : Circle, poissonKernel 0 ((r : ℂ) * (Circle.exp θ₀ : ℂ)) (ξ : ℂ)
          ∂(μ.singularPart circleLebesgueMeasure))
      (𝓝[<] 1) (𝓝 0)) :
    Tendsto (fun r : ℝ ↦ szegoEntropy μ ((r : ℂ) * (Circle.exp θ₀ : ℂ))) (𝓝[<] 1) (𝓝 0) := by
  refine tendsto_szegoEntropy_radial_of_poisson_limits hw₀_pos hsing
    (tendsto_integral_mul_poissonKernel_radial_of_isLebesguePoint hw_int hw_lp) ?_
  rw [← hlog_eq]
  exact tendsto_integral_mul_poissonKernel_radial_of_isLebesguePoint hμ.2 hlog_lp

end RadialPoissonLimits

/-! ### 2. Literal `L¹(Circle)` Wrapper for Contour Endpoint Selection -/

section ContourEndpointWrapper

private lemma conj_circle_mul (ζ : Circle) : starRingEnd ℂ (ζ : ℂ) * (ζ : ℂ) = 1 := by
  rw [Complex.conj_mul', Circle.norm_coe, Complex.ofReal_one, one_pow]

private lemma ae_volume_Ioc_of_ae_circleLebesgueMeasure {P : Circle → Prop}
    (hP : ∀ᵐ ξ : Circle ∂circleLebesgueMeasure, P ξ) :
    ∀ᵐ θ : ℝ ∂(volume.restrict (Ioc 0 (2 * π))),
      P ⟨Complex.unitCircleParam θ, mem_sphere_zero_iff_norm.mpr (norm_unitCircleParam θ)⟩ := by
  obtain ⟨M, hM_sub, hM_meas, hM0⟩ := exists_measurable_superset_of_null (ae_iff.mp hP)
  have hset_sph : MeasurableSet (sphere (0 : ℂ) 1) := isClosed_sphere.measurableSet
  let fcoe : Circle → ℂ := fun u ↦ (u : ℂ)
  have hfcoe_emb : MeasurableEmbedding fcoe := MeasurableEmbedding.subtype_coe hset_sph
  set S : Set ℂ := fcoe '' M
  have hS_meas : MeasurableSet S := hfcoe_emb.measurableSet_image.mpr hM_meas
  have hmap_eq : Complex.unitCircleMeasure = circleLebesgueMeasure.map fcoe := by
    let _ : IsProbabilityMeasure Complex.unitCircleMeasure :=
      Complex.isProbabilityMeasure_unitCircleMeasure
    let _ : IsFiniteMeasure (circleLebesgueMeasure.map fcoe) :=
      circleLebesgueMeasure.isFiniteMeasure_map fcoe
    refine Measure.ext_of_integral_eq_on_compactlySupported fun φ ↦ ?_
    have him : ∫ x : ℂ, φ x ∂(circleLebesgueMeasure.map fcoe) =
        ∫ u : Circle, φ (fcoe u) ∂circleLebesgueMeasure :=
      integral_map hfcoe_emb.measurable.aemeasurable φ.continuous.aestronglyMeasurable
    rw [him, Complex.integral_unitCircleMeasure_eq_circleLebesgueMeasure (fun z ↦ φ z)]
  have hS0 : Complex.unitCircleMeasure S = 0 := by
    rw [hmap_eq, Measure.map_apply hfcoe_emb.measurable hS_meas,
      hfcoe_emb.injective.preimage_image]
    exact hM0
  rw [Complex.unitCircleMeasure_def, smul_apply, smul_eq_mul,
    Measure.map_apply Complex.measurable_unitCircleParam hS_meas] at hS0
  have hinv_ne : ENNReal.ofReal (2 * π)⁻¹ ≠ 0 :=
    ENNReal.ofReal_ne_zero_iff.mpr (inv_pos.mpr Real.two_pi_pos)
  have hpre0 : (volume.restrict (Ioc 0 (2 * π))) (Complex.unitCircleParam ⁻¹' S) = 0 :=
    (mul_eq_zero.mp hS0).resolve_left hinv_ne
  rw [ae_iff]
  refine measure_mono_null (fun θ hθ ↦ ?_) hpre0
  exact ⟨⟨Complex.unitCircleParam θ, mem_sphere_zero_iff_norm.mpr (norm_unitCircleParam θ)⟩,
    hM_sub hθ, rfl⟩

private lemma isInUnitDiskHardyOne_clamp_boundary {f : ℂ → ℂ} (hf : Complex.IsInUnitDiskHardyOne f)
    {g : Circle → ℝ} (hg_nn : ∀ ξ : Circle, 0 ≤ g ξ)
    (hf_le : ∀ᵐ ξ : Circle ∂circleLebesgueMeasure, ‖f (ξ : ℂ)‖ ≤ g ξ) :
    let f₁ : ℂ → ℂ := fun z ↦
      if hz : ‖z‖ = 1 then
        if ‖f z‖ ≤ g ⟨z, mem_sphere_zero_iff_norm.mpr hz⟩ then f z else 0
      else f z
    Complex.IsInUnitDiskHardyOne f₁ ∧
      (∀ ξ : Circle, ‖f₁ (ξ : ℂ)‖ ≤ g ξ) ∧
      (∀ z : ℂ, ‖z‖ < 1 → f₁ z = f z) := by
  intro f₁
  have hf₁_in : ∀ z : ℂ, ‖z‖ < 1 → f₁ z = f z := fun z hz ↦ by
    dsimp [f₁]; rw [dite_eq_right_of_eq_false (eq_false hz.ne)]
  have hf₁_ae : (fun θ : ℝ ↦ f₁ (Complex.unitCircleParam θ)) =ᵐ[volume.restrict (Ioc 0 (2 * π))]
      fun θ : ℝ ↦ f (Complex.unitCircleParam θ) := by
    filter_upwards [ae_volume_Ioc_of_ae_circleLebesgueMeasure hf_le] with θ hθ
    dsimp [f₁]
    rw [dite_eq_left_of_eq_true (eq_true (Complex.norm_unitCircleParam θ)),
      ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot hθ)]
  refine ⟨⟨?_, ?_, ?_, ?_, ?_⟩, fun ξ ↦ ?_, hf₁_in⟩
  · exact hf.differentiableOn.congr fun z hz ↦ hf₁_in z (Complex.mem_openUnitDisk_iff.mp hz)
  · obtain ⟨M, hM⟩ := hf.exists_norm_bound
    refine ⟨M, fun r hr0 hr1 ↦ ?_⟩
    have heq : ∀ θ : ℝ, ‖f₁ ((r : ℂ) * Complex.unitCircleParam θ)‖ =
        ‖f ((r : ℂ) * Complex.unitCircleParam θ)‖ := fun θ ↦ by
      rw [hf₁_in]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0.le,
        Complex.norm_unitCircleParam, mul_one]
      exact hr1
    simp_rw [heq]
    exact hM r hr0 hr1
  · exact hf.aestronglyMeasurable.congr hf₁_ae.symm
  · exact hf.integrableOn_norm.congr (hf₁_ae.symm.mono fun θ hθ ↦ congrArg norm hθ)
  · refine hf.tendsto_radial_L1.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with r hr
    have hcong : (fun θ : ℝ ↦
          ‖f ((r : ℂ) * Complex.unitCircleParam θ) - f (Complex.unitCircleParam θ)‖) =ᵐ[
            volume.restrict (Ioc 0 (2 * π))]
          fun θ : ℝ ↦
            ‖f₁ ((r : ℂ) * Complex.unitCircleParam θ) - f₁ (Complex.unitCircleParam θ)‖ := by
      filter_upwards [hf₁_ae] with θ hθ
      have h1 : f₁ ((r : ℂ) * Complex.unitCircleParam θ) =
          f ((r : ℂ) * Complex.unitCircleParam θ) := by
        apply hf₁_in
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le,
          Complex.norm_unitCircleParam, mul_one]
        exact hr.2
      rw [h1, hθ]
    change (∫ θ in (0 : ℝ)..(2 * π),
        ‖f ((r : ℂ) * Complex.unitCircleParam θ) - f (Complex.unitCircleParam θ)‖) =
      ∫ θ in (0 : ℝ)..(2 * π),
        ‖f₁ ((r : ℂ) * Complex.unitCircleParam θ) - f₁ (Complex.unitCircleParam θ)‖
    rw [intervalIntegral.integral_of_le Real.two_pi_pos.le,
      intervalIntegral.integral_of_le Real.two_pi_pos.le]
    exact integral_congr_ae hcong
  · dsimp [f₁]
    rw [dite_eq_left_of_eq_true (eq_true (Circle.norm_coe ξ))]
    split_ifs with h2
    · exact h2
    · rw [norm_zero]; exact hg_nn ξ

private lemma dist_lt_two_and_inShorterClosedArc_of_angles (zeta : Circle) {θm θp : ℝ}
    (hθm : θm ∈ Ioo 0 (π / 3)) (hθp : θp ∈ Ioo 0 (π / 3)) :
    let ξm : Circle := zeta * Circle.exp (-θm)
    let ξp : Circle := zeta * Circle.exp θp
    ‖(ξp : ℂ) - (ξm : ℂ)‖ < 2 ∧ InShorterClosedArc ξm ξp zeta := by
  intro ξm ξp
  set α : ℝ := (θm + θp) / 2
  set β : ℝ := (θp - θm) / 2
  have hα_pos : 0 < α := by dsimp [α]; linarith [hθm.1, hθp.1]
  have hα_lt : α < π / 3 := by dsimp [α]; linarith [hθm.2, hθp.2]
  have hβ_abs : |β| ≤ α := abs_le.mpr ⟨by dsimp [α, β]; linarith [hθm.1, hθp.1],
    by dsimp [α, β]; linarith [hθm.1, hθp.1]⟩
  have hcos_pos : 0 < Real.cos α :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  set μC : Circle := zeta * Circle.exp β
  have hsum_eq : (ξm : ℂ) + (ξp : ℂ) = ((2 * Real.cos α : ℝ) : ℂ) * (μC : ℂ) := by
    have h1 : (Circle.exp (-α) : ℂ) * (Circle.exp β : ℂ) = (Circle.exp (-θm) : ℂ) := by
      rw [Circle.coe_exp, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_add]
      congr 1; dsimp [α, β]; push_cast; ring
    have h2 : (Circle.exp α : ℂ) * (Circle.exp β : ℂ) = (Circle.exp θp : ℂ) := by
      rw [Circle.coe_exp, Circle.coe_exp, Circle.coe_exp, ← Complex.exp_add]
      congr 1; dsimp [α, β]; push_cast; ring
    have hcos_c : ((2 * Real.cos α : ℝ) : ℂ) =
        (Circle.exp (-α) : ℂ) + (Circle.exp α : ℂ) := by
      rw [Circle.coe_exp, Circle.coe_exp, Complex.exp_mul_I, Complex.exp_mul_I]
      push_cast
      rw [Complex.cos_neg, Complex.sin_neg]
      ring
    calc
      (ξm : ℂ) + (ξp : ℂ)
          = (zeta : ℂ) * ((Circle.exp (-θm) : ℂ) + (Circle.exp θp : ℂ)) := by
            rw [Circle.coe_mul, Circle.coe_mul, mul_add]
      _ = (zeta : ℂ) * (((Circle.exp (-α) : ℂ) + (Circle.exp α : ℂ)) *
            (Circle.exp β : ℂ)) := by rw [← h1, ← h2, add_mul]
      _ = ((2 * Real.cos α : ℝ) : ℂ) * (μC : ℂ) := by
            rw [← hcos_c, Circle.coe_mul]; ring
  have hnorm_sum : ‖(ξm : ℂ) + (ξp : ℂ)‖ = 2 * Real.cos α := by
    rw [hsum_eq, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      Circle.norm_coe μC, mul_one]
  have hpara : ‖(ξm : ℂ) + (ξp : ℂ)‖ ^ 2 + ‖(ξp : ℂ) - (ξm : ℂ)‖ ^ 2 = 4 := by
    have h1 := Complex.normSq_add (ξm : ℂ) (ξp : ℂ)
    have h2 := Complex.normSq_sub (ξm : ℂ) (ξp : ℂ)
    rw [norm_sub_rev (ξp : ℂ) (ξm : ℂ)]
    simp only [Complex.normSq_eq_norm_sq, Circle.norm_coe ξm, Circle.norm_coe ξp] at h1 h2 ⊢
    linarith
  have hnorm_sub : ‖(ξp : ℂ) - (ξm : ℂ)‖ = 2 * Real.sin α := by
    have hsin_nn : 0 ≤ Real.sin α :=
      (Real.sin_pos_of_pos_of_lt_pi hα_pos (by linarith [Real.pi_pos])).le
    rw [hnorm_sum] at hpara
    exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
      (by linarith [Real.sin_sq_add_cos_sq α])
  have hdist_lt2 : ‖(ξp : ℂ) - (ξm : ℂ)‖ < 2 := by
    rw [hnorm_sub]
    have hsin_lt : Real.sin α < Real.sin (π / 2) :=
      Real.sin_lt_sin_of_lt_of_le_pi_div_two (by linarith [Real.pi_pos]) le_rfl
        (by linarith [Real.pi_pos])
    rw [Real.sin_pi_div_two] at hsin_lt
    linarith
  refine ⟨hdist_lt2, ?_⟩
  have hmid : contourMidpoint ξm ξp = (μC : ℂ) := by
    rw [contourMidpoint_def, hnorm_sum, hsum_eq,
      mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (by positivity))]
  have hprod : starRingEnd ℂ (contourMidpoint ξm ξp) * (zeta : ℂ) =
      (Circle.exp (-β) : ℂ) := by
    rw [hmid, show (μC : ℂ) = (zeta : ℂ) * (Circle.exp β : ℂ) from Circle.coe_mul _ _,
      map_mul, show starRingEnd ℂ (Circle.exp β : ℂ) = (Circle.exp (-β) : ℂ) by
        rw [Circle.coe_exp, Circle.coe_exp, ← Complex.exp_conj]
        simp [Complex.conj_ofReal]]
    calc
      (starRingEnd ℂ (zeta : ℂ) * (Circle.exp (-β) : ℂ)) * (zeta : ℂ)
          = (starRingEnd ℂ (zeta : ℂ) * (zeta : ℂ)) * (Circle.exp (-β) : ℂ) := by ring
      _ = (Circle.exp (-β) : ℂ) := by
            rw [conj_circle_mul, one_mul]
  have hexp_neg : (Circle.exp (-β) : ℂ) = (Real.cos β : ℂ) - (Real.sin β : ℂ) * I := by
    rw [Circle.coe_exp, Complex.exp_mul_I, Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    ring
  have hre : (starRingEnd ℂ (contourMidpoint ξm ξp) * (zeta : ℂ)).re = Real.cos β := by
    rw [hprod, hexp_neg, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re,
      Complex.I_re, mul_zero, Complex.ofReal_im, Complex.I_im, mul_one, sub_zero, sub_zero]
  have him : |(starRingEnd ℂ (contourMidpoint ξm ξp) * (zeta : ℂ)).im| = Real.sin |β| := by
    have him0 : (starRingEnd ℂ (contourMidpoint ξm ξp) * (zeta : ℂ)).im = -Real.sin β := by
      rw [hprod, hexp_neg, Complex.sub_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re,
        Complex.I_im, mul_one, Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, zero_sub]
    rw [him0, abs_neg]
    rcases le_total 0 β with hβ0 | hβ0
    · rw [abs_of_nonneg hβ0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hβ0
        (by linarith [abs_of_nonneg hβ0 ▸ hβ_abs, Real.pi_pos]))]
    · have hsin_le : Real.sin β ≤ 0 := by
        have h := Real.sin_nonneg_of_nonneg_of_le_pi (neg_nonneg.mpr hβ0)
          (by linarith [abs_of_nonpos hβ0 ▸ hβ_abs, Real.pi_pos])
        rw [Real.sin_neg] at h; linarith
      rw [abs_of_nonpos hsin_le, abs_of_nonpos hβ0, Real.sin_neg]
  rw [inShorterClosedArc_def, hre, him, hnorm_sum, hnorm_sub]
  have hcos_β : Real.cos α ≤ Real.cos β := by
    rw [← Real.cos_abs β]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg β) (by linarith [Real.pi_pos]) hβ_abs
  have hsin_β : Real.sin |β| ≤ Real.sin α :=
    Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith [Real.pi_pos, abs_nonneg β])
      (by linarith [Real.pi_pos]) hβ_abs
  refine ⟨hcos_pos.le.trans hcos_β, ?_⟩
  calc
    (2 * Real.cos α / 2) * Real.sin |β| = Real.cos α * Real.sin |β| := by ring
    _ ≤ Real.cos β * Real.sin α :=
          mul_le_mul hcos_β hsin_β (Real.sin_nonneg_of_nonneg_of_le_pi (abs_nonneg β)
            (by linarith [Real.pi_pos])) (hcos_pos.le.trans hcos_β)
    _ = (2 * Real.sin α / 2) * Real.cos β := by ring

/-- Contour maximal arc-selection bound for `H¹(𝔻)`: there exists an absolute constant `C > 0`
such that for any integrable `h : Circle → ℝ` (not assumed globally nonnegative), `eta > 0`, and
`lam : ℂ` with `3 / 4 ≤ ‖lam‖ < 1` and `∫ ξ, h ξ * P_lam(ξ) dm(ξ) ≤ eta`, setting
`r = 2 * ‖lam‖ - 1` and `zeta = lam / ‖lam‖`, there exist `ξm, ξp : Circle` with `‖ξp - ξm‖ < 2`,
`InShorterClosedArc ξm ξp zeta`, and `1 - r ≤ ‖ξ_± - zeta‖ ≤ 2 * (1 - r)` such that every
`f ∈ H¹(𝔻)` satisfying `‖f‖ ≤ h` `circleLebesgueMeasure`-a.e. on `Circle` satisfies
`‖f z‖ ≤ C * eta` for all `z ∈ contourGamma ξm ξp r`. -/
theorem hardyOne_contourGamma_bound :
    ∃ C : ℝ, 0 < C ∧
      ∀ (h : Circle → ℝ), Integrable h circleLebesgueMeasure →
        ∀ (eta : ℝ), 0 < eta →
          ∀ (lam : ℂ) (hlam_lo : 3 / 4 ≤ ‖lam‖) (hlam_hi : ‖lam‖ < 1),
            (∫ ξ : Circle, h ξ * poissonKernel 0 lam (ξ : ℂ) ∂circleLebesgueMeasure ≤ eta) →
            let r : ℝ := 2 * ‖lam‖ - 1
            let zeta : Circle := ⟨lam / (‖lam‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
              rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg lam),
                div_self (by linarith)])⟩
            ∃ ξm ξp : Circle,
              ‖(ξp : ℂ) - (ξm : ℂ)‖ < 2 ∧
              InShorterClosedArc ξm ξp zeta ∧
              (1 - r ≤ ‖(ξm : ℂ) - (zeta : ℂ)‖ ∧
                ‖(ξm : ℂ) - (zeta : ℂ)‖ ≤ 2 * (1 - r)) ∧
              (1 - r ≤ ‖(ξp : ℂ) - (zeta : ℂ)‖ ∧
                ‖(ξp : ℂ) - (zeta : ℂ)‖ ≤ 2 * (1 - r)) ∧
              ∀ (f : ℂ → ℂ), Complex.IsInUnitDiskHardyOne f →
                (∀ᵐ ξ : Circle ∂circleLebesgueMeasure, ‖f (ξ : ℂ)‖ ≤ h ξ) →
                ∀ z ∈ contourGamma ξm ξp r, ‖f z‖ ≤ C * eta := by
  obtain ⟨C, hC, hArc⟩ := exists_arc_endpoints_norm_le_of_integral_poissonKernel_le
  refine ⟨C, hC, ?_⟩
  intro h hh_int eta heta lam hlam_lo hlam_hi h_int r zeta
  have hr_lo : 1 / 2 ≤ r := by dsimp [r]; linarith
  have hr_hi : r < 1 := by dsimp [r]; linarith
  by_cases hh_ae : ∀ᵐ ξ : Circle ∂circleLebesgueMeasure, 0 ≤ h ξ
  · let h_pos : Circle → ℝ := fun ξ ↦ max (h ξ) 0
    have hh_pos_nn : ∀ ξ : Circle, 0 ≤ h_pos ξ := fun ξ ↦ le_max_right _ _
    have hh_pos_int : Integrable h_pos circleLebesgueMeasure := hh_int.pos_part
    have hint_eq : ∫ ξ : Circle, h_pos ξ * poissonKernel 0 lam (ξ : ℂ) ∂circleLebesgueMeasure =
        ∫ ξ : Circle, h ξ * poissonKernel 0 lam (ξ : ℂ) ∂circleLebesgueMeasure := by
      refine integral_congr_ae ?_
      filter_upwards [hh_ae] with ξ hξ
      dsimp [h_pos]
      rw [max_eq_left hξ]
    obtain ⟨θm, hθm, θp, hθp, hm_bd, hp_bd, hgamma⟩ :=
      hArc h_pos hh_pos_nn hh_pos_int eta heta lam hlam_lo hlam_hi (hint_eq.trans_le h_int)
    let ξm : Circle := zeta * Circle.exp (-θm)
    let ξp : Circle := zeta * Circle.exp θp
    obtain ⟨hdist, harc⟩ := dist_lt_two_and_inShorterClosedArc_of_angles zeta hθm hθp
    refine ⟨ξm, ξp, hdist, harc, ⟨hm_bd.1, by linarith [hm_bd.2]⟩,
      ⟨hp_bd.1, by linarith [hp_bd.2]⟩, fun f hf hf_le z hz ↦ ?_⟩
    have hf_le_pos : ∀ᵐ ξ : Circle ∂circleLebesgueMeasure, ‖f (ξ : ℂ)‖ ≤ h_pos ξ :=
      hf_le.mono fun ξ hξ ↦ hξ.trans (le_max_left _ _)
    obtain ⟨hf₁, hf₁_le, hf₁_in⟩ := isInUnitDiskHardyOne_clamp_boundary hf hh_pos_nn hf_le_pos
    have hz_lt : ‖z‖ < 1 := (mem_ball_of_mem_contourGamma (by linarith) hr_hi hz).2
    rw [← hf₁_in z hz_lt]
    exact hgamma _ hf₁ hf₁_le z hz
  · let θ₀ : ℝ := 2 * Real.arcsin ((1 - r) / 2)
    have hθ₀ : θ₀ ∈ Ioo 0 (π / 3) := by
      have ha := Real.arcsin_lt_arcsin (by linarith : (-1 : ℝ) ≤ (1 - r) / 2) (by linarith)
        (by norm_num : (1 / 2 : ℝ) ≤ 1)
      rw [← Real.sin_pi_div_six, Real.arcsin_sin (by linarith [Real.pi_pos])
        (by linarith [Real.pi_pos])] at ha
      exact ⟨mul_pos two_pos (Real.arcsin_pos.mpr (by linarith)), by dsimp [θ₀]; linarith⟩
    have hsin_θ₀ : Real.sin (θ₀ / 2) = (1 - r) / 2 := by
      rw [show θ₀ / 2 = Real.arcsin ((1 - r) / 2) by dsimp [θ₀]; ring]
      exact Real.sin_arcsin (by linarith) (by linarith)
    let ξm : Circle := zeta * Circle.exp (-θ₀)
    let ξp : Circle := zeta * Circle.exp θ₀
    have hchord_p : ‖(ξp : ℂ) - (zeta : ℂ)‖ = 1 - r := by
      rw [show (ξp : ℂ) - (zeta : ℂ) = (zeta : ℂ) * ((Circle.exp θ₀ : ℂ) - 1) by
        rw [Circle.coe_mul]; ring,
        norm_mul, Circle.norm_coe zeta, one_mul, Complex.norm_circleExp_sub_one,
        abs_of_pos (by linarith [hsin_θ₀])]
      linarith [hsin_θ₀]
    have hchord_m : ‖(ξm : ℂ) - (zeta : ℂ)‖ = 1 - r := by
      rw [show (ξm : ℂ) - (zeta : ℂ) = (zeta : ℂ) * ((Circle.exp (-θ₀) : ℂ) - 1) by
        rw [Circle.coe_mul]; ring,
        norm_mul, Circle.norm_coe zeta, one_mul, Complex.norm_circleExp_sub_one,
        neg_div, Real.sin_neg, abs_neg, abs_of_pos (by linarith [hsin_θ₀])]
      linarith [hsin_θ₀]
    obtain ⟨hdist, harc⟩ := dist_lt_two_and_inShorterClosedArc_of_angles zeta hθ₀ hθ₀
    refine ⟨ξm, ξp, hdist, harc, ⟨hchord_m.ge, by linarith [hchord_m]⟩,
      ⟨hchord_p.ge, by linarith [hchord_p]⟩, fun f _ hf_le ↦ ?_⟩
    exact False.elim (hh_ae (hf_le.mono fun ξ hξ ↦ (norm_nonneg _).trans hξ))

end ContourEndpointWrapper

/-! ### 3. Radial Poisson Harnack Comparisons and Entropy Supremum Guards -/

section RadialPoissonAndEntropyGuards

private lemma poissonKernel_radial_eq (ζ ξ : Circle) {r : ℝ} (hr0 : 0 ≤ r) :
    poissonKernel 0 ((r : ℂ) * (ζ : ℂ)) (ξ : ℂ) =
      (1 - r ^ 2) / ((1 - r) ^ 2 + r * ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ 2) := by
  rw [poissonKernel_def, sub_zero, sub_zero, Circle.norm_coe ξ, one_pow,
    norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, Circle.norm_coe ζ, mul_one,
    Complex.norm_sub_r_smul_sq ξ ζ r]

/-- Radial Harnack upper bound for the Poisson kernel along a fixed ray `r * ζ`: for
`0 ≤ s ≤ t < 1` and `ζ, ξ : Circle`,
`poissonKernel 0 (t * ζ) ξ ≤ 2 * ((1 - s) / (1 - t)) * poissonKernel 0 (s * ζ) ξ`. -/
theorem poissonKernel_radial_le_of_le (ζ ξ : Circle) {s t : ℝ}
    (hs0 : 0 ≤ s) (hst : s ≤ t) (ht1 : t < 1) :
    poissonKernel 0 ((t : ℂ) * (ζ : ℂ)) (ξ : ℂ) ≤
      2 * ((1 - s) / (1 - t)) * poissonKernel 0 ((s : ℂ) * (ζ : ℂ)) (ξ : ℂ) := by
  have ht0 : 0 ≤ t := hs0.trans hst
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
  have h1s_pos : 0 < 1 - s := by linarith
  set q : ℝ := (1 - s) / (1 - t)
  have hq_pos : 0 < q := div_pos h1s_pos h1t_pos
  have hq_ge1 : 1 ≤ q := (one_le_div h1t_pos).mpr (by linarith)
  have hq_sq_ge1 : 1 ≤ q ^ 2 := by nlinarith
  set d : ℝ := ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ 2
  have hd_nn : 0 ≤ d := sq_nonneg _
  have hden_s_le : (1 - s) ^ 2 + s * d ≤ q ^ 2 * ((1 - t) ^ 2 + t * d) := by
    have h1 : (1 - s) ^ 2 = q ^ 2 * (1 - t) ^ 2 := by
      dsimp [q]; field_simp [h1t_pos.ne']
    have h2 : s * d ≤ q ^ 2 * (t * d) := by
      calc
        s * d ≤ t * d := mul_le_mul_of_nonneg_right hst hd_nn
        _ ≤ q ^ 2 * (t * d) := le_mul_of_one_le_left (mul_nonneg ht0 hd_nn) hq_sq_ge1
    linarith
  have hden_t_pos : 0 < (1 - t) ^ 2 + t * d :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos h1t_pos) (mul_nonneg ht0 hd_nn)
  have hden_s_pos : 0 < (1 - s) ^ 2 + s * d :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos h1s_pos) (mul_nonneg hs0 hd_nn)
  rw [poissonKernel_radial_eq ζ ξ ht0, poissonKernel_radial_eq ζ ξ hs0]
  change (1 - t ^ 2) / ((1 - t) ^ 2 + t * d) ≤ 2 * q * ((1 - s ^ 2) / ((1 - s) ^ 2 + s * d))
  have h1s2_nn : 0 ≤ 1 - s ^ 2 := by nlinarith [hs0, h1s_pos]
  have hnum_le : 1 - t ^ 2 ≤ (2 / q) * (1 - s ^ 2) := by
    have hts : (1 - t) / (1 - s) = q⁻¹ := by dsimp [q]; rw [inv_div]
    calc
      1 - t ^ 2 = (1 - t) * (1 + t) := by ring
      _ ≤ (1 - t) * 2 := mul_le_mul_of_nonneg_left (by linarith) h1t_pos.le
      _ = (2 * ((1 - t) / (1 - s))) * (1 - s) := by field_simp [h1s_pos.ne']
      _ = (2 / q) * (1 - s) := by rw [hts, div_eq_mul_inv]
      _ ≤ (2 / q) * ((1 - s) * (1 + s)) :=
            mul_le_mul_of_nonneg_left (le_mul_of_one_le_right h1s_pos.le (by linarith))
              (div_nonneg zero_le_two hq_pos.le)
      _ = (2 / q) * (1 - s ^ 2) := by ring
  have hden_div : ((1 - s) ^ 2 + s * d) / q ^ 2 ≤ (1 - t) ^ 2 + t * d :=
    (div_le_iff₀ (sq_pos_of_pos hq_pos)).mpr (by linarith)
  calc
    (1 - t ^ 2) / ((1 - t) ^ 2 + t * d)
        ≤ ((2 / q) * (1 - s ^ 2)) / (((1 - s) ^ 2 + s * d) / q ^ 2) :=
          div_le_div₀ (mul_nonneg (div_nonneg zero_le_two hq_pos.le) h1s2_nn) hnum_le
            (div_pos hden_s_pos (sq_pos_of_pos hq_pos)) hden_div
    _ = 2 * q * ((1 - s ^ 2) / ((1 - s) ^ 2 + s * d)) := by
          field_simp [hq_pos.ne', hden_s_pos.ne']

private lemma mul_poissonKernel_radial_le (ζ ξ : Circle) {s t : ℝ}
    (hs_half : 1 / 2 ≤ s) (hst : s ≤ t) (ht1 : t < 1) :
    ((1 - t) / (2 * (1 - s))) * poissonKernel 0 ((s : ℂ) * (ζ : ℂ)) (ξ : ℂ) ≤
      poissonKernel 0 ((t : ℂ) * (ζ : ℂ)) (ξ : ℂ) := by
  have hs0 : 0 ≤ s := by linarith
  have ht0 : 0 ≤ t := hs0.trans hst
  have h1t_pos : 0 < 1 - t := sub_pos.mpr ht1
  have h1s_pos : 0 < 1 - s := by linarith
  set d : ℝ := ‖(ξ : ℂ) - (ζ : ℂ)‖ ^ 2
  have hd_nn : 0 ≤ d := sq_nonneg _
  have hden_t_le : (1 - t) ^ 2 + t * d ≤ 2 * ((1 - s) ^ 2 + s * d) := by
    have hsq : (1 - t) ^ 2 ≤ (1 - s) ^ 2 := pow_le_pow_left₀ h1t_pos.le (by linarith) 2
    have htd : t * d ≤ 2 * (s * d) := by
      have ht_le_2s : t ≤ 2 * s := by linarith
      exact (mul_le_mul_of_nonneg_right ht_le_2s hd_nn).trans_eq (by ring)
    linarith [sq_nonneg (1 - s)]
  have hden_t_pos : 0 < (1 - t) ^ 2 + t * d :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos h1t_pos) (mul_nonneg ht0 hd_nn)
  have hden_s_pos : 0 < (1 - s) ^ 2 + s * d :=
    add_pos_of_pos_of_nonneg (sq_pos_of_pos h1s_pos) (mul_nonneg hs0 hd_nn)
  rw [poissonKernel_radial_eq ζ ξ hs0, poissonKernel_radial_eq ζ ξ ht0]
  change ((1 - t) / (2 * (1 - s))) * ((1 - s ^ 2) / ((1 - s) ^ 2 + s * d)) ≤
    (1 - t ^ 2) / ((1 - t) ^ 2 + t * d)
  have hnum_ge : ((1 - t) / (1 - s)) * (1 - s ^ 2) ≤ 1 - t ^ 2 := by
    calc
      ((1 - t) / (1 - s)) * (1 - s ^ 2)
          = (1 - t) * (1 + s) := by
            rw [show 1 - s ^ 2 = (1 - s) * (1 + s) by ring]
            field_simp [h1s_pos.ne']
      _ ≤ (1 - t) * (1 + t) := mul_le_mul_of_nonneg_left (by linarith) h1t_pos.le
      _ = 1 - t ^ 2 := by ring
  calc
    ((1 - t) / (2 * (1 - s))) * ((1 - s ^ 2) / ((1 - s) ^ 2 + s * d))
        = (((1 - t) / (1 - s)) * (1 - s ^ 2)) / (2 * ((1 - s) ^ 2 + s * d)) := by
          field_simp [h1s_pos.ne', hden_s_pos.ne']
    _ ≤ (1 - t ^ 2) / ((1 - t) ^ 2 + t * d) :=
          div_le_div₀ (by nlinarith [ht0, ht1]) hnum_ge hden_t_pos hden_t_le

/-- Radial Harnack–Jensen scaling of Szegő relative entropy: for `1 / 2 ≤ s ≤ t < 1` and any
finite Szegő measure `μ` on `Circle`,
`((1 - t) / (2 * (1 - s))) * szegoEntropy μ (s * ζ) ≤ szegoEntropy μ (t * ζ)`. -/
theorem radial_szegoEntropy_scale_le
    {μ : Measure Circle} [IsFiniteMeasure μ] (hμ : IsSzegoMeasure μ) (ζ : Circle)
    {s t : ℝ} (hs_half : 1 / 2 ≤ s) (hst : s ≤ t) (ht1 : t < 1) :
    ((1 - t) / (2 * (1 - s))) * szegoEntropy μ ((s : ℂ) * (ζ : ℂ)) ≤
      szegoEntropy μ ((t : ℂ) * (ζ : ℂ)) := by
  have hs0 : 0 ≤ s := by linarith
  have ht0 : 0 ≤ t := hs0.trans hst
  have hs1 : s < 1 := hst.trans_lt ht1
  have hzs : ‖(s : ℂ) * (ζ : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hs0, Circle.norm_coe ζ, mul_one]
    exact hs1
  have hzt : ‖(t : ℂ) * (ζ : ℂ)‖ < 1 := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ht0, Circle.norm_coe ζ, mul_one]
    exact ht1
  have hθ0 : 0 ≤ (1 - t) / (2 * (1 - s)) :=
    div_nonneg (sub_nonneg.mpr ht1.le) (by linarith)
  have hθ1 : (1 - t) / (2 * (1 - s)) ≤ 1 :=
    (div_le_one (by linarith : 0 < 2 * (1 - s))).mpr (by linarith)
  exact mul_szegoEntropy_le_of_mul_poissonKernel_le hμ hzs hzt hθ0 hθ1 fun ξ ↦
    mul_poissonKernel_radial_le ζ ξ hs_half hst ht1

/-- Domain, nonemptiness, and `BddAbove` guard for the radial Szegő entropy supremum
`sSup ((fun ρ ↦ √(szegoEntropy μ (ρ * ζ))) '' Ico (1 - δ) 1)`: under `1 ≤ A`, `10 * A ≤ n`,
`0 < δ ≤ A / n`, and `szegoEntropy μ (ρ * ζ) ≤ ε₀` on `Ico (1 - A / n) 1`, every point `ρ * ζ`
for `ρ ∈ Ico (1 - δ) 1` lies inside the open unit disk with nonnegative `szegoEntropy`, and the
image under `ρ ↦ √(szegoEntropy μ (ρ * ζ))` is nonempty and bounded above. -/
theorem bddAbove_and_nonempty_sqrt_szegoEntropy_image
    {μ : Measure Circle} [IsProbabilityMeasure μ] (hμ : IsSzegoMeasure μ)
    {A : ℝ} (hA : 1 ≤ A) {n : ℕ} (hn : 10 * A ≤ (n : ℝ)) (ζ : Circle)
    {δ ε₀ : ℝ} (hδ0 : 0 < δ) (hδA : δ ≤ A / (n : ℝ))
    (hε : ∀ ρ ∈ Ico (1 - A / (n : ℝ)) 1, szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) ≤ ε₀) :
    (∀ ρ ∈ Ico (1 - δ) 1,
      ‖(ρ : ℂ) * (ζ : ℂ)‖ < 1 ∧ 0 ≤ szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ))) ∧
    (Ico (1 - δ) 1).Nonempty ∧
    ((fun ρ : ℝ ↦ Real.sqrt (szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)))) ''
      Ico (1 - δ) 1).Nonempty ∧
    BddAbove ((fun ρ : ℝ ↦ Real.sqrt (szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)))) ''
      Ico (1 - δ) 1) := by
  have hn_pos : (0 : ℝ) < n := by linarith
  have hAn_le : A / (n : ℝ) ≤ 1 / 10 := by
    rw [div_le_iff₀ hn_pos]; linarith
  have hdom : ∀ ρ ∈ Ico (1 - δ) 1,
      ‖(ρ : ℂ) * (ζ : ℂ)‖ < 1 ∧ 0 ≤ szegoEntropy μ ((ρ : ℂ) * (ζ : ℂ)) := fun ρ hρ ↦ by
    have hρ_nn : 0 ≤ ρ := by linarith [hρ.1, hδA, hAn_le]
    have hnorm : ‖(ρ : ℂ) * (ζ : ℂ)‖ < 1 := by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_nn, Circle.norm_coe ζ, mul_one]
      exact hρ.2
    exact ⟨hnorm, szegoEntropy_nonneg hμ hnorm⟩
  have hne : (Ico (1 - δ) 1).Nonempty := ⟨1 - δ, le_rfl, by linarith⟩
  refine ⟨hdom, hne, hne.image _, ⟨Real.sqrt ε₀, ?_⟩⟩
  rintro y ⟨ρ, hρ, rfl⟩
  exact Real.sqrt_le_sqrt (hε ρ ⟨by linarith [hρ.1, hδA], hρ.2⟩)

end RadialPoissonAndEntropyGuards

/-! ### 4. Uniform Perturbed-Polynomial Bounds on Closed Boundary Disks -/

section PerturbedClosedBallBounds

private lemma diffContOnCl_div_of_ne_zero {f g : ℂ → ℂ} {U : Set ℂ}
    (hf : Differentiable ℂ f) (hg : Differentiable ℂ g)
    (hg_ne : ∀ z ∈ closure U, g z ≠ 0) :
    DiffContOnCl ℂ (fun z ↦ f z / g z) U :=
  ⟨fun z hz ↦ (hf.differentiableAt.div hg.differentiableAt
    (hg_ne z (subset_closure hz))).differentiableWithinAt,
   hf.continuous.continuousOn.div hg.continuous.continuousOn hg_ne⟩

private lemma opucPerturbedPhiStar_reflect_eval (μ : Measure Circle) (n : ℕ) (a : ℂ)
    {z : ℂ} (hz : z ≠ 0) :
    (opucPerturbedPhiStar μ n a).eval (circleReflect z) =
      (circleReflect z) ^ n * starRingEnd ℂ ((opucPerturbedPhi μ n a).eval z) := by
  have href_ne : circleReflect z ≠ 0 := by
    rw [circleReflect_def]
    exact inv_ne_zero ((map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hz)
  have hinv : (starRingEnd ℂ (circleReflect z))⁻¹ = z := by
    rw [circleReflect_def, map_inv₀, RingHomCompTriple.comp_apply, RingHom.id_apply, inv_inv]
  rw [Polynomial.opucPerturbedPhiStar_eq_circleStar,
    Polynomial.eval_circleStar_eq_pow_mul_conj_eval n
      (Polynomial.degree_opucPerturbedPhi_le μ n a) href_ne, hinv]

private lemma opucPerturbedPhi_reflect_eval (μ : Measure Circle) (n : ℕ) (a : ℂ)
    {z : ℂ} (hz : z ≠ 0) :
    (opucPerturbedPhi μ n a).eval (circleReflect z) =
      (circleReflect z) ^ n * starRingEnd ℂ ((opucPerturbedPhiStar μ n a).eval z) := by
  have href_ne : circleReflect z ≠ 0 := by
    rw [circleReflect_def]
    exact inv_ne_zero ((map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hz)
  have hinv : (starRingEnd ℂ (circleReflect z))⁻¹ = z := by
    rw [circleReflect_def, map_inv₀, RingHomCompTriple.comp_apply, RingHom.id_apply, inv_inv]
  have hstar : opucPerturbedPhi μ n a = circleStar n (opucPerturbedPhiStar μ n a) := by
    rw [Polynomial.opucPerturbedPhiStar_eq_circleStar]
    exact (Polynomial.circleStar_circleStar (Polynomial.degree_opucPerturbedPhi_le μ n a)).symm
  conv_lhs => rw [hstar]
  rw [Polynomial.eval_circleStar_eq_pow_mul_conj_eval n
    (Polynomial.degree_opucPerturbedPhiStar_le μ n a) href_ne, hinv]

private lemma gammaStar_point_bounds {μ : Measure Circle} [IsProbabilityMeasure μ]
    (hsupp : μ.support.Infinite) {n : ℕ} (hn : 1 ≤ n) {a lam₀ z w : ℂ}
    (ha : ‖a‖ < 1) (hlam₀ : ‖lam₀‖ < 1) {B_pow S : ℝ}
    (hB1 : 1 ≤ B_pow) (hS0 : 0 ≤ S) (hS_small : S * B_pow ^ 2 ≤ 1 / 16)
    (hw_ne : w ≠ 0) (hw_lt : ‖w‖ < 1) (hz_ne : z ≠ 0) (hz_ref : z = circleReflect w)
    (hwn_ge : B_pow⁻¹ ≤ ‖w ^ n‖)
    (hw_pbd : ‖(opucPerturbedPhiStar μ n a).eval lam₀ /
      (opucPerturbedPhiStar μ n a).eval w - 1‖ ≤ S)
    (hw_bbd : ‖perturbedBlaschke μ n a w - perturbedPhase μ n a lam₀ * w ^ n‖ ≤ S) :
    (opucPerturbedPhiStar μ n a).eval z ≠ 0 ∧
      ‖perturbedBlaschke μ n a z - perturbedPhase μ n a lam₀ * z ^ n‖ ≤ 4 * B_pow ^ 2 * S ∧
      ‖(opucPerturbedPhiStar μ n a).eval lam₀ / (opucPerturbedPhiStar μ n a).eval z - 1‖ ≤
        4 * B_pow * S ∧
      ‖perturbedBlaschke μ n a z - perturbedPhase μ n a lam₀ * z ^ n‖ ≤ 1 / 8 ∧
      ‖(opucPerturbedPhiStar μ n a).eval lam₀ / (opucPerturbedPhiStar μ n a).eval z - 1‖ ≤
        1 / 4 := by
  let P := opucPerturbedPhiStar μ n a
  let Q := opucPerturbedPhi μ n a
  have hPw_ne : P.eval w ≠ 0 :=
    Polynomial.opucPerturbedPhiStar_eval_ne_zero_of_norm_le_one hsupp hn ha hw_lt.le
  have hPlam_ne : P.eval lam₀ ≠ 0 :=
    Polynomial.opucPerturbedPhiStar_eval_ne_zero_of_norm_le_one hsupp hn ha hlam₀.le
  have hB_pos : 0 < B_pow := by linarith
  have hB2 : 1 ≤ B_pow ^ 2 := by nlinarith [hB1]
  have hSB_le : S * B_pow ≤ 1 / 16 := by nlinarith
  have hS_le_inv2 : S ≤ B_pow⁻¹ / 2 := by
    rw [inv_eq_one_div, div_div, le_div_iff₀ (by positivity)]
    linarith
  have hα_norm : ‖perturbedPhase μ n a lam₀‖ = 1 := by
    rw [perturbedPhase_def, norm_div, Complex.norm_conj, div_self (norm_ne_zero_iff.mpr hPlam_ne)]
  have hbw_ge : B_pow⁻¹ / 2 ≤ ‖perturbedBlaschke μ n a w‖ := by
    have htri := norm_sub_norm_le (perturbedPhase μ n a lam₀ * w ^ n) (perturbedBlaschke μ n a w)
    rw [norm_sub_rev, norm_mul, hα_norm, one_mul] at htri
    linarith
  have hbw_pos : 0 < ‖perturbedBlaschke μ n a w‖ :=
    lt_of_lt_of_le (div_pos (inv_pos.mpr hB_pos) two_pos) hbw_ge
  have hbw_ne : perturbedBlaschke μ n a w ≠ 0 := norm_ne_zero_iff.mp hbw_pos.ne'
  have hQw_ne : Q.eval w ≠ 0 := fun h0 ↦
    hbw_ne (by rw [perturbedBlaschke_def]; change Q.eval w / P.eval w = 0; rw [h0, zero_div])
  have hPz_eq : P.eval z = z ^ n * starRingEnd ℂ (Q.eval w) :=
    hz_ref ▸ opucPerturbedPhiStar_reflect_eval μ n a hw_ne
  have hQz_eq : Q.eval z = z ^ n * starRingEnd ℂ (P.eval w) :=
    hz_ref ▸ opucPerturbedPhi_reflect_eval μ n a hw_ne
  have hconj_ne : ∀ c : ℂ, c ≠ 0 → starRingEnd ℂ c ≠ 0 := fun c hc ↦
    (map_ne_zero_iff (starRingEnd ℂ) (RingHom.injective _)).mpr hc
  have hPz_ne : P.eval z ≠ 0 := by
    rw [hPz_eq]; exact mul_ne_zero (pow_ne_zero n hz_ne) (hconj_ne _ hQw_ne)
  have hzn_conj : z ^ n = (starRingEnd ℂ (w ^ n))⁻¹ := by
    rw [hz_ref, circleReflect_def, inv_pow, ← map_pow]
  have hbz_eq : perturbedBlaschke μ n a z = starRingEnd ℂ ((perturbedBlaschke μ n a w)⁻¹) := by
    rw [perturbedBlaschke_def, perturbedBlaschke_def]
    change Q.eval z / P.eval z = starRingEnd ℂ ((Q.eval w / P.eval w)⁻¹)
    rw [hQz_eq, hPz_eq, inv_div, map_div₀]
    field_simp [pow_ne_zero n hz_ne, hconj_ne _ hQw_ne]
  have hα_conj : perturbedPhase μ n a lam₀ = (starRingEnd ℂ (perturbedPhase μ n a lam₀))⁻¹ := by
    rw [perturbedPhase_def, map_div₀, RingHomCompTriple.comp_apply, RingHom.id_apply, inv_div]
  have hαzn_eq : perturbedPhase μ n a lam₀ * z ^ n =
      starRingEnd ℂ ((perturbedPhase μ n a lam₀ * w ^ n)⁻¹) := by
    conv_lhs => rw [hα_conj, hzn_conj]
    rw [← mul_inv, ← map_mul, ← map_inv₀]
  have hb_diff_eq : perturbedBlaschke μ n a z - perturbedPhase μ n a lam₀ * z ^ n =
      starRingEnd ℂ ((perturbedPhase μ n a lam₀ * w ^ n - perturbedBlaschke μ n a w) /
        (perturbedBlaschke μ n a w * (perturbedPhase μ n a lam₀ * w ^ n))) := by
    rw [hbz_eq, hαzn_eq, ← map_sub]
    congr 1
    have hα_ne : perturbedPhase μ n a lam₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [hα_norm]; norm_num)
    field_simp [hbw_ne, hα_ne, pow_ne_zero n hw_ne]
  have hb_bd : ‖perturbedBlaschke μ n a z - perturbedPhase μ n a lam₀ * z ^ n‖ ≤
      2 * B_pow ^ 2 * S := by
    rw [hb_diff_eq, Complex.norm_conj, norm_div, norm_sub_rev, norm_mul, norm_mul, hα_norm, one_mul]
    have hden_ge : (B_pow ^ 2)⁻¹ / 2 ≤ ‖perturbedBlaschke μ n a w‖ * ‖w ^ n‖ := by
      have h1 := mul_le_mul hbw_ge hwn_ge (inv_nonneg.mpr hB_pos.le) hbw_pos.le
      exact (by field_simp [hB_pos.ne'] : (B_pow ^ 2)⁻¹ / 2 = (B_pow⁻¹ / 2) * B_pow⁻¹).trans_le h1
    exact (div_le_div₀ hS0 hw_bbd (div_pos (inv_pos.mpr (sq_pos_of_pos hB_pos)) two_pos)
      hden_ge).trans_eq (by field_simp [hB_pos.ne'])
  have hP_ratio_eq : P.eval lam₀ / P.eval z =
      starRingEnd ℂ ((P.eval lam₀ / P.eval w) *
        (perturbedPhase μ n a lam₀ * w ^ n / perturbedBlaschke μ n a w)) := by
    rw [hPz_eq, hzn_conj, perturbedBlaschke_def, perturbedPhase_def]
    simp only [map_mul, map_div₀, map_pow, RingHomCompTriple.comp_apply, RingHom.id_apply]
    rw [inv_mul_eq_div, div_div_eq_mul_div]
    have h4 : (starRingEnd ℂ w) ^ n ≠ 0 := by
      rw [← map_pow]; exact hconj_ne _ (pow_ne_zero n hw_ne)
    dsimp only [P, Q] at hPlam_ne hPw_ne hQw_ne ⊢
    field_simp [hPlam_ne, hPw_ne, hQw_ne, hconj_ne _ hPlam_ne, hconj_ne _ hPw_ne,
      hconj_ne _ hQw_ne, h4]
  let u : ℂ := P.eval lam₀ / P.eval w
  let v : ℂ := perturbedPhase μ n a lam₀ * w ^ n / perturbedBlaschke μ n a w
  have hu_le : ‖u‖ ≤ 3 / 2 := by
    have htri := norm_sub_le (u - 1) (-1)
    rw [sub_neg_eq_add, sub_add_cancel, norm_neg, norm_one] at htri
    have hS16 : S ≤ 1 / 16 := by nlinarith [hB2, hS_small, hS0]
    linarith [hw_pbd]
  have hv_sub : ‖v - 1‖ ≤ 2 * B_pow * S := by
    rw [show v - 1 = (perturbedPhase μ n a lam₀ * w ^ n - perturbedBlaschke μ n a w) /
      perturbedBlaschke μ n a w by dsimp [v]; field_simp [hbw_ne], norm_div, norm_sub_rev]
    exact (div_le_div₀ hS0 hw_bbd (div_pos (inv_pos.mpr hB_pos) two_pos) hbw_ge).trans_eq
      (by field_simp [hB_pos.ne'])
  have hP_bd : ‖P.eval lam₀ / P.eval z - 1‖ ≤ 4 * B_pow * S := by
    rw [hP_ratio_eq, show (1 : ℂ) = starRingEnd ℂ 1 from (map_one _).symm, ← map_sub,
      Complex.norm_conj]
    change ‖u * v - 1‖ ≤ _
    rw [show u * v - 1 = u * (v - 1) + (u - 1) by ring]
    calc
      ‖u * (v - 1) + (u - 1)‖ ≤ ‖u‖ * ‖v - 1‖ + ‖u - 1‖ :=
        (norm_add_le _ _).trans (by rw [norm_mul])
      _ ≤ (3 / 2) * (2 * B_pow * S) + S :=
            add_le_add (mul_le_mul hu_le hv_sub (norm_nonneg _) (by norm_num)) hw_pbd
      _ = (3 * B_pow + 1) * S := by ring
      _ ≤ (4 * B_pow) * S := mul_le_mul_of_nonneg_right (by linarith) hS0
      _ = 4 * B_pow * S := by ring
  refine ⟨hPz_ne, hb_bd.trans (by nlinarith), hP_bd, by linarith, by linarith⟩

private lemma omega_frontier_norm_le {ξm ξp : Circle} {r B : ℝ}
    (hfront : frontier (contourOmega ξm ξp r) ⊆
      (contourGamma ξm ξp r ∪ ({(ξm : ℂ), (ξp : ℂ)} : Set ℂ)) ∪ contourGammaStar ξm ξp r)
    (hr_lt : r < 1) {f : ℂ → ℂ}
    (h_cont_end : ∀ ξ : Circle, (ξ : ℂ) ∈ frontier (contourOmega ξm ξp r) →
      ContinuousAt (fun w : ℂ ↦ ‖f w‖) (ξ : ℂ))
    (h_on_contour : ∀ w ∈ contourGamma ξm ξp r ∪ contourGammaStar ξm ξp r, ‖f w‖ ≤ B) :
    ∀ z ∈ frontier (contourOmega ξm ξp r), ‖f z‖ ≤ B := by
  have h_end_mem : ∀ ξ : Circle,
      Filter.Tendsto (fun ρ : ℝ ↦ (ρ : ℂ) * (ξ : ℂ)) (𝓝[<] 1) (𝓝 (ξ : ℂ)) := fun ξ ↦ by
    have h1 : Continuous (fun ρ : ℝ ↦ (ρ : ℂ) * (ξ : ℂ)) :=
      Complex.continuous_ofReal.mul continuous_const
    simpa using (h1.tendsto 1).mono_left nhdsWithin_le_nhds
  have h_end_ray : ∀ ξ : Circle, ξ = ξm ∨ ξ = ξp →
      ∀ᶠ ρ : ℝ in 𝓝[<] 1, (ρ : ℂ) * (ξ : ℂ) ∈ contourGamma ξm ξp r := fun ξ hξ ↦ by
    filter_upwards [Ico_mem_nhdsLT hr_lt] with ρ hρ
    left
    rcases hξ with rfl | rfl
    · left; exact ⟨ρ, hρ, rfl⟩
    · right; exact ⟨ρ, hρ, rfl⟩
  intro z hz
  rcases hfront hz with (hzγ | hzend) | hzγs
  · exact h_on_contour z (Or.inl hzγ)
  · rcases hzend with rfl | rfl
    · refine le_of_tendsto ((h_cont_end ξm hz).tendsto.comp (h_end_mem ξm)) ?_
      filter_upwards [h_end_ray ξm (Or.inl rfl)] with ρ hρ
      exact h_on_contour _ (Or.inl hρ)
    · refine le_of_tendsto ((h_cont_end ξp hz).tendsto.comp (h_end_mem ξp)) ?_
      filter_upwards [h_end_ray ξp (Or.inr rfl)] with ρ hρ
      exact h_on_contour _ (Or.inl hρ)
  · exact h_on_contour z (Or.inr hzγs)

private lemma closedBall_perturbed_bounds_pos
    {C₀ : ℝ} (hC₀_pos : 0 < C₀)
    (hArc : ∀ (h : Circle → ℝ), (∀ ξ : Circle, 0 ≤ h ξ) → Integrable h circleLebesgueMeasure →
      ∀ (eta : ℝ), 0 < eta → ∀ (lam : ℂ) (hlam_lo : 3 / 4 ≤ ‖lam‖) (hlam_hi : ‖lam‖ < 1),
        (∫ ξ : Circle, h ξ * poissonKernel 0 lam (ξ : ℂ) ∂circleLebesgueMeasure ≤ eta) →
        let r : ℝ := 2 * ‖lam‖ - 1
        let zeta : Circle := ⟨lam / (‖lam‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
          rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg lam),
            div_self (by linarith)])⟩
        ∃ θm ∈ Ioo 0 (π / 3), ∃ θp ∈ Ioo 0 (π / 3),
          let ξm : Circle := zeta * Circle.exp (-θm)
          let ξp : Circle := zeta * Circle.exp θp
          (1 - r ≤ ‖(ξm : ℂ) - (zeta : ℂ)‖ ∧ ‖(ξm : ℂ) - (zeta : ℂ)‖ ≤ (3 / 2) * (1 - r)) ∧
          (1 - r ≤ ‖(ξp : ℂ) - (zeta : ℂ)‖ ∧ ‖(ξp : ℂ) - (zeta : ℂ)‖ ≤ (3 / 2) * (1 - r)) ∧
          ∀ (f : ℂ → ℂ), Complex.IsInUnitDiskHardyOne f →
            (∀ ξ : Circle, ‖f (ξ : ℂ)‖ ≤ h ξ) →
            ∀ z ∈ contourGamma ξm ξp r, ‖f z‖ ≤ C₀ * eta)
    {μ : Measure Circle} [IsProbabilityMeasure μ] (hsupp : μ.support.Infinite)
    {n : ℕ} (hn : 1 ≤ n) {a lam₀ : ℂ} (ha : ‖a‖ < 1) (hlam₀ : ‖lam₀‖ < 1)
    (ζ : Circle) {ρ_c B_pow E : ℝ} (hρ_lo : 7 / 8 ≤ ρ_c) (hρ_hi : ρ_c < 1)
    (hB1 : 1 ≤ B_pow) (hpow_ge : B_pow⁻¹ ≤ (2 * ρ_c - 1) ^ n)
    (hE_pos : 0 < E) (hsmall : Real.sqrt (C₀ * E) * B_pow ^ 2 ≤ 1 / 16)
    (hint : ∫ ξ : Circle,
      (‖(opucPerturbedPhiStar μ n a).eval lam₀ /
          (opucPerturbedPhiStar μ n a).eval (ξ : ℂ) - 1‖ ^ 2 +
        ‖perturbedBlaschke μ n a (ξ : ℂ) -
          perturbedPhase μ n a lam₀ * (ξ : ℂ) ^ n‖ ^ 2) *
        poissonKernel 0 ((ρ_c : ℂ) * (ζ : ℂ)) (ξ : ℂ) ∂circleLebesgueMeasure ≤ E) :
    ∀ z ∈ closedBall (ζ : ℂ) ((23 / 25) * (1 - (2 * ρ_c - 1))),
      (opucPerturbedPhiStar μ n a).eval z ≠ 0 ∧
      ‖perturbedBlaschke μ n a z - perturbedPhase μ n a lam₀ * z ^ n‖ ≤
        4 * Real.sqrt C₀ * B_pow ^ 2 * Real.sqrt E ∧
      ‖(opucPerturbedPhiStar μ n a).eval lam₀ / (opucPerturbedPhiStar μ n a).eval z - 1‖ ≤
        4 * Real.sqrt C₀ * B_pow * Real.sqrt E ∧
      ‖perturbedBlaschke μ n a z - perturbedPhase μ n a lam₀ * z ^ n‖ ≤ 1 / 8 ∧
      ‖(opucPerturbedPhiStar μ n a).eval lam₀ / (opucPerturbedPhiStar μ n a).eval z - 1‖ ≤
        1 / 4 := by
  set r : ℝ := 2 * ρ_c - 1
  let P := opucPerturbedPhiStar μ n a
  let Q := opucPerturbedPhi μ n a
  have hP_ne_cl : ∀ z : ℂ, ‖z‖ ≤ 1 → P.eval z ≠ 0 := fun z hz ↦
    Polynomial.opucPerturbedPhiStar_eval_ne_zero_of_norm_le_one hsupp hn ha hz
  have hPlam_ne : P.eval lam₀ ≠ 0 := hP_ne_cl lam₀ hlam₀.le
  set lam_c : ℂ := (ρ_c : ℂ) * (ζ : ℂ)
  have hlam_c_norm : ‖lam_c‖ = ρ_c := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith), Circle.norm_coe ζ, mul_one]
  have hlam_c_lo : 3 / 4 ≤ ‖lam_c‖ := by linarith
  have hlam_c_hi : ‖lam_c‖ < 1 := by linarith
  let g₁_sq : ℂ → ℂ := fun z ↦ (P.eval lam₀ / P.eval z - 1) ^ 2
  let g₂_sq : ℂ → ℂ := fun z ↦ (perturbedBlaschke μ n a z - perturbedPhase μ n a lam₀ * z ^ n) ^ 2
  let h : Circle → ℝ := fun ξ ↦ ‖g₁_sq (ξ : ℂ)‖ + ‖g₂_sq (ξ : ℂ)‖
  have hcl : closure (ball (0 : ℂ) 1) = closedBall 0 1 := closure_ball 0 zero_ne_one.symm
  have hg₁_dc : DiffContOnCl ℂ g₁_sq (ball 0 1) := by
    have h1 := (diffContOnCl_div_of_ne_zero (differentiable_const (P.eval lam₀)) P.differentiable
      (fun z hz ↦ hP_ne_cl z (mem_closedBall_zero_iff.mp (hcl ▸ hz)))).sub
      (differentiable_const (1 : ℂ)).diffContOnCl
    exact ⟨h1.differentiableOn.pow 2, h1.continuousOn.pow 2⟩
  have hg₂_dc : DiffContOnCl ℂ g₂_sq (ball 0 1) := by
    have h1 := (diffContOnCl_div_of_ne_zero Q.differentiable P.differentiable
      (fun z hz ↦ hP_ne_cl z (mem_closedBall_zero_iff.mp (hcl ▸ hz)))).sub
      ((differentiable_const (perturbedPhase μ n a lam₀) |>.mul
        (differentiable_id.pow n)).diffContOnCl)
    exact ⟨h1.differentiableOn.pow 2, h1.continuousOn.pow 2⟩
  have hg₁_h1 : Complex.IsInUnitDiskHardyOne g₁_sq :=
    Complex.isInUnitDiskHardyOne_of_continuousOn_closedBall
      (by rw [Complex.closedUnitDisk_def, ← hcl]; exact hg₁_dc.continuousOn)
      (by rw [Complex.openUnitDisk_def]; exact hg₁_dc.differentiableOn)
  have hg₂_h1 : Complex.IsInUnitDiskHardyOne g₂_sq :=
    Complex.isInUnitDiskHardyOne_of_continuousOn_closedBall
      (by rw [Complex.closedUnitDisk_def, ← hcl]; exact hg₂_dc.continuousOn)
      (by rw [Complex.openUnitDisk_def]; exact hg₂_dc.differentiableOn)
  have hh_cont : Continuous h :=
    ((hg₁_dc.continuousOn.comp_continuous continuous_subtype_val
      (fun ξ : Circle ↦ hcl ▸ mem_closedBall_zero_iff.mpr (Circle.norm_coe ξ).le)).norm).add
    ((hg₂_dc.continuousOn.comp_continuous continuous_subtype_val
      (fun ξ : Circle ↦ hcl ▸ mem_closedBall_zero_iff.mpr (Circle.norm_coe ξ).le)).norm)
  have hh_int_le :
      ∫ ξ : Circle, h ξ * poissonKernel 0 lam_c (ξ : ℂ) ∂circleLebesgueMeasure ≤ E := by
    simpa only [h, g₁_sq, g₂_sq, norm_pow] using hint
  obtain ⟨θm, hθm, θp, hθp, hm_bd, hp_bd, hgamma⟩ :=
    hArc h (fun _ ↦ add_nonneg (norm_nonneg _) (norm_nonneg _))
      (hh_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
      E hE_pos lam_c hlam_c_lo hlam_c_hi hh_int_le
  have hzeta_eq : (⟨lam_c / (‖lam_c‖ : ℂ), mem_sphere_zero_iff_norm.mpr (by
      rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg lam_c),
        div_self (by linarith)])⟩ : Circle) = ζ := by
    ext
    dsimp [lam_c]
    rw [hlam_c_norm, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr (by linarith))]
  rw [hzeta_eq] at hm_bd hp_bd hgamma
  rw [hlam_c_norm] at hm_bd hp_bd hgamma
  set ξm : Circle := ζ * Circle.exp (-θm)
  set ξp : Circle := ζ * Circle.exp θp
  set S : ℝ := Real.sqrt (C₀ * E)
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hB2 : 1 ≤ B_pow ^ 2 := by nlinarith [hB1]
  have hS_eq : S = Real.sqrt C₀ * Real.sqrt E := Real.sqrt_mul hC₀_pos.le E
  have hr_pos : 0 < r := by dsimp [r]; linarith
  have hr_lo : 1 / 2 ≤ r := by dsimp [r]; linarith
  have hr_lt : r < 1 := by dsimp [r]; linarith
  have hcontour : ∀ w ∈ contourGamma ξm ξp r ∪ contourGammaStar ξm ξp r,
      P.eval w ≠ 0 ∧
      ‖perturbedBlaschke μ n a w - perturbedPhase μ n a lam₀ * w ^ n‖ ≤ 4 * B_pow ^ 2 * S ∧
      ‖P.eval lam₀ / P.eval w - 1‖ ≤ 4 * B_pow * S ∧
      ‖perturbedBlaschke μ n a w - perturbedPhase μ n a lam₀ * w ^ n‖ ≤ 1 / 8 ∧
      ‖P.eval lam₀ / P.eval w - 1‖ ≤ 1 / 4 := by
    have hγ₁ : ∀ w ∈ contourGamma ξm ξp r, ‖P.eval lam₀ / P.eval w - 1‖ ≤ S := fun w hw ↦ by
      have hbd := hgamma g₁_sq hg₁_h1 (fun _ ↦ le_add_of_nonneg_right (norm_nonneg _)) w hw
      dsimp [g₁_sq] at hbd
      rw [norm_pow, ← Real.sq_sqrt (mul_nonneg hC₀_pos.le hE_pos.le)] at hbd
      nlinarith [norm_nonneg (P.eval lam₀ / P.eval w - 1), hS0]
    have hγ₂ : ∀ w ∈ contourGamma ξm ξp r,
        ‖perturbedBlaschke μ n a w - perturbedPhase μ n a lam₀ * w ^ n‖ ≤ S := fun w hw ↦ by
      have hbd := hgamma g₂_sq hg₂_h1 (fun _ ↦ le_add_of_nonneg_left (norm_nonneg _)) w hw
      dsimp [g₂_sq] at hbd
      rw [norm_pow, ← Real.sq_sqrt (mul_nonneg hC₀_pos.le hE_pos.le)] at hbd
      nlinarith [norm_nonneg (perturbedBlaschke μ n a w - perturbedPhase μ n a lam₀ * w ^ n), hS0]
    intro z hz
    rcases hz with hzγ | hzγs
    · obtain ⟨_, hz_lt⟩ := mem_ball_of_mem_contourGamma hr_pos hr_lt hzγ
      have hp := hγ₁ z hzγ; have hb := hγ₂ z hzγ
      have hS16 : S ≤ 1 / 16 := by nlinarith [hB2, hsmall, hS0]
      exact ⟨hP_ne_cl z hz_lt.le, hb.trans (by nlinarith [hB2, hS0]),
        hp.trans (by nlinarith [hB1, hS0]), by linarith, by linarith⟩
    · let w : ℂ := circleReflect z
      obtain ⟨hw_ge, hw_lt⟩ := mem_ball_of_mem_contourGamma hr_pos hr_lt hzγs
      have hz_gt : 1 < ‖z‖ := (mem_ext_of_mem_contourGammaStar hr_pos hr_lt hzγs).1
      have hwn_ge : B_pow⁻¹ ≤ ‖w ^ n‖ := by
        rw [norm_pow]; exact hpow_ge.trans (pow_le_pow_left₀ hr_pos.le hw_ge n)
      exact gammaStar_point_bounds hsupp hn ha hlam₀ hB1 hS0 hsmall
        (norm_ne_zero_iff.mp (by linarith)) hw_lt (norm_ne_zero_iff.mp (by linarith))
        (circleReflect_circleReflect z).symm hwn_ge (hγ₁ w hzγs) (hγ₂ w hzγs)
  obtain ⟨hdist, _⟩ := dist_lt_two_and_inShorterClosedArc_of_angles ζ hθm hθp
  have hne : ξm ≠ ξp := fun heq ↦ by
    have hexp_eq : Circle.exp (-θm) = Circle.exp θp := mul_left_cancel heq
    have hexp : Circle.exp (θm + θp) = 1 := by
      rw [Circle.exp_add, ← hexp_eq, ← Circle.exp_add, add_neg_cancel, Circle.exp_zero]
    have hn0 : ‖(Circle.exp (θm + θp) : ℂ) - 1‖ = 0 := by rw [hexp]; simp
    rw [Complex.norm_circleExp_sub_one] at hn0
    have hsin : 0 < Real.sin ((θm + θp) / 2) := Real.sin_pos_of_pos_of_lt_pi
      (by linarith [hθm.1, hθp.1]) (by linarith [hθm.2, hθp.2, Real.pi_pos])
    linarith [abs_of_pos hsin]
  have hfront := frontier_contourOmega_subset hr_pos hdist
  have hbdd := isBounded_contourOmega ξm ξp r
  let f_inv : ℂ → ℂ := fun z ↦ P.eval z / P.eval lam₀ - 1
  have hf_inv_front : ∀ z ∈ frontier (contourOmega ξm ξp r), ‖f_inv z‖ ≤ 1 / 2 := by
    refine omega_frontier_norm_le hfront hr_lt
      (fun _ _ ↦ ((P.continuous.div_const (P.eval lam₀)).sub continuous_const).norm.continuousAt)
      fun w hw ↦ ?_
    obtain ⟨_, _, _, _, hP14⟩ := hcontour w hw
    let u := P.eval lam₀ / P.eval w
    have hu_ge : 3 / 4 ≤ ‖u‖ := by
      have h1 := norm_sub_norm_le 1 u; rw [norm_one, norm_sub_rev] at h1; linarith
    have hu_ne : u ≠ 0 := norm_ne_zero_iff.mp (by linarith)
    have hfinv_eq : f_inv w = -(u - 1) / u := by
      have hu_inv : P.eval w / P.eval lam₀ = u⁻¹ := (inv_div _ _).symm
      dsimp [f_inv]
      rw [hu_inv]
      field_simp [hu_ne]
      ring
    rw [hfinv_eq, norm_div, norm_neg]
    exact (div_le_iff₀ (by linarith : 0 < ‖u‖)).mpr (by linarith)
  have hf_inv_dc : DiffContOnCl ℂ f_inv (contourOmega ξm ξp r) :=
    ((P.differentiable.div_const _).sub (differentiable_const 1)).diffContOnCl
  have hP_ne_omega : ∀ z ∈ closure (contourOmega ξm ξp r), P.eval z ≠ 0 := by
    intro z hz h0
    have hle := Complex.norm_le_of_forall_mem_frontier_norm_le hbdd hf_inv_dc hf_inv_front hz
    dsimp [f_inv] at hle; rw [h0, zero_div, zero_sub, norm_neg, norm_one] at hle
    norm_num at hle
  let g₁ : ℂ → ℂ := fun z ↦ P.eval lam₀ / P.eval z - 1
  let g₂ : ℂ → ℂ := fun z ↦ perturbedBlaschke μ n a z - perturbedPhase μ n a lam₀ * z ^ n
  have hg₁_dc2 : DiffContOnCl ℂ g₁ (contourOmega ξm ξp r) :=
    (diffContOnCl_div_of_ne_zero (differentiable_const _) P.differentiable hP_ne_omega).sub
      (differentiable_const 1).diffContOnCl
  have hg₂_dc2 : DiffContOnCl ℂ g₂ (contourOmega ξm ξp r) :=
    (diffContOnCl_div_of_ne_zero Q.differentiable P.differentiable hP_ne_omega).sub
      ((differentiable_const _).mul (differentiable_id.pow n)).diffContOnCl
  have hg₁_front : ∀ z ∈ frontier (contourOmega ξm ξp r),
      ‖g₁ z‖ ≤ min (4 * B_pow * S) (1 / 4) :=
    omega_frontier_norm_le hfront hr_lt
      (fun _ hξ ↦ ((continuousAt_const.div P.continuous.continuousAt
        (hP_ne_omega _ (frontier_subset_closure hξ))).sub continuousAt_const).norm)
      fun w hw ↦ le_min (hcontour w hw).2.2.1 (hcontour w hw).2.2.2.2
  have hg₂_front : ∀ z ∈ frontier (contourOmega ξm ξp r),
      ‖g₂ z‖ ≤ min (4 * B_pow ^ 2 * S) (1 / 8) :=
    omega_frontier_norm_le hfront hr_lt
      (fun _ hξ ↦ ((Q.continuous.continuousAt.div P.continuous.continuousAt
        (hP_ne_omega _ (frontier_subset_closure hξ))).sub
        (continuousAt_const.mul (continuousAt_id.pow n))).norm)
      fun w hw ↦ le_min (hcontour w hw).2.1 (hcontour w hw).2.2.2.1
  have hsub_cl : closedBall (ζ : ℂ) ((23 / 25) * (1 - r)) ⊆ closure (contourOmega ξm ξp r) :=
    (closedBall_subset_contourOmega hr_lo hr_lt
      ⟨hθm.1, by linarith [hθm.2, Real.pi_pos]⟩ ⟨hθp.1, by linarith [hθp.2, Real.pi_pos]⟩
      hm_bd.1 hm_bd.2 hp_bd.1 hp_bd.2 le_rfl).trans subset_closure
  intro z hz_ball
  have hz := hsub_cl hz_ball
  have h1 := Complex.norm_le_of_forall_mem_frontier_norm_le hbdd hg₁_dc2 hg₁_front hz
  have h2 := Complex.norm_le_of_forall_mem_frontier_norm_le hbdd hg₂_dc2 hg₂_front hz
  refine ⟨hP_ne_omega z hz, ?_, ?_, h2.trans (min_le_right _ _), h1.trans (min_le_right _ _)⟩
  · exact (h2.trans (min_le_left _ _)).trans_eq (by rw [hS_eq]; ring)
  · exact (h1.trans (min_le_left _ _)).trans_eq (by rw [hS_eq]; ring)

/-- Uniform nonvanishing and norm bounds on `closedBall ζ ((23 / 25) * (1 - (2 * ρ_c - 1)))` for
`opucPerturbedPhiStar μ n a` and `perturbedBlaschke μ n a`: there exists an absolute constant
`C₀ > 0` such that whenever the boundary `L²` Poisson error at `ρ_c * ζ` (`7 / 8 ≤ ρ_c < 1`) is at
most `E ≥ 0` and `√(C₀ * E) * B_pow ^ 2 ≤ 1 / 16` with `B_pow⁻¹ ≤ (2 * ρ_c - 1) ^ n`, the polynomial
`opucPerturbedPhiStar μ n a` vanishes nowhere on `closedBall ζ ((23 / 25) * (1 - (2 * ρ_c - 1)))`
and both `perturbedBlaschke μ n a z - perturbedPhase μ n a lam₀ * z ^ n` and
`(opucPerturbedPhiStar μ n a).eval lam₀ / (opucPerturbedPhiStar μ n a).eval z - 1` satisfy uniform
`O(√E)` and smallness bounds across the closed disk. -/
theorem closedBall_perturbed_bounds :
    ∃ C₀ : ℝ, 0 < C₀ ∧
      ∀ {μ : Measure Circle} [IsProbabilityMeasure μ], μ.support.Infinite →
        ∀ {n : ℕ}, 1 ≤ n →
          ∀ {a lam₀ : ℂ}, ‖a‖ < 1 → ‖lam₀‖ < 1 →
            ∀ (ζ : Circle) {ρ_c B_pow E : ℝ},
              7 / 8 ≤ ρ_c → ρ_c < 1 →
              1 ≤ B_pow → B_pow⁻¹ ≤ (2 * ρ_c - 1) ^ n →
              0 ≤ E → Real.sqrt (C₀ * E) * B_pow ^ 2 ≤ 1 / 16 →
              (∫ ξ : Circle,
                (‖(opucPerturbedPhiStar μ n a).eval lam₀ /
                    (opucPerturbedPhiStar μ n a).eval (ξ : ℂ) - 1‖ ^ 2 +
                  ‖perturbedBlaschke μ n a (ξ : ℂ) -
                    perturbedPhase μ n a lam₀ * (ξ : ℂ) ^ n‖ ^ 2) *
                  poissonKernel 0 ((ρ_c : ℂ) * (ζ : ℂ)) (ξ : ℂ) ∂circleLebesgueMeasure ≤ E) →
              ∀ z ∈ closedBall (ζ : ℂ) ((23 / 25) * (1 - (2 * ρ_c - 1))),
                (opucPerturbedPhiStar μ n a).eval z ≠ 0 ∧
                ‖perturbedBlaschke μ n a z - perturbedPhase μ n a lam₀ * z ^ n‖ ≤
                  4 * Real.sqrt C₀ * B_pow ^ 2 * Real.sqrt E ∧
                ‖(opucPerturbedPhiStar μ n a).eval lam₀ /
                    (opucPerturbedPhiStar μ n a).eval z - 1‖ ≤
                  4 * Real.sqrt C₀ * B_pow * Real.sqrt E ∧
                ‖perturbedBlaschke μ n a z - perturbedPhase μ n a lam₀ * z ^ n‖ ≤ 1 / 8 ∧
                ‖(opucPerturbedPhiStar μ n a).eval lam₀ /
                    (opucPerturbedPhiStar μ n a).eval z - 1‖ ≤ 1 / 4 := by
  obtain ⟨C₀, hC₀_pos, hArc⟩ := exists_arc_endpoints_norm_le_of_integral_poissonKernel_le
  refine ⟨C₀, hC₀_pos, ?_⟩
  intro μ _ hsupp n hn a lam₀ ha hlam₀ ζ ρ_c B_pow E hρ_lo hρ_hi hB1 hpow_ge hE_nn hsmall hint
  rcases eq_or_lt_of_le hE_nn with rfl | hE_pos
  · intro z hz
    have hB_pos : 0 < B_pow := by linarith
    set ε₁ : ℝ := ((1 / 16) / B_pow ^ 2) ^ 2 / C₀
    have hε₁_pos : 0 < ε₁ := by positivity
    have hsm_ε : ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → Real.sqrt (C₀ * ε) * B_pow ^ 2 ≤ 1 / 16 :=
      fun ε _ hle ↦ by
        have h1 : C₀ * ε ≤ ((1 / 16) / B_pow ^ 2) ^ 2 := by
          dsimp [ε₁] at hle; exact (le_div_iff₀' hC₀_pos).mp hle
        have hrt := Real.sqrt_le_sqrt h1
        rw [Real.sqrt_sq (by positivity)] at hrt
        exact (mul_le_mul_of_nonneg_right hrt (by positivity)).trans_eq
          (div_mul_cancel₀ _ (by positivity))
    have h_at : ∀ ε : ℝ, 0 < ε → ε ≤ ε₁ →
        (opucPerturbedPhiStar μ n a).eval z ≠ 0 ∧
        ‖perturbedBlaschke μ n a z - perturbedPhase μ n a lam₀ * z ^ n‖ ≤
          4 * Real.sqrt C₀ * B_pow ^ 2 * Real.sqrt ε ∧
        ‖(opucPerturbedPhiStar μ n a).eval lam₀ / (opucPerturbedPhiStar μ n a).eval z - 1‖ ≤
          4 * Real.sqrt C₀ * B_pow * Real.sqrt ε := fun ε hε0 hε1 ↦ by
      have hres := closedBall_perturbed_bounds_pos hC₀_pos hArc hsupp hn ha hlam₀ ζ hρ_lo hρ_hi
        hB1 hpow_ge hε0 (hsm_ε ε hε0 hε1) (hint.trans hε0.le) z hz
      exact ⟨hres.1, hres.2.1, hres.2.2.1⟩
    have hzero_of_le : ∀ {d K : ℝ}, 0 ≤ d → 0 < K →
        (∀ ε : ℝ, 0 < ε → ε ≤ ε₁ → d ≤ K * Real.sqrt ε) → d = 0 := fun {d K} hd0 hK hbd ↦ by
      by_contra hne
      have hd_pos : 0 < d := lt_of_le_of_ne hd0 (Ne.symm hne)
      set ε : ℝ := min ε₁ ((d / (2 * K)) ^ 2)
      have hε_pos : 0 < ε := lt_min hε₁_pos (sq_pos_of_pos (by positivity))
      have h1 := hbd ε hε_pos (min_le_left _ _)
      have h2 : Real.sqrt ε ≤ d / (2 * K) := by
        have hrt := Real.sqrt_le_sqrt (min_le_right ε₁ ((d / (2 * K)) ^ 2))
        rwa [Real.sqrt_sq (by positivity)] at hrt
      have h3 : K * Real.sqrt ε ≤ d / 2 :=
        (mul_le_mul_of_nonneg_left h2 hK.le).trans_eq (by field_simp [hK.ne'])
      linarith
    have hb0 : ‖perturbedBlaschke μ n a z - perturbedPhase μ n a lam₀ * z ^ n‖ = 0 :=
      hzero_of_le (norm_nonneg _) (by positivity) fun ε h0 h1 ↦ (h_at ε h0 h1).2.1
    have hp0 : ‖(opucPerturbedPhiStar μ n a).eval lam₀ /
        (opucPerturbedPhiStar μ n a).eval z - 1‖ = 0 :=
      hzero_of_le (norm_nonneg _) (by positivity) fun ε h0 h1 ↦ (h_at ε h0 h1).2.2
    refine ⟨(h_at ε₁ hε₁_pos le_rfl).1, ?_, ?_, ?_, ?_⟩ <;> simp [hb0, hp0]
  · exact closedBall_perturbed_bounds_pos hC₀_pos hArc hsupp hn ha hlam₀ ζ hρ_lo hρ_hi
      hB1 hpow_ge hE_pos hsmall hint

end PerturbedClosedBallBounds

end Papers.arxiv_2306_13722

end
