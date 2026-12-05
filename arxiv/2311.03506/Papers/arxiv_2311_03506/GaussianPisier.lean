module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey G. Bobkov, Bruno Volzone, "On Gilles
   Pisier’s approach to Gaussian concentration, isoperimetry, and Poincaré-type inequalities",
   arXiv:2311.03506, https://arxiv.org/abs/2311.03506, DOI: https://doi.org/10.1214/24-ejp1104.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2311_03506.SphericalCup

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.Continuous
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.StrictConvexSpace
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Gaussian.Transforms

/-!
# Pisier's Inequalities, Gaussian `Lᵖ` Poincaré Bounds, and Concentration

This module formalizes Section 1 of Bobkov and Volzone (`arXiv:2311.03506`):

* `measurePreserving_sphericalRotation_withDensity` and `sphericalCup_withDensity_eq_self`:
  rotational invariance and spherical cup self-duality (`μ̂ = μ`) for radially symmetric densities
  on `ℝⁿ × ℝⁿ`;
* `stdGaussian_prod_eq_withDensity`, `measurePreserving_sphericalRotation_stdGaussian`, and
  `sphericalCup_stdGaussian_prod`: rotational invariance of `γₙ ⊗ γₙ` under `U_t`;
* `pisier_gaussian_ineq` and `pisier_gaussian_mean_zero_ineq`: Theorem 1.1
  (`\label{gaussianineqth}`, Eqs. `\eqref{Pisier}` and `\eqref{Pisier2}`), Pisier's
  integro-differential inequalities on Gauss space `(ℝⁿ, γₙ)`;
* `gaussianPoincareConst`, `gaussian_lp_poincare_double`, and `gaussian_lp_poincare`:
  Gaussian `Lᵖ` Poincaré-type inequalities (Eqs. `\eqref{Gaussdoubineq}`–`\eqref{Gaussclassineq}`)
  with dimension-free constants `c_p = (π / 2)^p (2^{p/2} / √π) Γ((p + 1) / 2)`;
* `gaussian_exp_concentration`: the Gaussian dimension-free exponential concentration bound
  `E exp(f(X)) ≤ E exp((π² / 8) ‖∇f(X)‖²)` for `γₙ`-mean-zero `f`
  (Eq. `\eqref{exponentialboundgaus}`).

## Main declarations

* `Papers.arxiv_2311_03506.pisier_gaussian_ineq`
* `Papers.arxiv_2311_03506.pisier_gaussian_mean_zero_ineq`
* `Papers.arxiv_2311_03506.gaussianPoincareConst`
* `Papers.arxiv_2311_03506.gaussian_lp_poincare_double`
* `Papers.arxiv_2311_03506.gaussian_lp_poincare`
* `Papers.arxiv_2311_03506.gaussian_exp_concentration`

## Source correspondence

* `main.tex` (`arXiv:2311.03506`, Section 1):
  - Theorem `\ref{gaussianineqth}`, Eqs. `\eqref{Pisier}`–`\eqref{Pisier2}` (`pisier_gaussian_ineq`,
    `pisier_gaussian_mean_zero_ineq`)
  - Eqs. `\eqref{Gaussdoubineq}`–`\eqref{Gaussclassineq}` (`gaussian_lp_poincare_double`,
    `gaussian_lp_poincare`)
  - Eq. `\eqref{exponentialboundgaus}` (`gaussian_exp_concentration`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2311_03506

/-! ### Rotational invariance and Pisier's inequality in Gauss space (Section 1) -/

/-- Any measure `volume.withDensity w` on `ℝⁿ × ℝⁿ` whose density `w` is invariant under
`sphericalRotation n t` is preserved by `sphericalRotation n t`. -/
theorem measurePreserving_sphericalRotation_withDensity {n : ℕ}
    {w : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    (t : ℝ)
    (hw_inv : ∀ p, w (sphericalRotation n t p) = w p) :
    MeasurePreserving (sphericalRotation n t) (volume.withDensity w) (volume.withDensity w) := by
  have hmeas : Measurable (sphericalRotation n t) :=
    (linearEquivHomeomorph (sphericalRotation n t)).measurable
  refine ⟨hmeas, ?_⟩
  ext s hs
  rw [Measure.map_apply hmeas hs, withDensity_apply _ (hmeas hs), withDensity_apply _ hs]
  have hcomp : (s.indicator w) ∘ (sphericalRotation n t) =
      ((sphericalRotation n t) ⁻¹' s).indicator w := by
    ext p
    by_cases hp : sphericalRotation n t p ∈ s
    · simp only [Function.comp_apply, Set.indicator_of_mem hp,
        Set.indicator_of_mem (show p ∈ (sphericalRotation n t) ⁻¹' s from hp), hw_inv p]
    · simp only [Function.comp_apply, Set.indicator_of_notMem hp,
        Set.indicator_of_notMem (show p ∉ (sphericalRotation n t) ⁻¹' s from hp)]
  have hset : (∫⁻ p in (sphericalRotation n t) ⁻¹' s, w p) =
      ∫⁻ p, ((sphericalRotation n t) ⁻¹' s).indicator w p :=
    (lintegral_indicator (hmeas hs) w).symm
  rw [hset, ← hcomp, ← lintegral_indicator hs w]
  exact (volume_preserving_sphericalRotation n t).lintegral_comp_emb
    (linearEquivHomeomorph (sphericalRotation n t)).measurableEmbedding (s.indicator w)

/-- Any density-defined measure on `ℝⁿ × ℝⁿ` whose density is invariant under all rotations
`U_t` (`0 < t < π/2`) coincides with its spherical cup (`μ̂ = μ`). -/
theorem sphericalCup_withDensity_eq_self {n : ℕ}
    {w : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) → ℝ≥0∞}
    (hw_inv : ∀ t p, w (sphericalRotation n t p) = w p) :
    sphericalCup (volume.withDensity w) = volume.withDensity w := by
  ext s hs
  rw [← lintegral_indicator_one hs, lintegral_sphericalCup _ (measurable_one.indicator hs)]
  have hslice : (fun t : ℝ ↦
      ∫⁻ p, s.indicator 1 (sphericalRotation n t p) ∂(volume.withDensity w)) =
      fun _ : ℝ ↦ ∫⁻ p, s.indicator 1 p ∂(volume.withDensity w) := funext fun t ↦
    (measurePreserving_sphericalRotation_withDensity t (hw_inv t)).lintegral_comp_emb
      (linearEquivHomeomorph (sphericalRotation n t)).measurableEmbedding (s.indicator 1)
  rw [hslice, lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioo, sub_zero,
    mul_comm (ENNReal.ofReal (2 / Real.pi)), mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  have hpi : (Real.pi / 2) * (2 / Real.pi) = 1 := by field_simp [Real.pi_ne_zero]
  rw [hpi, ENNReal.ofReal_one, mul_one]
  exact lintegral_indicator_one hs

/-- Explicit density representation of the product Gaussian `γₙ ⊗ γₙ` on `ℝⁿ × ℝⁿ`. -/
theorem stdGaussian_prod_eq_withDensity (n : ℕ) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n))) =
      volume.withDensity (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ)) *
          Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2))) := by
  rw [TauCeti.Probability.stdGaussian_eq_withDensity, Fintype.card_fin]
  set f : EuclideanSpace ℝ (Fin n) → ℝ≥0∞ := fun x ↦
    ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))
  have hf : Measurable f := by fun_prop
  rw [prod_withDensity hf hf, Measure.volume_eq_prod]
  refine withDensity_congr_ae (Eventually.of_forall fun p ↦ ?_)
  dsimp only [f]
  have ha : 0 ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖p.1‖ ^ 2 / 2) := by positivity
  rw [← ENNReal.ofReal_mul ha]
  congr 1
  calc
    ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖p.1‖ ^ 2 / 2)) *
        ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖p.2‖ ^ 2 / 2))
      = ((2 * Real.pi) ^ (-(n : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2)) *
          (Real.exp (-‖p.1‖ ^ 2 / 2) * Real.exp (-‖p.2‖ ^ 2 / 2)) := by ring
    _ = (2 * Real.pi) ^ (-(n : ℝ) / 2 + -(n : ℝ) / 2) *
          Real.exp (-‖p.1‖ ^ 2 / 2 + -‖p.2‖ ^ 2 / 2) := by
        rw [← Real.rpow_add (by positivity), ← Real.exp_add]
    _ = (2 * Real.pi) ^ (-(n : ℝ)) * Real.exp (-(‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) / 2) := by
        congr 2 <;> ring

/-- Rotational invariance of `γₙ ⊗ γₙ` under `U_t` (`(γₙ ⊗ γₙ) ∘ U_t⁻¹ = γₙ ⊗ γₙ`). -/
theorem measurePreserving_sphericalRotation_stdGaussian (n : ℕ) (t : ℝ) :
    MeasurePreserving (sphericalRotation n t)
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n))))
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) := by
  rw [stdGaussian_prod_eq_withDensity]
  refine measurePreserving_sphericalRotation_withDensity t fun p ↦ ?_
  simp only [sphericalRotation_norm_sq]

/-- The spherical cup of `γₙ ⊗ γₙ` is `γₙ ⊗ γₙ` itself. -/
theorem sphericalCup_stdGaussian_prod (n : ℕ) :
    sphericalCup
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) =
      (stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  rw [stdGaussian_prod_eq_withDensity]
  refine sphericalCup_withDensity_eq_self fun t p ↦ ?_
  simp only [sphericalRotation_norm_sq]

/-- **Theorem 1.1 (`\label{gaussianineqth}`, Eq. `\eqref{Pisier}`)**: Pisier's integro-differential
inequality for a convex function `Ψ : ℝ → ℝ` and a `C¹` function `f : ℝⁿ → ℝ` with respect to
the standard Gaussian measure `γₙ`. -/
theorem pisier_gaussian_ineq {n : ℕ} {Ψ : ℝ → ℝ} (hΨ_conv : ConvexOn ℝ univ Ψ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hint_lhs : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      Ψ (f p.2 - f p.1))
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))))
    (hint_rhs : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      Ψ ((Real.pi / 2) * inner ℝ (gradient f p.1) p.2))
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n))))) :
    ∫ x, ∫ y, Ψ (f y - f x) ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      ∫ x, ∫ y, Ψ ((Real.pi / 2) * inner ℝ (gradient f x) y)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  rw [← integral_prod _ hint_lhs, ← integral_prod _ hint_rhs]
  have hΨ_cont : Continuous Ψ := by
    have hcont_on := hΨ_conv.continuousOn_interior
    rw [interior_univ] at hcont_on
    exact continuousOn_univ.mp hcont_on
  have hgrad_cont : Continuous (gradient f) :=
    (hf.gradient_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
  have hslice_int : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      Integrable (fun t ↦ Ψ ((Real.pi / 2) *
        inner ℝ (gradient f (sphericalRotation n t p).1) (sphericalRotation n t p).2))
        quarterCircleProbMeasure := by
    intro p
    have hcont_t : Continuous (fun t ↦ Ψ ((Real.pi / 2) *
        inner ℝ (gradient f (sphericalRotation n t p).1) (sphericalRotation n t p).2)) := by
      refine hΨ_cont.comp (continuous_const.mul (Continuous.inner ?_ ?_))
      · exact hgrad_cont.comp (by
          simp only [sphericalRotation_apply]
          exact (Real.continuous_cos.smul continuous_const).add
            (Real.continuous_sin.smul continuous_const))
      · simp only [sphericalRotation_apply]
        exact (Real.continuous_sin.neg.smul continuous_const).add
          (Real.continuous_cos.smul continuous_const)
    exact hcont_t.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
      |>.smul_measure ENNReal.ofReal_ne_top
  have hprod_int : Integrable
      (Function.uncurry fun t (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
        Ψ ((Real.pi / 2) *
          inner ℝ (gradient f (sphericalRotation n t p).1) (sphericalRotation n t p).2))
      (quarterCircleProbMeasure.prod (γ.prod γ)) := by
    have haes : AEStronglyMeasurable
        (Function.uncurry fun t (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ↦
          Ψ ((Real.pi / 2) *
            inner ℝ (gradient f (sphericalRotation n t p).1) (sphericalRotation n t p).2))
        (quarterCircleProbMeasure.prod (γ.prod γ)) := by
      refine (hΨ_cont.comp (continuous_const.mul (Continuous.inner ?_ ?_))).aestronglyMeasurable
      · refine hgrad_cont.comp ?_
        simp only [sphericalRotation_apply]
        exact ((Real.continuous_cos.comp continuous_fst).smul
          (continuous_fst.comp continuous_snd)).add
          ((Real.continuous_sin.comp continuous_fst).smul (continuous_snd.comp continuous_snd))
      · simp only [sphericalRotation_apply]
        exact ((Real.continuous_sin.comp continuous_fst).neg.smul
          (continuous_fst.comp continuous_snd)).add
          ((Real.continuous_cos.comp continuous_fst).smul (continuous_snd.comp continuous_snd))
    refine ⟨haes, ?_⟩
    rw [HasFiniteIntegral, lintegral_prod _ haes.eNorm]
    dsimp only [Function.uncurry_apply_pair]
    have hslice_enorm : ∀ t : ℝ,
        (∫⁻ p, ‖Ψ ((Real.pi / 2) *
          inner ℝ (gradient f (sphericalRotation n t p).1) (sphericalRotation n t p).2)‖ₑ
          ∂(γ.prod γ)) =
        ∫⁻ p, ‖Ψ ((Real.pi / 2) * inner ℝ (gradient f p.1) p.2)‖ₑ ∂(γ.prod γ) := fun t ↦
      (measurePreserving_sphericalRotation_stdGaussian n t).lintegral_comp_emb
        (linearEquivHomeomorph (sphericalRotation n t)).measurableEmbedding
        (fun q ↦ ‖Ψ ((Real.pi / 2) * inner ℝ (gradient f q.1) q.2)‖ₑ)
    simp_rw [hslice_enorm]
    rw [lintegral_const, measure_univ, mul_one]
    exact hint_rhs.2
  have hpointwise : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      Ψ (f p.2 - f p.1) ≤
        ∫ t, Ψ ((Real.pi / 2) *
          inner ℝ (gradient f (sphericalRotation n t p).1) (sphericalRotation n t p).2)
          ∂quarterCircleProbMeasure := by
    intro p
    have hftc : f p.2 - f p.1 =
        ∫ t in (0 : ℝ)..(Real.pi / 2),
          inner ℝ (gradient f (sphericalRotation n t p).1) (sphericalRotation n t p).2 := by
      have hderiv : ∀ t ∈ Set.uIcc (0 : ℝ) (Real.pi / 2),
          HasDerivAt (fun s ↦ f (sphericalRotation n s p).1)
            (inner ℝ (gradient f (sphericalRotation n t p).1) (sphericalRotation n t p).2) t := by
        intro t _
        have hpath : HasDerivAt (fun s ↦ (sphericalRotation n s p).1)
            (sphericalRotation n t p).2 t := by
          simp only [sphericalRotation_apply]
          have h1 : HasDerivAt (fun s ↦ Real.cos s • p.1) (-Real.sin t • p.1) t := by
            simpa using (Real.hasDerivAt_cos t).smul_const p.1
          have h2 : HasDerivAt (fun s ↦ Real.sin s • p.2) (Real.cos t • p.2) t := by
            simpa using (Real.hasDerivAt_sin t).smul_const p.2
          convert h1.add h2 using 1
        have hg_at := (hf.differentiable (by norm_num : (1 : WithTop ℕ∞) ≠ 0)
          (sphericalRotation n t p).1).hasGradientAt
        exact hg_at.hasFDerivAt.comp_hasDerivAt t hpath
      have hint_deriv : IntervalIntegrable
          (fun t ↦ inner ℝ (gradient f (sphericalRotation n t p).1) (sphericalRotation n t p).2)
          volume 0 (Real.pi / 2) := by
        refine Continuous.intervalIntegrable ?_ 0 (Real.pi / 2)
        refine Continuous.inner (hgrad_cont.comp ?_) ?_
        · simp only [sphericalRotation_apply]
          exact (Real.continuous_cos.smul continuous_const).add
            (Real.continuous_sin.smul continuous_const)
        · simp only [sphericalRotation_apply]
          exact (Real.continuous_sin.neg.smul continuous_const).add
            (Real.continuous_cos.smul continuous_const)
      have h0 : f (sphericalRotation n 0 p).1 = f p.1 := by simp [sphericalRotation_apply]
      have hpi2 : f (sphericalRotation n (Real.pi / 2) p).1 = f p.2 := by
        simp [sphericalRotation_apply]
      rw [← hpi2, ← h0]
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_deriv).symm
    have havg : f p.2 - f p.1 =
        ∫ t, (Real.pi / 2) *
          inner ℝ (gradient f (sphericalRotation n t p).1) (sphericalRotation n t p).2
          ∂quarterCircleProbMeasure := by
      rw [hftc, intervalIntegral.integral_of_le (by positivity),
        ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      simp only [quarterCircleProbMeasure_def, integral_smul_measure, ENNReal.toReal_ofReal
        (by positivity : (0 : ℝ) ≤ 2 / Real.pi), smul_eq_mul]
      rw [← integral_const_mul]
      have hconst : (2 / Real.pi) * (Real.pi / 2) = 1 := by field_simp [Real.pi_ne_zero]
      simp_rw [← mul_assoc, hconst, one_mul]
    rw [havg]
    have hint_g : Integrable
        (fun t ↦ (Real.pi / 2) *
          inner ℝ (gradient f (sphericalRotation n t p).1) (sphericalRotation n t p).2)
        quarterCircleProbMeasure := by
      have hcont_g : Continuous
          (fun t ↦ (Real.pi / 2) *
            inner ℝ (gradient f (sphericalRotation n t p).1) (sphericalRotation n t p).2) := by
        refine continuous_const.mul (Continuous.inner (hgrad_cont.comp ?_) ?_)
        · simp only [sphericalRotation_apply]
          exact (Real.continuous_cos.smul continuous_const).add
            (Real.continuous_sin.smul continuous_const)
        · simp only [sphericalRotation_apply]
          exact (Real.continuous_sin.neg.smul continuous_const).add
            (Real.continuous_cos.smul continuous_const)
      exact hcont_g.continuousOn.integrableOn_Icc.mono_set Set.Ioo_subset_Icc_self
        |>.smul_measure ENNReal.ofReal_ne_top
    exact hΨ_conv.map_integral_le (by simpa using hΨ_conv.continuousOn_interior) isClosed_univ
      (Eventually.of_forall fun _ ↦ mem_univ _) hint_g (hslice_int p)
  calc
    ∫ p, Ψ (f p.2 - f p.1) ∂(γ.prod γ)
      ≤ ∫ p, ∫ t, Ψ ((Real.pi / 2) *
          inner ℝ (gradient f (sphericalRotation n t p).1) (sphericalRotation n t p).2)
          ∂quarterCircleProbMeasure ∂(γ.prod γ) :=
        integral_mono hint_lhs hprod_int.integral_prod_right hpointwise
    _ = ∫ x : ℝ × (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)),
          Ψ ((Real.pi / 2) *
            inner ℝ (gradient f (sphericalRotation n x.1 x.2).1) (sphericalRotation n x.1 x.2).2)
          ∂(quarterCircleProbMeasure.prod (γ.prod γ)) :=
        (integral_prod_symm _ hprod_int).symm
    _ = ∫ t, ∫ p, Ψ ((Real.pi / 2) *
          inner ℝ (gradient f (sphericalRotation n t p).1) (sphericalRotation n t p).2)
          ∂(γ.prod γ) ∂quarterCircleProbMeasure :=
        integral_prod _ hprod_int
    _ = ∫ _, ∫ q, Ψ ((Real.pi / 2) * inner ℝ (gradient f q.1) q.2) ∂(γ.prod γ)
          ∂quarterCircleProbMeasure := by
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        exact (measurePreserving_sphericalRotation_stdGaussian n t).integral_comp
          (linearEquivHomeomorph (sphericalRotation n t)).measurableEmbedding
          (fun q ↦ Ψ ((Real.pi / 2) * inner ℝ (gradient f q.1) q.2))
    _ = ∫ q, Ψ ((Real.pi / 2) * inner ℝ (gradient f q.1) q.2) ∂(γ.prod γ) := by simp

/-- **Theorem 1.1 (`\label{gaussianineqth}`, Eq. `\eqref{Pisier2}`)**: If `f` has `γₙ`-mean zero,
then `∫ Ψ(f) dγₙ ≤ ∬ Ψ((π/2)⟪∇f(x), y⟫) dγₙ(x) dγₙ(y)`. -/
theorem pisier_gaussian_mean_zero_ineq {n : ℕ} {Ψ : ℝ → ℝ} (hΨ_conv : ConvexOn ℝ univ Ψ)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hf_int : Integrable f (stdGaussian (EuclideanSpace ℝ (Fin n))))
    (hmean : ∫ x, f x ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) = 0)
    (hint_f : Integrable (fun x ↦ Ψ (f x)) (stdGaussian (EuclideanSpace ℝ (Fin n))))
    (hint_lhs : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      Ψ (f p.2 - f p.1))
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))))
    (hint_rhs : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      Ψ ((Real.pi / 2) * inner ℝ (gradient f p.1) p.2))
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n))))) :
    ∫ x, Ψ (f x) ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
      ∫ x, ∫ y, Ψ ((Real.pi / 2) * inner ℝ (gradient f x) y)
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))
        ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hint_swap : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      Ψ (f p.1 - f p.2)) (γ.prod γ) :=
    ((Measure.measurePreserving_swap (μ := γ) (ν := γ)).integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding
      (g := fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ Ψ (f p.2 - f p.1))).mpr
      hint_lhs
  have hjensen : ∫ x, Ψ (f x) ∂γ ≤ ∫ x, ∫ y, Ψ (f x - f y) ∂γ ∂γ := by
    refine integral_mono_ae hint_f hint_swap.integral_prod_left ?_
    filter_upwards [hint_swap.prod_right_ae] with x hx
    have hmean_x : f x = ∫ y, (f x - f y) ∂γ := by
      rw [integral_sub (integrable_const _) hf_int, integral_const, probReal_univ, one_smul,
        hmean, sub_zero]
    nth_rw 1 [hmean_x]
    exact hΨ_conv.map_integral_le (by simpa using hΨ_conv.continuousOn_interior) isClosed_univ
      (Eventually.of_forall fun _ ↦ mem_univ _) ((integrable_const _).sub hf_int) hx
  have hsymm_eq : ∫ x, ∫ y, Ψ (f x - f y) ∂γ ∂γ = ∫ x, ∫ y, Ψ (f y - f x) ∂γ ∂γ := by
    rw [← integral_prod _ hint_swap, ← integral_prod _ hint_lhs]
    exact (Measure.measurePreserving_swap (μ := γ) (ν := γ)).integral_comp
      MeasurableEquiv.prodComm.measurableEmbedding (fun p ↦ Ψ (f p.2 - f p.1))
  exact hjensen.trans (hsymm_eq ▸ pisier_gaussian_ineq hΨ_conv hf hint_lhs hint_rhs)

/-! ### Gaussian projections, `Lᵖ` Poincaré inequalities, and exponential concentration -/

/-- The pushforward of `stdGaussian (EuclideanSpace ℝ (Fin n))` under `y ↦ ⟪v, y⟫` is the
rescaled 1D standard Gaussian `(gaussianReal 0 1).map (‖v‖ * ·)`. -/
theorem stdGaussian_map_inner {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun y ↦ inner ℝ v y) =
      (gaussianReal 0 1).map (fun t ↦ ‖v‖ * t) := by
  by_cases hv : v = 0
  · subst hv
    simp
  · have hnorm_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv
    let u : EuclideanSpace ℝ (Fin n) := (‖v‖⁻¹) • v
    have hu_norm : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hnorm_pos.ne']
    have hn_pos : 0 < n := by
      by_contra hn0
      simp only [not_lt, Nat.le_zero] at hn0
      subst hn0
      exact hv (Subsingleton.elim _ _)
    let i₀ : Fin n := ⟨0, hn_pos⟩
    have hortho : Orthonormal ℝ (({i₀} : Set (Fin n)).domRestrict (fun _ : Fin n ↦ u)) := by
      rw [orthonormal_iff_ite]
      rintro ⟨i, hi⟩ ⟨j, hj⟩
      simp only [Set.mem_singleton_iff] at hi hj
      subst hi; subst hj
      simp [Set.domRestrict_apply, hu_norm]
    have hcard : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = Fintype.card (Fin n) := by
      simp
    obtain ⟨b, hb⟩ := hortho.exists_orthonormalBasis_extension_of_card_eq hcard
    have hb0 : b i₀ = u := hb i₀ (Set.mem_singleton i₀)
    have hstd_b := stdGaussian_eq_map_pi_orthonormalBasis b
    have hmeas_b : Measurable (fun x : Fin n → ℝ ↦ ∑ i, x i • b i) :=
      Finset.measurable_sum _ fun i _ ↦ (measurable_pi_apply i).smul_const (b i)
    have hunit : (stdGaussian (EuclideanSpace ℝ (Fin n))).map (fun y ↦ inner ℝ u y) =
        gaussianReal 0 1 := by
      rw [hstd_b, Measure.map_map (g := fun y ↦ inner ℝ u y)
        (f := fun x : Fin n → ℝ ↦ ∑ i, x i • b i)
        (continuous_const.inner continuous_id).measurable hmeas_b]
      have hcomp : ((fun y ↦ inner ℝ u y) ∘ fun x : Fin n → ℝ ↦ ∑ i, x i • b i) =
          fun x ↦ x i₀ := by
        ext x
        simp only [Function.comp_apply, ← hb0, inner_sum, inner_smul_right]
        simp [orthonormal_iff_ite.mp b.orthonormal]
      rw [hcomp]
      exact (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) i₀).map_eq
    have hscale : (fun y ↦ inner ℝ v y) = (fun t ↦ ‖v‖ * t) ∘ (fun y ↦ inner ℝ u y) := by
      ext y
      simp only [Function.comp_apply, u, inner_smul_left, RCLike.conj_to_real]
      field_simp [hnorm_pos.ne']
    rw [hscale, ← Measure.map_map (g := fun t ↦ ‖v‖ * t) (f := fun y ↦ inner ℝ u y)
      (continuous_const.mul continuous_id).measurable
      (continuous_const.inner continuous_id).measurable, hunit]

/-- Absolute `p`-th moment of a standard normal variable `ξ ~ N(0, 1)` (`p > -1`). -/
theorem integral_abs_rpow_gaussianReal_std {p : ℝ} (hp : -1 < p) :
    ∫ ξ : ℝ, |ξ| ^ p ∂(gaussianReal 0 1) =
      (2 ^ (p / 2) / Real.sqrt Real.pi) * Real.Gamma ((p + 1) / 2) := by
  have hsn : ‖(EuclideanSpace.single (0 : Fin 1) (1 : ℝ))‖ = 1 := by
    rw [EuclideanSpace.norm_eq]
    simp
  have h1d : (stdGaussian (EuclideanSpace ℝ (Fin 1))).map
      (fun y : EuclideanSpace ℝ (Fin 1) ↦ inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) y) =
      gaussianReal 0 1 := by
    rw [stdGaussian_map_inner, hsn]
    simp
  have hnorm1 : (stdGaussian (EuclideanSpace ℝ (Fin 1))).map (fun y ↦ ‖y‖) =
      TauCeti.Probability.chiMeasure 1 1 := by
    simp [TauCeti.Probability.stdGaussian_map_norm]
  have hinner_norm : ∀ y : EuclideanSpace ℝ (Fin 1),
      |inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) y| = ‖y‖ := by
    intro y
    rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.norm_eq]
    simp [dotProduct, Real.sqrt_sq_eq_abs]
  calc
    ∫ ξ : ℝ, |ξ| ^ p ∂(gaussianReal 0 1)
      = ∫ y : EuclideanSpace ℝ (Fin 1),
          |inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) y| ^ p
          ∂(stdGaussian (EuclideanSpace ℝ (Fin 1))) := by
        rw [← h1d, integral_map
          (φ := fun y : EuclideanSpace ℝ (Fin 1) ↦ inner ℝ (EuclideanSpace.single 0 (1 : ℝ)) y)
          (f := fun r : ℝ ↦ |r| ^ p)
          (continuous_const.inner continuous_id).aemeasurable
          (continuous_abs.measurable.pow_const p).aestronglyMeasurable]
    _ = ∫ y : EuclideanSpace ℝ (Fin 1), ‖y‖ ^ p
          ∂(stdGaussian (EuclideanSpace ℝ (Fin 1))) := by
        simp_rw [hinner_norm]
    _ = ∫ r : ℝ, r ^ p ∂(TauCeti.Probability.chiMeasure 1 1) := by
        rw [← hnorm1, integral_map (φ := fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖)
          (f := fun r : ℝ ↦ r ^ p)
          measurable_norm.aemeasurable (measurable_id.pow_const p).aestronglyMeasurable]
    _ = (2 ^ (p / 2) / Real.sqrt Real.pi) * Real.Gamma ((p + 1) / 2) := by
        rw [TauCeti.Probability.integral_rpow_chiMeasure (by norm_num) (by norm_num) hp,
          Real.Gamma_one_half_eq, one_rpow, one_mul]
        ring_nf

/-- `p`-th absolute directional Gaussian moment:
`∫ |⟪v, y⟫|^p dγₙ(y) = ‖v‖^p (2^{p/2} / √π) Γ((p + 1) / 2)`. -/
theorem integral_abs_inner_rpow_stdGaussian {n : ℕ} (v : EuclideanSpace ℝ (Fin n))
    {p : ℝ} (hp : 0 ≤ p) :
    ∫ y, |inner ℝ v y| ^ p ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) =
      ‖v‖ ^ p * ((2 ^ (p / 2) / Real.sqrt Real.pi) * Real.Gamma ((p + 1) / 2)) := by
  rw [← integral_map (φ := fun y ↦ inner ℝ v y) (f := fun r : ℝ ↦ |r| ^ p)
    (continuous_const.inner continuous_id).aemeasurable
    (continuous_abs.measurable.pow_const p).aestronglyMeasurable, stdGaussian_map_inner,
    integral_map (φ := fun t : ℝ ↦ ‖v‖ * t) (f := fun r : ℝ ↦ |r| ^ p)
      (continuous_const.mul continuous_id).aemeasurable
      (continuous_abs.measurable.pow_const p).aestronglyMeasurable]
  have hcomp : (fun t : ℝ ↦ |‖v‖ * t| ^ p) =
      fun t ↦ ‖v‖ ^ p * |t| ^ p := by
    ext t
    rw [abs_mul, abs_of_nonneg (norm_nonneg v), Real.mul_rpow (norm_nonneg v) (abs_nonneg t)]
  simp_rw [hcomp]
  rw [integral_const_mul, integral_abs_rpow_gaussianReal_std (by linarith)]

/-- Dimension-free constant `c_p = (π / 2)^p (2^{p/2} / √π) Γ((p + 1) / 2)` in the Gaussian
`Lᵖ` Poincaré inequalities (Eqs. `\eqref{Gaussdoubineq}`–`\eqref{Gaussclassineq}`). -/
@[expose] def gaussianPoincareConst (p : ℝ) : ℝ :=
  (Real.pi / 2) ^ p * (2 ^ (p / 2) / Real.sqrt Real.pi) * Real.Gamma ((p + 1) / 2)

theorem gaussianPoincareConst_def (p : ℝ) :
    gaussianPoincareConst p =
      (Real.pi / 2) ^ p * (2 ^ (p / 2) / Real.sqrt Real.pi) * Real.Gamma ((p + 1) / 2) := rfl

/-- **Gaussian `Lᵖ` Poincaré inequality (Eq. `\eqref{Gaussdoubineq}`)**:
`∬ |f(x) - f(y)|^p dγₙ(x) dγₙ(y) ≤ c_p ∫ ‖∇f(x)‖^p dγₙ(x)` for `p ≥ 1`, with integrability of the
left-hand side deduced from integrability of `‖∇f‖^p`. -/
theorem gaussian_lp_poincare_double {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hint_grad : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖gradient f x‖ ^ p)
      (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        |f q.1 - f q.2| ^ p)
        ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod (stdGaussian (EuclideanSpace ℝ (Fin n)))) ∧
      ∫ x, ∫ y, |f x - f y| ^ p ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))
          ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
        gaussianPoincareConst p *
          ∫ x, ‖gradient f x‖ ^ p ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hconv : ConvexOn ℝ univ (fun r : ℝ ↦ |r| ^ p) := by
    simpa [Real.norm_eq_abs] using TauCeti.convexOn_norm_rpow (E := ℝ) hp
  have hint_rhs : Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      |(Real.pi / 2) * inner ℝ (gradient f q.1) q.2| ^ p) (γ.prod γ) := by
    have hgrad_cont : Continuous (gradient f) :=
      (hf.gradient_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
    have haes : AEStronglyMeasurable
        (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          |(Real.pi / 2) * inner ℝ (gradient f q.1) q.2| ^ p) (γ.prod γ) :=
      (((continuous_const.mul (Continuous.inner (hgrad_cont.comp continuous_fst)
          continuous_snd)).abs.measurable).pow_const p).aestronglyMeasurable
    refine (integrable_prod_iff haes).mpr ⟨Eventually.of_forall fun x ↦ ?_, ?_⟩
    · have hpow : Integrable (fun t : ℝ ↦ |t| ^ p) (gaussianReal 0 1) := by
        let k := Nat.ceil p
        have hexp_sum : Integrable (fun t : ℝ ↦
            (1 : ℝ) + (k.factorial : ℝ) * (Real.exp ((1 : ℝ) * t) + Real.exp ((-1 : ℝ) * t)))
            (gaussianReal 0 1) :=
          (integrable_const (1 : ℝ)).add
            (((integrable_exp_mul_gaussianReal 1).add
              (integrable_exp_mul_gaussianReal (-1))).const_mul (k.factorial : ℝ))
        refine hexp_sum.mono' (continuous_abs.measurable.pow_const p).aestronglyMeasurable
          (Eventually.of_forall fun t ↦ ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
        have hk_bound : |t| ^ k ≤
            (k.factorial : ℝ) * (Real.exp ((1 : ℝ) * t) + Real.exp ((-1 : ℝ) * t)) := by
          have hfac : |t| ^ k / (k.factorial : ℝ) ≤ Real.exp |t| :=
            Real.pow_div_factorial_le_exp |t| (abs_nonneg t) k
          have hfac_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
          have hpow_le : |t| ^ k ≤ (k.factorial : ℝ) * Real.exp |t| := by
            rwa [div_le_iff₀ hfac_pos, mul_comm] at hfac
          have habs_exp : Real.exp |t| ≤ Real.exp ((1 : ℝ) * t) + Real.exp ((-1 : ℝ) * t) := by
            rcases le_total 0 t with ht | ht
            · rw [abs_of_nonneg ht, one_mul]
              linarith [Real.exp_pos ((-1 : ℝ) * t)]
            · rw [abs_of_nonpos ht]
              have hneg : (-1 : ℝ) * t = -t := by ring
              rw [hneg]
              linarith [Real.exp_pos ((1 : ℝ) * t)]
          exact hpow_le.trans (mul_le_mul_of_nonneg_left habs_exp hfac_pos.le)
        by_cases ht1 : |t| ≤ 1
        · exact le_add_of_le_of_nonneg (Real.rpow_le_one (abs_nonneg t) ht1 (by linarith))
            (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
        · push Not at ht1
          have hle : |t| ^ p ≤ |t| ^ (k : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le ht1.le (Nat.le_ceil p)
          rw [Real.rpow_natCast] at hle
          exact le_add_of_nonneg_of_le zero_le_one (hle.trans hk_bound)
      have h1 : Integrable (fun t : ℝ ↦ |‖gradient f x‖ * t| ^ p) (gaussianReal 0 1) := by
        simpa [abs_mul, abs_of_nonneg (norm_nonneg _), Real.mul_rpow (norm_nonneg _)
          (abs_nonneg _)] using hpow.const_mul (‖gradient f x‖ ^ p)
      have hinner_int : Integrable (fun y ↦ |inner ℝ (gradient f x) y| ^ p) γ := by
        have hmap1 : Integrable (fun t : ℝ ↦ |t| ^ p)
            ((gaussianReal 0 1).map (fun t : ℝ ↦ ‖gradient f x‖ * t)) :=
          (integrable_map_measure (g := fun t : ℝ ↦ |t| ^ p)
            (continuous_abs.measurable.pow_const p).aestronglyMeasurable
            (continuous_const.mul continuous_id').aemeasurable).mpr h1
        rw [← stdGaussian_map_inner] at hmap1
        exact (integrable_map_measure (g := fun t : ℝ ↦ |t| ^ p)
          (continuous_abs.measurable.pow_const p).aestronglyMeasurable
          (continuous_const.inner continuous_id').aemeasurable).mp hmap1
      dsimp only
      have hscale : (fun y ↦ |(Real.pi / 2) * inner ℝ (gradient f x) y| ^ p) =
          fun y ↦ (Real.pi / 2) ^ p * |inner ℝ (gradient f x) y| ^ p := by
        ext y
        rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2),
          Real.mul_rpow (by positivity) (abs_nonneg _)]
      rw [hscale]
      exact hinner_int.const_mul _
    · dsimp only
      have hnonneg : ∀ x,
          (∫ y, ‖|(Real.pi / 2) * inner ℝ (gradient f x) y| ^ p‖ ∂γ) =
            ∫ y, |(Real.pi / 2) * inner ℝ (gradient f x) y| ^ p ∂γ := fun x ↦
        integral_congr_ae (Eventually.of_forall fun y ↦
          Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _))
      have hinner_eval : ∀ x,
          (∫ y, |(Real.pi / 2) * inner ℝ (gradient f x) y| ^ p ∂γ) =
            gaussianPoincareConst p * ‖gradient f x‖ ^ p := by
        intro x
        have hscale : (fun y ↦ |(Real.pi / 2) * inner ℝ (gradient f x) y| ^ p) =
            fun y ↦ (Real.pi / 2) ^ p * |inner ℝ (gradient f x) y| ^ p := by
          ext y
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2),
            Real.mul_rpow (by positivity) (abs_nonneg _)]
        rw [hscale, integral_const_mul, integral_abs_inner_rpow_stdGaussian _ (by linarith)]
        simp only [gaussianPoincareConst]
        ring
      simp_rw [hnonneg, hinner_eval]
      exact hint_grad.const_mul _
  have hint_lhs : Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      |f q.2 - f q.1| ^ p) (γ.prod γ) :=
    (pisier_sphericalCup_integral_ineq (γ.prod γ) hconv
      (fun r ↦ Real.rpow_nonneg (abs_nonneg r) p) hf
      (by rwa [sphericalCup_stdGaussian_prod])).1
  have hint_swap : Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      |f q.1 - f q.2| ^ p) (γ.prod γ) := by
    simpa [abs_sub_comm] using hint_lhs
  refine ⟨hint_swap, ?_⟩
  have hpisier := pisier_gaussian_ineq hconv hf hint_lhs hint_rhs
  have hsymm : ∫ x, ∫ y, |f x - f y| ^ p ∂γ ∂γ = ∫ x, ∫ y, |f y - f x| ^ p ∂γ ∂γ := by
    refine integral_congr_ae (Eventually.of_forall fun x ↦ integral_congr_ae
      (Eventually.of_forall fun y ↦ ?_))
    dsimp only
    rw [abs_sub_comm]
  rw [hsymm]
  refine hpisier.trans (le_of_eq ?_)
  have hrhs_eval : ∀ x,
      (∫ y, |(Real.pi / 2) * inner ℝ (gradient f x) y| ^ p ∂γ) =
        gaussianPoincareConst p * ‖gradient f x‖ ^ p := by
    intro x
    have hscale : (fun y ↦ |(Real.pi / 2) * inner ℝ (gradient f x) y| ^ p) =
        fun y ↦ (Real.pi / 2) ^ p * |inner ℝ (gradient f x) y| ^ p := by
      ext y
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2),
        Real.mul_rpow (by positivity) (abs_nonneg _)]
    rw [hscale, integral_const_mul, integral_abs_inner_rpow_stdGaussian _ (by linarith)]
    simp only [gaussianPoincareConst]
    ring
  rw [integral_congr_ae (Eventually.of_forall hrhs_eval), integral_const_mul]

/-- **Gaussian `Lᵖ` Poincaré inequality around the mean (Eq. `\eqref{Gaussclassineq}`)**:
`∫ |f - ∫ f dγₙ|^p dγₙ ≤ c_p ∫ ‖∇f‖^p dγₙ` for `p ≥ 1`, with integrability of `f` and
`|f - ∫ f dγₙ|^p` deduced from integrability of `‖∇f‖^p`. -/
theorem gaussian_lp_poincare {n : ℕ} {p : ℝ} (hp : 1 ≤ p)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hint_grad : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ ‖gradient f x‖ ^ p)
      (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    Integrable f (stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
      Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
        |f x - ∫ y, f y ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))| ^ p)
        (stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
      ∫ x, |f x - ∫ y, f y ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))| ^ p
          ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
        gaussianPoincareConst p *
          ∫ x, ‖gradient f x‖ ^ p ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hconv : ConvexOn ℝ univ (fun r : ℝ ↦ |r| ^ p) := by
    simpa [Real.norm_eq_abs] using TauCeti.convexOn_norm_rpow (E := ℝ) hp
  obtain ⟨hint_swap, hdouble⟩ := gaussian_lp_poincare_double hp hf hint_grad
  obtain ⟨y₀, hy₀⟩ := (hint_swap.prod_left_ae).exists
  have hf_sub_int : Integrable (fun x ↦ |f x - f y₀|) γ := by
    refine ((integrable_const (1 : ℝ)).add hy₀).mono'
      ((hf.continuous.sub continuous_const).abs.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _), Pi.add_apply]
    by_cases h1 : |f x - f y₀| ≤ 1
    · exact le_add_of_le_of_nonneg h1 (Real.rpow_nonneg (abs_nonneg _) p)
    · push Not at h1
      have hle : |f x - f y₀| ^ (1 : ℝ) ≤ |f x - f y₀| ^ p :=
        Real.rpow_le_rpow_of_exponent_le h1.le hp
      rw [Real.rpow_one] at hle
      exact le_add_of_nonneg_of_le zero_le_one hle
  have hf_int : Integrable f γ := by
    refine (hf_sub_int.add (integrable_const |f y₀|)).mono' hf.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    have htri := abs_add_le (f x - f y₀) (f y₀)
    rwa [sub_add_cancel] at htri
  have hae_jensen : ∀ᵐ x ∂γ,
      |f x - ∫ y, f y ∂γ| ^ p ≤ ∫ y, |f x - f y| ^ p ∂γ := by
    filter_upwards [hint_swap.prod_right_ae] with x hx
    have hmean_x : f x - ∫ y, f y ∂γ = ∫ y, (f x - f y) ∂γ := by
      rw [integral_sub (integrable_const _) hf_int, integral_const, probReal_univ, one_smul]
    nth_rw 1 [hmean_x]
    exact hconv.map_integral_le (by simpa using hconv.continuousOn_interior) isClosed_univ
      (Eventually.of_forall fun _ ↦ mem_univ _) ((integrable_const _).sub hf_int) hx
  have hint_mean : Integrable (fun x ↦ |f x - ∫ y, f y ∂γ| ^ p) γ := by
    refine hint_swap.integral_prod_left.mono'
      (((hf.continuous.sub continuous_const).abs.measurable.pow_const p).aestronglyMeasurable) ?_
    filter_upwards [hae_jensen] with x hx
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) p)]
    exact hx
  refine ⟨hf_int, hint_mean, ?_⟩
  have hjensen : ∫ x, |f x - ∫ y, f y ∂γ| ^ p ∂γ ≤ ∫ x, ∫ y, |f x - f y| ^ p ∂γ ∂γ :=
    integral_mono_ae hint_mean hint_swap.integral_prod_left hae_jensen
  exact hjensen.trans hdouble

/-- **Gaussian exponential concentration bound (Eq. `\eqref{exponentialboundgaus}`)**:
For a `C¹` function `f : ℝⁿ → ℝ` with `γₙ`-mean zero whose gradient satisfies
`∫ exp((π² / 8) ‖∇f(x)‖²) dγₙ(x) < ∞`, both `f` and `exp ∘ f` are `γₙ`-integrable and
`∫ exp(f(x)) dγₙ(x) ≤ ∫ exp((π² / 8) ‖∇f(x)‖²) dγₙ(x)`. -/
theorem gaussian_exp_concentration {n : ℕ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hmean : ∫ x, f x ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) = 0)
    (hint_grad : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      Real.exp ((Real.pi ^ 2 / 8) * ‖gradient f x‖ ^ 2))
      (stdGaussian (EuclideanSpace ℝ (Fin n)))) :
    Integrable f (stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
      Integrable (fun x ↦ Real.exp (f x)) (stdGaussian (EuclideanSpace ℝ (Fin n))) ∧
      ∫ x, Real.exp (f x) ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) ≤
        ∫ x, Real.exp ((Real.pi ^ 2 / 8) * ‖gradient f x‖ ^ 2)
          ∂(stdGaussian (EuclideanSpace ℝ (Fin n))) := by
  set γ := stdGaussian (EuclideanSpace ℝ (Fin n))
  have hmgf_inner : ∀ x : EuclideanSpace ℝ (Fin n),
      (∫ y, Real.exp ((Real.pi / 2) * inner ℝ (gradient f x) y) ∂γ) =
        Real.exp ((Real.pi ^ 2 / 8) * ‖gradient f x‖ ^ 2) := by
    intro x
    rw [← integral_map (φ := fun y ↦ inner ℝ (gradient f x) y)
      (f := fun r : ℝ ↦ Real.exp ((Real.pi / 2) * r))
      (continuous_const.inner continuous_id).aemeasurable
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable,
      stdGaussian_map_inner,
      integral_map (φ := fun t : ℝ ↦ ‖gradient f x‖ * t)
        (f := fun r : ℝ ↦ Real.exp ((Real.pi / 2) * r))
        (continuous_const.mul continuous_id).aemeasurable
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)).aestronglyMeasurable]
    have hcomp : (fun t : ℝ ↦ Real.exp ((Real.pi / 2) * (‖gradient f x‖ * t))) =
        fun t ↦ Real.exp (((Real.pi / 2) * ‖gradient f x‖) * t) := by
      ext t; ring_nf
    simp_rw [hcomp]
    rw [TauCeti.Probability.gaussian_exp_integral]
    congr 1
    ring
  have hint_rhs : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      Real.exp ((Real.pi / 2) * inner ℝ (gradient f p.1) p.2)) (γ.prod γ) := by
    have hgrad_cont : Continuous (gradient f) :=
      (hf.gradient_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
    have haes : AEStronglyMeasurable
        (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          Real.exp ((Real.pi / 2) * inner ℝ (gradient f p.1) p.2)) (γ.prod γ) :=
      (Real.continuous_exp.comp (continuous_const.mul
        (Continuous.inner (hgrad_cont.comp continuous_fst) continuous_snd))).aestronglyMeasurable
    refine (integrable_prod_iff haes).mpr ⟨Eventually.of_forall fun x ↦ ?_, ?_⟩
    · dsimp only
      have h1 : Integrable (fun t : ℝ ↦ Real.exp ((Real.pi / 2) * (‖gradient f x‖ * t)))
          (gaussianReal 0 1) := by
        have h1' : Integrable (fun t : ℝ ↦ Real.exp (((Real.pi / 2) * ‖gradient f x‖) * t))
            (gaussianReal 0 1) :=
          integrable_exp_mul_gaussianReal _
        refine h1'.congr (Eventually.of_forall fun t ↦ ?_)
        dsimp only
        ring_nf
      have hmap : Integrable (fun r : ℝ ↦ Real.exp ((Real.pi / 2) * r))
          ((gaussianReal 0 1).map (fun t : ℝ ↦ ‖gradient f x‖ * t)) :=
        (integrable_map_measure (g := fun r : ℝ ↦ Real.exp ((Real.pi / 2) * r))
          (Real.continuous_exp.comp (continuous_const.mul continuous_id')).aestronglyMeasurable
          (continuous_const.mul continuous_id').aemeasurable).mpr h1
      rw [← stdGaussian_map_inner] at hmap
      exact (integrable_map_measure (g := fun r : ℝ ↦ Real.exp ((Real.pi / 2) * r))
        (Real.continuous_exp.comp (continuous_const.mul continuous_id')).aestronglyMeasurable
        (continuous_const.inner continuous_id').aemeasurable).mp hmap
    · dsimp only
      have hnonneg : ∀ x,
          (∫ y, ‖Real.exp ((Real.pi / 2) * inner ℝ (gradient f x) y)‖ ∂γ) =
            ∫ y, Real.exp ((Real.pi / 2) * inner ℝ (gradient f x) y) ∂γ := fun x ↦
        integral_congr_ae (Eventually.of_forall fun y ↦
          Real.norm_of_nonneg (Real.exp_pos _).le)
      simp_rw [hnonneg, hmgf_inner]
      exact hint_grad
  have hint_lhs : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      Real.exp (f p.2 - f p.1)) (γ.prod γ) :=
    (pisier_sphericalCup_integral_ineq (γ.prod γ) convexOn_exp (fun r ↦ (Real.exp_pos r).le) hf
      (by rwa [sphericalCup_stdGaussian_prod])).1
  have hint_swap : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      Real.exp (f p.1 - f p.2)) (γ.prod γ) :=
    ((Measure.measurePreserving_swap (μ := γ) (ν := γ)).integrable_comp_emb
      MeasurableEquiv.prodComm.measurableEmbedding
      (g := fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        Real.exp (f p.2 - f p.1))).mpr hint_lhs
  obtain ⟨y₀, hy₀_pos, hy₀_neg⟩ := (hint_swap.prod_left_ae.and hint_lhs.prod_left_ae).exists
  have hf_sub_int : Integrable (fun x ↦ |f x - f y₀|) γ := by
    refine (hy₀_pos.add hy₀_neg).mono'
      ((hf.continuous.sub continuous_const).abs.aestronglyMeasurable)
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (abs_nonneg _), Pi.add_apply]
    rcases le_total 0 (f x - f y₀) with hge | hle
    · rw [abs_of_nonneg hge]
      have h1 := Real.add_one_le_exp (f x - f y₀)
      linarith [Real.exp_pos (f y₀ - f x)]
    · rw [abs_of_nonpos hle]
      have h1 := Real.add_one_le_exp (f y₀ - f x)
      linarith [Real.exp_pos (f x - f y₀)]
  have hf_int : Integrable f γ := by
    refine (hf_sub_int.add (integrable_const |f y₀|)).mono' hf.continuous.aestronglyMeasurable
      (Eventually.of_forall fun x ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    have htri := abs_add_le (f x - f y₀) (f y₀)
    rwa [sub_add_cancel] at htri
  have hint_exp : Integrable (fun x ↦ Real.exp (f x)) γ := by
    refine hint_swap.integral_prod_left.mono'
      (Real.continuous_exp.comp hf.continuous).aestronglyMeasurable ?_
    filter_upwards [hint_swap.prod_right_ae] with x hx
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    have hmean_x : f x = ∫ y, (f x - f y) ∂γ := by
      rw [integral_sub (integrable_const _) hf_int, integral_const, probReal_univ, one_smul,
        hmean, sub_zero]
    nth_rw 1 [hmean_x]
    exact convexOn_exp.map_integral_le Real.continuous_exp.continuousOn isClosed_univ
      (Eventually.of_forall fun _ ↦ mem_univ _) ((integrable_const _).sub hf_int) hx
  refine ⟨hf_int, hint_exp, ?_⟩
  have hpisier := pisier_gaussian_mean_zero_ineq convexOn_exp hf hf_int hmean hint_exp hint_lhs
    hint_rhs
  exact hpisier.trans (le_of_eq (integral_congr_ae (Eventually.of_forall hmgf_inner)))

end Papers.arxiv_2311_03506
