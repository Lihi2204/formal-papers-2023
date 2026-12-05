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
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Papers.arxiv_2311_03506.CauchyMeasures
public import Papers.arxiv_2311_03506.GaussianPisier
public import Papers.arxiv_2311_03506.IsotropyAndSphere
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2311_03506.GammaBounds
import Papers.arxiv_2311_03506.SphericalCup
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Convex.StrictConvexSpace
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Probability.Distributions.Chi.Basic
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Density
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# Cauchy Measures on `ℝⁿ × ℝⁿ` and `Lᵖ` Poincaré-Type Inequalities

This module formalizes Section 7 and Theorem 2.3 of Bobkov and Volzone (`arXiv:2311.03506`):

* `cauchyProdMeasure`, `cauchyProdMeasure_eq_map_cauchyMeasure`, and
  `isRotationallyInvariant_cauchyProdMeasure`: the `2n`-dimensional Cauchy measure `𝔪_{2n,α}`
  on `ℝⁿ × ℝⁿ` (Eq. `\eqref{densityCauchyRnRn}`) and its rotational invariance under `U_t`;
* `gaussianRatioConst`, `gaussianRatioConst_eq_ratio`, and
  `integral_abs_inner_rpow_uniformSphereMeasure`: the Gaussian ratio constant `G(n, p)`
  (Eq. `\eqref{G}`) and spherical averages of `|⟪v, θ⟫|ᵖ`;
* `cauchyDirectionalIntegral` and `cauchyDirectionalIntegral_eq`: Lemma 7.1 (`\label{computIp}`,
  Eqs. `\eqref{Ip}`–`\eqref{constantIp}`);
* `cauchyPoincareConst`, `poincare_cauchy`, `poincare_cauchy_sq`, and
  `rescaledCauchy_const_tendsto`: Theorem 2.3 (`\label{Poinccauchytheo}`,
  Eq. `\eqref{Poinccauchy}`), the quadratic case `p = 2` (Eq. `\eqref{Poinccauchyp=2}`), and the
  Gaussian rescaling limit (Eq. `\eqref{rescaledCauchy}`).

## Main declarations

* `Papers.arxiv_2311_03506.cauchyProdMeasure`
* `Papers.arxiv_2311_03506.gaussianRatioConst`
* `Papers.arxiv_2311_03506.cauchyDirectionalIntegral`
* `Papers.arxiv_2311_03506.cauchyDirectionalIntegral_eq`
* `Papers.arxiv_2311_03506.cauchyPoincareConst`
* `Papers.arxiv_2311_03506.poincare_cauchy`
* `Papers.arxiv_2311_03506.poincare_cauchy_sq`
* `Papers.arxiv_2311_03506.rescaledCauchy_const_tendsto`

## Source correspondence

* `main.tex` (`arXiv:2311.03506`, Sections 2 and 7):
  - Eq. `\eqref{densityCauchyRnRn}` (`cauchyProdMeasure`,
    `isRotationallyInvariant_cauchyProdMeasure`)
  - Eq. `\eqref{G}` (`gaussianRatioConst`, `gaussianRatioConst_eq_ratio`)
  - Lemma `\ref{computIp}`, Eqs. `\eqref{Ip}`–`\eqref{constantIp}`
    (`cauchyDirectionalIntegral`, `cauchyDirectionalIntegral_eq`)
  - Theorem `\ref{Poinccauchytheo}`, Eq. `\eqref{Poinccauchy}`, Eq. `\eqref{Poinccauchyp=2}`,
    and Eq. `\eqref{rescaledCauchy}` (`cauchyPoincareConst`, `poincare_cauchy`,
    `poincare_cauchy_sq`, `rescaledCauchy_const_tendsto`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2311_03506

/-! ### Cauchy measures on `ℝⁿ × ℝⁿ` and Lemma 7.1 (Section 7) -/

/-- **Eq. `\eqref{densityCauchyRnRn}`**: The `2n`-dimensional Cauchy measure `𝔪_{2n,α}` on
`ℝⁿ × ℝⁿ` with density `w_{2n,α}(x, y) = (1 / c_{2n,α}) (1 + ‖x‖² + ‖y‖²)^{-α}`. -/
@[expose] def cauchyProdMeasure (n : ℕ) (α : ℝ) :
    Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  volume.withDensity (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
    ENNReal.ofReal ((cauchyNormalizingConst (2 * n) α)⁻¹ * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) ^ (-α)))

theorem cauchyProdMeasure_def (n : ℕ) (α : ℝ) :
    cauchyProdMeasure n α =
      volume.withDensity (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal ((cauchyNormalizingConst (2 * n) α)⁻¹ *
          (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) ^ (-α))) := rfl

/-- `𝔪_{2n,α}` is the pushforward of `cauchyMeasure (2 * n) α` under the canonical block
identification `ℝ^{2n} ≃ ℝⁿ × ℝⁿ`. -/
theorem cauchyProdMeasure_eq_map_cauchyMeasure (n : ℕ) (α : ℝ) :
    cauchyProdMeasure n α =
      (cauchyMeasure (2 * n) α).map
        (fun z : EuclideanSpace ℝ (Fin (2 * n)) ↦
          (WithLp.toLp 2 (fun i : Fin n ↦ z.ofLp ((finCongr (two_mul n)).symm (Fin.castAdd n i))),
           WithLp.toLp 2
             (fun i : Fin n ↦ z.ofLp ((finCongr (two_mul n)).symm (Fin.natAdd n i))))) := by
  let e2 : Fin (2 * n) ≃ Fin (n + n) := finCongr (two_mul n)
  have hnorm_sq : ∀ z : EuclideanSpace ℝ (Fin (2 * n)),
      ‖z‖ ^ 2 =
        ‖WithLp.toLp (p := 2) (fun i : Fin n ↦ z.ofLp (e2.symm (Fin.castAdd n i)))‖ ^ 2 +
          ‖WithLp.toLp (p := 2) (fun i : Fin n ↦ z.ofLp (e2.symm (Fin.natAdd n i)))‖ ^ 2 := by
    intro z
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    simp only [Real.norm_eq_abs, sq_abs]
    rw [← Equiv.sum_comp e2.symm (fun k : Fin (2 * n) ↦ z.ofLp k ^ 2), Fin.sum_univ_add]
  let splitLie : EuclideanSpace ℝ (Fin (2 * n)) ≃ₗᵢ[ℝ]
      WithLp 2 (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    { toLinearEquiv :=
        { toFun := fun z ↦ WithLp.toLp 2
            (WithLp.toLp 2 (fun i : Fin n ↦ z.ofLp (e2.symm (Fin.castAdd n i))),
             WithLp.toLp 2 (fun i : Fin n ↦ z.ofLp (e2.symm (Fin.natAdd n i))))
          map_add' := fun a b ↦ WithLp.ofLp_injective (p := 2) (Prod.ext
            (WithLp.ofLp_injective (p := 2) (funext fun i ↦ by simp))
            (WithLp.ofLp_injective (p := 2) (funext fun i ↦ by simp)))
          map_smul' := fun c a ↦ WithLp.ofLp_injective (p := 2) (Prod.ext
            (WithLp.ofLp_injective (p := 2) (funext fun i ↦ by simp))
            (WithLp.ofLp_injective (p := 2) (funext fun i ↦ by simp)))
          invFun := fun w ↦ WithLp.toLp 2 (fun k : Fin (2 * n) ↦
            Fin.append (WithLp.ofLp w).1.ofLp (WithLp.ofLp w).2.ofLp (e2 k))
          left_inv := fun z ↦ by
            ext k
            obtain ⟨m, rfl⟩ := e2.symm.surjective k
            refine Fin.addCases (fun j ↦ ?_) (fun j ↦ ?_) m
            · simp
            · dsimp only
              rw [e2.apply_symm_apply, Fin.append_right]
          right_inv := fun w ↦ WithLp.ofLp_injective (p := 2) (Prod.ext
            (WithLp.ofLp_injective (p := 2) (funext fun j ↦ by simp))
            (WithLp.ofLp_injective (p := 2) (funext fun j ↦ by
              dsimp only
              rw [e2.apply_symm_apply, Fin.append_right]))) }
      norm_map' := fun z ↦ by
        change ‖WithLp.toLp 2
            (WithLp.toLp 2 (fun i : Fin n ↦ z.ofLp (e2.symm (Fin.castAdd n i))),
             WithLp.toLp 2 (fun i : Fin n ↦ z.ofLp (e2.symm (Fin.natAdd n i))))‖ = ‖z‖
        have hsq :
            ‖WithLp.toLp 2
              (WithLp.toLp 2 (fun i : Fin n ↦ z.ofLp (e2.symm (Fin.castAdd n i))),
               WithLp.toLp 2 (fun i : Fin n ↦ z.ofLp (e2.symm (Fin.natAdd n i))))‖ ^ 2 =
            ‖z‖ ^ 2 := by
          rw [WithLp.prod_norm_sq_eq_of_L2]
          exact (hnorm_sq z).symm
        nlinarith [norm_nonneg (WithLp.toLp 2
          (WithLp.toLp 2 (fun i : Fin n ↦ z.ofLp (e2.symm (Fin.castAdd n i))),
           WithLp.toLp 2 (fun i : Fin n ↦ z.ofLp (e2.symm (Fin.natAdd n i))))), norm_nonneg z] }
  have hvp : MeasurePreserving
      (fun z : EuclideanSpace ℝ (Fin (2 * n)) ↦
        (WithLp.toLp 2 (fun i : Fin n ↦ z.ofLp (e2.symm (Fin.castAdd n i))),
         WithLp.toLp 2 (fun i : Fin n ↦ z.ofLp (e2.symm (Fin.natAdd n i)))))
      volume volume :=
    (WithLp.volume_preserving_ofLp (U := EuclideanSpace ℝ (Fin n))
      (V := EuclideanSpace ℝ (Fin n))).comp splitLie.measurePreserving
  ext s hs
  rw [cauchyProdMeasure, withDensity_apply _ hs,
    Measure.map_apply hvp.measurable hs, cauchyMeasure_def, withDensity_apply _ (hvp.measurable hs)]
  have hcomp :
      ((fun z : EuclideanSpace ℝ (Fin (2 * n)) ↦
        (WithLp.toLp 2 (fun i : Fin n ↦ z.ofLp (e2.symm (Fin.castAdd n i))),
         WithLp.toLp 2 (fun i : Fin n ↦ z.ofLp (e2.symm (Fin.natAdd n i))))) ⁻¹' s).indicator
        (fun z ↦ ENNReal.ofReal (cauchyDensity (2 * n) α z)) =
      (s.indicator (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal ((cauchyNormalizingConst (2 * n) α)⁻¹ *
          (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) ^ (-α)))) ∘
        (fun z : EuclideanSpace ℝ (Fin (2 * n)) ↦
          (WithLp.toLp 2 (fun i : Fin n ↦ z.ofLp (e2.symm (Fin.castAdd n i))),
           WithLp.toLp 2 (fun i : Fin n ↦ z.ofLp (e2.symm (Fin.natAdd n i))))) := by
    ext z
    by_cases hz :
        (WithLp.toLp (p := 2) (fun i : Fin n ↦ z.ofLp (e2.symm (Fin.castAdd n i))),
         WithLp.toLp (p := 2) (fun i : Fin n ↦ z.ofLp (e2.symm (Fin.natAdd n i)))) ∈ s
    · simp only [mem_preimage, hz, indicator_of_mem, Function.comp_apply, cauchyDensity_def,
        hnorm_sq z, add_assoc]
    · rw [Function.comp_apply, Set.indicator_of_notMem hz,
        Set.indicator_of_notMem (show z ∉ _ from hz)]
  rw [← lintegral_indicator (hvp.measurable hs), hcomp, ← lintegral_indicator hs]
  have hg_meas : Measurable
      (s.indicator (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        ENNReal.ofReal ((cauchyNormalizingConst (2 * n) α)⁻¹ *
          (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) ^ (-α)))) :=
    (((measurable_const.mul
      (((measurable_const.add ((measurable_norm.comp measurable_fst).pow_const 2)).add
        ((measurable_norm.comp measurable_snd).pow_const 2)).pow_const
          _)).ennreal_ofReal)).indicator
      hs
  exact (hvp.lintegral_comp hg_meas).symm

/-- `𝔪_{2n,α}` is a probability measure for `n ≥ 1` and `α > n`. -/
theorem isProbabilityMeasure_cauchyProdMeasure {n : ℕ} [NeZero n]
    {α : ℝ} (hα : (n : ℝ) < α) :
    IsProbabilityMeasure (cauchyProdMeasure n α) := by
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
  have h2n : 1 ≤ 2 * n := by omega
  have hα' : ((2 * n : ℕ) : ℝ) / 2 < α := by push_cast; linarith
  have := isProbabilityMeasure_cauchyMeasure h2n hα'
  rw [cauchyProdMeasure_eq_map_cauchyMeasure]
  exact ⟨by rw [Measure.map_apply (by fun_prop) MeasurableSet.univ]; exact measure_univ⟩

/-- `𝔪_{2n,α}` is rotationally invariant on `ℝⁿ × ℝⁿ`. -/
theorem isRotationallyInvariant_cauchyProdMeasure (n : ℕ) (α : ℝ) :
    IsRotationallyInvariant (cauchyProdMeasure n α) := by
  intro t
  have hmp := measurePreserving_sphericalRotation_withDensity (n := n)
    (w := fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      ENNReal.ofReal ((cauchyNormalizingConst (2 * n) α)⁻¹ * (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) ^ (-α)))
    t (fun p ↦ by
      congr 3
      linarith [sphericalRotation_norm_sq n t p])
  exact hmp.map_eq

/-- **Eq. `\eqref{G}`**: The Gaussian ratio constant
`G(n, p) = E|ξ|ᵖ / E|Z|ᵖ = (1 / √π) Γ(n / 2) Γ((p + 1) / 2) / Γ((n + p) / 2)`. -/
@[expose] def gaussianRatioConst (n : ℕ) (p : ℝ) : ℝ :=
  (1 / Real.sqrt Real.pi) *
    ((Real.Gamma ((n : ℝ) / 2) * Real.Gamma ((p + 1) / 2)) / Real.Gamma (((n : ℝ) + p) / 2))

/-- **Eq. `\eqref{G}`**: `G(n, p)` equals the ratio of `p`-th absolute moments of `γ₁` and `γₙ`. -/
theorem gaussianRatioConst_eq_ratio {n : ℕ} (hn : 1 ≤ n) {p : ℝ} (hp : 0 ≤ p) :
    gaussianRatioConst n p =
      (∫ x : ℝ, |x| ^ p ∂(gaussianReal 0 1)) /
        (∫ z : EuclideanSpace ℝ (Fin n), ‖z‖ ^ p ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) = n := by
    simp [finrank_euclideanSpace]
  rw [integral_abs_rpow_gaussianReal_std (by linarith : -1 < p)]
  have hmap := TauCeti.Probability.stdGaussian_map_norm (EuclideanSpace ℝ (Fin n))
  rw [hdim] at hmap
  have hint_norm :
      (∫ z : EuclideanSpace ℝ (Fin n), ‖z‖ ^ p ∂(stdGaussian (EuclideanSpace ℝ (Fin n)))) =
        ∫ r : ℝ, r ^ p ∂(TauCeti.Probability.chiMeasure (n : ℝ) 1) := by
    rw [← hmap, integral_map (by fun_prop) (by fun_prop)]
  rw [hint_norm, TauCeti.Probability.integral_rpow_chiMeasure hn_pos zero_lt_one (by linarith)]
  simp only [Real.one_rpow, one_mul, gaussianRatioConst]
  have h2p : (2 : ℝ) ^ (p / 2) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
  have hsqrt : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hgn : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hgnp : Real.Gamma (((n : ℝ) + p) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [h2p, hsqrt, hgn, hgnp]

/-- Spherical average of `|⟪v, θ⟫|ᵖ` over `S^{n-1}` equals `G(n, p) ‖v‖ᵖ`
(`main.tex` line 1224). -/
theorem integral_abs_inner_rpow_uniformSphereMeasure {n : ℕ} (hn : 1 ≤ n)
    {p : ℝ} (hp : 0 ≤ p) (v : EuclideanSpace ℝ (Fin n)) :
    ∫ θ : Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1,
      |inner ℝ v (θ : EuclideanSpace ℝ (Fin n))| ^ p
      ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin n))) =
      gaussianRatioConst n p * ‖v‖ ^ p := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  let E := EuclideanSpace ℝ (Fin n)
  have hdim : Module.finrank ℝ E = n := by simp [E, finrank_euclideanSpace]
  have : Nontrivial E := by
    dsimp [E]
    refine ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp ⟨0, hn⟩) h
    simp at h0
  let e : Metric.sphere (0 : E) 1 := ⟨EuclideanSpace.single ⟨0, hn⟩ 1, by
    rw [mem_sphere_zero_iff_norm, PiLp.norm_single, Real.norm_eq_abs, abs_one]⟩
  have hpolar := TauCeti.Probability.stdGaussian_map_sphereDirection_prod_norm e
  rw [hdim] at hpolar
  have hae_z : ∀ᵐ z : E ∂stdGaussian E, z ≠ 0 := by
    rw [TauCeti.Probability.stdGaussian_eq_withDensity,
      ae_withDensity_iff (by fun_prop)]
    filter_upwards [compl_mem_ae_iff.mpr (measure_singleton (0 : E))] with z hz _
    exact hz
  have hae_eq : (fun z : E ↦ |inner ℝ v z| ^ p) =ᵐ[stdGaussian E]
      fun z : E ↦ |inner ℝ v (TauCeti.sphereDirection e z : E)| ^ p * ‖z‖ ^ p := by
    filter_upwards [hae_z] with z hz
    have hdir : ‖z‖ • (TauCeti.sphereDirection e z : E) = z := by
      rw [TauCeti.coe_sphereDirection_of_ne_zero e hz, NormedSpace.normalize,
        smul_inv_smul₀ (norm_ne_zero_iff.mpr hz)]
    conv_lhs => rw [← hdir]
    rw [inner_smul_right, abs_mul, abs_of_nonneg (norm_nonneg z), mul_comm,
      mul_rpow (abs_nonneg _) (norm_nonneg z)]
  have hint_z : Integrable (fun z : E ↦ |inner ℝ v z| ^ p) (stdGaussian E) := by
    have hmap := stdGaussian_map_inner v
    have hpow : Integrable (fun t : ℝ ↦ |t| ^ p) (gaussianReal 0 1) := by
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
      · exact le_add_of_le_of_nonneg (Real.rpow_le_one (abs_nonneg t) ht1 hp)
          (mul_nonneg (Nat.cast_nonneg _) (add_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
      · push Not at ht1
        have hle : |t| ^ p ≤ |t| ^ (k : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le ht1.le (Nat.le_ceil p)
        rw [Real.rpow_natCast] at hle
        exact le_add_of_nonneg_of_le zero_le_one (hle.trans hk_bound)
    have hint_1d : Integrable (fun x : ℝ ↦ (‖v‖ * |x|) ^ p) (gaussianReal 0 1) := by
      have hscale : (fun x : ℝ ↦ (‖v‖ * |x|) ^ p) = fun x ↦ ‖v‖ ^ p * |x| ^ p := by
        ext x; exact mul_rpow (norm_nonneg v) (abs_nonneg x)
      rw [hscale]
      exact hpow.const_mul _
    have hmap1 : Integrable (fun r : ℝ ↦ |r| ^ p)
        ((gaussianReal 0 1).map (fun t : ℝ ↦ ‖v‖ * t)) := by
      refine (integrable_map_measure (g := fun r : ℝ ↦ |r| ^ p)
        (continuous_abs.measurable.pow_const p).aestronglyMeasurable
        (continuous_const.mul continuous_id').aemeasurable).mpr ?_
      refine hint_1d.congr (Eventually.of_forall fun t ↦ ?_)
      simp only [Function.comp_apply, Pi.mul_apply, abs_mul, abs_of_nonneg (norm_nonneg v)]
    rw [← hmap] at hmap1
    exact (integrable_map_measure (g := fun r : ℝ ↦ |r| ^ p)
      (continuous_abs.measurable.pow_const p).aestronglyMeasurable
      (continuous_const.inner continuous_id').measurable.aemeasurable).mp hmap1
  have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure (n : ℝ) 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure hn_pos.le zero_lt_one
  have h1 : ∫ z : E, |inner ℝ v z| ^ p ∂stdGaussian E =
      (∫ θ : Metric.sphere (0 : E) 1, |inner ℝ v (θ : E)| ^ p
        ∂TauCeti.Probability.uniformSphereMeasure E) *
        (∫ r : ℝ, r ^ p ∂TauCeti.Probability.chiMeasure (n : ℝ) 1) := by
    rw [integral_congr_ae hae_eq]
    have hmeas_pair : Measurable (fun z : E ↦ (TauCeti.sphereDirection e z, ‖z‖)) :=
      (TauCeti.measurable_sphereDirection e).prodMk measurable_norm
    have hmeas_prod : Measurable (fun q : Metric.sphere (0 : E) 1 × ℝ ↦
        |inner ℝ v (q.1 : E)| ^ p * q.2 ^ p) :=
      (((continuous_const.inner continuous_subtype_val).abs.measurable.pow_const p).comp
        measurable_fst).mul ((measurable_id.pow_const p).comp measurable_snd)
    have hint_prod : Integrable (fun q : Metric.sphere (0 : E) 1 × ℝ ↦
        |inner ℝ v (q.1 : E)| ^ p * q.2 ^ p)
        ((TauCeti.Probability.uniformSphereMeasure E).prod
          (TauCeti.Probability.chiMeasure (n : ℝ) 1)) := by
      rw [← hpolar]
      refine (integrable_map_measure hmeas_prod.aestronglyMeasurable
        hmeas_pair.aemeasurable).mpr ?_
      exact hint_z.congr hae_eq
    have hmap_int := integral_map (μ := stdGaussian E)
      hmeas_pair.aemeasurable hmeas_prod.aestronglyMeasurable
    rw [hpolar] at hmap_int
    rw [← hmap_int, integral_prod _ hint_prod]
    simp_rw [integral_const_mul]
    rw [integral_mul_const]
  rw [integral_abs_inner_rpow_stdGaussian v hp,
    TauCeti.Probability.integral_rpow_chiMeasure hn_pos zero_lt_one (by linarith)] at h1
  simp only [Real.one_rpow, one_mul] at h1
  have hg1 := Real.Gamma_pos_of_pos (by linarith : 0 < ((n : ℝ) + p) / 2)
  have hg2 := Real.Gamma_pos_of_pos (by positivity : 0 < (n : ℝ) / 2)
  have hchi_ne :
      (2 : ℝ) ^ (p / 2) * Real.Gamma (((n : ℝ) + p) / 2) / Real.Gamma ((n : ℝ) / 2) ≠ 0 := by
    positivity
  have h2 := congrArg (fun z ↦ z / ((2 : ℝ) ^ (p / 2) * Real.Gamma (((n : ℝ) + p) / 2) /
    Real.Gamma ((n : ℝ) / 2))) h1
  rw [mul_div_cancel_right₀ _ hchi_ne] at h2
  rw [← h2, gaussianRatioConst]
  have h2p : (2 : ℝ) ^ (p / 2) ≠ 0 := (rpow_pos_of_pos two_pos _).ne'
  have hsqrt : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hgn : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hgnp : Real.Gamma (((n : ℝ) + p) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  field_simp [h2p, hsqrt, hgn, hgnp]

/-- **Eq. `\eqref{Ip}`**: The directional Cauchy integral
`I_p(x, v) = ∫_{ℝⁿ} |⟪v, y⟫|ᵖ (1 + ‖x‖² + ‖y‖²)^{-α} dy`. -/
@[expose] def cauchyDirectionalIntegral (n : ℕ) (α p : ℝ)
    (x v : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin n),
    |inner ℝ v y| ^ p * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) ^ (-α)

private lemma measurable_sphere_val (n : ℕ) :
    Measurable (Subtype.val :
      Metric.sphere (0 : EuclideanSpace ℝ (Fin n)) 1 → EuclideanSpace ℝ (Fin n)) :=
  continuous_subtype_val.measurable

private lemma lintegral_radial_cauchy_eq {n : ℕ} (hn : 1 ≤ n)
    {α p : ℝ} (hp : 0 ≤ p) (hα : ((n : ℝ) + p) / 2 < α) (a : ℝ) :
    (∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ ((n : ℝ) + p - 1) * (1 + a ^ 2 + r ^ 2) ^ (-α))) =
      ENNReal.ofReal ((1 + a ^ 2) ^ (-(α - ((n : ℝ) + p) / 2)) *
        ((Real.Gamma (((n : ℝ) + p) / 2) * Real.Gamma ((2 * α - ((n : ℝ) + p)) / 2) /
          Real.Gamma (((n : ℝ) + p) / 2 + (2 * α - ((n : ℝ) + p)) / 2)) / 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hα_pos : 0 < α := lt_of_le_of_lt (by positivity) hα
  let c : ℝ := Real.sqrt (1 + a ^ 2)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have hc_sq : c ^ 2 = 1 + a ^ 2 := Real.sq_sqrt (by positivity)
  let φ : ℝ → ℝ := fun s ↦ c * s
  have hφ_image : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
    ext r
    simp only [mem_image, mem_Ioi, φ]
    exact ⟨fun ⟨s, hs, heq⟩ ↦ heq ▸ mul_pos hc_pos hs,
      fun hr ↦ ⟨c⁻¹ * r, mul_pos (inv_pos.mpr hc_pos) hr, mul_inv_cancel_left₀ hc_pos.ne' r⟩⟩
  have hφ_deriv : ∀ s ∈ Ioi (0 : ℝ), HasDerivWithinAt φ c (Ioi (0 : ℝ)) s := by
    intro s _
    simpa using ((hasDerivAt_id' s).const_mul c).hasDerivWithinAt
  have hφ_inj : InjOn φ (Ioi (0 : ℝ)) :=
    fun _ _ _ _ h ↦ mul_left_cancel₀ hc_pos.ne' h
  rw [← hφ_image,
    lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hφ_deriv hφ_inj]
  have h_s_congr :
      (∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal |c| *
          ENNReal.ofReal ((φ s) ^ ((n : ℝ) + p - 1) * (1 + a ^ 2 + (φ s) ^ 2) ^ (-α))) =
      ∫⁻ s in Ioi (0 : ℝ),
        ENNReal.ofReal ((1 + a ^ 2) ^ (-(α - ((n : ℝ) + p) / 2))) *
          ENNReal.ofReal (s ^ (((n : ℝ) + p) - 1) * (1 + s ^ 2) ^ (-(2 * α) / 2)) := by
    refine setLIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs_pos : 0 < s := hs
    rw [abs_of_pos hc_pos, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    dsimp [φ]
    have hpow_mul : (c * s) ^ ((n : ℝ) + p - 1) =
        c ^ ((n : ℝ) + p - 1) * s ^ (((n : ℝ) + p) - 1) :=
      mul_rpow hc_pos.le hs_pos.le
    have h1_sq : 1 + a ^ 2 + (c * s) ^ 2 = (1 + a ^ 2) * (1 + s ^ 2) := by
      rw [← hc_sq]; ring
    rw [hpow_mul, h1_sq, mul_rpow (by positivity) (by positivity)]
    have hexp_α : -(2 * α) / 2 = -α := by ring
    rw [hexp_α]
    have hc_pow : c * c ^ ((n : ℝ) + p - 1) * (1 + a ^ 2) ^ (-α) =
        (1 + a ^ 2) ^ (-(α - ((n : ℝ) + p) / 2)) := by
      dsimp [c]
      have hx1 : (0 : ℝ) < 1 + a ^ 2 := by positivity
      have hsqrt_pow : √(1 + a ^ 2) ^ ((n : ℝ) + p - 1) =
          (1 + a ^ 2) ^ (((n : ℝ) + p - 1) / 2) := by
        rw [Real.sqrt_eq_rpow, ← rpow_mul hx1.le]
        ring_nf
      rw [hsqrt_pow, Real.sqrt_eq_rpow, ← rpow_add hx1, ← rpow_add hx1]
      congr 1
      ring
    calc c * (c ^ ((n : ℝ) + p - 1) * s ^ (((n : ℝ) + p) - 1) *
          ((1 + a ^ 2) ^ (-α) * (1 + s ^ 2) ^ (-α)))
        = (c * c ^ ((n : ℝ) + p - 1) * (1 + a ^ 2) ^ (-α)) *
            (s ^ (((n : ℝ) + p) - 1) * (1 + s ^ 2) ^ (-α)) := by ring
      _ = (1 + a ^ 2) ^ (-(α - ((n : ℝ) + p) / 2)) *
            (s ^ (((n : ℝ) + p) - 1) * (1 + s ^ 2) ^ (-α)) := by rw [hc_pow]
  have hmeas_s : Measurable (fun s : ℝ ↦
      ENNReal.ofReal (s ^ (((n : ℝ) + p) - 1) * (1 + s ^ 2) ^ (-(2 * α) / 2))) :=
    ((measurable_id.pow_const _).mul
      ((measurable_const.add (measurable_id.pow_const 2)).pow_const _)).ennreal_ofReal
  rw [h_s_congr, lintegral_const_mul _ hmeas_s]
  have hbeta_int := TauCeti.integral_rpow_mul_one_add_sq_rpow
    (s := (n : ℝ) + p) (r := 2 * α) (by linarith) (by linarith)
  rw [ProbabilityTheory.beta] at hbeta_int
  have hpos_beta : 0 < (Real.Gamma (((n : ℝ) + p) / 2) * Real.Gamma ((2 * α - ((n : ℝ) + p)) / 2) /
      Real.Gamma (((n : ℝ) + p) / 2 + (2 * α - ((n : ℝ) + p)) / 2)) / 2 :=
    div_pos (div_pos (mul_pos (Real.Gamma_pos_of_pos (by linarith))
      (Real.Gamma_pos_of_pos (by linarith)))
      (Real.Gamma_pos_of_pos (by linarith))) two_pos
  have h_s_nonneg : ∀ᵐ s ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ))),
      0 ≤ s ^ (((n : ℝ) + p) - 1) * (1 + s ^ 2) ^ (-(2 * α) / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    positivity
  have hint_on : IntegrableOn
      (fun s : ℝ ↦ s ^ (((n : ℝ) + p) - 1) * (1 + s ^ 2) ^ (-(2 * α) / 2)) (Ioi 0) := by
    by_contra hnot
    have hzero := integral_undef hnot
    rw [hbeta_int] at hzero
    exact hpos_beta.ne' hzero
  rw [← ofReal_integral_eq_lintegral_ofReal hint_on h_s_nonneg,
    hbeta_int, ← ENNReal.ofReal_mul (by positivity)]

/-- **Lemma 7.1 (`\label{computIp}`, Eqs. `\eqref{expressIp}`–`\eqref{constantIp}`)**:
For `n ≥ 1`, `p ≥ 0`, `α > (n + p) / 2`, and `β = α - (n + p) / 2`,
`I_p(x, v) = (π^{n/2} / √π) (Γ(α - (n + p) / 2) Γ((p + 1) / 2) / Γ(α)) (1 + ‖x‖²)^{-β} ‖v‖ᵖ`. -/
theorem cauchyDirectionalIntegral_eq {n : ℕ} (hn : 1 ≤ n)
    {α p : ℝ} (hp : 0 ≤ p) (hα : ((n : ℝ) + p) / 2 < α)
    (x v : EuclideanSpace ℝ (Fin n)) :
    cauchyDirectionalIntegral n α p x v =
      ((Real.pi ^ ((n : ℝ) / 2) / Real.sqrt Real.pi) *
        ((Real.Gamma (α - ((n : ℝ) + p) / 2) * Real.Gamma ((p + 1) / 2)) / Real.Gamma α)) *
        (1 + ‖x‖ ^ 2) ^ (-(α - ((n : ℝ) + p) / 2)) * ‖v‖ ^ p := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hα_pos : 0 < α := lt_of_le_of_lt (by positivity) hα
  let E := EuclideanSpace ℝ (Fin n)
  have hdim : Module.finrank ℝ E = n := by simp [E, finrank_euclideanSpace]
  have : Nontrivial E := by
    dsimp [E]
    refine ⟨⟨0, EuclideanSpace.single ⟨0, hn⟩ 1, fun h ↦ ?_⟩⟩
    have h0 := congrArg (fun w : EuclideanSpace ℝ (Fin n) ↦ w.ofLp ⟨0, hn⟩) h
    simp at h0
  have hmeas_y : Measurable (fun y : E ↦ |inner ℝ v y| ^ p * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) ^ (-α)) :=
    ((continuous_const.inner continuous_id).abs.measurable.pow_const p).mul
      (((measurable_const.add (measurable_norm.pow_const 2)).pow_const _))
  have hnonneg_y : ∀ y : E, 0 ≤ |inner ℝ v y| ^ p * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) ^ (-α) :=
    fun y ↦ by positivity
  have hlint_y : (∫⁻ y : E,
      ENNReal.ofReal (|inner ℝ v y| ^ p * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) ^ (-α))) =
      ENNReal.ofReal (((Real.pi ^ ((n : ℝ) / 2) / Real.sqrt Real.pi) *
        ((Real.Gamma (α - ((n : ℝ) + p) / 2) * Real.Gamma ((p + 1) / 2)) / Real.Gamma α)) *
        (1 + ‖x‖ ^ 2) ^ (-(α - ((n : ℝ) + p) / 2)) * ‖v‖ ^ p) := by
    rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hmeas_y.ennreal_ofReal, hdim]
    have harea := sphereArea_eq_toSphere_volume_real_univ hn
    have huniv : (volume : Measure E).toSphere univ =
        ENNReal.ofReal ((n : ℝ) * unitBallVolume n) := by
      have hfin : (volume : Measure E).toSphere univ ≠ ⊤ := by
        rw [Measure.toSphere_apply_univ, hdim]
        exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (measure_ball_lt_top).ne
      rw [← ENNReal.ofReal_toReal hfin]
      congr 1
      exact harea.symm
    have hmeas_val : Measurable (Subtype.val : Metric.sphere (0 : E) 1 → E) :=
      measurable_sphere_val n
    have hmeas_inner_theta :
        Measurable (fun θ : Metric.sphere (0 : E) 1 ↦ |inner ℝ v (θ : E)| ^ p) :=
      ((continuous_const.inner continuous_id).abs.measurable.pow_const p).comp hmeas_val
    have hsphere_int : (∫⁻ θ : Metric.sphere (0 : E) 1,
        ENNReal.ofReal (|inner ℝ v (θ : E)| ^ p) ∂(volume : Measure E).toSphere) =
        ENNReal.ofReal ((n : ℝ) * unitBallVolume n * (gaussianRatioConst n p * ‖v‖ ^ p)) := by
      have h1 := integral_abs_inner_rpow_uniformSphereMeasure hn hp v
      have hint_θ : Integrable (fun θ : Metric.sphere (0 : E) 1 ↦ |inner ℝ v (θ : E)| ^ p)
          (TauCeti.Probability.uniformSphereMeasure E) := by
        refine (integrable_const (‖v‖ ^ p)).mono' hmeas_inner_theta.aestronglyMeasurable ?_
        refine Eventually.of_forall fun θ ↦ ?_
        rw [Real.norm_of_nonneg (by positivity)]
        have hcs : |inner ℝ v (θ : E)| ≤ ‖v‖ := by
          have := abs_real_inner_le_norm v (θ : E)
          simpa [mem_sphere_zero_iff_norm.mp θ.2] using this
        exact rpow_le_rpow (abs_nonneg _) hcs hp
      rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity)
        hint_θ.aestronglyMeasurable, TauCeti.Probability.uniformSphereMeasure_def,
        lintegral_smul_measure, smul_eq_mul, huniv] at h1
      have h2 := congrArg (fun z : ℝ ↦
        ENNReal.ofReal ((n : ℝ) * unitBallVolume n) * ENNReal.ofReal z) h1
      have hub_pos := unitBallVolume_pos n
      have h_ne0 : ENNReal.ofReal ((n : ℝ) * unitBallVolume n) ≠ 0 :=
        pos_iff_ne_zero.mp (ENNReal.ofReal_pos.2 (by positivity))
      have h_lt_top : (∫⁻ θ : Metric.sphere (0 : E) 1,
          ENNReal.ofReal (|inner ℝ v (θ : E)| ^ p) ∂(volume : Measure E).toSphere) < ⊤ := by
        refine (lintegral_mono fun θ ↦ ENNReal.ofReal_le_ofReal (by
          have hcs : |inner ℝ v (θ : E)| ≤ ‖v‖ := by
            have := abs_real_inner_le_norm v (θ : E)
            simpa [mem_sphere_zero_iff_norm.mp θ.2] using this
          exact rpow_le_rpow (abs_nonneg _) hcs hp)).trans_lt ?_
        rw [lintegral_const]
        exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (measure_lt_top _ _)
      rw [ENNReal.ofReal_toReal (ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr h_ne0) h_lt_top.ne),
        ← mul_assoc, ENNReal.mul_inv_cancel h_ne0 ENNReal.ofReal_ne_top, one_mul,
        ← ENNReal.ofReal_mul (by positivity)] at h2
      exact h2
    have h_inner : ∀ r ∈ Ioi (0 : ℝ),
        (ENNReal.ofReal (r ^ (n - 1)) *
          ∫⁻ θ : Metric.sphere (0 : E) 1,
            ENNReal.ofReal (|inner ℝ v (r • (θ : E))| ^ p *
              (1 + ‖x‖ ^ 2 + ‖r • (θ : E)‖ ^ 2) ^ (-α)) ∂(volume : Measure E).toSphere) =
        ENNReal.ofReal ((n : ℝ) * unitBallVolume n * (gaussianRatioConst n p * ‖v‖ ^ p)) *
          ENNReal.ofReal (r ^ ((n : ℝ) + p - 1) * (1 + ‖x‖ ^ 2 + r ^ 2) ^ (-α)) := by
      intro r (hr : 0 < r)
      have hnorm : ∀ θ : Metric.sphere (0 : E) 1, ‖r • (θ : E)‖ = r := by
        intro θ; rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp θ.2, mul_one]
      have hpoint : ∀ θ : Metric.sphere (0 : E) 1,
          ENNReal.ofReal (|inner ℝ v (r • (θ : E))| ^ p *
            (1 + ‖x‖ ^ 2 + ‖r • (θ : E)‖ ^ 2) ^ (-α)) =
          ENNReal.ofReal (r ^ p * (1 + ‖x‖ ^ 2 + r ^ 2) ^ (-α)) *
            ENNReal.ofReal (|inner ℝ v (θ : E)| ^ p) := by
        intro θ
        rw [hnorm θ, inner_smul_right, abs_mul, abs_of_pos hr,
          mul_rpow hr.le (abs_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
      simp_rw [hpoint]
      rw [lintegral_const_mul _ hmeas_inner_theta.ennreal_ofReal,
        hsphere_int, ← mul_assoc,
        mul_comm _ (ENNReal.ofReal ((n : ℝ) * unitBallVolume n *
          (gaussianRatioConst n p * ‖v‖ ^ p))), mul_assoc]
      congr 1
      rw [← ENNReal.ofReal_mul (pow_nonneg hr.le (n - 1))]
      congr 1
      have hpow : r ^ (n - 1) * r ^ p = r ^ ((n : ℝ) + p - 1) := by
        rw [← rpow_natCast r (n - 1), ← rpow_add hr, Nat.cast_sub hn, Nat.cast_one]
        congr 1; ring
      calc r ^ (n - 1) * (r ^ p * (1 + ‖x‖ ^ 2 + r ^ 2) ^ (-α))
          = (r ^ (n - 1) * r ^ p) * (1 + ‖x‖ ^ 2 + r ^ 2) ^ (-α) := by ring
        _ = r ^ ((n : ℝ) + p - 1) * (1 + ‖x‖ ^ 2 + r ^ 2) ^ (-α) := by rw [hpow]
    have hswap_meas : AEMeasurable
        (Function.uncurry fun (θ : Metric.sphere (0 : E) 1) (r : ℝ) ↦
          ENNReal.ofReal (r ^ (n - 1)) *
            ENNReal.ofReal (|inner ℝ v (r • (θ : E))| ^ p *
              (1 + ‖x‖ ^ 2 + ‖r • (θ : E)‖ ^ 2) ^ (-α)))
        ((volume : Measure E).toSphere.prod ((volume : Measure ℝ).restrict (Ioi 0))) := by
      refine (((measurable_snd.pow_const (n - 1)).ennreal_ofReal).mul ?_).aemeasurable
      exact (hmeas_y.comp (measurable_snd.smul (hmeas_val.comp measurable_fst))).ennreal_ofReal
    have hmeas_r : Measurable (fun r : ℝ ↦
        ENNReal.ofReal (r ^ ((n : ℝ) + p - 1) * (1 + ‖x‖ ^ 2 + r ^ 2) ^ (-α))) :=
      ((measurable_id.pow_const ((n : ℝ) + p - 1)).mul
        ((measurable_const.add (measurable_id.pow_const 2)).pow_const (-α))).ennreal_ofReal
    rw [lintegral_lintegral_swap hswap_meas]
    have h_congr : (∫⁻ r in Ioi (0 : ℝ),
        ∫⁻ θ : Metric.sphere (0 : E) 1,
          ENNReal.ofReal (r ^ (n - 1)) *
            ENNReal.ofReal (|inner ℝ v (r • (θ : E))| ^ p *
              (1 + ‖x‖ ^ 2 + ‖r • (θ : E)‖ ^ 2) ^ (-α)) ∂(volume : Measure E).toSphere) =
        ∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal ((n : ℝ) * unitBallVolume n * (gaussianRatioConst n p * ‖v‖ ^ p)) *
            ENNReal.ofReal (r ^ ((n : ℝ) + p - 1) * (1 + ‖x‖ ^ 2 + r ^ 2) ^ (-α)) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
      have hmeas_θ : Measurable (fun θ : Metric.sphere (0 : E) 1 ↦
          ENNReal.ofReal (|inner ℝ v (r • (θ : E))| ^ p *
            (1 + ‖x‖ ^ 2 + ‖r • (θ : E)‖ ^ 2) ^ (-α))) :=
        (hmeas_y.comp ((continuous_const_smul r).measurable.comp hmeas_val)).ennreal_ofReal
      rw [lintegral_const_mul _ hmeas_θ]
      exact h_inner r hr
    have hgr_nn : 0 ≤ gaussianRatioConst n p := by
      dsimp [gaussianRatioConst]
      have hg1 : 0 < Real.Gamma (((n : ℝ) + p) / 2) := Real.Gamma_pos_of_pos (by linarith)
      have hg2 : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
      positivity
    have hcoeff_nn :
        0 ≤ (n : ℝ) * unitBallVolume n * (gaussianRatioConst n p * ‖v‖ ^ p) :=
      mul_nonneg (mul_nonneg (Nat.cast_nonneg n) (unitBallVolume_pos n).le)
        (mul_nonneg hgr_nn (by positivity))
    rw [h_congr, lintegral_const_mul _ hmeas_r, lintegral_radial_cauchy_eq hn hp hα ‖x‖,
      ← ENNReal.ofReal_mul hcoeff_nn]
    congr 1
    rw [unitBallVolume_of_pos hn, gaussianRatioConst]
    have hsub_eq : (2 * α - ((n : ℝ) + p)) / 2 = α - ((n : ℝ) + p) / 2 := by ring
    have hadd_eq : ((n : ℝ) + p) / 2 + (α - ((n : ℝ) + p) / 2) = α := by ring
    rw [hsub_eq, hadd_eq]
    have hgn : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have hgnp : Real.Gamma (((n : ℝ) + p) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (by linarith)).ne'
    have hgα : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα_pos).ne'
    have hsqrt : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    field_simp [hn_pos.ne', hgn, hgnp, hgα, hsqrt]
  have hint_y : Integrable (fun y : E ↦ |inner ℝ v y| ^ p * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) ^ (-α)) := by
    refine ⟨hmeas_y.aestronglyMeasurable, ?_⟩
    have heq : (∫⁻ y : E, ‖|inner ℝ v y| ^ p * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) ^ (-α)‖ₑ) =
        ∫⁻ y : E, ENNReal.ofReal (|inner ℝ v y| ^ p * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) ^ (-α)) := by
      refine lintegral_congr fun y ↦ ?_
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnonneg_y y)]
    rw [hasFiniteIntegral_iff_eNorm, heq, hlint_y]
    exact ENNReal.ofReal_lt_top
  have hg_sub := Real.Gamma_pos_of_pos (sub_pos.mpr hα)
  have hg_p1 := Real.Gamma_pos_of_pos (by linarith : 0 < (p + 1) / 2)
  have hg_α := Real.Gamma_pos_of_pos hα_pos
  rw [cauchyDirectionalIntegral,
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnonneg_y)
      hint_y.aestronglyMeasurable,
    hlint_y, ENNReal.toReal_ofReal (by positivity)]

/-! ### Theorem 2.3: `Lᵖ` Poincaré-type inequality for Cauchy measures (Section 7) -/

/-- **Theorem 2.3**: The Cauchy `Lᵖ` Poincaré constant
`C(n, α, p) = (1 / √π) Γ((p + 1) / 2) Γ(α - n - p / 2) / Γ(α - n)`. -/
@[expose] def cauchyPoincareConst (n : ℕ) (α p : ℝ) : ℝ :=
  (1 / Real.sqrt Real.pi) *
    ((Real.Gamma ((p + 1) / 2) * Real.Gamma (α - (n : ℝ) - p / 2)) / Real.Gamma (α - (n : ℝ)))

theorem cauchyPoincareConst_def (n : ℕ) (α p : ℝ) :
    cauchyPoincareConst n α p =
      (1 / Real.sqrt Real.pi) *
        ((Real.Gamma ((p + 1) / 2) * Real.Gamma (α - (n : ℝ) - p / 2)) /
          Real.Gamma (α - (n : ℝ))) := rfl

/-- **Theorem 2.3 (`\label{Poinccauchytheo}`, Eq. `\eqref{Poinccauchy}`)**:
For `n ≥ 1`, `α > n + 1 / 2`, `1 ≤ p < 2 (α - n)`, and `β = α - (n + p) / 2`, every `C¹`
function `f : ℝⁿ → ℝ` with `∫ ‖∇f‖ᵖ d𝔪_{n,β} < ∞` satisfies `|f(x) - f(y)|ᵖ ∈ L¹(𝔪_{2n,α})` and
`∬ |f(x) - f(y)|ᵖ d𝔪_{2n,α}(x, y) ≤ C(n, α, p) (π / 2)ᵖ ∫ ‖∇f(x)‖ᵖ d𝔪_{n,β}(x)`. -/
theorem poincare_cauchy {n : ℕ} (hn : 1 ≤ n)
    {α p : ℝ} (hα : (n : ℝ) + 1 / 2 < α) (hp1 : 1 ≤ p) (hp2 : p < 2 * (α - (n : ℝ)))
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hint_rhs : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖gradient f x‖ ^ p) (cauchyMeasure n (α - ((n : ℝ) + p) / 2))) :
    Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        |f q.1 - f q.2| ^ p) (cauchyProdMeasure n α) ∧
      ∫ q, |f q.1 - f q.2| ^ p ∂(cauchyProdMeasure n α) ≤
        cauchyPoincareConst n α p * (Real.pi / 2) ^ p *
          ∫ x, ‖gradient f x‖ ^ p ∂(cauchyMeasure n (α - ((n : ℝ) + p) / 2)) := by
  have : NeZero n := ⟨by omega⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hα_n : (n : ℝ) < α := by linarith
  have hα_pos : 0 < α := lt_of_le_of_lt (by positivity) hα_n
  have hp_pos : 0 < p := zero_lt_one.trans_le hp1
  let β : ℝ := α - ((n : ℝ) + p) / 2
  have hβ_gt : (n : ℝ) / 2 < β := by dsimp [β]; linarith
  have hα_np : ((n : ℝ) + p) / 2 < α := by linarith
  have hc_β_pos := cauchyNormalizingConst_pos hβ_gt
  have hc_2n_pos := cauchyNormalizingConst_pos
    (by push_cast; linarith : ((2 * n : ℕ) : ℝ) / 2 < α)
  let E := EuclideanSpace ℝ (Fin n)
  let A : ℝ := (Real.pi ^ ((n : ℝ) / 2) / Real.sqrt Real.pi) *
    ((Real.Gamma (α - ((n : ℝ) + p) / 2) * Real.Gamma ((p + 1) / 2)) / Real.Gamma α)
  have hA_pos : 0 < A := by
    have hg_sub := Real.Gamma_pos_of_pos (sub_pos.mpr hα_np)
    have hg_p1 := Real.Gamma_pos_of_pos (by linarith : 0 < (p + 1) / 2)
    have hg_α := Real.Gamma_pos_of_pos hα_pos
    dsimp [A]
    positivity
  have hgrad_cont : Continuous (gradient f) :=
    (hf.gradient_right (by norm_num : (0 : WithTop ℕ∞) + 1 ≤ 1)).continuous
  have hrhs_meas : Measurable (fun q : E × E ↦ |inner ℝ (gradient f q.1) q.2| ^ p) :=
    (Continuous.inner (hgrad_cont.comp continuous_fst)
      continuous_snd).abs.measurable.pow_const p
  have h_fubini :
      ∫ q : E × E, |inner ℝ (gradient f q.1) q.2| ^ p ∂(cauchyProdMeasure n α) =
        A * cauchyNormalizingConst n β / cauchyNormalizingConst (2 * n) α *
          ∫ x : E, ‖gradient f x‖ ^ p ∂(cauchyMeasure n β) := by
    have h_inner_x : ∀ x : E,
        (∫⁻ y : E,
          ENNReal.ofReal ((cauchyNormalizingConst (2 * n) α)⁻¹ *
            (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) ^ (-α) * |inner ℝ (gradient f x) y| ^ p)) =
        ENNReal.ofReal (A * cauchyNormalizingConst n β / cauchyNormalizingConst (2 * n) α) *
          ENNReal.ofReal (cauchyDensity n β x * ‖gradient f x‖ ^ p) := by
      intro x
      have hpull : (∫⁻ y : E,
          ENNReal.ofReal ((cauchyNormalizingConst (2 * n) α)⁻¹ *
            (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) ^ (-α) * |inner ℝ (gradient f x) y| ^ p)) =
          ENNReal.ofReal ((cauchyNormalizingConst (2 * n) α)⁻¹) *
            ∫⁻ y : E, ENNReal.ofReal (|inner ℝ (gradient f x) y| ^ p *
              (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) ^ (-α)) := by
        refine (lintegral_congr fun y ↦ ?_).trans
          (lintegral_const_mul _ (((continuous_const.inner continuous_id).abs.measurable.pow_const
            p).mul ((measurable_const.add
            (measurable_norm.pow_const 2)).pow_const _)).ennreal_ofReal)
        rw [← ENNReal.ofReal_mul (inv_nonneg.mpr hc_2n_pos.le)]
        congr 1; ring
      rw [hpull]
      have hIp := cauchyDirectionalIntegral_eq hn hp_pos.le hα_np x (gradient f x)
      dsimp only [cauchyDirectionalIntegral] at hIp
      have hint_y : Integrable (fun y : E ↦
          |inner ℝ (gradient f x) y| ^ p * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) ^ (-α)) := by
        have hpos_const : 0 < A * (1 + ‖x‖ ^ 2) ^ (-β) :=
          mul_pos hA_pos (by positivity)
        by_cases hgx : ‖gradient f x‖ = 0
        · have hae0 : (fun y : E ↦ |inner ℝ (gradient f x) y| ^ p *
              (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) ^ (-α)) = 0 := by
            ext y
            have hg0 : gradient f x = 0 := norm_eq_zero.mp hgx
            simp [hg0, Real.zero_rpow hp_pos.ne']
          rw [hae0]; exact integrable_zero _ _ _
        · let c_y := A * (1 + ‖x‖ ^ 2) ^ (-β) * ‖gradient f x‖ ^ p
          have hc_y_pos : 0 < c_y := mul_pos hpos_const
            (rpow_pos_of_pos (norm_pos_iff.mpr (norm_ne_zero_iff.mp hgx)) p)
          have hint_scaled : Integrable (fun y : E ↦
              c_y⁻¹ * (|inner ℝ (gradient f x) y| ^ p * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) ^ (-α))) := by
            refine integrable_of_integral_eq_one ?_
            rw [integral_const_mul, hIp, inv_mul_cancel₀ hc_y_pos.ne']
          have hmul_eq : (fun y : E ↦ c_y * (c_y⁻¹ * (|inner ℝ (gradient f x) y| ^ p *
              (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) ^ (-α)))) =
              fun y : E ↦ |inner ℝ (gradient f x) y| ^ p * (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) ^ (-α) := by
            ext y; exact mul_inv_cancel_left₀ hc_y_pos.ne' _
          rw [← hmul_eq]
          exact hint_scaled.const_mul c_y
      have hlint_eq : (∫⁻ y : E, ENNReal.ofReal (|inner ℝ (gradient f x) y| ^ p *
          (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) ^ (-α))) =
          ENNReal.ofReal (A * (1 + ‖x‖ ^ 2) ^ (-β) * ‖gradient f x‖ ^ p) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint_y
          (Eventually.of_forall fun _ ↦ by positivity), hIp]
      rw [hlint_eq, ← ENNReal.ofReal_mul (inv_nonneg.mpr hc_2n_pos.le),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [cauchyDensity_def]
      have hc_β : cauchyNormalizingConst n β ≠ 0 := hc_β_pos.ne'
      field_simp [hc_β]
    have hlint_rhs : (∫⁻ q : E × E, ENNReal.ofReal (|inner ℝ (gradient f q.1) q.2| ^ p)
        ∂(cauchyProdMeasure n α)) =
        ENNReal.ofReal (A * cauchyNormalizingConst n β / cauchyNormalizingConst (2 * n) α) *
          ∫⁻ x : E, ENNReal.ofReal (‖gradient f x‖ ^ p) ∂(cauchyMeasure n β) := by
      have hw_prod_meas : Measurable (fun q : E × E ↦
          ENNReal.ofReal ((cauchyNormalizingConst (2 * n) α)⁻¹ *
            (1 + ‖q.1‖ ^ 2 + ‖q.2‖ ^ 2) ^ (-α))) :=
        (measurable_const.mul ((measurable_const.add
          ((measurable_norm.comp measurable_fst).pow_const 2)).add
          ((measurable_norm.comp measurable_snd).pow_const 2) |>.pow_const _)).ennreal_ofReal
      rw [cauchyProdMeasure,
        lintegral_withDensity_eq_lintegral_mul _ hw_prod_meas hrhs_meas.ennreal_ofReal,
        Measure.volume_eq_prod, lintegral_prod _ (hw_prod_meas.mul
          hrhs_meas.ennreal_ofReal).aemeasurable]
      have h_rew : ∀ x : E,
          (∫⁻ y : E, ENNReal.ofReal ((cauchyNormalizingConst (2 * n) α)⁻¹ *
            (1 + ‖x‖ ^ 2 + ‖y‖ ^ 2) ^ (-α)) *
            ENNReal.ofReal (|inner ℝ (gradient f x) y| ^ p)) =
          ENNReal.ofReal (A * cauchyNormalizingConst n β / cauchyNormalizingConst (2 * n) α) *
            ENNReal.ofReal (cauchyDensity n β x * ‖gradient f x‖ ^ p) := by
        intro x
        rw [← h_inner_x x]
        refine lintegral_congr fun y ↦ ?_
        rw [← ENNReal.ofReal_mul (by positivity)]
      simp only [Pi.mul_apply]
      rw [lintegral_congr h_rew]
      have hw_β_meas : Measurable (fun x : E ↦ ENNReal.ofReal (cauchyDensity n β x)) := by
        simp_rw [cauchyDensity_def]
        exact (measurable_const.mul ((measurable_const.add
          (measurable_norm.pow_const 2)).pow_const _)).ennreal_ofReal
      have h_rhs_x_meas : Measurable (fun x : E ↦
          ENNReal.ofReal (cauchyDensity n β x * ‖gradient f x‖ ^ p)) := by
        simp_rw [cauchyDensity_def]
        exact ((measurable_const.mul ((measurable_const.add
          (measurable_norm.pow_const 2)).pow_const _)).mul
          (hgrad_cont.norm.measurable.pow_const p)).ennreal_ofReal
      rw [lintegral_const_mul _ h_rhs_x_meas,
        cauchyMeasure_def, lintegral_withDensity_eq_lintegral_mul _ hw_β_meas
          (hgrad_cont.norm.measurable.pow_const p).ennreal_ofReal]
      congr 1
      refine lintegral_congr fun x ↦ ?_
      simp only [Pi.mul_apply]
      have hdens_nn : 0 ≤ cauchyDensity n β x :=
        mul_nonneg (inv_nonneg.mpr hc_β_pos.le) (by positivity)
      rw [mul_comm, ← ENNReal.ofReal_mul hdens_nn]
      congr 1; ring
    have hint_grad_nn : ∀ x : E, 0 ≤ ‖gradient f x‖ ^ p := fun x ↦ by positivity
    have hint_nn : 0 ≤ ∫ x : E, ‖gradient f x‖ ^ p ∂(cauchyMeasure n β) :=
      integral_nonneg hint_grad_nn
    have hgrad_lint : (∫⁻ x : E, ENNReal.ofReal (‖gradient f x‖ ^ p) ∂(cauchyMeasure n β)) =
        ENNReal.ofReal (∫ x : E, ‖gradient f x‖ ^ p ∂(cauchyMeasure n β)) := by
      rw [← ofReal_integral_eq_lintegral_ofReal hint_rhs (Eventually.of_forall hint_grad_nn)]
    rw [hgrad_lint, ← ENNReal.ofReal_mul (by positivity)] at hlint_rhs
    have hint_inner_prod : Integrable (fun q : E × E ↦ |inner ℝ (gradient f q.1) q.2| ^ p)
        (cauchyProdMeasure n α) := by
      refine ⟨hrhs_meas.aestronglyMeasurable, ?_⟩
      have heq : (∫⁻ q : E × E, ‖|inner ℝ (gradient f q.1) q.2| ^ p‖ₑ ∂(cauchyProdMeasure n α)) =
          ∫⁻ q : E × E, ENNReal.ofReal (|inner ℝ (gradient f q.1) q.2| ^ p)
            ∂(cauchyProdMeasure n α) := by
        refine lintegral_congr fun q ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
      rw [hasFiniteIntegral_iff_eNorm, heq, hlint_rhs]
      exact ENNReal.ofReal_lt_top
    rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity)
      hint_inner_prod.aestronglyMeasurable, hlint_rhs,
      ENNReal.toReal_ofReal (by positivity)]
  have hprob : IsProbabilityMeasure (cauchyProdMeasure n α) :=
    isProbabilityMeasure_cauchyProdMeasure hα_n
  have hconv : ConvexOn ℝ univ (fun r : ℝ ↦ |r| ^ p) := by
    simpa [Real.norm_eq_abs] using TauCeti.convexOn_norm_rpow (E := ℝ) hp1
  have hpis := pisier_rotationallyInvariant_ineq (isRotationallyInvariant_cauchyProdMeasure n α)
    hconv (fun r ↦ by positivity) hf
  have hrhs_lint :
      (∫⁻ q : E × E, ENNReal.ofReal (|(Real.pi / 2) * inner ℝ (gradient f q.1) q.2| ^ p)
        ∂(cauchyProdMeasure n α)) =
      ENNReal.ofReal ((Real.pi / 2) ^ p *
        ∫ q : E × E, |inner ℝ (gradient f q.1) q.2| ^ p ∂(cauchyProdMeasure n α)) := by
    have hscale : (fun q : E × E ↦ |(Real.pi / 2) * inner ℝ (gradient f q.1) q.2| ^ p) =
        fun q ↦ (Real.pi / 2) ^ p * |inner ℝ (gradient f q.1) q.2| ^ p := by
      ext q
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < Real.pi / 2),
        mul_rpow (by positivity) (abs_nonneg _)]
    have hint_inner_prod : Integrable (fun q : E × E ↦ |inner ℝ (gradient f q.1) q.2| ^ p)
        (cauchyProdMeasure n α) := by
      refine ⟨hrhs_meas.aestronglyMeasurable, ?_⟩
      have heq : (∫⁻ q : E × E, ‖|inner ℝ (gradient f q.1) q.2| ^ p‖ₑ ∂(cauchyProdMeasure n α)) =
          ∫⁻ q : E × E, ENNReal.ofReal (|inner ℝ (gradient f q.1) q.2| ^ p)
            ∂(cauchyProdMeasure n α) := by
        refine lintegral_congr fun q ↦ ?_
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
      rw [hasFiniteIntegral_iff_eNorm, heq]
      by_contra! htop
      have htop_eq : (∫⁻ q : E × E, ENNReal.ofReal (|inner ℝ (gradient f q.1) q.2| ^ p)
          ∂(cauchyProdMeasure n α)) = ⊤ := top_le_iff.mp htop
      have h1 : (∫ q : E × E, |inner ℝ (gradient f q.1) q.2| ^ p ∂(cauchyProdMeasure n α)) = 0 := by
        rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity)
          hrhs_meas.aestronglyMeasurable, htop_eq, ENNReal.toReal_top]
      rw [h1] at h_fubini
      have hpos_rhs : 0 < A * cauchyNormalizingConst n β / cauchyNormalizingConst (2 * n) α :=
        by positivity
      have hnn_int : 0 ≤ ∫ x : E, ‖gradient f x‖ ^ p ∂(cauchyMeasure n β) :=
        integral_nonneg fun _ ↦ by positivity
      have hgrad0 : ∫ x : E, ‖gradient f x‖ ^ p ∂(cauchyMeasure n β) = 0 := by
        nlinarith
      have hae_grad0 : ∀ᵐ x ∂(cauchyMeasure n β), ‖gradient f x‖ ^ p = 0 :=
        (integral_eq_zero_iff_of_nonneg_ae (Eventually.of_forall fun _ ↦ by positivity)
          hint_rhs).mp hgrad0
      have hae_grad_zero : ∀ᵐ x ∂(volume : Measure E), gradient f x = 0 := by
        have hw_meas : Measurable (fun x : E ↦ ENNReal.ofReal (cauchyDensity n β x)) := by
          simp_rw [cauchyDensity_def]
          exact (measurable_const.mul ((measurable_const.add
            (measurable_norm.pow_const 2)).pow_const _)).ennreal_ofReal
        rw [cauchyMeasure_def, ae_withDensity_iff hw_meas] at hae_grad0
        filter_upwards [hae_grad0] with x hx
        have hdens_pos : 0 < cauchyDensity n β x :=
          mul_pos (inv_pos.mpr hc_β_pos) (by positivity)
        have hpow0 : ‖gradient f x‖ ^ p = 0 :=
          hx (pos_iff_ne_zero.mp (ENNReal.ofReal_pos.2 hdens_pos))
        exact norm_eq_zero.mp ((rpow_eq_zero (norm_nonneg _) hp_pos.ne').mp hpow0)
      have hae_zero_prod :
          ∀ q : E × E, ENNReal.ofReal (|inner ℝ (gradient f q.1) q.2| ^ p) = 0 := by
        intro q
        have hx0 : gradient f q.1 = 0 := by
          by_contra hz
          have hopen : IsOpen {w : E | gradient f w ≠ 0} := isOpen_ne.preimage hgrad_cont
          exact (hopen.measure_pos volume ⟨q.1, hz⟩).ne' (ae_iff.mp hae_grad_zero)
        simp [hx0, Real.zero_rpow hp_pos.ne']
      have hzero_int : (∫⁻ q : E × E, ENNReal.ofReal (|inner ℝ (gradient f q.1) q.2| ^ p)
          ∂(cauchyProdMeasure n α)) = 0 := by
        simp_rw [hae_zero_prod]
        exact lintegral_zero
      rw [hzero_int] at htop_eq
      exact ENNReal.zero_ne_top htop_eq
    rw [show (fun q : E × E ↦ ENNReal.ofReal (|(Real.pi / 2) * inner ℝ (gradient f q.1) q.2| ^ p)) =
        fun q ↦ ENNReal.ofReal ((Real.pi / 2) ^ p * |inner ℝ (gradient f q.1) q.2| ^ p) from
        funext fun q ↦ congrArg ENNReal.ofReal (congrFun hscale q),
      ← ofReal_integral_eq_lintegral_ofReal (hint_inner_prod.const_mul _)
      (Eventually.of_forall fun _ ↦ by positivity), integral_const_mul]
  have hint_lhs' : Integrable (fun q : E × E ↦ |f q.2 - f q.1| ^ p) (cauchyProdMeasure n α) := by
    have haes : AEStronglyMeasurable (fun q : E × E ↦ |f q.2 - f q.1| ^ p)
        (cauchyProdMeasure n α) :=
      (((hf.continuous.comp continuous_snd).sub
        (hf.continuous.comp continuous_fst)).abs.measurable.pow_const p).aestronglyMeasurable
    refine ⟨haes, ?_⟩
    rw [hasFiniteIntegral_iff_eNorm]
    have hen : (∫⁻ q : E × E, ‖|f q.2 - f q.1| ^ p‖ₑ ∂(cauchyProdMeasure n α)) =
        ∫⁻ q : E × E, ENNReal.ofReal (|f q.2 - f q.1| ^ p) ∂(cauchyProdMeasure n α) :=
      lintegral_congr fun q ↦ by
        rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (by positivity)]
    rw [hen]
    exact lt_of_le_of_lt (hpis.trans_eq hrhs_lint) ENNReal.ofReal_lt_top
  have hint_lhs : Integrable (fun q : E × E ↦ |f q.1 - f q.2| ^ p) (cauchyProdMeasure n α) := by
    convert hint_lhs' using 2 with q; rw [abs_sub_comm]
  have hlhs_lint : (∫⁻ q : E × E, ENNReal.ofReal (|f q.2 - f q.1| ^ p) ∂(cauchyProdMeasure n α)) =
      ENNReal.ofReal (∫ q : E × E, |f q.1 - f q.2| ^ p ∂(cauchyProdMeasure n α)) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hint_lhs'
      (Eventually.of_forall fun _ ↦ by positivity)]
    congr 1
    refine integral_congr_ae (Eventually.of_forall fun q ↦ ?_)
    dsimp only
    rw [abs_sub_comm]
  have h_inner_nn : 0 ≤ ∫ q : E × E, |inner ℝ (gradient f q.1) q.2| ^ p ∂(cauchyProdMeasure n α) :=
    integral_nonneg fun _ ↦ by positivity
  rw [hlhs_lint, hrhs_lint, ENNReal.ofReal_le_ofReal_iff (by positivity)] at hpis
  refine ⟨hint_lhs, hpis.trans (le_of_eq ?_)⟩
  rw [h_fubini]
  have hconst_eq : A * cauchyNormalizingConst n β / cauchyNormalizingConst (2 * n) α =
      cauchyPoincareConst n α p := by
    rw [cauchyNormalizingConst_prod]
    dsimp [A, cauchyPoincareConst, β]
    rw [cauchyNormalizingConst_def]
    have hsub1 : α - ((n : ℝ) + p) / 2 - (n : ℝ) / 2 = α - (n : ℝ) - p / 2 := by ring
    rw [hsub1]
    have hpi_half : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos Real.pi_pos _).ne'
    have hpi_n : Real.pi ^ n ≠ 0 := pow_ne_zero n Real.pi_pos.ne'
    have hpi_sq : Real.pi ^ ((n : ℝ) / 2) * Real.pi ^ ((n : ℝ) / 2) = Real.pi ^ n := by
      rw [← rpow_add Real.pi_pos, add_halves, Real.rpow_natCast]
    have hg_β : Real.Gamma (α - ((n : ℝ) + p) / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (sub_pos.mpr hα_np)).ne'
    have hg_α : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα_pos).ne'
    have hg_αn : Real.Gamma (α - (n : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα_n)).ne'
    have hsqrt : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
    calc (Real.pi ^ ((n : ℝ) / 2) / Real.sqrt Real.pi) *
          ((Real.Gamma (α - ((n : ℝ) + p) / 2) * Real.Gamma ((p + 1) / 2)) / Real.Gamma α) *
          (Real.pi ^ ((n : ℝ) / 2) *
            (Real.Gamma (α - (n : ℝ) - p / 2) / Real.Gamma (α - ((n : ℝ) + p) / 2))) /
          (Real.pi ^ n * (Real.Gamma (α - (n : ℝ)) / Real.Gamma α))
        = ((Real.pi ^ ((n : ℝ) / 2) * Real.pi ^ ((n : ℝ) / 2)) / Real.pi ^ n) *
            (Real.Gamma (α - ((n : ℝ) + p) / 2) / Real.Gamma (α - ((n : ℝ) + p) / 2)) *
            (Real.Gamma α / Real.Gamma α) *
            ((1 / Real.sqrt Real.pi) *
              ((Real.Gamma ((p + 1) / 2) * Real.Gamma (α - (n : ℝ) - p / 2)) /
                Real.Gamma (α - (n : ℝ)))) := by
          field_simp [hpi_half, hpi_n, hg_β, hg_α, hg_αn, hsqrt]
      _ = 1 * 1 * 1 * ((1 / Real.sqrt Real.pi) *
            ((Real.Gamma ((p + 1) / 2) * Real.Gamma (α - (n : ℝ) - p / 2)) /
              Real.Gamma (α - (n : ℝ)))) := by
          rw [hpi_sq, div_self hpi_n, div_self hg_β, div_self hg_α]
      _ = (1 / Real.sqrt Real.pi) *
            ((Real.Gamma ((p + 1) / 2) * Real.Gamma (α - (n : ℝ) - p / 2)) /
              Real.Gamma (α - (n : ℝ))) := by ring
  rw [hconst_eq]
  ring

/-- **Eq. `\eqref{Poinccauchyp=2}`**: Quadratic special case `p = 2` (`α > n + 1`,
`β = α - n / 2 - 1`):
`∬ |f(x) - f(y)|² d𝔪_{2n,α}(x, y) ≤ (π² / (8(α - n - 1))) ∫ ‖∇f(x)‖² d𝔪_{n,β}(x)`. -/
theorem poincare_cauchy_sq {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : (n : ℝ) + 1 < α)
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hf : ContDiff ℝ 1 f)
    (hint_rhs : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖gradient f x‖ ^ 2) (cauchyMeasure n (α - (n : ℝ) / 2 - 1))) :
    Integrable (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        |f q.1 - f q.2| ^ 2) (cauchyProdMeasure n α) ∧
      ∫ q, |f q.1 - f q.2| ^ 2 ∂(cauchyProdMeasure n α) ≤
        (Real.pi ^ 2 / (8 * (α - (n : ℝ) - 1))) *
          ∫ x, ‖gradient f x‖ ^ 2 ∂(cauchyMeasure n (α - (n : ℝ) / 2 - 1)) := by
  have hβ_eq : α - ((n : ℝ) + 2) / 2 = α - (n : ℝ) / 2 - 1 := by ring
  have hint_rhs' : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖gradient f x‖ ^ (2 : ℝ)) (cauchyMeasure n (α - ((n : ℝ) + 2) / 2)) := by
    rw [hβ_eq]
    simpa only [Real.rpow_two] using hint_rhs
  obtain ⟨hint_lhs, h1⟩ := poincare_cauchy hn (α := α) (p := 2) (by linarith)
    (by norm_num : (1 : ℝ) ≤ 2) (by linarith) hf hint_rhs'
  simp only [rpow_two] at hint_lhs h1
  rw [hβ_eq] at h1
  refine ⟨hint_lhs, h1.trans (le_of_eq ?_)⟩
  congr 1
  dsimp [cauchyPoincareConst]
  have hgam_32 : Real.Gamma (((2 : ℝ) + 1) / 2) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
    have h := Real.Gamma_add_one (show (1 / 2 : ℝ) ≠ 0 by norm_num)
    have h1 : (1 / 2 : ℝ) + 1 = ((2 : ℝ) + 1) / 2 := by ring
    rwa [h1, Real.Gamma_one_half_eq] at h
  have hgam_αn : Real.Gamma (α - (n : ℝ)) = (α - (n : ℝ) - 1) * Real.Gamma (α - (n : ℝ) - 1) := by
    have h := Real.Gamma_add_one (show α - (n : ℝ) - 1 ≠ 0 by linarith)
    have h1 : (α - (n : ℝ) - 1) + 1 = α - (n : ℝ) := by ring
    rwa [h1] at h
  have hsub : α - (n : ℝ) - 2 / 2 = α - (n : ℝ) - 1 := by ring
  rw [hgam_32, hgam_αn, hsub]
  have hsqrt : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hg : Real.Gamma (α - (n : ℝ) - 1) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hdiff : α - (n : ℝ) - 1 ≠ 0 := by linarith
  have h2_ne : (2 : ℝ) ≠ 0 := two_ne_zero
  calc
    (1 / Real.sqrt Real.pi) *
        (((1 / 2 : ℝ) * Real.sqrt Real.pi * Real.Gamma (α - (n : ℝ) - 1)) /
          ((α - (n : ℝ) - 1) * Real.Gamma (α - (n : ℝ) - 1))) *
        (Real.pi / 2) ^ 2
      = (Real.sqrt Real.pi / Real.sqrt Real.pi) *
          (Real.Gamma (α - (n : ℝ) - 1) / Real.Gamma (α - (n : ℝ) - 1)) *
          (Real.pi ^ 2 / (8 * (α - (n : ℝ) - 1))) := by
        field_simp [hsqrt, hg, hdiff, h2_ne]
        ring
    _ = Real.pi ^ 2 / (8 * (α - (n : ℝ) - 1)) := by
        rw [div_self hsqrt, div_self hg]; ring

/-- **Eq. `\eqref{rescaledCauchy}`**: Asymptotic convergence of the rescaled Cauchy Poincaré
constant `C(n, α, p) (2α)^{p/2} (π / 2)ᵖ → c_p` as `α → ∞`. -/
theorem rescaledCauchy_const_tendsto (n : ℕ) (p : ℝ) :
    Tendsto (fun α : ℝ ↦ cauchyPoincareConst n α p * (2 * α) ^ (p / 2) * (Real.pi / 2) ^ p)
      atTop (𝓝 (gaussianPoincareConst p)) := by
  have h1 : Tendsto (fun y : ℝ ↦ Real.Gamma (y + p / 2) / (Real.Gamma y * y ^ (p / 2)))
      atTop (𝓝 1) := by
    let a : ℝ := p / 2
    have hlog_lim : Tendsto (fun y : ℝ ↦
        (y + a - 1 / 2) * Real.log (1 + a / y) - a +
          (Real.binetMu (y + a) - Real.binetMu y)) atTop (𝓝 0) := by
      have h_ay_zero : Tendsto (fun y : ℝ ↦ a / y) atTop (𝓝 0) :=
        tendsto_const_nhds.div_atTop tendsto_id
      have h_one_plus : Tendsto (fun y : ℝ ↦ 1 + a / y) atTop (𝓝 1) := by
        simpa using tendsto_const_nhds.add h_ay_zero
      have h_const_log : Tendsto (fun y : ℝ ↦ (a - 1 / 2) * Real.log (1 + a / y))
          atTop (𝓝 0) := by
        have hcont : ContinuousAt Real.log 1 := Real.continuousAt_log one_ne_zero
        simpa using tendsto_const_nhds.mul (hcont.tendsto.comp h_one_plus)
      have h_ylog : Tendsto (fun y : ℝ ↦ y * Real.log (1 + a / y)) atTop (𝓝 a) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
          (g := fun y : ℝ ↦ a - 2 * a ^ 2 / y) (h := fun _ : ℝ ↦ a) ?_ tendsto_const_nhds ?_ ?_
        · have : Tendsto (fun y : ℝ ↦ a - 2 * a ^ 2 / y) atTop (𝓝 (a - 0)) :=
            tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop tendsto_id)
          simpa using this
        · filter_upwards [eventually_gt_atTop (max 1 (2 * |a| + 1))] with y hy
          have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hy.le)
          have h2a : 2 * |a| < y := by
            have := lt_of_le_of_lt (le_max_right _ _) hy
            linarith
          have habs_div : |a / y| ≤ 1 / 2 := by
            rw [abs_div, abs_of_pos hy_pos, div_le_div_iff₀ hy_pos zero_lt_two]
            linarith
          have h1_ge : (1 / 2 : ℝ) ≤ 1 + a / y := by
            have := (abs_le.mp habs_div).1
            linarith
          have h1_pos : 0 < 1 + a / y := by linarith
          have hlog_inv := Real.log_le_sub_one_of_pos (inv_pos.mpr h1_pos)
          rw [Real.log_inv] at hlog_inv
          have hlow_t : a / y - 2 * (a / y) ^ 2 ≤ Real.log (1 + a / y) := by
            have hya_ne : y + a ≠ 0 := by
              have := abs_lt.mp (show |a| < y / 2 by linarith)
              linarith
            have hfrac : a / y - (a / y) ^ 2 / (1 + a / y) = 1 - (1 + a / y)⁻¹ := by
              field_simp [h1_pos.ne', hy_pos.ne', hya_ne]; ring
            have hden_le : (a / y) ^ 2 / (1 + a / y) ≤ 2 * (a / y) ^ 2 := by
              rw [div_le_iff₀ h1_pos]
              nlinarith [sq_nonneg (a / y)]
            linarith
          have hmul := mul_le_mul_of_nonneg_left hlow_t hy_pos.le
          have halg : y * (a / y - 2 * (a / y) ^ 2) = a - 2 * a ^ 2 / y := by
            field_simp [hy_pos.ne']
          linarith
        · filter_upwards [eventually_gt_atTop (max 1 (2 * |a| + 1))] with y hy
          have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hy.le)
          have h2a : 2 * |a| < y := by
            have := lt_of_le_of_lt (le_max_right _ _) hy
            linarith
          have h2a' := abs_lt.mp (show |a| < y / 2 by linarith)
          have h1_pos : 0 < 1 + a / y := by
            have : -(1 / 2 : ℝ) < a / y := by
              rw [lt_div_iff₀ hy_pos]; linarith
            linarith
          have hup := Real.log_le_sub_one_of_pos h1_pos
          have hmul := mul_le_mul_of_nonneg_left
            (show Real.log (1 + a / y) ≤ a / y by linarith) hy_pos.le
          have halg : y * (a / y) = a := mul_div_cancel₀ a hy_pos.ne'
          linarith
      have h12_lim : Tendsto (fun y : ℝ ↦ 1 / (12 * y)) atTop (𝓝 0) := by
        have hmul0 : Tendsto (fun y : ℝ ↦ (1 / 12 : ℝ) * y⁻¹) atTop (𝓝 ((1 / 12 : ℝ) * 0)) :=
          tendsto_const_nhds.mul tendsto_inv_atTop_zero
        rw [mul_zero] at hmul0
        refine hmul0.congr fun y ↦ ?_
        ring
      have hmu_y : Tendsto Real.binetMu atTop (𝓝 0) :=
        tendsto_of_tendsto_of_tendsto_of_le_of_le' (f := Real.binetMu)
          (g := fun _ ↦ (0 : ℝ)) (h := fun y ↦ 1 / (12 * y))
          tendsto_const_nhds h12_lim
          (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
              exact (Real.binetMu_pos hy).le)
          (by filter_upwards [eventually_gt_atTop (0 : ℝ)] with y hy
              exact (Real.binetMu_lt_inv_twelve_mul hy).le)
      have hmu_ya : Tendsto (fun y : ℝ ↦ Real.binetMu (y + a)) atTop (𝓝 0) :=
        hmu_y.comp (tendsto_id.atTop_add tendsto_const_nhds)
      have hcomb := ((h_ylog.add h_const_log).sub_const a).add (hmu_ya.sub hmu_y)
      have h0 : a + 0 - a + (0 - 0) = 0 := by ring
      rw [h0] at hcomb
      refine hcomb.congr fun y ↦ ?_
      ring
    have hexp_lim := (Real.continuous_exp.tendsto 0).comp hlog_lim
    rw [Real.exp_zero] at hexp_lim
    refine hexp_lim.congr' ?_
    filter_upwards [eventually_gt_atTop (max 1 (2 * |a| + 1))] with y hy
    have hy_pos : 0 < y := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hy.le)
    have h2a : 2 * |a| < y := by
      have := lt_of_le_of_lt (le_max_right _ _) hy
      linarith
    have h2a' := abs_lt.mp (show |a| < y / 2 by linarith)
    have hya_pos : 0 < y + a := by linarith
    have h1_pos : 0 < 1 + a / y := by
      rw [← mul_pos_iff_of_pos_right hy_pos]
      have : (1 + a / y) * y = y + a := by field_simp [hy_pos.ne']
      linarith
    dsimp only [Function.comp_apply]
    have hquot_pos : 0 < Real.Gamma (y + a) / (Real.Gamma y * y ^ a) :=
      div_pos (Real.Gamma_pos_of_pos hya_pos)
        (mul_pos (Real.Gamma_pos_of_pos hy_pos) (rpow_pos_of_pos hy_pos a))
    rw [← Real.exp_log hquot_pos]
    congr 1
    rw [Real.log_div (Real.Gamma_pos_of_pos hya_pos).ne'
      (mul_ne_zero (Real.Gamma_pos_of_pos hy_pos).ne' (rpow_pos_of_pos hy_pos a).ne'),
      Real.log_mul (Real.Gamma_pos_of_pos hy_pos).ne' (rpow_pos_of_pos hy_pos a).ne',
      Real.log_rpow hy_pos, Real.log_Gamma_eq_binetMu hya_pos, Real.log_Gamma_eq_binetMu hy_pos]
    have hya_eq : y + a = y * (1 + a / y) := by field_simp [hy_pos.ne']
    rw [hya_eq, Real.log_mul hy_pos.ne' h1_pos.ne']
    field_simp [hy_pos.ne']
    ring
  have hshift : Tendsto (fun α : ℝ ↦ α - (n : ℝ) - p / 2) atTop atTop := by
    have h0 : Tendsto (fun α : ℝ ↦ α + (-(n : ℝ) + -(p / 2))) atTop atTop :=
      tendsto_id.atTop_add tendsto_const_nhds
    refine h0.congr fun α ↦ ?_
    ring
  have h2 := (h1.comp hshift).inv₀ one_ne_zero
  rw [inv_one] at h2
  have hratio_inv : Tendsto (fun α : ℝ ↦ ((α - (n : ℝ) - p / 2) / α) ^ (p / 2))
      atTop (𝓝 (1 ^ (p / 2))) := by
    refine Tendsto.rpow_const ?_ (Or.inl one_ne_zero)
    have hdiv : ∀ᶠ α : ℝ in atTop,
        (α - (n : ℝ) - p / 2) / α = 1 - ((n : ℝ) + p / 2) * α⁻¹ := by
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
      field_simp [hα.ne']; ring
    rw [tendsto_congr' hdiv]
    have hsub0 : Tendsto (fun α : ℝ ↦ (1 : ℝ) - ((n : ℝ) + p / 2) * α⁻¹)
        atTop (𝓝 ((1 : ℝ) - ((n : ℝ) + p / 2) * 0)) :=
      (tendsto_const_nhds (x := (1 : ℝ))).sub
        ((tendsto_const_nhds (x := (n : ℝ) + p / 2)).mul tendsto_inv_atTop_zero)
    simpa using hsub0
  rw [one_rpow] at hratio_inv
  have hratio := hratio_inv.inv₀ one_ne_zero
  rw [inv_one] at hratio
  have hprod := h2.mul hratio
  rw [one_mul] at hprod
  have hconst_mul := (tendsto_const_nhds
    (x := (Real.pi / 2) ^ p * (2 ^ (p / 2) / Real.sqrt Real.pi) *
      Real.Gamma ((p + 1) / 2))).mul hprod
  rw [mul_one] at hconst_mul
  rw [gaussianPoincareConst_def]
  refine hconst_mul.congr' ?_
  filter_upwards [eventually_gt_atTop (max 1 (max ((n : ℝ) + 1) ((n : ℝ) + p / 2)))] with α hα
  have hα_pos : 0 < α := lt_of_lt_of_le zero_lt_one (le_trans (le_max_left _ _) hα.le)
  have hα_n1 : (n : ℝ) + 1 < α :=
    lt_of_le_of_lt ((le_max_left _ _).trans (le_max_right _ _)) hα
  have hα_gt : (n : ℝ) + p / 2 < α :=
    lt_of_le_of_lt ((le_max_right _ _).trans (le_max_right _ _)) hα
  have hsub_pos : 0 < α - (n : ℝ) - p / 2 := by linarith
  dsimp only [Function.comp_apply, cauchyPoincareConst]
  have hadd : α - (n : ℝ) - p / 2 + p / 2 = α - (n : ℝ) := by ring
  rw [hadd, div_rpow hsub_pos.le hα_pos.le, inv_div, mul_rpow two_pos.le hα_pos.le]
  have hsqrt : Real.sqrt Real.pi ≠ 0 := Real.sqrt_ne_zero'.mpr Real.pi_pos
  have hg : Real.Gamma (α - (n : ℝ)) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hg_sub : Real.Gamma (α - (n : ℝ) - p / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos hsub_pos).ne'
  have hsub_rpow : (α - (n : ℝ) - p / 2) ^ (p / 2) ≠ 0 :=
    (rpow_pos_of_pos hsub_pos _).ne'
  have hα_rpow : α ^ (p / 2) ≠ 0 := (rpow_pos_of_pos hα_pos _).ne'
  field_simp [hsqrt, hg, hg_sub, hsub_rpow, hα_rpow]
  have h2_sub_pos : 0 < (2 * (α - (n : ℝ)) - p) / 2 := by linarith
  exact mul_div_cancel_right₀ _ (rpow_pos_of_pos h2_sub_pos _).ne'

end Papers.arxiv_2311_03506
