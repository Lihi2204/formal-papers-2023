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

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.Probability.Distributions.Chi.Basic

import PaperLib.Analysis.SpecialFunctions.StirlingBinet
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Real
import Papers.arxiv_2311_03506.GammaBounds
import Papers.arxiv_2311_03506.GaussianPisier
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Constructions.HaarToSphere
import TauCeti.Probability.Distributions.Chi.Gaussian
import TauCeti.Probability.Distributions.Chi.Moments
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Multidimensional Cauchy Measures: Normalizing Constants, Projections, and Moments

This module formalizes Section 6 of Bobkov and Volzone (`arXiv:2311.03506`):

* `cauchyNormalizingConst`, `cauchyDensity`, and `cauchyMeasure`: Definition 6.1
  (`\label{Cacuhymeas}`, Eqs. `\eqref{cauchyweight}`–`\eqref{normalizconst}`), the
  `n`-dimensional Cauchy distribution `𝔪_{n,α}` of order `α > n / 2`;
* `cauchyMeasure_eq_map_stdGaussian_div_chi` and `cauchyMeasure_map_proj`: characterization of
  `𝔪_{n,α}` as `Z / η` for `Z ~ γₙ` independent of `η ~ χ_d` (`d = 2α - n`), and coordinate
  projection stability `𝔪_{k,β}` with `β = α - (n - k) / 2` (Eq. `\eqref{beta}`);
* `cauchyMeasure_integral_norm_rpow` and `cauchyMeasure_integral_norm_sq`: polynomial moments
  of the Euclidean norm under `𝔪_{n,α}` (`0 ≤ p < 2α - n`);
* `rescaledCauchyDensity_tendsto`: pointwise convergence of the rescaled Cauchy density
  `(2α)^{-n/2} w_{n,α}(x / √(2α)) → (2π)^{-n/2} exp(-‖x‖² / 2)` as `α → ∞`.

## Main declarations

* `Papers.arxiv_2311_03506.cauchyNormalizingConst`
* `Papers.arxiv_2311_03506.cauchyDensity`
* `Papers.arxiv_2311_03506.cauchyMeasure`
* `Papers.arxiv_2311_03506.cauchyMeasure_eq_map_stdGaussian_div_chi`
* `Papers.arxiv_2311_03506.cauchyMeasure_map_proj`
* `Papers.arxiv_2311_03506.cauchyMeasure_integral_norm_rpow`
* `Papers.arxiv_2311_03506.cauchyMeasure_integral_norm_sq`
* `Papers.arxiv_2311_03506.rescaledCauchyDensity_tendsto`

## Source correspondence

* `main.tex` (`arXiv:2311.03506`, Section 6):
  - Definition `\ref{Cacuhymeas}`, Eqs. `\eqref{cauchyweight}`–`\eqref{normalizconst}`
    (`cauchyNormalizingConst`, `cauchyDensity`, `cauchyMeasure`)
  - Section `\ref{BACKGROUND CAUCHY}` `χ_d`-characterization, projections Eq. `\eqref{beta}`,
    Gaussian density limit, and Euclidean moments (`cauchyMeasure_eq_map_stdGaussian_div_chi`,
    `cauchyMeasure_map_proj`, `rescaledCauchyDensity_tendsto`,
    `cauchyMeasure_integral_norm_rpow`, `cauchyMeasure_integral_norm_sq`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Set Filter Topology
open scoped ENNReal InnerProductSpace

namespace Papers.arxiv_2311_03506

/-! ### Definition and normalizing constant of multidimensional Cauchy measures (Section 6) -/

/-- **Eq. `\eqref{normalizconst}`**: The normalizing constant
`c_{n,α} = π^{n/2} Γ(α - n / 2) / Γ(α)` of the `n`-dimensional Cauchy measure of order `α`. -/
@[expose] def cauchyNormalizingConst (n : ℕ) (α : ℝ) : ℝ :=
  Real.pi ^ ((n : ℝ) / 2) * (Real.Gamma (α - (n : ℝ) / 2) / Real.Gamma α)

theorem cauchyNormalizingConst_def (n : ℕ) (α : ℝ) :
    cauchyNormalizingConst n α =
      Real.pi ^ ((n : ℝ) / 2) * (Real.Gamma (α - (n : ℝ) / 2) / Real.Gamma α) := rfl

/-- Positivity of `c_{n,α}` for `α > n / 2`. -/
theorem cauchyNormalizingConst_pos {n : ℕ} {α : ℝ} (hα : (n : ℝ) / 2 < α) :
    0 < cauchyNormalizingConst n α := by
  have hα_pos : 0 < α := lt_of_le_of_lt (by positivity) hα
  exact mul_pos (rpow_pos_of_pos Real.pi_pos _)
    (div_pos (Real.Gamma_pos_of_pos (sub_pos.mpr hα)) (Real.Gamma_pos_of_pos hα_pos))

/-- **Eq. `\eqref{normalizconstRnRn}`**: Specialization `c_{2n,α} = πⁿ Γ(α - n) / Γ(α)`. -/
theorem cauchyNormalizingConst_prod (n : ℕ) (α : ℝ) :
    cauchyNormalizingConst (2 * n) α =
      Real.pi ^ n * (Real.Gamma (α - (n : ℝ)) / Real.Gamma α) := by
  simp only [cauchyNormalizingConst, Nat.cast_mul, Nat.cast_ofNat]
  have h2 : (2 * (n : ℝ)) / 2 = (n : ℝ) := by ring
  rw [h2, Real.rpow_natCast]

/-- **Definition 6.1 (`\label{Cacuhymeas}`, Eq. `\eqref{cauchyweight}`)**:
Density `w_{n,α}(x) = (1 / c_{n,α}) (1 + ‖x‖²)^{-α}` of the `n`-dimensional Cauchy measure
of order `α > n / 2`. -/
@[expose] def cauchyDensity (n : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  (cauchyNormalizingConst n α)⁻¹ * (1 + ‖x‖ ^ 2) ^ (-α)

theorem cauchyDensity_def (n : ℕ) (α : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    cauchyDensity n α x = (cauchyNormalizingConst n α)⁻¹ * (1 + ‖x‖ ^ 2) ^ (-α) := rfl

/-- **Definition 6.1**: The `n`-dimensional Cauchy measure `𝔪_{n,α}`
on `ℝⁿ` of order `α > n / 2`. -/
@[expose] def cauchyMeasure (n : ℕ) (α : ℝ) : Measure (EuclideanSpace ℝ (Fin n)) :=
  volume.withDensity (fun x ↦ ENNReal.ofReal (cauchyDensity n α x))

theorem cauchyMeasure_def (n : ℕ) (α : ℝ) :
    cauchyMeasure n α = volume.withDensity (fun x ↦ ENNReal.ofReal (cauchyDensity n α x)) := rfl

private lemma lintegral_one_add_norm_sq_rpow {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : (n : ℝ) / 2 < α) :
    (∫⁻ x : EuclideanSpace ℝ (Fin n), ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-α))) =
      ENNReal.ofReal (cauchyNormalizingConst n α) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hα_pos : 0 < α := lt_of_le_of_lt (by positivity) hα
  let E := EuclideanSpace ℝ (Fin n)
  have hdim : Module.finrank ℝ E = n := by simp [E, finrank_euclideanSpace]
  have : Nontrivial E := by rw [← Module.finrank_pos_iff (R := ℝ), hdim]; exact hn
  have hmeas : Measurable (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (-α)) :=
    (measurable_const.add (measurable_norm.pow_const 2)).pow_const _
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hmeas.ennreal_ofReal, hdim]
  have harea := sphereArea_eq_toSphere_volume_real_univ hn
  have huniv : (volume : Measure E).toSphere univ =
      ENNReal.ofReal ((n : ℝ) * unitBallVolume n) := by
    have hfin : (volume : Measure E).toSphere univ ≠ ⊤ := by
      rw [Measure.toSphere_apply_univ, hdim]
      exact ENNReal.mul_ne_top (ENNReal.natCast_ne_top n) (measure_ball_lt_top).ne
    rw [← ENNReal.ofReal_toReal hfin]
    congr 1
    exact harea.symm
  have h_rad : ∀ θ : Metric.sphere (0 : E) 1,
      (∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (n - 1)) * ENNReal.ofReal ((1 + ‖r • (θ : E)‖ ^ 2) ^ (-α))) =
      ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ ((n : ℝ) - 1) * (1 + r ^ 2) ^ (-(2 * α) / 2)) := by
    intro θ
    refine setLIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hnorm : ‖r • (θ : E)‖ = r := by
      rw [norm_smul, Real.norm_of_nonneg hr.le, mem_sphere_zero_iff_norm.mp θ.2, mul_one]
    rw [hnorm, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    have hpow : r ^ (n - 1) = r ^ ((n : ℝ) - 1) := by
      rw [← rpow_natCast r (n - 1), Nat.cast_sub hn, Nat.cast_one]
    have hexp : -(2 * α) / 2 = -α := by ring
    rw [hpow, hexp]
  simp_rw [h_rad]
  rw [lintegral_const, huniv]
  have hbeta_int := TauCeti.integral_rpow_mul_one_add_sq_rpow
    (s := (n : ℝ)) (r := 2 * α) hn_pos (by linarith)
  rw [ProbabilityTheory.beta] at hbeta_int
  have h_r_nonneg : ∀ᵐ r ∂((volume : Measure ℝ).restrict (Ioi (0 : ℝ))),
      0 ≤ r ^ ((n : ℝ) - 1) * (1 + r ^ 2) ^ (-(2 * α) / 2) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r (hr : 0 < r)
    positivity
  have hpos_val : 0 < (Real.Gamma ((n : ℝ) / 2) * Real.Gamma ((2 * α - (n : ℝ)) / 2) /
      Real.Gamma ((n : ℝ) / 2 + (2 * α - (n : ℝ)) / 2)) / 2 :=
    div_pos (div_pos (mul_pos (Real.Gamma_pos_of_pos (by positivity))
      (Real.Gamma_pos_of_pos (by linarith)))
      (Real.Gamma_pos_of_pos (by linarith))) two_pos
  have h_int_eq : (∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal (r ^ ((n : ℝ) - 1) * (1 + r ^ 2) ^ (-(2 * α) / 2))) =
      ENNReal.ofReal ((Real.Gamma ((n : ℝ) / 2) * Real.Gamma ((2 * α - (n : ℝ)) / 2) /
        Real.Gamma ((n : ℝ) / 2 + (2 * α - (n : ℝ)) / 2)) / 2) := by
    have hint_on : IntegrableOn
        (fun r : ℝ ↦ r ^ ((n : ℝ) - 1) * (1 + r ^ 2) ^ (-(2 * α) / 2)) (Ioi 0) := by
      by_contra hnot
      have hzero := integral_undef hnot
      rw [hbeta_int] at hzero
      exact hpos_val.ne' hzero
    rw [← ofReal_integral_eq_lintegral_ofReal hint_on h_r_nonneg, hbeta_int]
  have hvol_nonneg : 0 ≤ unitBallVolume n := by
    rw [unitBallVolume_of_pos hn]
    positivity
  rw [h_int_eq, mul_comm, ← ENNReal.ofReal_mul (mul_nonneg hn_pos.le hvol_nonneg)]
  congr 1
  rw [unitBallVolume_of_pos hn]
  have hsub_eq : (2 * α - (n : ℝ)) / 2 = α - (n : ℝ) / 2 := by ring
  have hadd_eq : (n : ℝ) / 2 + (α - (n : ℝ) / 2) = α := by ring
  rw [hsub_eq, hadd_eq]
  have hgamma_half : Real.Gamma ((n : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hgamma_α : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα_pos).ne'
  rw [cauchyNormalizingConst]
  field_simp [hn_pos.ne', hgamma_half, hgamma_α]

/-- Integrability of `(1 + ‖x‖²)^{-α}` on `ℝⁿ` for `n ≥ 1` and `α > n / 2`. -/
theorem integrable_one_add_norm_sq_rpow {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : (n : ℝ) / 2 < α) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖ ^ 2) ^ (-α)) := by
  let E := EuclideanSpace ℝ (Fin n)
  have hmeas : Measurable (fun x : E ↦ (1 + ‖x‖ ^ 2) ^ (-α)) :=
    (measurable_const.add (measurable_norm.pow_const 2)).pow_const _
  have hnonneg : ∀ x : E, 0 ≤ (1 + ‖x‖ ^ 2) ^ (-α) := fun x ↦ by positivity
  refine ⟨hmeas.aestronglyMeasurable, ?_⟩
  have heq : (∫⁻ x : E, ‖(1 + ‖x‖ ^ 2) ^ (-α)‖ₑ) =
      ∫⁻ x : E, ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-α)) := by
    refine lintegral_congr fun x ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnonneg x)]
  rw [HasFiniteIntegral, heq, lintegral_one_add_norm_sq_rpow hn hα]
  exact ENNReal.ofReal_lt_top

/-- **Eqs. `\eqref{integnormalizconst}`–`\eqref{normalizconst}`**:
For `n ≥ 1` and `α > n / 2`, `∫_{ℝⁿ} (1 + ‖x‖²)^{-α} dx = c_{n,α}`. -/
theorem integral_one_add_norm_sq_rpow {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : (n : ℝ) / 2 < α) :
    ∫ x : EuclideanSpace ℝ (Fin n), (1 + ‖x‖ ^ 2) ^ (-α) = cauchyNormalizingConst n α := by
  have hnonneg : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ (1 + ‖x‖ ^ 2) ^ (-α) := fun x ↦ by positivity
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall hnonneg)
    (integrable_one_add_norm_sq_rpow hn hα).aestronglyMeasurable,
    lintegral_one_add_norm_sq_rpow hn hα,
    ENNReal.toReal_ofReal (cauchyNormalizingConst_pos hα).le]

/-- **Definition 6.1**: For `n ≥ 1` and `α > n / 2`, `𝔪_{n,α}` is a
probability measure on `ℝⁿ`. -/
theorem isProbabilityMeasure_cauchyMeasure {n : ℕ} (hn : 1 ≤ n) {α : ℝ} (hα : (n : ℝ) / 2 < α) :
    IsProbabilityMeasure (cauchyMeasure n α) := by
  refine ⟨?_⟩
  rw [cauchyMeasure, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  have hnonneg : ∀ x : EuclideanSpace ℝ (Fin n), 0 ≤ cauchyDensity n α x := by
    intro x
    exact mul_nonneg (inv_nonneg.mpr (cauchyNormalizingConst_pos hα).le) (by positivity)
  have hint : Integrable (cauchyDensity n α) :=
    (integrable_one_add_norm_sq_rpow hn hα).const_mul _
  rw [← ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnonneg)]
  simp only [cauchyDensity, integral_const_mul, integral_one_add_norm_sq_rpow hn hα,
    inv_mul_cancel₀ (cauchyNormalizingConst_pos hα).ne', ENNReal.ofReal_one]

/-- **Section 6 (`χ_d`-characterization)**: For `n ≥ 1` and `α > n / 2` with `d = 2α - n > 0`,
`𝔪_{n,α}` is the law of `Z / η` where `Z ~ γₙ` and `η ~ χ_d` are independent. -/
theorem cauchyMeasure_eq_map_stdGaussian_div_chi {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : (n : ℝ) / 2 < α) :
    cauchyMeasure n α =
      ((stdGaussian (EuclideanSpace ℝ (Fin n))).prod
        (TauCeti.Probability.chiMeasure (2 * α - (n : ℝ)) 1)).map
        (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2⁻¹ • p.1) := by
  ext s hs
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hα_pos : 0 < α := lt_of_le_of_lt (by positivity) hα
  let d : ℝ := 2 * α - (n : ℝ)
  have hd_pos : 0 < d := by dsimp [d]; linarith
  have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure d 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure hd_pos.le zero_lt_one
  let E := EuclideanSpace ℝ (Fin n)
  have hdim : Module.finrank ℝ E = n := by simp [E, finrank_euclideanSpace]
  have hmeas_div : Measurable (fun p : E × ℝ ↦ p.2⁻¹ • p.1) :=
    (measurable_snd.inv).smul measurable_fst
  rw [Measure.map_apply hmeas_div hs,
    ← lintegral_indicator_one (hmeas_div hs),
    lintegral_prod_symm _ (measurable_one.indicator (hmeas_div hs)).aemeasurable]
  have h_inner : ∀ r ∈ Ioi (0 : ℝ),
      (∫⁻ z : E, ((fun p : E × ℝ ↦ p.2⁻¹ • p.1) ⁻¹' s).indicator 1 (z, r) ∂stdGaussian E) =
      ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) * r ^ n) *
        ∫⁻ x : E, s.indicator 1 x *
          ENNReal.ofReal (Real.exp (-r ^ 2 * ‖x‖ ^ 2 / 2)) ∂volume := by
    intro r (hr : 0 < r)
    rw [TauCeti.Probability.stdGaussian_eq_withDensity]
    simp only [Fintype.card_fin]
    have hdens_meas : Measurable (fun x : E ↦
        ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))) :=
      (((measurable_norm.pow_const 2).neg.div_const 2).exp.const_mul
        ((2 * Real.pi) ^ (-(n : ℝ) / 2))).ennreal_ofReal
    have h_wd := lintegral_withDensity_eq_lintegral_mul (μ := (volume : Measure E)) hdens_meas
      ((measurable_one.indicator (hmeas_div hs)).comp
        (measurable_id.prodMk (measurable_const (a := r))))
    simp only [Function.comp_apply, id_eq] at h_wd
    rw [h_wd]
    have hpoint : ∀ z : E,
        ((fun p : E × ℝ ↦ p.2⁻¹ • p.1) ⁻¹' s).indicator 1 (z, r) *
          ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖z‖ ^ 2 / 2)) =
        ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2)) *
          (s.indicator 1 (r⁻¹ • z) * ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / 2))) := by
      intro z
      rw [ENNReal.ofReal_mul (by positivity)]
      have hind : ((fun p : E × ℝ ↦ p.2⁻¹ • p.1) ⁻¹' s).indicator (1 : E × ℝ → ℝ≥0∞) (z, r) =
          s.indicator 1 (r⁻¹ • z) := by
        by_cases hzs : r⁻¹ • z ∈ s <;> simp [Set.indicator, hzs]
      rw [hind]
      ring
    have h_lcongr :
        (∫⁻ a : E,
          (((fun x : E ↦
              ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))) :
              E → ℝ≥0∞) *
            (((fun p : E × ℝ ↦ p.2⁻¹ • p.1) ⁻¹' s).indicator (1 : E × ℝ → ℝ≥0∞) ∘
              fun a : E ↦ (a, r))) a ∂volume) =
        ∫⁻ z : E, ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2)) *
          (s.indicator 1 (r⁻¹ • z) * ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / 2))) ∂volume := by
      refine lintegral_congr fun z ↦ ?_
      rw [Pi.mul_apply, Function.comp_apply, mul_comm]
      exact hpoint z
    rw [h_lcongr, lintegral_const_mul]
    swap
    · exact ((measurable_one.indicator ((measurable_const_smul r⁻¹) hs)).mul
        (((measurable_norm.pow_const 2).neg.div_const 2 |>.exp).ennreal_ofReal))
    have hmap_smul : (volume : Measure E).map (fun x : E ↦ r • x) =
        ENNReal.ofReal ((r ^ n)⁻¹) • (volume : Measure E) := by
      rw [Measure.map_addHaar_smul volume hr.ne', hdim,
        abs_of_pos (inv_pos.mpr (pow_pos hr n))]
    have hmeas_smul : Measurable (fun x : E ↦ r • x) :=
      measurable_const_smul r
    let g_z : E → ℝ≥0∞ := fun z ↦
      s.indicator 1 (r⁻¹ • z) * ENNReal.ofReal (Real.exp (-‖z‖ ^ 2 / 2))
    have hg_z_meas : Measurable g_z :=
      (measurable_one.indicator ((measurable_const_smul r⁻¹) hs)).mul
        (((measurable_norm.pow_const 2).neg.div_const 2 |>.exp).ennreal_ofReal)
    have h1 := lintegral_map (μ := (volume : Measure E)) hg_z_meas hmeas_smul
    rw [hmap_smul, lintegral_smul_measure] at h1
    have hrn_ne : ENNReal.ofReal (r ^ n) ≠ 0 := (ENNReal.ofReal_pos.mpr (pow_pos hr n)).ne'
    have h_iso : ∫⁻ z : E, g_z z ∂volume =
        ENNReal.ofReal (r ^ n) * ∫⁻ x : E, g_z (r • x) ∂volume := by
      have h2 := congrArg (fun z ↦ ENNReal.ofReal (r ^ n) * z) h1
      rw [smul_eq_mul, ← mul_assoc, ENNReal.ofReal_inv_of_pos (pow_pos hr n),
        ENNReal.mul_inv_cancel hrn_ne ENNReal.ofReal_ne_top, one_mul] at h2
      exact h2
    rw [h_iso, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    refine lintegral_congr fun x ↦ ?_
    dsimp [g_z]
    rw [inv_smul_smul₀ hr.ne', norm_smul, Real.norm_of_nonneg hr.le]
    congr 3
    ring
  rw [TauCeti.Probability.chiMeasure_eq_withDensity hd_pos,
    lintegral_withDensity_eq_lintegral_mul _
      (TauCeti.Probability.measurable_chiPDF d 1)
      (Measurable.lintegral_prod_left' (measurable_one.indicator (hmeas_div hs)))]
  have h_r_congr : (∫⁻ r : ℝ,
      (∫⁻ z : E, ((fun p : E × ℝ ↦ p.2⁻¹ • p.1) ⁻¹' s).indicator 1 (z, r) ∂stdGaussian E) *
        TauCeti.Probability.chiPDF d 1 r ∂volume) =
      ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal ((2 * Real.pi) ^ (-(n : ℝ) / 2) *
          ((2 : ℝ) ^ (1 - d / 2) / Real.Gamma (d / 2))) *
          (ENNReal.ofReal (r ^ (2 * α - 1) * Real.exp (-r ^ 2 / 2)) *
            ∫⁻ x : E, s.indicator 1 x *
              ENNReal.ofReal (Real.exp (-r ^ 2 * ‖x‖ ^ 2 / 2)) ∂volume) := by
    rw [← lintegral_indicator measurableSet_Ioi]
    refine lintegral_congr fun r ↦ ?_
    by_cases hr : r ∈ Ioi (0 : ℝ)
    · rw [indicator_of_mem hr, h_inner r hr]
      have hr_pos : 0 < r := hr
      rw [TauCeti.Probability.chiPDF_of_pos hd_pos zero_lt_one hr_pos]
      simp only [div_one]
      have hfactor_eq :
          (2 * Real.pi) ^ (-(n : ℝ) / 2) * r ^ n *
            ((2 : ℝ) ^ (1 - d / 2) / Real.Gamma (d / 2) * r ^ (d - 1) * Real.exp (-r ^ 2 / 2)) =
          ((2 * Real.pi) ^ (-(n : ℝ) / 2) * ((2 : ℝ) ^ (1 - d / 2) / Real.Gamma (d / 2))) *
            (r ^ (2 * α - 1) * Real.exp (-r ^ 2 / 2)) := by
        rw [← rpow_natCast r n]
        have hmul : (2 * Real.pi) ^ (-(n : ℝ) / 2) * r ^ (n : ℝ) *
            ((2 : ℝ) ^ (1 - d / 2) / Real.Gamma (d / 2) * r ^ (d - 1) * Real.exp (-r ^ 2 / 2)) =
            (2 * Real.pi) ^ (-(n : ℝ) / 2) * ((2 : ℝ) ^ (1 - d / 2) / Real.Gamma (d / 2)) *
              ((r ^ (d - 1) * r ^ (n : ℝ)) * Real.exp (-r ^ 2 / 2)) := by ring
        rw [hmul, ← rpow_add hr_pos]
        have hexp : d - 1 + (n : ℝ) = 2 * α - 1 := by dsimp [d]; ring
        rw [hexp]
      have hnonneg1 : 0 ≤ (2 * Real.pi) ^ (-(n : ℝ) / 2) *
          ((2 : ℝ) ^ (1 - d / 2) / Real.Gamma (d / 2)) :=
        mul_nonneg (rpow_nonneg (by positivity) _)
          (div_nonneg (rpow_nonneg zero_le_two _) (Real.Gamma_pos_of_pos (half_pos hd_pos)).le)
      rw [mul_right_comm, ← ENNReal.ofReal_mul (by positivity), hfactor_eq,
        ENNReal.ofReal_mul hnonneg1, mul_assoc]
    · rw [indicator_of_notMem hr]
      have hr_le : r ≤ 0 := not_lt.mp hr
      rw [TauCeti.Probability.chiPDF_of_nonpos hr_le]
      simp
  simp_rw [Pi.mul_apply, mul_comm (TauCeti.Probability.chiPDF d 1 _)]
  rw [h_r_congr, lintegral_const_mul]
  · have hswap : (∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal (r ^ (2 * α - 1) * Real.exp (-r ^ 2 / 2)) *
          ∫⁻ x : E, s.indicator 1 x *
            ENNReal.ofReal (Real.exp (-r ^ 2 * ‖x‖ ^ 2 / 2)) ∂volume) =
        ∫⁻ x : E, s.indicator 1 x *
          ∫⁻ r in Ioi (0 : ℝ),
            ENNReal.ofReal (r ^ (2 * α - 1) * Real.exp (-r ^ 2 * (1 + ‖x‖ ^ 2) / 2)) := by
      have h_pull : ∀ r ∈ Ioi (0 : ℝ),
          (ENNReal.ofReal (r ^ (2 * α - 1) * Real.exp (-r ^ 2 / 2)) *
            ∫⁻ x : E, s.indicator 1 x *
              ENNReal.ofReal (Real.exp (-r ^ 2 * ‖x‖ ^ 2 / 2)) ∂volume) =
          ∫⁻ x : E, s.indicator 1 x *
            ENNReal.ofReal (r ^ (2 * α - 1) * Real.exp (-r ^ 2 * (1 + ‖x‖ ^ 2) / 2)) ∂volume := by
        intro r (hr : 0 < r)
        have hmeas_x : Measurable (fun x : E ↦
            s.indicator (1 : E → ℝ≥0∞) x * ENNReal.ofReal (Real.exp (-r ^ 2 * ‖x‖ ^ 2 / 2))) :=
          (measurable_one.indicator hs).mul
            ((((measurable_norm.pow_const 2).const_mul (-r ^ 2)).div_const 2).exp.ennreal_ofReal)
        rw [← lintegral_const_mul _ hmeas_x]
        refine lintegral_congr fun x ↦ ?_
        rw [mul_left_comm, ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.exp_add]
        congr 3
        ring_nf
      rw [setLIntegral_congr_fun measurableSet_Ioi h_pull]
      have h_swap_meas : AEMeasurable
          (Function.uncurry fun (r : ℝ) (x : E) ↦
            s.indicator (1 : E → ℝ≥0∞) x *
              ENNReal.ofReal (r ^ (2 * α - 1) * Real.exp (-r ^ 2 * (1 + ‖x‖ ^ 2) / 2)))
          (((volume : Measure ℝ).restrict (Ioi (0 : ℝ))).prod (volume : Measure E)) := by
        refine ((measurable_one.indicator hs).comp measurable_snd).mul ?_ |>.aemeasurable
        exact (((measurable_fst.pow_const _).mul
          ((((measurable_fst.pow_const 2).neg.mul
            (measurable_const.add ((measurable_norm.comp measurable_snd).pow_const 2))).div_const 2
            |>.exp))).ennreal_ofReal)
      rw [lintegral_lintegral_swap h_swap_meas]
      refine lintegral_congr fun x ↦ ?_
      have hmeas_r : Measurable (fun r : ℝ ↦
          ENNReal.ofReal (r ^ (2 * α - 1) * Real.exp (-r ^ 2 * (1 + ‖x‖ ^ 2) / 2))) :=
        ((measurable_id.pow_const _).mul
          ((((measurable_id.pow_const 2).neg.mul
            (measurable_const.add (measurable_const))).div_const 2).exp)).ennreal_ofReal
      rw [lintegral_const_mul _ hmeas_r]
    rw [hswap]
    have h_r_eval : ∀ x : E,
        (∫⁻ r in Ioi (0 : ℝ),
          ENNReal.ofReal (r ^ (2 * α - 1) * Real.exp (-r ^ 2 * (1 + ‖x‖ ^ 2) / 2))) =
        ENNReal.ofReal (2 ^ (α - 1) * Real.Gamma α) *
          ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-α)) := by
      intro x
      let c : ℝ := Real.sqrt (1 + ‖x‖ ^ 2)
      have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
      have hc_sq : c ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
      let φ : ℝ → ℝ := fun u ↦ c⁻¹ * u
      have hφ_image : φ '' Ioi (0 : ℝ) = Ioi (0 : ℝ) := by
        ext r
        simp only [mem_image, mem_Ioi, φ]
        exact ⟨fun ⟨u, hu, heq⟩ ↦ heq ▸ mul_pos (inv_pos.mpr hc_pos) hu,
          fun hr ↦ ⟨c * r, mul_pos hc_pos hr, inv_mul_cancel_left₀ hc_pos.ne' r⟩⟩
      have hφ_deriv : ∀ u ∈ Ioi (0 : ℝ), HasDerivWithinAt φ c⁻¹ (Ioi (0 : ℝ)) u :=
        fun u _ ↦ by simpa [φ] using ((hasDerivAt_id u).const_mul c⁻¹).hasDerivWithinAt
      have hφ_inj : InjOn φ (Ioi (0 : ℝ)) :=
        fun _ _ _ _ h ↦ mul_left_cancel₀ (inv_ne_zero hc_pos.ne') h
      rw [← hφ_image,
        lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hφ_deriv hφ_inj]
      have hpoint : ∀ u ∈ Ioi (0 : ℝ),
          ENNReal.ofReal |c⁻¹| *
            ENNReal.ofReal ((φ u) ^ (2 * α - 1) *
              Real.exp (-(φ u) ^ 2 * (1 + ‖x‖ ^ 2) / 2)) =
          ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-α)) *
            ENNReal.ofReal (u ^ (2 * α - 1) * Real.exp (-u ^ 2 / 2)) := by
        intro u (hu : 0 < u)
        rw [abs_of_pos (inv_pos.mpr hc_pos), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        dsimp [φ]
        have hpow_mul : (c⁻¹ * u) ^ (2 * α - 1) = c⁻¹ ^ (2 * α - 1) * u ^ (2 * α - 1) :=
          mul_rpow (inv_nonneg.mpr hc_pos.le) hu.le
        have hexp_eq : -(c⁻¹ * u) ^ 2 * (1 + ‖x‖ ^ 2) / 2 = -u ^ 2 / 2 := by
          rw [← hc_sq]; field_simp [hc_pos.ne']
        rw [hpow_mul, hexp_eq]
        have hc_pow : c⁻¹ * c⁻¹ ^ (2 * α - 1) = (1 + ‖x‖ ^ 2) ^ (-α) := by
          dsimp [c]
          rw [Real.sqrt_eq_rpow, ← rpow_neg (by positivity)]
          have hmul1 : (1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ)) *
              ((1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ (2 * α - 1) =
              ((1 + ‖x‖ ^ 2) ^ (-(1 / 2 : ℝ))) ^ ((1 : ℝ) + (2 * α - 1)) := by
            rw [rpow_add (rpow_pos_of_pos (by positivity) _), rpow_one]
          rw [hmul1, ← rpow_mul (by positivity)]
          congr 1
          ring
        calc c⁻¹ * (c⁻¹ ^ (2 * α - 1) * u ^ (2 * α - 1) * Real.exp (-u ^ 2 / 2))
            = (c⁻¹ * c⁻¹ ^ (2 * α - 1)) * (u ^ (2 * α - 1) * Real.exp (-u ^ 2 / 2)) := by ring
          _ = (1 + ‖x‖ ^ 2) ^ (-α) * (u ^ (2 * α - 1) * Real.exp (-u ^ 2 / 2)) := by
              rw [hc_pow]
      rw [setLIntegral_congr_fun measurableSet_Ioi hpoint]
      have hmeas_chi : Measurable (fun u : ℝ ↦
          ENNReal.ofReal (u ^ (2 * α - 1) * Real.exp (-u ^ 2 / 2))) :=
        ((measurable_id.pow_const _).mul
          (((measurable_id.pow_const 2).neg.div_const 2).exp)).ennreal_ofReal
      rw [lintegral_const_mul _ hmeas_chi, mul_comm]
      congr 1
      have h2α_pos : 0 < 2 * α := by linarith
      have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure (2 * α) 1) :=
        TauCeti.Probability.isProbabilityMeasure_chiMeasure h2α_pos.le zero_lt_one
      have h1 : (TauCeti.Probability.chiMeasure (2 * α) 1) univ = 1 := measure_univ
      have hchi_ind : TauCeti.Probability.chiPDF (2 * α) 1 =
          (Ioi (0 : ℝ)).indicator (TauCeti.Probability.chiPDF (2 * α) 1) := by
        ext u
        by_cases hu : 0 < u
        · simp [hu]
        · simp [hu, TauCeti.Probability.chiPDF_of_nonpos (not_lt.mp hu)]
      rw [TauCeti.Probability.chiMeasure_eq_withDensity h2α_pos,
        withDensity_apply _ MeasurableSet.univ, setLIntegral_univ, hchi_ind] at h1
      have h2 : (∫⁻ u : ℝ, (Ioi (0 : ℝ)).indicator
          (TauCeti.Probability.chiPDF (2 * α) 1) u) =
          ENNReal.ofReal ((2 : ℝ) ^ (1 - (2 * α) / 2) / Real.Gamma ((2 * α) / 2)) *
            ∫⁻ u in Ioi (0 : ℝ), ENNReal.ofReal (u ^ (2 * α - 1) * Real.exp (-u ^ 2 / 2)) := by
        rw [lintegral_indicator measurableSet_Ioi, ← lintegral_const_mul _ hmeas_chi]
        refine setLIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
        rw [TauCeti.Probability.chiPDF_of_pos h2α_pos zero_lt_one hu,
          ← ENNReal.ofReal_mul (by positivity)]
        simp only [div_one]
        congr 1
        ring
      rw [h2] at h1
      have h3 := congrArg (fun z ↦ ENNReal.ofReal (2 ^ (α - 1) * Real.Gamma α) * z) h1
      have h2α_div : (2 * α) / 2 = α := by ring
      have hpow2_cancel : (2 : ℝ) ^ (α - 1) * (2 : ℝ) ^ (1 - α) = 1 := by
        rw [← rpow_add two_pos]
        have : (α - 1) + (1 - α) = 0 := by ring
        rw [this, rpow_zero]
      rw [h2α_div, mul_one, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)] at h3
      have hprod1 : (2 : ℝ) ^ (α - 1) * Real.Gamma α *
          ((2 : ℝ) ^ (1 - α) / Real.Gamma α) = 1 := by
        have hgam : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα_pos).ne'
        calc (2 : ℝ) ^ (α - 1) * Real.Gamma α * ((2 : ℝ) ^ (1 - α) / Real.Gamma α)
            = ((2 : ℝ) ^ (α - 1) * (2 : ℝ) ^ (1 - α)) * (Real.Gamma α / Real.Gamma α) := by ring
          _ = 1 * 1 := by rw [hpow2_cancel, div_self hgam]
          _ = 1 := one_mul 1
      rw [hprod1, ENNReal.ofReal_one, one_mul] at h3
      exact h3
    simp_rw [h_r_eval]
    have hmeas_lhs : Measurable (fun x : E ↦
        s.indicator (1 : E → ℝ≥0∞) x *
          (ENNReal.ofReal (2 ^ (α - 1) * Real.Gamma α) *
            ENNReal.ofReal ((1 + ‖x‖ ^ 2) ^ (-α)))) :=
      (measurable_one.indicator hs).mul
        (measurable_const.mul
          (((measurable_const.add (measurable_norm.pow_const 2)).pow_const _).ennreal_ofReal))
    rw [← lintegral_const_mul _ hmeas_lhs, cauchyMeasure, withDensity_apply _ hs,
      ← lintegral_indicator hs]
    refine lintegral_congr fun x ↦ ?_
    by_cases hxs : x ∈ s
    · simp only [indicator_of_mem hxs, Pi.one_apply, one_mul, cauchyDensity]
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      dsimp [d]
      rw [cauchyNormalizingConst]
      have h2pi : ((2 : ℝ) * Real.pi) ^ (-(n : ℝ) / 2) =
          (2 : ℝ) ^ (-(n : ℝ) / 2) * Real.pi ^ (-(n : ℝ) / 2) :=
        mul_rpow two_pos.le Real.pi_pos.le
      have h2pow : (2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ (1 - (2 * α - (n : ℝ)) / 2) *
          (2 : ℝ) ^ (α - 1) = 1 := by
        rw [← rpow_add two_pos, ← rpow_add two_pos]
        have hexp : -(n : ℝ) / 2 + (1 - (2 * α - (n : ℝ)) / 2) + (α - 1) = 0 := by ring
        rw [hexp, rpow_zero]
      have hsub_eq : α - (n : ℝ) / 2 = (2 * α - (n : ℝ)) / 2 := by ring
      have hpi_neg : Real.pi ^ (-(n : ℝ) / 2) = (Real.pi ^ ((n : ℝ) / 2))⁻¹ := by
        rw [neg_div, rpow_neg Real.pi_pos.le]
      rw [h2pi, hsub_eq, hpi_neg]
      have hgamma_d : Real.Gamma ((2 * α - (n : ℝ)) / 2) ≠ 0 :=
        (Real.Gamma_pos_of_pos (by linarith)).ne'
      have hgamma_α : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα_pos).ne'
      have hpi_ne : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos Real.pi_pos _).ne'
      symm
      calc (2 : ℝ) ^ (-(n : ℝ) / 2) * (Real.pi ^ ((n : ℝ) / 2))⁻¹ *
            ((2 : ℝ) ^ (1 - (2 * α - (n : ℝ)) / 2) / Real.Gamma ((2 * α - (n : ℝ)) / 2)) *
            ((2 : ℝ) ^ (α - 1) * Real.Gamma α)
          = ((2 : ℝ) ^ (-(n : ℝ) / 2) * (2 : ℝ) ^ (1 - (2 * α - (n : ℝ)) / 2) *
              (2 : ℝ) ^ (α - 1)) *
            ((Real.pi ^ ((n : ℝ) / 2))⁻¹ *
              (Real.Gamma α / Real.Gamma ((2 * α - (n : ℝ)) / 2))) := by ring
        _ = 1 * ((Real.pi ^ ((n : ℝ) / 2))⁻¹ *
              (Real.Gamma α / Real.Gamma ((2 * α - (n : ℝ)) / 2))) := by rw [h2pow]
        _ = (Real.pi ^ ((n : ℝ) / 2) *
              (Real.Gamma ((2 * α - (n : ℝ)) / 2) / Real.Gamma α))⁻¹ := by
            field_simp [hgamma_d, hgamma_α, hpi_ne]
    · simp [indicator_of_notMem hxs]
  · refine Measurable.mul
      (((measurable_id.pow_const _).mul
        (((measurable_id.pow_const 2).neg.div_const 2).exp)).ennreal_ofReal)
      (Measurable.lintegral_prod_left'
        (f := fun p : E × ℝ ↦
          s.indicator 1 p.1 * ENNReal.ofReal (Real.exp (-p.2 ^ 2 * ‖p.1‖ ^ 2 / 2))) ?_)
    exact ((measurable_one.indicator hs).comp measurable_fst).mul
      ((((measurable_snd.pow_const 2).neg.mul
        ((measurable_norm.comp measurable_fst).pow_const 2)).div_const 2).exp.ennreal_ofReal)

/-- **Section 6, Eq. `\eqref{beta}`**: Coordinate projection of `𝔪_{n,α}` onto `ℝᵏ`
(`1 ≤ k ≤ n`) is `𝔪_{k,β}` with `β = α - (n - k) / 2`. -/
theorem cauchyMeasure_map_proj {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {α : ℝ} (hα : (n : ℝ) / 2 < α) :
    (cauchyMeasure n α).map
      (fun x : EuclideanSpace ℝ (Fin n) ↦
        WithLp.toLp 2 (fun i : Fin k ↦ x.ofLp (Fin.castLE hkn i))) =
      cauchyMeasure k (α - ((n : ℝ) - (k : ℝ)) / 2) := by
  have hn1 : 1 ≤ n := hk1.trans hkn
  have hβ : (k : ℝ) / 2 < α - ((n : ℝ) - (k : ℝ)) / 2 := by linarith
  have hd_eq : 2 * (α - ((n : ℝ) - (k : ℝ)) / 2) - (k : ℝ) = 2 * α - (n : ℝ) := by ring
  let proj : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin k) :=
    { toFun := fun x ↦ WithLp.toLp 2 (fun i : Fin k ↦ x.ofLp (Fin.castLE hkn i))
      map_add' := fun a b ↦ by ext i; simp
      map_smul' := fun c a ↦ by ext i; simp }
  have hproj_cont : Continuous proj := proj.continuous_of_finiteDimensional
  change (cauchyMeasure n α).map proj = cauchyMeasure k (α - ((n : ℝ) - (k : ℝ)) / 2)
  have hgauss_proj : (stdGaussian (EuclideanSpace ℝ (Fin n))).map proj =
      stdGaussian (EuclideanSpace ℝ (Fin k)) := by
    have hmeas_sum_n : Measurable
        (fun x : Fin n → ℝ ↦ ∑ i, x i • (EuclideanSpace.basisFun (Fin n) ℝ) i) := by
      fun_prop
    have hmeas_sum_k : Measurable
        (fun x : Fin k → ℝ ↦ ∑ i, x i • (EuclideanSpace.basisFun (Fin k) ℝ) i) := by
      fun_prop
    rw [stdGaussian_eq_map_pi_orthonormalBasis (EuclideanSpace.basisFun (Fin n) ℝ),
      stdGaussian_eq_map_pi_orthonormalBasis (EuclideanSpace.basisFun (Fin k) ℝ),
      Measure.map_map hproj_cont.measurable hmeas_sum_n]
    have hcomp : (proj : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k)) ∘
        (fun x : Fin n → ℝ ↦ ∑ i, x i • (EuclideanSpace.basisFun (Fin n) ℝ) i) =
        (fun x : Fin k → ℝ ↦ ∑ i, x i • (EuclideanSpace.basisFun (Fin k) ℝ) i) ∘
          (fun f : Fin n → ℝ ↦ fun i : Fin k ↦ f (Fin.castLE hkn i)) := by
      ext f i
      simp [proj, EuclideanSpace.basisFun_apply, Pi.single_apply]
    have hmeas_proj_pi : Measurable
        (fun f : Fin n → ℝ ↦ fun i : Fin k ↦ f (Fin.castLE hkn i)) :=
      Measurable.of_eval fun i ↦ measurable_pi_apply (Fin.castLE hkn i)
    rw [hcomp, ← Measure.map_map hmeas_sum_k hmeas_proj_pi]
    congr 1
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply hmeas_proj_pi (MeasurableSet.univ_pi hs)]
    let t : Fin n → Set ℝ := fun j ↦
      if h : (j : ℕ) < k then s ⟨j, h⟩ else univ
    have hpre : (fun f : Fin n → ℝ ↦ fun i : Fin k ↦ f (Fin.castLE hkn i)) ⁻¹' (univ.pi s) =
        univ.pi t := by
      ext f
      simp only [mem_preimage, mem_univ_pi, t]
      constructor
      · intro hf j
        split_ifs with hj
        · exact hf ⟨j, hj⟩
        · trivial
      · intro hf i
        have hi := hf (Fin.castLE hkn i)
        simp only [Fin.val_castLE, i.isLt, ↓reduceDIte, Fin.eta] at hi
        exact hi
    rw [hpre, Measure.pi_pi]
    have hprod : (∏ j : Fin n, gaussianReal 0 1 (t j)) = ∏ i : Fin k, gaussianReal 0 1 (s i) := by
      rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun j : Fin n ↦ (j : ℕ) < k)]
      have hsecond : (∏ j ∈ Finset.univ.filter (fun j : Fin n ↦ ¬ (j : ℕ) < k),
          gaussianReal 0 1 (t j)) = 1 := by
        refine Finset.prod_eq_one fun j hj ↦ ?_
        have hnot : ¬ (j : ℕ) < k := (Finset.mem_filter.mp hj).2
        simp [t, hnot]
      rw [hsecond, mul_one]
      refine Finset.prod_bij
        (fun (j : Fin n) (hj : j ∈ Finset.univ.filter (fun j : Fin n ↦ (j : ℕ) < k)) ↦
          (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin k))
        (fun _ _ ↦ Finset.mem_univ _)
        (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
        (fun i _ ↦ ⟨Fin.castLE hkn i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩,
          by ext; rfl⟩)
        (fun j hj ↦ by simp [t, (Finset.mem_filter.mp hj).2])
    exact hprod
  have hmeas_div_n : Measurable (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2⁻¹ • p.1) :=
    (measurable_snd.inv).smul measurable_fst
  have hmeas_div_k : Measurable (fun q : EuclideanSpace ℝ (Fin k) × ℝ ↦ q.2⁻¹ • q.1) :=
    (measurable_snd.inv).smul measurable_fst
  have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure (2 * α - (n : ℝ)) 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure (by linarith) zero_lt_one
  rw [cauchyMeasure_eq_map_stdGaussian_div_chi hn1 hα,
    cauchyMeasure_eq_map_stdGaussian_div_chi hk1 hβ, hd_eq,
    Measure.map_map hproj_cont.measurable hmeas_div_n]
  have hcomm : proj ∘ (fun p : EuclideanSpace ℝ (Fin n) × ℝ ↦ p.2⁻¹ • p.1) =
      (fun q : EuclideanSpace ℝ (Fin k) × ℝ ↦ q.2⁻¹ • q.1) ∘
        (Prod.map proj id) := by
    ext p
    simp [proj]
  rw [hcomm, ← Measure.map_map hmeas_div_k
    (hproj_cont.measurable.prodMap measurable_id),
    ← Measure.map_prod_map _ _ hproj_cont.measurable measurable_id,
    Measure.map_id, hgauss_proj]

/-- **Section 6 (`Moments of the Euclidean norm`)**: For `n ≥ 1`, `α > n / 2`, and
`0 ≤ p < 2α - n`,
`∫_{ℝⁿ} ‖x‖ᵖ d𝔪_{n,α}(x) = (Γ(α - (n + p) / 2) Γ((n + p) / 2)) / (Γ(α - n / 2) Γ(n / 2))`. -/
theorem cauchyMeasure_integral_norm_rpow {n : ℕ} (hn : 1 ≤ n)
    {α p : ℝ} (hα : (n : ℝ) / 2 < α) (hp0 : 0 ≤ p) (hp : p < 2 * α - (n : ℝ)) :
    ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ p ∂(cauchyMeasure n α) =
      (Real.Gamma (α - ((n : ℝ) + p) / 2) * Real.Gamma (((n : ℝ) + p) / 2)) /
        (Real.Gamma (α - (n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hα_pos : 0 < α := lt_of_le_of_lt (by positivity) hα
  let d : ℝ := 2 * α - (n : ℝ)
  have hd_pos : 0 < d := by dsimp [d]; linarith
  let E := EuclideanSpace ℝ (Fin n)
  have hdim : Module.finrank ℝ E = n := by simp [E, finrank_euclideanSpace]
  have hmeas_div : Measurable (fun q : E × ℝ ↦ q.2⁻¹ • q.1) :=
    (measurable_snd.inv).smul measurable_fst
  have : IsProbabilityMeasure (TauCeti.Probability.chiMeasure d 1) :=
    TauCeti.Probability.isProbabilityMeasure_chiMeasure hd_pos.le zero_lt_one
  have hae_pos : ∀ᵐ q ∂((stdGaussian E).prod (TauCeti.Probability.chiMeasure d 1)), 0 < q.2 :=
    (Measure.quasiMeasurePreserving_snd (μ := stdGaussian E)
      (ν := TauCeti.Probability.chiMeasure d 1)).ae
      (TauCeti.Probability.ae_pos_chiMeasure (s := 1) hd_pos)
  have hint_z : Integrable (fun z : E ↦ ‖z‖ ^ p) (stdGaussian E) := by
    have hmap := TauCeti.Probability.stdGaussian_map_norm E
    rw [hdim] at hmap
    have hint_chi : Integrable (fun r : ℝ ↦ r ^ p) (TauCeti.Probability.chiMeasure (n : ℝ) 1) :=
      (TauCeti.Probability.integrable_rpow_chiMeasure_iff hn_pos zero_lt_one p).mpr (by linarith)
    rw [← hmap] at hint_chi
    exact (integrable_map_measure hint_chi.aestronglyMeasurable measurable_norm.aemeasurable).mp
      hint_chi
  have hint_r : Integrable (fun r : ℝ ↦ r ^ (-p)) (TauCeti.Probability.chiMeasure d 1) :=
    (TauCeti.Probability.integrable_rpow_chiMeasure_iff hd_pos zero_lt_one (-p)).mpr
      (by dsimp [d]; linarith)
  have hint_prod : Integrable (fun q : E × ℝ ↦ ‖q.1‖ ^ p * q.2 ^ (-p))
      ((stdGaussian E).prod (TauCeti.Probability.chiMeasure d 1)) :=
    hint_z.mul_prod hint_r
  rw [cauchyMeasure_eq_map_stdGaussian_div_chi hn hα,
    integral_map hmeas_div.aemeasurable (measurable_norm.pow_const p).aestronglyMeasurable]
  have hae_eq : (fun q : E × ℝ ↦ ‖q.2⁻¹ • q.1‖ ^ p) =ᵐ[(stdGaussian E).prod
      (TauCeti.Probability.chiMeasure d 1)]
      fun q : E × ℝ ↦ ‖q.1‖ ^ p * q.2 ^ (-p) := by
    filter_upwards [hae_pos] with q hq
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr hq).le, mul_comm,
      mul_rpow (norm_nonneg q.1) (inv_pos.mpr hq).le, inv_rpow hq.le, rpow_neg hq.le]
  rw [integral_congr_ae hae_eq, integral_prod _ hint_prod]
  simp_rw [integral_const_mul]
  rw [integral_mul_const]
  have hz_val : ∫ z : E, ‖z‖ ^ p ∂stdGaussian E =
      2 ^ (p / 2) * Real.Gamma (((n : ℝ) + p) / 2) / Real.Gamma ((n : ℝ) / 2) := by
    have hmap := TauCeti.Probability.stdGaussian_map_norm E
    rw [hdim] at hmap
    have h1 := integral_map (μ := stdGaussian E) measurable_norm.aemeasurable
      (measurable_id.pow_const p).aestronglyMeasurable
    simp only [id_eq] at h1
    rw [hmap, TauCeti.Probability.integral_rpow_chiMeasure hn_pos zero_lt_one (by linarith),
      one_rpow, one_mul] at h1
    exact h1.symm
  have hr_val : ∫ r : ℝ, r ^ (-p) ∂(TauCeti.Probability.chiMeasure d 1) =
      2 ^ (-p / 2) * Real.Gamma (α - ((n : ℝ) + p) / 2) / Real.Gamma (α - (n : ℝ) / 2) := by
    rw [TauCeti.Probability.integral_rpow_chiMeasure hd_pos zero_lt_one (by dsimp [d]; linarith)]
    have h1 : (d + -p) / 2 = α - ((n : ℝ) + p) / 2 := by dsimp [d]; ring
    have h2 : d / 2 = α - (n : ℝ) / 2 := by dsimp [d]; ring
    rw [h1, h2]
    simp
  rw [hz_val, hr_val]
  have h2_cancel : (2 : ℝ) ^ (p / 2) * (2 : ℝ) ^ (-p / 2) = 1 := by
    rw [← rpow_add two_pos]
    have : p / 2 + -p / 2 = 0 := by ring
    rw [this, rpow_zero]
  have hgamma_n : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hgamma_sub : Real.Gamma (α - (n : ℝ) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (sub_pos.mpr hα)).ne'
  calc (2 ^ (p / 2) * Real.Gamma (((n : ℝ) + p) / 2) / Real.Gamma ((n : ℝ) / 2)) *
        (2 ^ (-p / 2) * Real.Gamma (α - ((n : ℝ) + p) / 2) / Real.Gamma (α - (n : ℝ) / 2))
      = (2 ^ (p / 2) * 2 ^ (-p / 2)) *
          ((Real.Gamma (α - ((n : ℝ) + p) / 2) * Real.Gamma (((n : ℝ) + p) / 2)) /
            (Real.Gamma (α - (n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2))) := by
        field_simp [hgamma_n, hgamma_sub]
    _ = (Real.Gamma (α - ((n : ℝ) + p) / 2) * Real.Gamma (((n : ℝ) + p) / 2)) /
          (Real.Gamma (α - (n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2)) := by
        rw [h2_cancel, one_mul]

/-- **Section 6**: For `n ≥ 1` and `α > (n + 2) / 2`,
`∫_{ℝⁿ} ‖x‖² d𝔪_{n,α}(x) = n / (2α - n - 2)`. -/
theorem cauchyMeasure_integral_norm_sq {n : ℕ} (hn : 1 ≤ n)
    {α : ℝ} (hα : ((n : ℝ) + 2) / 2 < α) :
    ∫ x : EuclideanSpace ℝ (Fin n), ‖x‖ ^ 2 ∂(cauchyMeasure n α) =
      (n : ℝ) / (2 * α - (n : ℝ) - 2) := by
  have hα' : (n : ℝ) / 2 < α := by linarith
  have h := cauchyMeasure_integral_norm_rpow hn hα' (p := 2) zero_le_two (by linarith)
  simp only [rpow_two] at h
  rw [h]
  have hadd : ((n : ℝ) + 2) / 2 = (n : ℝ) / 2 + 1 := by ring
  have hsub : α - (n : ℝ) / 2 = (α - ((n : ℝ) / 2 + 1)) + 1 := by ring
  rw [hadd, hsub]
  rw [Real.Gamma_add_one (by linarith : α - ((n : ℝ) / 2 + 1) ≠ 0),
    Real.Gamma_add_one (by positivity : (n : ℝ) / 2 ≠ 0)]
  have hg1 : Real.Gamma (α - ((n : ℝ) / 2 + 1)) ≠ 0 :=
    (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hg2 : Real.Gamma ((n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
  have hnum : Real.Gamma (α - ((n : ℝ) / 2 + 1)) * (((n : ℝ) / 2) * Real.Gamma ((n : ℝ) / 2)) =
      (Real.Gamma (α - ((n : ℝ) / 2 + 1)) * Real.Gamma ((n : ℝ) / 2)) * ((n : ℝ) / 2) := by ring
  have hden : ((α - ((n : ℝ) / 2 + 1)) * Real.Gamma (α - ((n : ℝ) / 2 + 1))) *
      Real.Gamma ((n : ℝ) / 2) =
      (Real.Gamma (α - ((n : ℝ) / 2 + 1)) * Real.Gamma ((n : ℝ) / 2)) *
        (α - ((n : ℝ) / 2 + 1)) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ (mul_ne_zero hg1 hg2)]
  field_simp
  ring

/-- **Section 6 (`Gaussian limit`)**: Pointwise convergence of the rescaled Cauchy density
`(2α)^{-n/2} w_{n,α}(x / √(2α)) → (2π)^{-n/2} exp(-‖x‖² / 2)` as `α → ∞`. -/
theorem rescaledCauchyDensity_tendsto (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    Tendsto (fun α : ℝ ↦ (2 * α) ^ (-(n : ℝ) / 2) * cauchyDensity n α ((Real.sqrt (2 * α))⁻¹ • x))
      atTop (𝓝 ((2 * Real.pi) ^ (-(n : ℝ) / 2) * Real.exp (-‖x‖ ^ 2 / 2))) := by
  let c : ℝ := ‖x‖ ^ 2 / 2
  have hbase : Tendsto (fun α : ℝ ↦ (1 + c / α) ^ (-α)) atTop (𝓝 (Real.exp (-c))) := by
    have hlog_lim : Tendsto (fun α : ℝ ↦ -α * Real.log (1 + c / α)) atTop (𝓝 (-c)) := by
      by_cases hc : c = 0
      · simp [hc]
      · have hslope := HasDerivAt.tendsto_slope_zero (Real.hasDerivAt_log one_ne_zero)
        rw [inv_one] at hslope
        have harg : Tendsto (fun α : ℝ ↦ c * α⁻¹) atTop (𝓝[≠] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨by simpa using (tendsto_const_nhds (x := c)).mul tendsto_inv_atTop_zero, ?_⟩
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
          exact mul_ne_zero hc (inv_ne_zero hα.ne')
        have hcomp := (hslope.comp harg).const_mul (-c)
        rw [mul_one] at hcomp
        refine hcomp.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
        dsimp only [Function.comp_apply]
        rw [Real.log_one, sub_zero, smul_eq_mul]
        field_simp [hc, hα.ne']
    have hexp := (Real.continuous_exp.tendsto (-c)).comp hlog_lim
    refine hexp.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
    dsimp only [Function.comp_apply]
    have hpos : 0 < 1 + c / α := by
      have hc_nn : 0 ≤ c := by dsimp [c]; positivity
      positivity
    rw [Real.rpow_def_of_pos hpos]
    congr 1
    ring
  let s : ℝ := (n : ℝ) / 2
  have hgamma : Tendsto (fun α : ℝ ↦
      α ^ (-s) * (Real.Gamma α / Real.Gamma (α - s))) atTop (𝓝 1) := by
    have hlog1 : Tendsto (fun α : ℝ ↦ α * Real.log (1 - s / α) + s) atTop (𝓝 0) := by
      by_cases hs : s = 0
      · simp [hs]
      · have hslope := HasDerivAt.tendsto_slope_zero (Real.hasDerivAt_log one_ne_zero)
        rw [inv_one] at hslope
        have harg : Tendsto (fun α : ℝ ↦ -s * α⁻¹) atTop (𝓝[≠] 0) := by
          rw [tendsto_nhdsWithin_iff]
          refine ⟨by simpa using (tendsto_const_nhds (x := -s)).mul tendsto_inv_atTop_zero, ?_⟩
          filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
          exact mul_ne_zero (neg_ne_zero.mpr hs) (inv_ne_zero hα.ne')
        have hcomp := ((hslope.comp harg).const_mul (-s)).add_const s
        have hlim0 : -s * 1 + s = 0 := by ring
        rw [hlim0] at hcomp
        refine hcomp.congr' ?_
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with α hα
        dsimp only [Function.comp_apply]
        rw [Real.log_one, sub_zero, smul_eq_mul]
        have h1m : 1 + -s * α⁻¹ = 1 - s * α⁻¹ := by ring
        rw [h1m]
        field_simp [hs, hα.ne']
    have hlog2 : Tendsto (fun α : ℝ ↦ (s + 1 / 2) * Real.log (1 - s / α)) atTop (𝓝 0) := by
      have harg : Tendsto (fun α : ℝ ↦ 1 - s / α) atTop (𝓝 1) := by
        simpa [div_eq_mul_inv] using
          (tendsto_const_nhds (x := (1 : ℝ))).sub
            ((tendsto_const_nhds (x := s)).mul tendsto_inv_atTop_zero)
      have hcomp := ((Real.continuousAt_log one_ne_zero).tendsto.comp harg).const_mul (s + 1 / 2)
      simpa [Real.log_one] using hcomp
    have hmu1 : Tendsto Real.binetMu atTop (𝓝 0) := by
      refine squeeze_zero'
        (eventually_gt_atTop (0 : ℝ) |>.mono fun α hα ↦ (Real.binetMu_pos hα).le)
        (eventually_gt_atTop (0 : ℝ) |>.mono fun α hα ↦ (Real.binetMu_lt_inv_twelve_mul hα).le)
        ?_
      simpa [one_div, mul_inv, mul_comm] using
        (tendsto_const_nhds (x := (1 / 12 : ℝ))).mul tendsto_inv_atTop_zero
    have hmu2 : Tendsto (fun α : ℝ ↦ Real.binetMu (α - s)) atTop (𝓝 0) :=
      hmu1.comp (tendsto_id.atTop_add tendsto_const_nhds)
    have hlog_tot : Tendsto (fun α : ℝ ↦
        Real.log (α ^ (-s) * (Real.Gamma α / Real.Gamma (α - s)))) atTop (𝓝 0) := by
      have hcomb := ((hlog1.neg.add hlog2).add (hmu1.sub hmu2))
      simp only [neg_zero, add_zero, sub_self] at hcomb
      refine hcomb.congr' ?_
      filter_upwards [eventually_gt_atTop s] with α hα
      have hα_pos : 0 < α := lt_of_le_of_lt (by dsimp [s]; positivity) hα
      have hsub_pos : 0 < α - s := sub_pos.mpr hα
      rw [Real.log_mul (rpow_pos_of_pos hα_pos _).ne'
        (div_pos (Real.Gamma_pos_of_pos hα_pos) (Real.Gamma_pos_of_pos hsub_pos)).ne',
        Real.log_rpow hα_pos,
        Real.log_div (Real.Gamma_pos_of_pos hα_pos).ne' (Real.Gamma_pos_of_pos hsub_pos).ne',
        Real.log_Gamma_eq_binetMu hα_pos, Real.log_Gamma_eq_binetMu hsub_pos]
      have h1m : 1 - s / α = (α - s) / α := by field_simp [hα_pos.ne']
      rw [h1m, Real.log_div hsub_pos.ne' hα_pos.ne']
      ring
    have hexp := (Real.continuous_exp.tendsto 0).comp hlog_tot
    rw [Real.exp_zero] at hexp
    refine hexp.congr' ?_
    filter_upwards [eventually_gt_atTop s] with α hα
    have hα_pos : 0 < α := lt_of_le_of_lt (by dsimp [s]; positivity) hα
    have hsub_pos : 0 < α - s := sub_pos.mpr hα
    dsimp only [Function.comp_apply]
    exact Real.exp_log (mul_pos (rpow_pos_of_pos hα_pos _)
      (div_pos (Real.Gamma_pos_of_pos hα_pos) (Real.Gamma_pos_of_pos hsub_pos)))
  have htot := (tendsto_const_nhds (x := (2 * Real.pi) ^ (-(n : ℝ) / 2))).mul (hgamma.mul hbase)
  rw [one_mul] at htot
  have hneg_half : -‖x‖ ^ 2 / 2 = -c := by dsimp [c]; ring
  rw [hneg_half]
  refine htot.congr' ?_
  filter_upwards [eventually_gt_atTop ((n : ℝ) / 2)] with α hα
  have hα_pos : 0 < α := lt_of_le_of_lt (by positivity) hα
  have h2α_pos : 0 < 2 * α := by positivity
  dsimp [cauchyDensity, cauchyNormalizingConst, c, s]
  rw [norm_smul, Real.norm_of_nonneg (inv_pos.mpr (Real.sqrt_pos.mpr h2α_pos)).le,
    mul_pow, inv_pow, Real.sq_sqrt h2α_pos.le]
  have harg : 1 + (2 * α)⁻¹ * ‖x‖ ^ 2 = 1 + ‖x‖ ^ 2 / 2 / α := by
    field_simp [hα_pos.ne']
  rw [harg]
  have h2pi : (2 * Real.pi) ^ (-(n : ℝ) / 2) =
      (2 : ℝ) ^ (-(n : ℝ) / 2) * Real.pi ^ (-(n : ℝ) / 2) :=
    mul_rpow two_pos.le Real.pi_pos.le
  have h2α : (2 * α) ^ (-(n : ℝ) / 2) =
      (2 : ℝ) ^ (-(n : ℝ) / 2) * α ^ (-((n : ℝ) / 2)) := by
    rw [mul_rpow two_pos.le hα_pos.le]
    congr 2; ring
  have hpi_neg : Real.pi ^ (-(n : ℝ) / 2) = (Real.pi ^ ((n : ℝ) / 2))⁻¹ := by
    rw [← rpow_neg Real.pi_pos.le]
    congr 1; ring
  rw [h2pi, h2α, hpi_neg]
  have hpi_ne : Real.pi ^ ((n : ℝ) / 2) ≠ 0 := (rpow_pos_of_pos Real.pi_pos _).ne'
  have hg1 : Real.Gamma (α - (n : ℝ) / 2) ≠ 0 := (Real.Gamma_pos_of_pos (sub_pos.mpr hα)).ne'
  have hg2 : Real.Gamma α ≠ 0 := (Real.Gamma_pos_of_pos hα_pos).ne'
  field_simp [hpi_ne, hg1, hg2]

end Papers.arxiv_2311_03506
