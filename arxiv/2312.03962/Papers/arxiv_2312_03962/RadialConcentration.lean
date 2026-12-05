module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter H. Baxendale, "Lyapunov exponents and
   shear-induced chaos for a Hopf bifurcation with additive noise", arXiv:2312.03962,
   https://arxiv.org/abs/2312.03962, DOI: https://doi.org/10.1007/s00440-024-01301-4. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2312_03962.RadialBounds

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import TauCeti.MeasureTheory.Integral.Bochner.CauchySchwarz

/-!
# Radial Scaling, Stochastic Monotonicity, and Small-Noise Concentration

This module develops parameter rescaling, stochastic monotonicity in `(μ, a)`, Cauchy–Schwarz
moment interpolation and compact-interval tightness, uniform small-noise radial moment bounds,
Gaussian domination of squared-radius functionals, `L¹` radial concentration around `r₀ = √(μ / a)`,
and exponential radial tail bounds outside `[s₁, s₂]` for the autonomous radial stationary
probability measure `Papers.«arxiv-2312.03962».radialMeasure` of Baxendale (`arXiv:2312.03962`).

## Main declarations

* `Papers.«arxiv-2312.03962».map_scale_radialMeasure` ,
  `Papers.«arxiv-2312.03962».map_div_const_radialMeasure` ,
  `Papers.«arxiv-2312.03962».integral_rpow_radialMeasure_sigma` : general two-parameter space-time
  rescaling
  `map (r ↦ B r) ν_{(μ, a, σ)} = ν_{(A μ, A a / B², √A B σ)}`, spatial division specialization
  `map (r ↦ r / B) ν_{(μ, a, σ)} = ν_{(μ, a B², σ / B)}`, and `B = σ` power-moment identity
  `σ^{-γ} ∫ r^γ dν_{(μ, a, σ)} = ∫ r^γ dν_{(μ, a σ², 1)}`.
* `Papers.«arxiv-2312.03962».integral_radialMeasure_mono_mu` ,
  `Papers.«arxiv-2312.03962».integral_radialMeasure_anti_a` ,
  `Papers.«arxiv-2312.03962».integral_rpow_radialMeasure_mono_mu` ,
  `Papers.«arxiv-2312.03962».integral_rpow_radialMeasure_anti_mu` ,
  `Papers.«arxiv-2312.03962».integral_rpow_radialMeasure_anti_a` ,
  `Papers.«arxiv-2312.03962».integral_rpow_radialMeasure_mono_a` :
  FKG stochastic monotonicity of `radialMeasure μ a σ` in `μ` (increasing) and in `a` (decreasing,
  including the `a₁ = 0, μ < 0` boundary), plus monotone/antitone corollaries for `r^γ` moments.
* `Papers.«arxiv-2312.03962».integral_two_thirds_radialMeasure_le_sqrt_mul`,
  `Papers.«arxiv-2312.03962».setIntegral_compl_Icc_two_thirds_radialMeasure_le` : Cauchy–Schwarz
  moment
  interpolation `∫ r^{2/3} dν ≤ √(∫ r^{-2/3} dν) √(∫ r² dν)` and uniform tail tightness
  `∫_{r ∉ [κ₁, κ₂]} r^{2/3} dν ≤ κ₁^{2/3} + κ₂^{-4/3} ∫ r² dν`.
* `Papers.«arxiv-2312.03962».integral_sq_radialMeasure_le`,
  `Papers.«arxiv-2312.03962».exists_integral_rpow_neg_two_thirds_radialMeasure_le`,
  `Papers.«arxiv-2312.03962».integral_rpow_two_thirds_radialMeasure_ge` : uniform small-noise upper
  bounds on
  `∫ r² dν` and `∫ r^{-2/3} dν` and uniform positive lower bound
  `(1/2) (μ / a)^{1/3} ≤ ∫ r^{2/3} dν` for `0 < μ, 0 < a`.
* `Papers.«arxiv-2312.03962».lintegral_comp_sq_radialMeasure_le` ,
  `Papers.«arxiv-2312.03962».integral_comp_sq_radialMeasure_le` ,
  `Papers.«arxiv-2312.03962».integral_sq_sub_radialMeasure_le` ,
  `Papers.«arxiv-2312.03962».integral_exp_sq_sub_radialMeasure_le` :
  Gaussian domination `∫ f(r²) dν_{(μ, a, σ)} ≤ 2 ∫ f d𝒩(μ / a, σ² / a)` for `0 ≤ μ`, centered
  moment bound `∫ (r² - μ / a)² dν ≤ 2 σ² / a`, and sub-Gaussian exponential moment bound
  `∫ exp(γ (r² - μ / a)²) dν ≤ 2 / √(1 - 2 γ σ² / a)` for `γ < a / (2 σ²)`.
* `Papers.«arxiv-2312.03962».integral_abs_sq_sub_radialMeasure_le`,
  `Papers.«arxiv-2312.03962».integral_abs_rpow_two_thirds_sub_radialMeasure_le`,
  `Papers.«arxiv-2312.03962».exists_setIntegral_one_add_sq_radialMeasure_le` : `L¹` concentration
  of `r²` and
  `r^{2/3}` around `μ / a` and `(μ / a)^{1/3}` at rates `√(2 σ² / a)` and `(2 σ² / a)^{1/6}`, and
  exponential decay `∫_{r ∉ [s₁, s₂]} (1 + r²) dν ≤ c₃ exp(-c₄ / σ²)` for
  `0 < s₁ < √(μ / a) < s₂`.

## Source correspondence

* Proposition `\ref{prop scale}` radial marginal rescaling and Section 6 (`\label{sec proof unif}`)
  `ν_{(μ, a σ², 1)}` rescaling ↔ `Papers.«arxiv-2312.03962».map_scale_radialMeasure`,
  `Papers.«arxiv-2312.03962».map_div_const_radialMeasure` ,
  `Papers.«arxiv-2312.03962».integral_rpow_radialMeasure_sigma` .
* Section 6 (`\label{sec proof unif}`), proof of Theorem `\ref{thm binf unif}` and Corollary
  `\ref{cor binf unif}` (Cauchy–Schwarz, `[κ₁, κ₂]ᶜ` tightness, stochastic monotonicity in `μ` and
  in `a` down to `a = 0` when `μ < 0`) ↔
  `Papers.«arxiv-2312.03962».integral_radialMeasure_mono_mu` ,
  `Papers.«arxiv-2312.03962».integral_radialMeasure_anti_a` ,
  `Papers.«arxiv-2312.03962».integral_two_thirds_radialMeasure_le_sqrt_mul`,
  `Papers.«arxiv-2312.03962».setIntegral_compl_Icc_two_thirds_radialMeasure_le`.
* Lemma `\ref{lem nu bounds}` ↔ `Papers.«arxiv-2312.03962».integral_sq_radialMeasure_le`,
  `Papers.«arxiv-2312.03962».exists_integral_rpow_neg_two_thirds_radialMeasure_le`,
  `Papers.«arxiv-2312.03962».integral_rpow_two_thirds_radialMeasure_ge`.
* Lemma `\ref{lem nu bounds2}`, equations `\eqref{normal}`, `\eqref{moment}`, `\eqref{exp moment}` ↔
  `Papers.«arxiv-2312.03962».lintegral_comp_sq_radialMeasure_le` ,
  `Papers.«arxiv-2312.03962».integral_comp_sq_radialMeasure_le` ,
  `Papers.«arxiv-2312.03962».integral_sq_sub_radialMeasure_le` ,
  `Papers.«arxiv-2312.03962».integral_exp_sq_sub_radialMeasure_le` .
* Section 7 (`\label{sec CE proof}`), equations `\eqref{r2 est}` and `\eqref{r23 est}` ↔
  `Papers.«arxiv-2312.03962».integral_abs_sq_sub_radialMeasure_le`,
  `Papers.«arxiv-2312.03962».integral_abs_rpow_two_thirds_sub_radialMeasure_le`.
* Section 8 (`\label{sec sigma0 proof}`), equation `\eqref{nu r ineq}` in the proof of Lemma
  `\ref{lem nu U}` ↔ `Papers.«arxiv-2312.03962».exists_setIntegral_one_add_sq_radialMeasure_le`.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal NNReal

namespace Papers.arxiv_2312_03962

/-! ### Part 1: Space-time rescaling of `radialMeasure` -/

private lemma lintegral_comp_sq_Ioi (g : ℝ → ℝ≥0∞) :
    (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (2 * r) * g (r ^ 2)) =
      ∫⁻ s in Set.Ioi (0 : ℝ), g s := by
  have himg : (fun r : ℝ ↦ r ^ 2) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext s; simp only [Set.mem_image, Set.mem_Ioi]; refine ⟨?_, fun hs ↦ ?_⟩
    · rintro ⟨r, hr, rfl⟩; exact sq_pos_of_pos hr
    · exact ⟨Real.sqrt s, Real.sqrt_pos.mpr hs, Real.sq_sqrt hs.le⟩
  have hmono : MonotoneOn (fun r : ℝ ↦ r ^ 2) (Set.Ioi 0) :=
    fun r₁ hr₁ r₂ _ hle ↦ pow_le_pow_left₀ hr₁.le hle 2
  have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ x ^ 2) (2 * r) (Set.Ioi 0) r := fun r _ ↦ by
    simpa using (hasDerivAt_pow 2 r).hasDerivWithinAt
  have hjac := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi
    hderiv hmono g
  rw [himg] at hjac
  exact hjac.symm

/-- Space-time rescaling of `radialMeasure`: pushing `radialMeasure μ a σ` forward along
`r ↦ B * r` (`0 < σ, 0 < A, 0 < B`) yields `radialMeasure (A * μ) (A * a / B ^ 2) (√A * B * σ)`. -/
theorem map_scale_radialMeasure (μ a : ℝ) {σ A B : ℝ} (hσ : 0 < σ) (hA : 0 < A) (hB : 0 < B) :
    Measure.map (fun r : Set.Ioi (0 : ℝ) ↦ (⟨B * r.1, mul_pos hB r.2⟩ : Set.Ioi (0 : ℝ)))
      (radialMeasure μ a σ) =
      radialMeasure (A * μ) (A * a / B ^ 2) (Real.sqrt A * B * σ) := by
  let scaleSub : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) := fun r ↦ ⟨B * r.1, mul_pos hB r.2⟩
  have hmeas_scale : Measurable scaleSub :=
    ((measurable_id.const_mul B).comp measurable_subtype_coe).subtype_mk
  have hunnorm : ∀ r : ℝ,
      radialUnnorm (A * μ) (A * a / B ^ 2) (Real.sqrt A * B * σ) (B * r) =
        B * radialUnnorm μ a σ r := fun r ↦ by
    by_cases hr : 0 < r
    · rw [radialUnnorm_of_pos _ _ _ (mul_pos hB hr), radialUnnorm_of_pos μ a σ hr]
      have hσ'_sq : (Real.sqrt A * B * σ) ^ 2 = A * B ^ 2 * σ ^ 2 := by
        rw [mul_pow, mul_pow, Real.sq_sqrt hA.le]
      rw [hσ'_sq]
      have hexp : (A * μ / (A * B ^ 2 * σ ^ 2)) * (B * r) ^ 2 -
          ((A * a / B ^ 2) / (2 * (A * B ^ 2 * σ ^ 2))) * (B * r) ^ 4 =
          (μ / σ ^ 2) * r ^ 2 - (a / (2 * σ ^ 2)) * r ^ 4 := by
        field_simp [hA.ne', hB.ne', hσ.ne']
      rw [hexp]; ring
    · rw [radialUnnorm_of_nonpos _ _ _ (mul_nonpos_of_nonneg_of_nonpos hB.le (not_lt.mp hr)),
        radialUnnorm_of_nonpos μ a σ (not_lt.mp hr), mul_zero]
  have himg : (fun r : ℝ ↦ B * r) '' Set.Ioi (0 : ℝ) = Set.Ioi (0 : ℝ) := by
    ext y; simp only [Set.mem_image, Set.mem_Ioi]; refine ⟨?_, fun hy ↦ ?_⟩
    · rintro ⟨r, hr, rfl⟩; exact mul_pos hB hr
    · exact ⟨y / B, div_pos hy hB, mul_div_cancel₀ y hB.ne'⟩
  have hderiv : ∀ r ∈ Set.Ioi (0 : ℝ),
      HasDerivWithinAt (fun x : ℝ ↦ B * x) B (Set.Ioi 0) r := fun r _ ↦ by
    simpa using ((hasDerivAt_id r).const_mul B).hasDerivWithinAt
  have hZ : radialNormConst (A * μ) (A * a / B ^ 2) (Real.sqrt A * B * σ) =
      B ^ 2 * radialNormConst μ a σ := by
    rw [radialNormConst_def, radialNormConst_def]
    have hjac := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hderiv
      (StrictMonoOn.injOn fun _ _ _ _ hlt ↦ mul_lt_mul_of_pos_left hlt hB)
      (radialUnnorm (A * μ) (A * a / B ^ 2) (Real.sqrt A * B * σ))
    rw [himg] at hjac
    rw [hjac]
    have hcongr : (∫ r in Set.Ioi (0 : ℝ),
          |B| • radialUnnorm (A * μ) (A * a / B ^ 2) (Real.sqrt A * B * σ) (B * r)) =
        ∫ r in Set.Ioi (0 : ℝ), B ^ 2 * radialUnnorm μ a σ r :=
      setIntegral_congr_fun measurableSet_Ioi fun r _ ↦ by
        rw [abs_of_pos hB, smul_eq_mul, hunnorm r]; ring
    rw [hcongr, integral_const_mul]
  have hdens : ∀ r : ℝ,
      radialDensity (A * μ) (A * a / B ^ 2) (Real.sqrt A * B * σ) (B * r) =
        B⁻¹ * radialDensity μ a σ r := fun r ↦ by
    rw [radialDensity_def, radialDensity_def, hunnorm r, hZ]; field_simp [hB.ne']
  ext S hS
  rw [Measure.map_apply hmeas_scale hS]
  let T : Set ℝ := Subtype.val '' S
  have hS_img : MeasurableSet T :=
    (MeasurableEmbedding.subtype_coe measurableSet_Ioi).measurableSet_image.mpr hS
  have hlhs : (radialMeasure μ a σ) (scaleSub ⁻¹' S) =
      ∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (radialDensity μ a σ r) *
        Set.indicator T 1 (B * r) := by
    rw [← lintegral_indicator_one (hS.preimage hmeas_scale)]
    have heq : ∀ r : Set.Ioi (0 : ℝ),
        Set.indicator (scaleSub ⁻¹' S) (1 : Set.Ioi (0 : ℝ) → ℝ≥0∞) r =
          Set.indicator T (1 : ℝ → ℝ≥0∞) (B * r.1) := fun r ↦ by
      by_cases hm : scaleSub r ∈ S
      · have hm' : r ∈ scaleSub ⁻¹' S := hm
        have hmT : B * r.1 ∈ T := ⟨scaleSub r, hm, rfl⟩
        rw [Set.indicator_of_mem hm', Set.indicator_of_mem hmT]; rfl
      · have hm' : r ∉ scaleSub ⁻¹' S := hm
        have hnm : B * r.1 ∉ T := by
          rintro ⟨y, hy, hy_eq⟩; exact hm (by convert hy; ext; exact hy_eq.symm)
        rw [Set.indicator_of_notMem hm', Set.indicator_of_notMem hnm]
    simp_rw [heq]
    exact lintegral_radialMeasure_eq μ a σ (fun r ↦ Set.indicator T 1 (B * r))
      ((measurable_one.indicator hS_img).comp (measurable_id.const_mul B))
  have hrhs : radialMeasure (A * μ) (A * a / B ^ 2) (Real.sqrt A * B * σ) S =
      ∫⁻ y in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (radialDensity (A * μ) (A * a / B ^ 2) (Real.sqrt A * B * σ) y) *
          Set.indicator T 1 y := by
    rw [← lintegral_indicator_one hS]
    have heq : ∀ y : Set.Ioi (0 : ℝ),
        Set.indicator S (1 : Set.Ioi (0 : ℝ) → ℝ≥0∞) y =
          Set.indicator T (1 : ℝ → ℝ≥0∞) y.1 := fun y ↦ by
      by_cases hm : y ∈ S
      · have hmT : y.1 ∈ T := ⟨y, hm, rfl⟩
        rw [Set.indicator_of_mem hm, Set.indicator_of_mem hmT]; rfl
      · have hnm : y.1 ∉ T := by
          rintro ⟨z, hz, hz_eq⟩; exact hm (Subtype.ext hz_eq.symm ▸ hz)
        rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hnm]
    simp_rw [heq]
    exact lintegral_radialMeasure_eq (A * μ) (A * a / B ^ 2) (Real.sqrt A * B * σ)
      (Set.indicator T 1) (measurable_one.indicator hS_img)
  rw [hlhs, hrhs]
  have hmono : MonotoneOn (fun r : ℝ ↦ B * r) (Set.Ioi 0) :=
    fun _ _ _ _ hle ↦ mul_le_mul_of_nonneg_left hle hB.le
  have hchg := lintegral_image_eq_lintegral_deriv_mul_of_monotoneOn measurableSet_Ioi hderiv hmono
    (fun y ↦ ENNReal.ofReal (radialDensity (A * μ) (A * a / B ^ 2) (Real.sqrt A * B * σ) y) *
      Set.indicator T 1 y)
  rw [himg] at hchg; rw [hchg]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r _ ↦ ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul hB.le, hdens r, mul_inv_cancel_left₀ hB.ne']

/-- Spatial division rescaling: pushing `radialMeasure μ a σ` forward under `r ↦ r / B` (`0 < σ`,
`0 < B`) yields `radialMeasure μ (a * B ^ 2) (σ / B)`. -/
theorem map_div_const_radialMeasure (μ a : ℝ) {σ B : ℝ} (hσ : 0 < σ) (hB : 0 < B) :
    Measure.map (fun r : Set.Ioi (0 : ℝ) ↦ (⟨r.1 / B, div_pos r.2 hB⟩ : Set.Ioi (0 : ℝ)))
      (radialMeasure μ a σ) = radialMeasure μ (a * B ^ 2) (σ / B) := by
  have hscale := map_scale_radialMeasure μ a hσ zero_lt_one (inv_pos.mpr hB)
  have hfun : (fun r : Set.Ioi (0 : ℝ) ↦ (⟨r.1 / B, div_pos r.2 hB⟩ : Set.Ioi (0 : ℝ))) =
      fun r : Set.Ioi (0 : ℝ) ↦ ⟨B⁻¹ * r.1, mul_pos (inv_pos.mpr hB) r.2⟩ := by
    ext r; simp [div_eq_inv_mul]
  rw [hfun, hscale]
  congr 1
  · ring
  · field_simp [hB.ne']
  · rw [Real.sqrt_one, one_mul, inv_mul_eq_div]

/-- Power-moment rescaling identity with `B = σ`:
`σ^{-γ} ∫ r^γ dν_{(μ, a, σ)} = ∫ r^γ dν_{(μ, a σ², 1)}` for `0 < σ` and all `γ : ℝ`. -/
theorem integral_rpow_radialMeasure_sigma (μ a : ℝ) {σ : ℝ} (γ : ℝ) (hσ : 0 < σ) :
    σ ^ (-γ) * (∫ r : Set.Ioi (0 : ℝ), r.1 ^ γ ∂(radialMeasure μ a σ)) =
      ∫ r : Set.Ioi (0 : ℝ), r.1 ^ γ ∂(radialMeasure μ (a * σ ^ 2) 1) := by
  have hmap := map_div_const_radialMeasure μ a hσ hσ
  rw [div_self hσ.ne'] at hmap
  rw [← hmap]
  let φ : Set.Ioi (0 : ℝ) → Set.Ioi (0 : ℝ) := fun r ↦ ⟨r.1 / σ, div_pos r.2 hσ⟩
  have hφ_meas : Measurable φ := (measurable_subtype_coe.div_const σ).subtype_mk
  have hmeas_pow : AEStronglyMeasurable (fun s : Set.Ioi (0 : ℝ) ↦ s.1 ^ γ)
      (Measure.map φ (radialMeasure μ a σ)) :=
    (measurable_subtype_coe.pow_const γ).aestronglyMeasurable
  rw [integral_map hφ_meas.aemeasurable hmeas_pow, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
  dsimp only [φ]
  rw [Real.div_rpow r.2.le hσ.le, div_eq_mul_inv, ← Real.rpow_neg hσ.le]
  ring

/-! ### Part 2: Stochastic monotonicity of `radialMeasure` in `μ` and `a` -/

private lemma fkg_covariance_nonneg {ν : Measure (Set.Ioi (0 : ℝ))} [IsProbabilityMeasure ν]
    {f w : Set.Ioi (0 : ℝ) → ℝ} (hf_mono : Monotone f) (hw_mono : Monotone w)
    (hf_int : Integrable f ν) (hw_int : Integrable w ν)
    (hfw_int : Integrable (fun r ↦ f r * w r) ν) :
    (∫ r, f r ∂ν) * (∫ r, w r ∂ν) ≤ ∫ r, f r * w r ∂ν := by
  let P := ν.prod ν
  have hnonneg : ∀ p : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ),
      0 ≤ (f p.1 - f p.2) * (w p.1 - w p.2) := fun ⟨x, y⟩ ↦ by
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr (hf_mono hxy))
        (sub_nonpos.mpr (hw_mono hxy))
    · exact mul_nonneg (sub_nonneg.mpr (hf_mono hyx)) (sub_nonneg.mpr (hw_mono hyx))
  have h1 : Integrable (fun p : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) ↦ (f p.1 * w p.1) * (1 : ℝ)) P :=
    hfw_int.mul_prod (integrable_const 1)
  have h1' : Integrable (fun p : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) ↦ f p.1 * w p.1) P := by
    simpa only [mul_one] using h1
  have h2 : Integrable (fun p : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) ↦ f p.1 * w p.2) P :=
    hf_int.mul_prod hw_int
  have h3 : Integrable (fun p : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) ↦ f p.2 * w p.1) P :=
    (hw_int.mul_prod hf_int).congr (ae_of_all _ fun _ ↦ mul_comm _ _)
  have h4 : Integrable (fun p : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) ↦ (1 : ℝ) * (f p.2 * w p.2)) P :=
    (integrable_const 1).mul_prod hfw_int
  have h4' : Integrable (fun p : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) ↦ f p.2 * w p.2) P := by
    simpa only [one_mul] using h4
  have hpos : 0 ≤ ∫ p, (f p.1 - f p.2) * (w p.1 - w p.2) ∂P := integral_nonneg hnonneg
  have hexpand : (fun p : Set.Ioi (0 : ℝ) × Set.Ioi (0 : ℝ) ↦
      (f p.1 - f p.2) * (w p.1 - w p.2)) =
      fun p ↦ (f p.1 * w p.1 - f p.1 * w p.2) - (f p.2 * w p.1 - f p.2 * w p.2) := by
    ext p; ring
  rw [hexpand] at hpos
  have hsub_all :
      (∫ p, ((f p.1 * w p.1 - f p.1 * w p.2) - (f p.2 * w p.1 - f p.2 * w p.2)) ∂P) =
        (∫ p, (f p.1 * w p.1 - f p.1 * w p.2) ∂P) -
          ∫ p, (f p.2 * w p.1 - f p.2 * w p.2) ∂P := integral_sub (h1'.sub h2) (h3.sub h4')
  have hs12 : (∫ p, (f p.1 * w p.1 - f p.1 * w p.2) ∂P) =
      (∫ p, f p.1 * w p.1 ∂P) - ∫ p, f p.1 * w p.2 ∂P := integral_sub h1' h2
  have hs34 : (∫ p, (f p.2 * w p.1 - f p.2 * w p.2) ∂P) =
      (∫ p, f p.2 * w p.1 ∂P) - ∫ p, f p.2 * w p.2 ∂P := integral_sub h3 h4'
  rw [hsub_all, hs12, hs34] at hpos
  have hi1 : (∫ p, f p.1 * w p.1 ∂P) = ∫ r, f r * w r ∂ν := by
    have h := integral_prod_mul (μ := ν) (ν := ν) (f := fun r ↦ f r * w r) (g := fun _ ↦ (1 : ℝ))
    simpa [P] using h
  have hi4 : (∫ p, f p.2 * w p.2 ∂P) = ∫ r, f r * w r ∂ν := by
    have h := integral_prod_mul (μ := ν) (ν := ν) (f := fun _ ↦ (1 : ℝ)) (g := fun r ↦ f r * w r)
    simpa [P] using h
  have hi2 : (∫ p, f p.1 * w p.2 ∂P) = (∫ r, f r ∂ν) * (∫ r, w r ∂ν) := integral_prod_mul f w
  have hi3 : (∫ p, f p.2 * w p.1 ∂P) = (∫ r, f r ∂ν) * (∫ r, w r ∂ν) := by
    have hc : (∫ p, f p.2 * w p.1 ∂P) = ∫ p, w p.1 * f p.2 ∂P :=
      integral_congr_ae (ae_of_all _ fun _ ↦ mul_comm _ _)
    rw [hc, integral_prod_mul w f, mul_comm]
  linarith

/-- Stochastic monotonicity of `radialMeasure μ a σ` in `μ`: if `μ₁ ≤ μ₂` (`0 < a, 0 < σ`), `f` is
monotone on `(0, ∞)`, and `f` is integrable under `radialMeasure μ₂ a σ`, then
`∫ f dν_{(μ₁, a, σ)} ≤ ∫ f dν_{(μ₂, a, σ)}`. -/
theorem integral_radialMeasure_mono_mu {μ₁ μ₂ a σ : ℝ} (hμ : μ₁ ≤ μ₂) (ha : 0 < a) (hσ : 0 < σ)
    {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Set.Ioi 0))
    (hf₂ : Integrable (fun r : Set.Ioi (0 : ℝ) ↦ f r.1) (radialMeasure μ₂ a σ)) :
    (∫ r : Set.Ioi (0 : ℝ), f r.1 ∂(radialMeasure μ₁ a σ)) ≤
      ∫ r : Set.Ioi (0 : ℝ), f r.1 ∂(radialMeasure μ₂ a σ) := by
  let _ : IsProbabilityMeasure (radialMeasure μ₂ a σ) := isProbabilityMeasure_radialMeasure μ₂ ha hσ
  let w : Set.Ioi (0 : ℝ) → ℝ := fun r ↦ Real.exp (((μ₁ - μ₂) / σ ^ 2) * r.1 ^ 2)
  have hw_anti : Monotone (fun r : Set.Ioi (0 : ℝ) ↦ -w r) := fun r₁ r₂ hle ↦
    neg_le_neg (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ r₁.2.le hle 2)
        (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hμ) (sq_nonneg σ))))
  have hw_bdd : ∀ r : Set.Ioi (0 : ℝ), ‖w r‖ ≤ 1 := fun r ↦ by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hμ) (sq_nonneg σ)) (sq_nonneg r.1))
  have hw_meas : Continuous w := by dsimp only [w]; fun_prop
  have hw_int : Integrable w (radialMeasure μ₂ a σ) :=
    (integrable_const (1 : ℝ)).mono' hw_meas.aestronglyMeasurable (ae_of_all _ hw_bdd)
  have hfw_int : Integrable (fun r : Set.Ioi (0 : ℝ) ↦ f r.1 * (-w r)) (radialMeasure μ₂ a σ) := by
    refine hf₂.norm.mono' (hf₂.aestronglyMeasurable.mul hw_meas.neg.aestronglyMeasurable)
      (ae_of_all _ fun r ↦ ?_)
    rw [norm_mul, norm_neg]; exact mul_le_of_le_one_right (norm_nonneg (f r.1)) (hw_bdd r)
  have hfkg := fkg_covariance_nonneg (fun r₁ r₂ hle ↦ hf_mono r₁.2 r₂.2 hle)
    hw_anti hf₂ hw_int.neg hfw_int
  have hratio_w : (∫ r, w r ∂(radialMeasure μ₂ a σ)) =
      radialNormConst μ₁ a σ / radialNormConst μ₂ a σ := by
    rw [integral_radialMeasure_eq μ₂ a σ (fun r ↦ Real.exp (((μ₁ - μ₂) / σ ^ 2) * r ^ 2)),
      radialNormConst_def, ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [radialDensity_def, radialUnnorm_of_pos μ₂ a σ hr, radialUnnorm_of_pos μ₁ a σ hr]
    have hexp : ((μ₁ - μ₂) / σ ^ 2) * r ^ 2 +
        ((μ₂ / σ ^ 2) * r ^ 2 - (a / (2 * σ ^ 2)) * r ^ 4) =
        (μ₁ / σ ^ 2) * r ^ 2 - (a / (2 * σ ^ 2)) * r ^ 4 := by field_simp [hσ.ne']; ring
    rw [← hexp, Real.exp_add]; ring
  have hratio_fw : (∫ r, f r.1 * w r ∂(radialMeasure μ₂ a σ)) =
      (radialNormConst μ₁ a σ / radialNormConst μ₂ a σ) *
        ∫ r, f r.1 ∂(radialMeasure μ₁ a σ) := by
    rw [integral_radialMeasure_eq μ₂ a σ (fun r ↦ f r * Real.exp (((μ₁ - μ₂) / σ ^ 2) * r ^ 2)),
      integral_radialMeasure_eq μ₁ a σ f, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [radialDensity_def, radialDensity_def, radialUnnorm_of_pos μ₂ a σ hr,
      radialUnnorm_of_pos μ₁ a σ hr]
    have hexp : ((μ₁ - μ₂) / σ ^ 2) * r ^ 2 +
        ((μ₂ / σ ^ 2) * r ^ 2 - (a / (2 * σ ^ 2)) * r ^ 4) =
        (μ₁ / σ ^ 2) * r ^ 2 - (a / (2 * σ ^ 2)) * r ^ 4 := by field_simp [hσ.ne']; ring
    rw [← hexp, Real.exp_add]
    field_simp [(radialNormConst_pos μ₁ ha hσ).ne', (radialNormConst_pos μ₂ ha hσ).ne']
  have hneg_eq : (∫ r : Set.Ioi (0 : ℝ), f r.1 * (-w r) ∂(radialMeasure μ₂ a σ)) =
      -(∫ r : Set.Ioi (0 : ℝ), f r.1 * w r ∂(radialMeasure μ₂ a σ)) := by
    simp_rw [mul_neg]; exact integral_neg _
  rw [integral_neg, hneg_eq, mul_neg, neg_le_neg_iff, hratio_w, hratio_fw] at hfkg
  have hpos_rat : 0 < radialNormConst μ₁ a σ / radialNormConst μ₂ a σ :=
    div_pos (radialNormConst_pos μ₁ ha hσ) (radialNormConst_pos μ₂ ha hσ)
  nlinarith

/-- Stochastic antitonicity of `radialMeasure μ a σ` in `a`: if `a₁ ≤ a₂` (`0 < σ`,
`0 < aᵢ ∨ aᵢ = 0 ∧ μ < 0`), `f` is monotone on `(0, ∞)`, and `f` is integrable under
`radialMeasure μ a₁ σ`, then `∫ f dν_{(μ, a₂, σ)} ≤ ∫ f dν_{(μ, a₁, σ)}`. -/
theorem integral_radialMeasure_anti_a {μ a₁ a₂ σ : ℝ} (ha : a₁ ≤ a₂) (hσ : 0 < σ)
    (ha₁ : 0 < a₁ ∨ a₁ = 0 ∧ μ < 0) (ha₂ : 0 < a₂ ∨ a₂ = 0 ∧ μ < 0)
    {f : ℝ → ℝ} (hf_mono : MonotoneOn f (Set.Ioi 0))
    (hf₁ : Integrable (fun r : Set.Ioi (0 : ℝ) ↦ f r.1) (radialMeasure μ a₁ σ)) :
    (∫ r : Set.Ioi (0 : ℝ), f r.1 ∂(radialMeasure μ a₂ σ)) ≤
      ∫ r : Set.Ioi (0 : ℝ), f r.1 ∂(radialMeasure μ a₁ σ) := by
  let _ : IsProbabilityMeasure (radialMeasure μ a₁ σ) :=
    isProbabilityMeasure_radialMeasure_of_nonneg_a hσ ha₁
  let w : Set.Ioi (0 : ℝ) → ℝ := fun r ↦ Real.exp (-((a₂ - a₁) / (2 * σ ^ 2)) * r.1 ^ 4)
  have hw_anti : Monotone (fun r : Set.Ioi (0 : ℝ) ↦ -w r) := fun r₁ r₂ hle ↦
    neg_le_neg (Real.exp_le_exp.mpr
      (mul_le_mul_of_nonpos_left (pow_le_pow_left₀ r₁.2.le hle 4)
        (neg_nonpos.mpr (div_nonneg (sub_nonneg.mpr ha) (by positivity)))))
  have hw_bdd : ∀ r : Set.Ioi (0 : ℝ), ‖w r‖ ≤ 1 := fun r ↦ by
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]
    exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (div_nonneg (sub_nonneg.mpr ha) (by positivity))) (by positivity))
  have hw_meas : Continuous w := by dsimp only [w]; fun_prop
  have hw_int : Integrable w (radialMeasure μ a₁ σ) :=
    (integrable_const (1 : ℝ)).mono' hw_meas.aestronglyMeasurable (ae_of_all _ hw_bdd)
  have hfw_int : Integrable (fun r : Set.Ioi (0 : ℝ) ↦ f r.1 * (-w r)) (radialMeasure μ a₁ σ) := by
    refine hf₁.norm.mono' (hf₁.aestronglyMeasurable.mul hw_meas.neg.aestronglyMeasurable)
      (ae_of_all _ fun r ↦ ?_)
    rw [norm_mul, norm_neg]; exact mul_le_of_le_one_right (norm_nonneg (f r.1)) (hw_bdd r)
  have hfkg := fkg_covariance_nonneg (fun r₁ r₂ hle ↦ hf_mono r₁.2 r₂.2 hle)
    hw_anti hf₁ hw_int.neg hfw_int
  have hratio_w : (∫ r, w r ∂(radialMeasure μ a₁ σ)) =
      radialNormConst μ a₂ σ / radialNormConst μ a₁ σ := by
    rw [integral_radialMeasure_eq μ a₁ σ (fun r ↦ Real.exp (-((a₂ - a₁) / (2 * σ ^ 2)) * r ^ 4)),
      radialNormConst_def, ← integral_div]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [radialDensity_def, radialUnnorm_of_pos μ a₁ σ hr, radialUnnorm_of_pos μ a₂ σ hr]
    have hexp : -((a₂ - a₁) / (2 * σ ^ 2)) * r ^ 4 +
        ((μ / σ ^ 2) * r ^ 2 - (a₁ / (2 * σ ^ 2)) * r ^ 4) =
        (μ / σ ^ 2) * r ^ 2 - (a₂ / (2 * σ ^ 2)) * r ^ 4 := by field_simp [hσ.ne']; ring
    rw [← hexp, Real.exp_add]; ring
  have hratio_fw : (∫ r, f r.1 * w r ∂(radialMeasure μ a₁ σ)) =
      (radialNormConst μ a₂ σ / radialNormConst μ a₁ σ) *
        ∫ r, f r.1 ∂(radialMeasure μ a₂ σ) := by
    rw [integral_radialMeasure_eq μ a₁ σ
        (fun r ↦ f r * Real.exp (-((a₂ - a₁) / (2 * σ ^ 2)) * r ^ 4)),
      integral_radialMeasure_eq μ a₂ σ f, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    rw [radialDensity_def, radialDensity_def, radialUnnorm_of_pos μ a₁ σ hr,
      radialUnnorm_of_pos μ a₂ σ hr]
    have hexp : -((a₂ - a₁) / (2 * σ ^ 2)) * r ^ 4 +
        ((μ / σ ^ 2) * r ^ 2 - (a₁ / (2 * σ ^ 2)) * r ^ 4) =
        (μ / σ ^ 2) * r ^ 2 - (a₂ / (2 * σ ^ 2)) * r ^ 4 := by field_simp [hσ.ne']; ring
    rw [← hexp, Real.exp_add]
    field_simp [(radialNormConst_pos_of_nonneg_a hσ ha₁).ne',
      (radialNormConst_pos_of_nonneg_a hσ ha₂).ne']
  have hneg_eq : (∫ r : Set.Ioi (0 : ℝ), f r.1 * (-w r) ∂(radialMeasure μ a₁ σ)) =
      -(∫ r : Set.Ioi (0 : ℝ), f r.1 * w r ∂(radialMeasure μ a₁ σ)) := by
    simp_rw [mul_neg]; exact integral_neg _
  rw [integral_neg, hneg_eq, mul_neg, neg_le_neg_iff, hratio_w, hratio_fw] at hfkg
  have hpos_rat : 0 < radialNormConst μ a₂ σ / radialNormConst μ a₁ σ :=
    div_pos (radialNormConst_pos_of_nonneg_a hσ ha₂) (radialNormConst_pos_of_nonneg_a hσ ha₁)
  nlinarith

/-- Monotonicity of positive-exponent radial moments `∫ r^γ dν_{(μ, a, σ)}` (`0 ≤ γ`) in `μ`. -/
theorem integral_rpow_radialMeasure_mono_mu {μ₁ μ₂ a σ γ : ℝ} (hμ : μ₁ ≤ μ₂) (ha : 0 < a)
    (hσ : 0 < σ) (hγ : 0 ≤ γ) :
    (∫ r : Set.Ioi (0 : ℝ), r.1 ^ γ ∂(radialMeasure μ₁ a σ)) ≤
      ∫ r : Set.Ioi (0 : ℝ), r.1 ^ γ ∂(radialMeasure μ₂ a σ) :=
  integral_radialMeasure_mono_mu hμ ha hσ
    (fun _ hr₁ _ _ hr ↦ Real.rpow_le_rpow hr₁.le hr hγ)
    (integrable_rpow_radialMeasure μ₂ ha hσ (by linarith))

/-- Antitonicity of negative-exponent radial moments `∫ r^γ dν_{(μ, a, σ)}` (`-2 < γ ≤ 0`) in
`μ`. -/
theorem integral_rpow_radialMeasure_anti_mu {μ₁ μ₂ a σ γ : ℝ} (hμ : μ₁ ≤ μ₂) (ha : 0 < a)
    (hσ : 0 < σ) (hγ_gt : -2 < γ) (hγ_le : γ ≤ 0) :
    (∫ r : Set.Ioi (0 : ℝ), r.1 ^ γ ∂(radialMeasure μ₂ a σ)) ≤
      ∫ r : Set.Ioi (0 : ℝ), r.1 ^ γ ∂(radialMeasure μ₁ a σ) := by
  have hneg := integral_radialMeasure_mono_mu hμ ha hσ (f := fun r ↦ -(r ^ γ))
    (fun _ hr₁ _ _ hr ↦ neg_le_neg (Real.rpow_le_rpow_of_nonpos hr₁ hr hγ_le))
    (integrable_rpow_radialMeasure μ₂ ha hσ hγ_gt).neg
  rw [integral_neg, integral_neg] at hneg
  linarith

/-- Antitonicity of positive-exponent radial moments `∫ r^γ dν_{(μ, a, σ)}` (`0 ≤ γ`) in `a`
(including `a₁ = 0` when `μ < 0`). -/
theorem integral_rpow_radialMeasure_anti_a {μ a₁ a₂ σ γ : ℝ} (ha : a₁ ≤ a₂) (hσ : 0 < σ)
    (ha₁ : 0 < a₁ ∨ a₁ = 0 ∧ μ < 0) (ha₂ : 0 < a₂ ∨ a₂ = 0 ∧ μ < 0) (hγ : 0 ≤ γ) :
    (∫ r : Set.Ioi (0 : ℝ), r.1 ^ γ ∂(radialMeasure μ a₂ σ)) ≤
      ∫ r : Set.Ioi (0 : ℝ), r.1 ^ γ ∂(radialMeasure μ a₁ σ) :=
  integral_radialMeasure_anti_a ha hσ ha₁ ha₂
    (fun _ hr₁ _ _ hr ↦ Real.rpow_le_rpow hr₁.le hr hγ)
    (integrable_rpow_radialMeasure_of_nonneg_a hσ ha₁ (by linarith))

/-- Monotonicity of negative-exponent radial moments `∫ r^γ dν_{(μ, a, σ)}` (`-2 < γ ≤ 0`) in `a`
(including `a₁ = 0` when `μ < 0`). -/
theorem integral_rpow_radialMeasure_mono_a {μ a₁ a₂ σ γ : ℝ} (ha : a₁ ≤ a₂) (hσ : 0 < σ)
    (ha₁ : 0 < a₁ ∨ a₁ = 0 ∧ μ < 0) (ha₂ : 0 < a₂ ∨ a₂ = 0 ∧ μ < 0)
    (hγ_gt : -2 < γ) (hγ_le : γ ≤ 0) :
    (∫ r : Set.Ioi (0 : ℝ), r.1 ^ γ ∂(radialMeasure μ a₁ σ)) ≤
      ∫ r : Set.Ioi (0 : ℝ), r.1 ^ γ ∂(radialMeasure μ a₂ σ) := by
  have hneg := integral_radialMeasure_anti_a ha hσ ha₁ ha₂ (f := fun r ↦ -(r ^ γ))
    (fun _ hr₁ _ _ hr ↦ neg_le_neg (Real.rpow_le_rpow_of_nonpos hr₁ hr hγ_le))
    (integrable_rpow_radialMeasure_of_nonneg_a hσ ha₁ hγ_gt).neg
  rw [integral_neg, integral_neg] at hneg
  linarith

/-! ### Part 3: Cauchy–Schwarz moment interpolation and compact-interval tightness -/

/-- Cauchy–Schwarz moment interpolation: for `0 < σ` and `0 < a ∨ a = 0 ∧ μ < 0`,
`∫ r^{2/3} dν_{(μ, a, σ)} ≤ √(∫ r^{-2/3} dν_{(μ, a, σ)}) * √(∫ r² dν_{(μ, a, σ)})`. -/
theorem integral_two_thirds_radialMeasure_le_sqrt_mul {μ a σ : ℝ} (hσ : 0 < σ)
    (ha : 0 < a ∨ a = 0 ∧ μ < 0) :
    (∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure μ a σ)) ≤
      Real.sqrt (∫ r : Set.Ioi (0 : ℝ), r.1 ^ (-(2 : ℝ) / 3) ∂(radialMeasure μ a σ)) *
        Real.sqrt (∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂(radialMeasure μ a σ)) := by
  let ν := radialMeasure μ a σ
  let f : Set.Ioi (0 : ℝ) → ℝ := fun r ↦ r.1 ^ (-(1 : ℝ) / 3)
  let g : Set.Ioi (0 : ℝ) → ℝ := fun r ↦ r.1
  have hf2 : MemLp f 2 ν := by
    refine (memLp_two_iff_integrable_sq
      (measurable_subtype_coe.pow_const _).aestronglyMeasurable).mpr ?_
    refine (integrable_rpow_radialMeasure_of_nonneg_a (γ := -(2 : ℝ) / 3) hσ ha
      (by norm_num)).congr (ae_of_all _ fun r ↦ ?_)
    dsimp only [f]
    rw [← Real.rpow_two, ← Real.rpow_mul r.2.le]; norm_num
  have hg2 : MemLp g 2 ν :=
    (memLp_two_iff_integrable_sq measurable_subtype_coe.aestronglyMeasurable).mpr
      (integrable_sq_radialMeasure_of_nonneg_a hσ ha)
  have hfg_eq : (fun r : Set.Ioi (0 : ℝ) ↦ r.1 ^ ((2 : ℝ) / 3)) = fun r ↦ f r * g r := by
    ext r; dsimp only [f, g]
    rw [← Real.rpow_add_one r.2.ne']; norm_num
  have hf_sq : (∫ r, f r ^ 2 ∂ν) = ∫ r, r.1 ^ (-(2 : ℝ) / 3) ∂ν := by
    refine integral_congr_ae (ae_of_all _ fun r ↦ ?_)
    dsimp only [f]; rw [← Real.rpow_two, ← Real.rpow_mul r.2.le]; norm_num
  rw [hfg_eq, ← hf_sq, ← Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
  exact Real.le_sqrt_of_sq_le (TauCeti.sq_integral_mul_le_integral_sq_mul_integral_sq hf2 hg2)

/-- Uniform tail tightness of `r^{2/3}` off `[κ₁, κ₂] ⊂ (0, ∞)`:
`∫_{r ∉ [κ₁, κ₂]} r^{2/3} dν_{(μ, a, σ)} ≤ κ₁^{2/3} + κ₂^{-4/3} ∫ r² dν_{(μ, a, σ)}`. -/
theorem setIntegral_compl_Icc_two_thirds_radialMeasure_le {μ a σ κ₁ κ₂ : ℝ} (hσ : 0 < σ)
    (ha : 0 < a ∨ a = 0 ∧ μ < 0) (hκ₁ : 0 < κ₁) (hκ₂ : 0 < κ₂) :
    (∫ r : Set.Ioi (0 : ℝ) in {r | r.1 ∉ Set.Icc κ₁ κ₂}, r.1 ^ ((2 : ℝ) / 3)
      ∂(radialMeasure μ a σ)) ≤
      κ₁ ^ ((2 : ℝ) / 3) +
        κ₂ ^ (-(4 : ℝ) / 3) * ∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂(radialMeasure μ a σ) := by
  let ν := radialMeasure μ a σ
  let _ : IsProbabilityMeasure ν := isProbabilityMeasure_radialMeasure_of_nonneg_a hσ ha
  let S : Set (Set.Ioi (0 : ℝ)) := {r | r.1 ∉ Set.Icc κ₁ κ₂}
  have hS_meas : MeasurableSet S := (measurableSet_Icc.preimage measurable_subtype_coe).compl
  have hint23 := integrable_rpow_radialMeasure_of_nonneg_a (γ := (2 : ℝ) / 3) hσ ha (by norm_num)
  have hint2 := integrable_sq_radialMeasure_of_nonneg_a hσ ha
  have hrhs_int : Integrable
      (fun r : Set.Ioi (0 : ℝ) ↦ κ₁ ^ ((2 : ℝ) / 3) + κ₂ ^ (-(4 : ℝ) / 3) * r.1 ^ 2) ν :=
    (integrable_const _).add (hint2.const_mul _)
  have hdom : ∀ r ∈ S, r.1 ^ ((2 : ℝ) / 3) ≤
      κ₁ ^ ((2 : ℝ) / 3) + κ₂ ^ (-(4 : ℝ) / 3) * r.1 ^ 2 := by
    intro r hr_not
    rcases not_and_or.mp hr_not with hlt1 | hgt2
    · push Not at hlt1
      have h1 : r.1 ^ ((2 : ℝ) / 3) ≤ κ₁ ^ ((2 : ℝ) / 3) :=
        Real.rpow_le_rpow r.2.le hlt1.le (by positivity)
      have h2 : 0 ≤ κ₂ ^ (-(4 : ℝ) / 3) * r.1 ^ 2 := by positivity
      linarith
    · push Not at hgt2
      have h1 : 0 ≤ κ₁ ^ ((2 : ℝ) / 3) := Real.rpow_nonneg hκ₁.le _
      have h2 : r.1 ^ ((2 : ℝ) / 3) ≤ κ₂ ^ (-(4 : ℝ) / 3) * r.1 ^ 2 := by
        have hr_pow : r.1 ^ ((2 : ℝ) / 3) = r.1 ^ (-(4 : ℝ) / 3) * r.1 ^ 2 := by
          rw [← Real.rpow_two, ← Real.rpow_add r.2]; norm_num
        rw [hr_pow]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hκ₂ hgt2.le (by norm_num)) (sq_nonneg r.1)
      linarith
  have hmono := setIntegral_mono_on hint23.integrableOn hrhs_int.integrableOn hS_meas hdom
  have hsub := setIntegral_le_integral (s := S) hrhs_int (ae_of_all _ fun r ↦ by
    change 0 ≤ κ₁ ^ ((2 : ℝ) / 3) + κ₂ ^ (-(4 : ℝ) / 3) * r.1 ^ 2; positivity)
  have hfull : (∫ r : Set.Ioi (0 : ℝ),
        (κ₁ ^ ((2 : ℝ) / 3) + κ₂ ^ (-(4 : ℝ) / 3) * r.1 ^ 2) ∂ν) =
      κ₁ ^ ((2 : ℝ) / 3) + κ₂ ^ (-(4 : ℝ) / 3) * ∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂ν := by
    rw [integral_add (integrable_const _) (hint2.const_mul _), integral_const, probReal_univ,
      one_smul, integral_const_mul]
  exact hmono.trans (hsub.trans_eq hfull)

/-! ### Part 4: Uniform small-noise radial moment bounds -/

/-- For `0 ≤ μ`, `0 < a`, and `0 < σ ≤ σ₀`,
`∫ r² dν_{(μ, a, σ)} ≤ μ / a + √(2 σ₀² / (π a))`. -/
theorem integral_sq_radialMeasure_le {μ a σ σ₀ : ℝ} (hμ : 0 ≤ μ) (ha : 0 < a) (hσ : 0 < σ)
    (hσσ₀ : σ ≤ σ₀) :
    (∫ r : Set.Ioi (0 : ℝ), r.1 ^ 2 ∂(radialMeasure μ a σ)) ≤
      μ / a + Real.sqrt (2 * σ₀ ^ 2 / (Real.pi * a)) := by
  rw [integral_sq_radialMeasure μ ha hσ]
  have herfc_ge : 1 ≤ TauCeti.Real.erfc (-μ / Real.sqrt (2 * a * σ ^ 2)) := by
    rw [← TauCeti.Real.erfc_zero]
    exact TauCeti.Real.strictAnti_erfc.antitone
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) (Real.sqrt_nonneg _))
  have hexp_le : Real.exp (-μ ^ 2 / (2 * a * σ ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg μ))
      (by positivity))
  have h1 : Real.sqrt (2 * σ ^ 2 / (Real.pi * a)) * Real.exp (-μ ^ 2 / (2 * a * σ ^ 2)) /
      TauCeti.Real.erfc (-μ / Real.sqrt (2 * a * σ ^ 2)) ≤
      Real.sqrt (2 * σ ^ 2 / (Real.pi * a)) := by
    rw [div_le_iff₀ (lt_of_lt_of_le zero_lt_one herfc_ge)]
    nlinarith [Real.sqrt_nonneg (2 * σ ^ 2 / (Real.pi * a))]
  have h2 : Real.sqrt (2 * σ ^ 2 / (Real.pi * a)) ≤ Real.sqrt (2 * σ₀ ^ 2 / (Real.pi * a)) :=
    Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ.le hσσ₀ 2) zero_le_two) (by positivity))
  linarith

/-- For `0 < μ` and `0 < a`, there exists `C > 0` depending only on `(μ, a)` such that
`∫ r^{-2/3} dν_{(μ, a, σ)} ≤ C` for every `σ > 0`. -/
theorem exists_integral_rpow_neg_two_thirds_radialMeasure_le {μ a : ℝ} (hμ : 0 < μ)
    (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ σ > 0,
      (∫ r : Set.Ioi (0 : ℝ), r.1 ^ (-(2 : ℝ) / 3) ∂(radialMeasure μ a σ)) ≤ C := by
  let r₁ : ℝ := Real.sqrt (μ / (2 * a))
  have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr (by positivity)
  have hr₁_sq : r₁ ^ 2 = μ / (2 * a) := Real.sq_sqrt (by positivity)
  let k : ℝ := (2 / Real.sqrt (Real.pi / (2 * a))) * Real.sqrt (4 * a / (Real.exp 1 * μ ^ 2))
  have hk_pos : 0 < k := by positivity
  refine ⟨k * r₁ ^ ((4 : ℝ) / 3) + (2 * a / μ) ^ ((1 : ℝ) / 3), by positivity, fun σ hσ ↦ ?_⟩
  let _ : IsProbabilityMeasure (radialMeasure μ a σ) := isProbabilityMeasure_radialMeasure μ ha hσ
  have hint := integrable_rpow_radialMeasure μ ha hσ (by norm_num : -2 < -(2 : ℝ) / 3)
  have hdens_le : ∀ r ∈ Set.Ioc 0 r₁, radialDensity μ a σ r ≤ k * r := fun r ⟨hr0, hrr₁⟩ ↦ by
    rw [radialDensity_eq_of_pos_a μ ha hσ hr0]
    have herfc_gt : 1 < TauCeti.Real.erfc (-μ / Real.sqrt (2 * a * σ ^ 2)) := by
      rw [← TauCeti.Real.erfc_zero]
      exact TauCeti.Real.strictAnti_erfc (div_neg_of_neg_of_pos (neg_neg_of_pos hμ)
        (Real.sqrt_pos.mpr (by positivity)))
    have hgap : μ / (2 * a) ≤ μ / a - r ^ 2 := by
      have hr2 : r ^ 2 ≤ r₁ ^ 2 := pow_le_pow_left₀ hr0.le hrr₁ 2
      have hhalf : μ / a - μ / (2 * a) = μ / (2 * a) := by ring
      linarith [hr₁_sq, hhalf]
    have hsq_gap : (μ / (2 * a)) ^ 2 ≤ (r ^ 2 - μ / a) ^ 2 := by
      calc (μ / (2 * a)) ^ 2 ≤ (μ / a - r ^ 2) ^ 2 := pow_le_pow_left₀ (by positivity) hgap 2
        _ = (r ^ 2 - μ / a) ^ 2 := by ring
    have hexp_le : Real.exp (-(a / (2 * σ ^ 2)) * (r ^ 2 - μ / a) ^ 2) ≤
        Real.exp (-μ ^ 2 / (8 * a * σ ^ 2)) := by
      refine Real.exp_le_exp.mpr ?_
      have hmul := mul_le_mul_of_nonneg_left hsq_gap (show 0 ≤ a / (2 * σ ^ 2) by positivity)
      have hid : -(a / (2 * σ ^ 2)) * (μ / (2 * a)) ^ 2 = -μ ^ 2 / (8 * a * σ ^ 2) := by
        field_simp [ha.ne', hσ.ne']; ring
      linarith
    have hσ_bound : Real.exp (-μ ^ 2 / (8 * a * σ ^ 2)) / σ ≤
        Real.sqrt (4 * a / (Real.exp 1 * μ ^ 2)) := by
      rw [div_le_iff₀ hσ]
      have hlin : μ ^ 2 / (4 * a * σ ^ 2) ≤ Real.exp (μ ^ 2 / (4 * a * σ ^ 2) - 1) := by
        linarith [Real.add_one_le_exp (μ ^ 2 / (4 * a * σ ^ 2) - 1)]
      have hprod : (Real.exp (-μ ^ 2 / (8 * a * σ ^ 2))) ^ 2 *
          Real.exp (μ ^ 2 / (4 * a * σ ^ 2) - 1) = (Real.exp 1)⁻¹ := by
        rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_neg]
        congr 1; field_simp [ha.ne', hσ.ne']; ring
      have hsq_ineq : (Real.exp (-μ ^ 2 / (8 * a * σ ^ 2))) ^ 2 * (μ ^ 2 / (4 * a * σ ^ 2)) ≤
          (Real.exp 1)⁻¹ :=
        (mul_le_mul_of_nonneg_left hlin (by positivity)).trans_eq hprod
      have hsq_sigma : Real.exp (-μ ^ 2 / (8 * a * σ ^ 2)) ^ 2 ≤
          (Real.sqrt (4 * a / (Real.exp 1 * μ ^ 2)) * σ) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by positivity), div_mul_eq_mul_div,
          le_div_iff₀ (show 0 < Real.exp 1 * μ ^ 2 by positivity)]
        have h3 := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right hsq_ineq (Real.exp_pos 1).le)
          (show 0 ≤ 4 * a * σ ^ 2 by positivity)
        rw [inv_mul_cancel₀ (Real.exp_pos 1).ne', one_mul] at h3
        have hsimp : Real.exp (-μ ^ 2 / (8 * a * σ ^ 2)) ^ 2 * (μ ^ 2 / (4 * a * σ ^ 2)) *
            Real.exp 1 * (4 * a * σ ^ 2) =
            Real.exp (-μ ^ 2 / (8 * a * σ ^ 2)) ^ 2 * (Real.exp 1 * μ ^ 2) := by
          field_simp [ha.ne', hσ.ne']
        linarith
      exact (abs_le_of_sq_le_sq' hsq_sigma (by positivity)).2
    have hden_eq : Real.sqrt (Real.pi * σ ^ 2 / (2 * a)) = Real.sqrt (Real.pi / (2 * a)) * σ := by
      rw [show Real.pi * σ ^ 2 / (2 * a) = (Real.pi / (2 * a)) * σ ^ 2 by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq hσ.le]
    rw [hden_eq]
    have hden_ge : Real.sqrt (Real.pi / (2 * a)) * σ ≤
        Real.sqrt (Real.pi / (2 * a)) * σ * TauCeti.Real.erfc (-μ / Real.sqrt (2 * a * σ ^ 2)) :=
      le_mul_of_one_le_right (by positivity) herfc_gt.le
    calc (2 * r * Real.exp (-(a / (2 * σ ^ 2)) * (r ^ 2 - μ / a) ^ 2)) /
          (Real.sqrt (Real.pi / (2 * a)) * σ *
            TauCeti.Real.erfc (-μ / Real.sqrt (2 * a * σ ^ 2)))
      _ ≤ (2 * r * Real.exp (-(a / (2 * σ ^ 2)) * (r ^ 2 - μ / a) ^ 2)) /
          (Real.sqrt (Real.pi / (2 * a)) * σ) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
      _ ≤ (2 * r * Real.exp (-μ ^ 2 / (8 * a * σ ^ 2))) / (Real.sqrt (Real.pi / (2 * a)) * σ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le (by positivity))
            (by positivity)
      _ = (2 / Real.sqrt (Real.pi / (2 * a))) *
          (Real.exp (-μ ^ 2 / (8 * a * σ ^ 2)) / σ) * r := by ring
      _ ≤ k * r := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hσ_bound (by positivity)) hr0.le
  rw [integral_radialMeasure_eq μ a σ (fun r ↦ r ^ (-(2 : ℝ) / 3))]
  have hint_on : IntegrableOn (fun r : ℝ ↦ r ^ (-(2 : ℝ) / 3) * radialDensity μ a σ r)
      (Set.Ioi 0) := by
    simpa only [smul_eq_mul, mul_comm] using
      (integrable_radialMeasure_iff (f := fun r : ℝ ↦ r ^ (-(2 : ℝ) / 3))).mp hint
  rw [← Set.Ioc_union_Ioi_eq_Ioi hr₁_pos.le,
    setIntegral_union Set.Ioc_disjoint_Ioi_same measurableSet_Ioi
      (hint_on.mono_set Set.Ioc_subset_Ioi_self) (hint_on.mono_set (Set.Ioi_subset_Ioi hr₁_pos.le))]
  have hpart1 : (∫ r in Set.Ioc 0 r₁, r ^ (-(2 : ℝ) / 3) * radialDensity μ a σ r) ≤
      k * r₁ ^ ((4 : ℝ) / 3) := by
    have hvol_fin : volume (Set.Ioc 0 r₁) ≠ ∞ := by
      rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top
    have hconst_int : IntegrableOn (fun _ : ℝ ↦ k * r₁ ^ ((1 : ℝ) / 3)) (Set.Ioc 0 r₁) :=
      integrableOn_const hvol_fin
    have hmono_int : (∫ r in Set.Ioc 0 r₁, r ^ (-(2 : ℝ) / 3) * radialDensity μ a σ r) ≤
        ∫ r in Set.Ioc 0 r₁, k * r₁ ^ ((1 : ℝ) / 3) := by
      refine setIntegral_mono_on (hint_on.mono_set Set.Ioc_subset_Ioi_self)
        hconst_int measurableSet_Ioc fun r ⟨hr0, hrr₁⟩ ↦ ?_
      have hr_prod : r ^ (-(2 : ℝ) / 3) * (k * r) = k * r ^ ((1 : ℝ) / 3) := by
        rw [mul_left_comm, ← Real.rpow_add_one hr0.ne', show -(2 : ℝ) / 3 + 1 = 1 / 3 by norm_num]
      calc r ^ (-(2 : ℝ) / 3) * radialDensity μ a σ r
        _ ≤ r ^ (-(2 : ℝ) / 3) * (k * r) :=
            mul_le_mul_of_nonneg_left (hdens_le r ⟨hr0, hrr₁⟩) (Real.rpow_nonneg hr0.le _)
        _ = k * r ^ ((1 : ℝ) / 3) := hr_prod
        _ ≤ k * r₁ ^ ((1 : ℝ) / 3) :=
            mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr0.le hrr₁ (by positivity)) hk_pos.le
    rw [setIntegral_const, Measure.real, Real.volume_Ioc, sub_zero,
      ENNReal.toReal_ofReal hr₁_pos.le, smul_eq_mul] at hmono_int
    have hr₁_pow : r₁ * (k * r₁ ^ ((1 : ℝ) / 3)) = k * r₁ ^ ((4 : ℝ) / 3) := by
      rw [mul_left_comm, ← Real.rpow_one_add' hr₁_pos.le (by norm_num),
        show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num]
    linarith
  have hpart2 : (∫ r in Set.Ioi r₁, r ^ (-(2 : ℝ) / 3) * radialDensity μ a σ r) ≤
      (2 * a / μ) ^ ((1 : ℝ) / 3) := by
    have hr₁_val : r₁ ^ (-(2 : ℝ) / 3) = (2 * a / μ) ^ ((1 : ℝ) / 3) := by
      dsimp only [r₁]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity),
        show (1 / 2 : ℝ) * (-(2 : ℝ) / 3) = -(1 / 3 : ℝ) by norm_num,
        Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), inv_div]
    have hmono_int : (∫ r in Set.Ioi r₁, r ^ (-(2 : ℝ) / 3) * radialDensity μ a σ r) ≤
        ∫ r in Set.Ioi r₁, (2 * a / μ) ^ ((1 : ℝ) / 3) * radialDensity μ a σ r := by
      refine setIntegral_mono_on (hint_on.mono_set (Set.Ioi_subset_Ioi hr₁_pos.le))
        (((integrableOn_radialDensity_of_nonneg_a hσ (Or.inl ha)).mono_set
          (Set.Ioi_subset_Ioi hr₁_pos.le)).const_mul _) measurableSet_Ioi fun r (hr : r₁ < r) ↦ ?_
      rw [← hr₁_val]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hr₁_pos hr.le (by norm_num))
        (radialDensity_nonneg μ a σ r)
    have hmass_le : (∫ r in Set.Ioi r₁, radialDensity μ a σ r) ≤ 1 := by
      rw [← integral_radialDensity_eq_one μ ha hσ]
      exact setIntegral_mono_set (integrableOn_radialDensity_of_nonneg_a hσ (Or.inl ha))
        (ae_of_all _ (radialDensity_nonneg μ a σ))
        (ae_of_all _ fun _ hx ↦ Set.Ioi_subset_Ioi hr₁_pos.le hx)
    rw [integral_const_mul] at hmono_int
    exact hmono_int.trans (mul_le_of_le_one_right (by positivity) hmass_le)
  linarith

/-- For `0 ≤ μ`, `0 < a`, and every `0 < σ`,
`(1 / 2) * (μ / a)^{1/3} ≤ ∫ r^{2/3} dν_{(μ, a, σ)}`. -/
theorem integral_rpow_two_thirds_radialMeasure_ge {μ a σ : ℝ} (hμ : 0 ≤ μ) (ha : 0 < a)
    (hσ : 0 < σ) :
    (1 / 2 : ℝ) * (μ / a) ^ ((1 : ℝ) / 3) ≤
      ∫ r : Set.Ioi (0 : ℝ), r.1 ^ ((2 : ℝ) / 3) ∂(radialMeasure μ a σ) := by
  rcases eq_or_lt_of_le hμ with rfl | hμ_pos
  · rw [zero_div, Real.zero_rpow (by positivity), mul_zero]
    exact (integral_rpow_radialMeasure_pos 0 ha hσ (by norm_num)).le
  let r₀ : ℝ := Real.sqrt (μ / a)
  have hr₀_pos : 0 < r₀ := Real.sqrt_pos.mpr (by positivity)
  have hr₀_sq : r₀ ^ 2 = μ / a := Real.sq_sqrt (by positivity)
  have hr₀_pow : r₀ ^ ((2 : ℝ) / 3) = (μ / a) ^ ((1 : ℝ) / 3) := by
    dsimp only [r₀]; rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num
  have hint : IntegrableOn (fun r : ℝ ↦ r ^ ((2 : ℝ) / 3) * radialDensity μ a σ r)
      (Set.Ioi 0) := by
    simpa only [smul_eq_mul, mul_comm] using
      (integrable_radialMeasure_iff (f := fun r : ℝ ↦ r ^ ((2 : ℝ) / 3))).mp
        (integrable_rpow_radialMeasure μ ha hσ (by norm_num))
  rw [integral_radialMeasure_eq μ a σ (fun r ↦ r ^ ((2 : ℝ) / 3))]
  have hsub : (∫ r in Set.Ioi r₀, r ^ ((2 : ℝ) / 3) * radialDensity μ a σ r) ≤
      ∫ r in Set.Ioi (0 : ℝ), r ^ ((2 : ℝ) / 3) * radialDensity μ a σ r := by
    refine setIntegral_mono_set hint (ae_of_all _ fun r ↦ ?_)
      (ae_of_all _ fun _ hx ↦ Set.Ioi_subset_Ioi hr₀_pos.le hx)
    change 0 ≤ r ^ ((2 : ℝ) / 3) * radialDensity μ a σ r
    by_cases hr : 0 < r
    · exact mul_nonneg (Real.rpow_nonneg hr.le _) (radialDensity_nonneg μ a σ r)
    · rw [radialDensity_of_nonpos μ a σ (not_lt.mp hr), mul_zero]
  refine le_trans ?_ hsub
  have htail_mass : (1 / 2 : ℝ) ≤ ∫ r in Set.Ioi r₀, radialDensity μ a σ r := by
    let k : ℝ := Real.sqrt (a / (2 * σ ^ 2))
    have hk : 0 < k := Real.sqrt_pos.mpr (by positivity)
    have hk_sq : k ^ 2 = a / (2 * σ ^ 2) := Real.sq_sqrt (by positivity)
    let Z : ℝ := Real.sqrt (Real.pi * σ ^ 2 / (2 * a)) *
      TauCeti.Real.erfc (-μ / Real.sqrt (2 * a * σ ^ 2))
    have hcongr : (∫ r in Set.Ioi r₀, radialDensity μ a σ r) =
        (∫ r in Set.Ioi r₀, 2 * r * Real.exp (-(k ^ 2) * (r ^ 2 - μ / a) ^ 2)) / Z := by
      rw [← integral_div]
      exact setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
        rw [radialDensity_eq_of_pos_a μ ha hσ (lt_trans hr₀_pos hr), hk_sq]
    rw [hcongr, (integrableOn_and_integral_Ioi_two_mul_exp_sub_sq hk hr₀_pos.le (μ / a)).2,
      hr₀_sq, sub_self, mul_zero, TauCeti.Real.erfc_zero, mul_one]
    have hpi_factor : Real.sqrt Real.pi / (2 * k) = Real.sqrt (Real.pi * σ ^ 2 / (2 * a)) := by
      have h2k : 2 * k = Real.sqrt (2 * a / σ ^ 2) := by
        conv_lhs => rw [← Real.sqrt_sq zero_le_two, ← Real.sqrt_mul (by positivity)]
        congr 1; field_simp [hσ.ne']
      rw [h2k, ← Real.sqrt_div Real.pi_pos.le]; congr 1; field_simp [ha.ne', hσ.ne']
    rw [hpi_factor]; dsimp only [Z]
    have hs_pos : 0 < Real.sqrt (Real.pi * σ ^ 2 / (2 * a)) := Real.sqrt_pos.mpr (by positivity)
    have herfc_lt := TauCeti.Real.erfc_lt_two (-μ / Real.sqrt (2 * a * σ ^ 2))
    have herfc_pos := TauCeti.Real.erfc_pos (-μ / Real.sqrt (2 * a * σ ^ 2))
    rw [div_mul_eq_div_div, div_self hs_pos.ne', le_div_iff₀ herfc_pos]; linarith
  have hmono_int : (μ / a) ^ ((1 : ℝ) / 3) * (∫ r in Set.Ioi r₀, radialDensity μ a σ r) ≤
      ∫ r in Set.Ioi r₀, r ^ ((2 : ℝ) / 3) * radialDensity μ a σ r := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on
      (((integrableOn_radialDensity_of_nonneg_a hσ (Or.inl ha)).mono_set
        (Set.Ioi_subset_Ioi hr₀_pos.le)).const_mul _)
      (hint.mono_set (Set.Ioi_subset_Ioi hr₀_pos.le)) measurableSet_Ioi fun r (hr : r₀ < r) ↦ ?_
    rw [← hr₀_pow]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow hr₀_pos.le hr.le (by positivity))
      (radialDensity_nonneg μ a σ r)
  calc (1 / 2 : ℝ) * (μ / a) ^ ((1 : ℝ) / 3)
    _ ≤ (∫ r in Set.Ioi r₀, radialDensity μ a σ r) * (μ / a) ^ ((1 : ℝ) / 3) :=
        mul_le_mul_of_nonneg_right htail_mass (by positivity)
    _ = (μ / a) ^ ((1 : ℝ) / 3) * (∫ r in Set.Ioi r₀, radialDensity μ a σ r) := mul_comm _ _
    _ ≤ ∫ r in Set.Ioi r₀, r ^ ((2 : ℝ) / 3) * radialDensity μ a σ r := hmono_int

/-! ### Part 5: Gaussian domination and sub-Gaussian moments of `r² - μ / a` -/

/-- Lower Lebesgue integral Gaussian domination: for `0 ≤ μ`, `0 < a`, `0 < σ`, and any measurable
`f : ℝ → ℝ≥0∞`,
`∫⁻ r, f(r²) dν_{(μ, a, σ)} ≤ 2 ∫⁻ x, f(x) d(gaussianReal (μ / a) (σ² / a))`. -/
theorem lintegral_comp_sq_radialMeasure_le {μ a σ : ℝ} (hμ : 0 ≤ μ) (ha : 0 < a) (hσ : 0 < σ)
    {f : ℝ → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ r : Set.Ioi (0 : ℝ), f (r.1 ^ 2) ∂(radialMeasure μ a σ)) ≤
      2 * ∫⁻ x : ℝ, f x ∂(gaussianReal (μ / a) ⟨σ ^ 2 / a, by positivity⟩) := by
  let v : ℝ≥0 := ⟨σ ^ 2 / a, by positivity⟩
  have hv_ne : v ≠ 0 := by
    intro h0; have : (v : ℝ) = 0 := congr_arg NNReal.toReal h0
    change σ ^ 2 / a = 0 at this; exact (div_pos (sq_pos_of_pos hσ) ha).ne' this
  rw [lintegral_radialMeasure_eq μ a σ (fun r ↦ f (r ^ 2)) (hf.comp (measurable_id.pow_const 2)),
    gaussianReal_of_var_ne_zero (μ / a) hv_ne,
    lintegral_withDensity_eq_lintegral_mul _ (measurable_gaussianPDF _ _) hf]
  have herfc_ge : 1 ≤ TauCeti.Real.erfc (-μ / Real.sqrt (2 * a * σ ^ 2)) := by
    rw [← TauCeti.Real.erfc_zero]
    exact TauCeti.Real.strictAnti_erfc.antitone
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hμ) (Real.sqrt_nonneg _))
  have hdens_le : ∀ r ∈ Set.Ioi (0 : ℝ),
      radialDensity μ a σ r ≤ 2 * (2 * r * gaussianPDFReal (μ / a) v (r ^ 2)) :=
    fun r (hr : 0 < r) ↦ by
      rw [radialDensity_eq_of_pos_a μ ha hσ hr, gaussianPDFReal_def]
      have hv_val : (v : ℝ) = σ ^ 2 / a := rfl
      have hsqrt_eq : Real.sqrt (2 * Real.pi * (σ ^ 2 / a)) =
          2 * Real.sqrt (Real.pi * σ ^ 2 / (2 * a)) := by
        have hprod : 2 * Real.pi * (σ ^ 2 / a) = 4 * (Real.pi * σ ^ 2 / (2 * a)) := by
          field_simp [ha.ne']; ring
        rw [hprod, Real.sqrt_mul (by positivity),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      have hexp_eq : -(r ^ 2 - μ / a) ^ 2 / (2 * (σ ^ 2 / a)) =
          -(a / (2 * σ ^ 2)) * (r ^ 2 - μ / a) ^ 2 := by field_simp [ha.ne', hσ.ne']
      change (2 * r * Real.exp (-(a / (2 * σ ^ 2)) * (r ^ 2 - μ / a) ^ 2)) /
          (Real.sqrt (Real.pi * σ ^ 2 / (2 * a)) *
            TauCeti.Real.erfc (-μ / Real.sqrt (2 * a * σ ^ 2))) ≤
        2 * (2 * r * ((Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ *
          Real.exp (-(r ^ 2 - μ / a) ^ 2 / (2 * (v : ℝ)))))
      rw [hv_val, hsqrt_eq, hexp_eq]
      have hs_pos : 0 < Real.sqrt (Real.pi * σ ^ 2 / (2 * a)) := Real.sqrt_pos.mpr (by positivity)
      have hden_ge : Real.sqrt (Real.pi * σ ^ 2 / (2 * a)) ≤
          Real.sqrt (Real.pi * σ ^ 2 / (2 * a)) *
            TauCeti.Real.erfc (-μ / Real.sqrt (2 * a * σ ^ 2)) :=
        le_mul_of_one_le_right hs_pos.le herfc_ge
      calc (2 * r * Real.exp (-(a / (2 * σ ^ 2)) * (r ^ 2 - μ / a) ^ 2)) /
            (Real.sqrt (Real.pi * σ ^ 2 / (2 * a)) *
              TauCeti.Real.erfc (-μ / Real.sqrt (2 * a * σ ^ 2)))
        _ ≤ (2 * r * Real.exp (-(a / (2 * σ ^ 2)) * (r ^ 2 - μ / a) ^ 2)) /
            Real.sqrt (Real.pi * σ ^ 2 / (2 * a)) :=
            div_le_div_of_nonneg_left (by positivity) hs_pos hden_ge
        _ = 2 * (2 * r * ((2 * Real.sqrt (Real.pi * σ ^ 2 / (2 * a)))⁻¹ *
            Real.exp (-(a / (2 * σ ^ 2)) * (r ^ 2 - μ / a) ^ 2))) := by
            field_simp [hs_pos.ne']
  have hmeas_rhs : Measurable (fun r : ℝ ↦
      ENNReal.ofReal (2 * r) * (gaussianPDF (μ / a) v (r ^ 2) * f (r ^ 2))) :=
    (measurable_id.const_mul 2).ennreal_ofReal.mul
      (((measurable_gaussianPDF _ _).comp (measurable_id.pow_const 2)).mul
        (hf.comp (measurable_id.pow_const 2)))
  have hstep1 : (∫⁻ r in Set.Ioi (0 : ℝ), ENNReal.ofReal (radialDensity μ a σ r) * f (r ^ 2)) ≤
      2 * ∫⁻ r in Set.Ioi (0 : ℝ),
        ENNReal.ofReal (2 * r) * (gaussianPDF (μ / a) v (r ^ 2) * f (r ^ 2)) := by
    rw [← lintegral_const_mul _ hmeas_rhs]
    refine setLIntegral_mono' measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
    have hof := ENNReal.ofReal_le_ofReal (hdens_le r hr)
    rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_ofNat, ← congr_fun (gaussianPDF_def (μ / a) v) (r ^ 2)] at hof
    calc ENNReal.ofReal (radialDensity μ a σ r) * f (r ^ 2)
      _ ≤ (2 * (ENNReal.ofReal (2 * r) * gaussianPDF (μ / a) v (r ^ 2))) * f (r ^ 2) :=
          mul_le_mul_left hof _
      _ = 2 * (ENNReal.ofReal (2 * r) * (gaussianPDF (μ / a) v (r ^ 2) * f (r ^ 2))) := by ring
  rw [lintegral_comp_sq_Ioi (fun s ↦ gaussianPDF (μ / a) v s * f s)] at hstep1
  exact hstep1.trans (mul_le_mul_right (setLIntegral_le_lintegral _ _) 2)

/-- Bochner integral Gaussian domination for nonnegative functions (`0 ≤ μ, 0 < a, 0 < σ`). -/
theorem integral_comp_sq_radialMeasure_le {μ a σ : ℝ} (hμ : 0 ≤ μ) (ha : 0 < a) (hσ : 0 < σ)
    {f : ℝ → ℝ} (hf_meas : Measurable f) (hf_nn : ∀ x, 0 ≤ f x)
    (hf_int : Integrable f (gaussianReal (μ / a) ⟨σ ^ 2 / a, by positivity⟩)) :
    Integrable (fun r : Set.Ioi (0 : ℝ) ↦ f (r.1 ^ 2)) (radialMeasure μ a σ) ∧
      (∫ r : Set.Ioi (0 : ℝ), f (r.1 ^ 2) ∂(radialMeasure μ a σ)) ≤
        2 * ∫ x : ℝ, f x ∂(gaussianReal (μ / a) ⟨σ ^ 2 / a, by positivity⟩) := by
  let gMeasure := gaussianReal (μ / a) ⟨σ ^ 2 / a, by positivity⟩
  have hlin := lintegral_comp_sq_radialMeasure_le hμ ha hσ hf_meas.ennreal_ofReal
  have hrhs_lt : (∫⁻ x : ℝ, ENNReal.ofReal (f x) ∂gMeasure) < ∞ := by
    rw [← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn)]
    exact ENNReal.ofReal_lt_top
  have hlhs_lt :
      (∫⁻ r : Set.Ioi (0 : ℝ), ENNReal.ofReal (f (r.1 ^ 2)) ∂(radialMeasure μ a σ)) < ∞ :=
    lt_of_le_of_lt hlin (ENNReal.mul_lt_top ENNReal.ofNat_lt_top hrhs_lt)
  have hint_rad : Integrable (fun r : Set.Ioi (0 : ℝ) ↦ f (r.1 ^ 2)) (radialMeasure μ a σ) := by
    refine ⟨(hf_meas.comp (measurable_subtype_coe.pow_const 2)).aestronglyMeasurable, ?_⟩
    rw [HasFiniteIntegral]
    refine lt_of_eq_of_lt ?_ hlhs_lt
    exact lintegral_congr fun r ↦ Real.eNorm_eq_ofReal (hf_nn (r.1 ^ 2))
  refine ⟨hint_rad, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint_rad (ae_of_all _ fun r ↦ hf_nn (r.1 ^ 2)),
    ← ofReal_integral_eq_lintegral_ofReal hf_int (ae_of_all _ hf_nn),
    ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two] at hlin
  exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg zero_le_two (integral_nonneg hf_nn))).mp hlin

/-- Fourth-order centered moment bound: for `0 ≤ μ`, `0 < a`, and `0 < σ`,
`∫ (r² - μ / a)² dν_{(μ, a, σ)} ≤ 2 σ² / a`. -/
theorem integral_sq_sub_radialMeasure_le {μ a σ : ℝ} (hμ : 0 ≤ μ) (ha : 0 < a) (hσ : 0 < σ) :
    (∫ r : Set.Ioi (0 : ℝ), (r.1 ^ 2 - μ / a) ^ 2 ∂(radialMeasure μ a σ)) ≤ 2 * σ ^ 2 / a := by
  let v : ℝ≥0 := ⟨σ ^ 2 / a, by positivity⟩
  have hvar : (∫ x : ℝ, (x - μ / a) ^ 2 ∂(gaussianReal (μ / a) v)) = σ ^ 2 / a := by
    have hv := variance_fun_id_gaussianReal (μ := μ / a) (v := v)
    rw [variance_eq_integral measurable_id'.aemeasurable, integral_id_gaussianReal] at hv; exact hv
  have hint_g : Integrable (fun x : ℝ ↦ (x - μ / a) ^ 2) (gaussianReal (μ / a) v) :=
    ((memLp_id_gaussianReal (μ := μ / a) (v := v) 2).sub (memLp_const (μ / a))).integrable_sq
  have hbound := (integral_comp_sq_radialMeasure_le (f := fun x ↦ (x - μ / a) ^ 2) hμ ha hσ
    (by fun_prop) (fun x ↦ sq_nonneg (x - μ / a)) hint_g).2
  change (∫ r : Set.Ioi (0 : ℝ), (r.1 ^ 2 - μ / a) ^ 2 ∂(radialMeasure μ a σ)) ≤
    2 * ∫ x : ℝ, (x - μ / a) ^ 2 ∂(gaussianReal (μ / a) v) at hbound
  rw [hvar, ← mul_div_assoc] at hbound; exact hbound

/-- Sub-Gaussian exponential moment bound: for `0 ≤ μ`, `0 < a`, `0 < σ`, and `γ < a / (2 σ²)`,
`∫ exp(γ (r² - μ / a)²) dν_{(μ, a, σ)} ≤ 2 / √(1 - 2 γ σ² / a)`. -/
theorem integral_exp_sq_sub_radialMeasure_le {μ a σ γ : ℝ} (hμ : 0 ≤ μ) (ha : 0 < a)
    (hσ : 0 < σ) (hγ : γ < a / (2 * σ ^ 2)) :
    Integrable (fun r : Set.Ioi (0 : ℝ) ↦ Real.exp (γ * (r.1 ^ 2 - μ / a) ^ 2))
        (radialMeasure μ a σ) ∧
      (∫ r : Set.Ioi (0 : ℝ), Real.exp (γ * (r.1 ^ 2 - μ / a) ^ 2) ∂(radialMeasure μ a σ)) ≤
        2 / Real.sqrt (1 - 2 * γ * σ ^ 2 / a) := by
  let v : ℝ≥0 := ⟨σ ^ 2 / a, by positivity⟩
  have hv_ne : v ≠ 0 := by
    intro h0; have : (v : ℝ) = 0 := congr_arg NNReal.toReal h0
    change σ ^ 2 / a = 0 at this; exact (div_pos (sq_pos_of_pos hσ) ha).ne' this
  let b : ℝ := a / (2 * σ ^ 2) - γ
  have hb_pos : 0 < b := sub_pos.mpr hγ
  have h1_pos : 0 < 1 - 2 * γ * σ ^ 2 / a := by
    have hlt : 2 * γ * σ ^ 2 < a := by
      have := (lt_div_iff₀ (show 0 < 2 * σ ^ 2 by positivity)).mp hγ; linarith
    rw [sub_pos, div_lt_one ha]; exact hlt
  have hpdf_mul : ∀ x : ℝ, gaussianPDFReal (μ / a) v x * Real.exp (γ * (x - μ / a) ^ 2) =
      (Real.sqrt (2 * Real.pi * (σ ^ 2 / a)))⁻¹ * Real.exp (-b * (x - μ / a) ^ 2) := fun x ↦ by
    rw [gaussianPDFReal_def]; dsimp only
    have hv_val : (v : ℝ) = σ ^ 2 / a := rfl
    rw [hv_val, mul_assoc (Real.sqrt (2 * Real.pi * (σ ^ 2 / a)))⁻¹, ← Real.exp_add]
    congr 2; dsimp only [b]; field_simp [ha.ne', hσ.ne']; ring
  have hgauss_int : Integrable (fun x : ℝ ↦ Real.exp (γ * (x - μ / a) ^ 2))
      (gaussianReal (μ / a) v) := by
    rw [gaussianReal_of_var_ne_zero (μ / a) hv_ne,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ ↦ gaussianPDF_lt_top)]
    have hshift : Integrable (fun x : ℝ ↦ Real.exp (-b * (x - μ / a) ^ 2)) volume :=
      (integrable_exp_neg_mul_sq hb_pos).comp_sub_right (μ / a)
    refine (hshift.const_mul (Real.sqrt (2 * Real.pi * (σ ^ 2 / a)))⁻¹).congr
      (ae_of_all _ fun x ↦ ?_)
    dsimp only [smul_eq_mul]; rw [toReal_gaussianPDF]; exact (hpdf_mul x).symm
  have hgauss_val : (∫ x : ℝ, Real.exp (γ * (x - μ / a) ^ 2) ∂(gaussianReal (μ / a) v)) =
      1 / Real.sqrt (1 - 2 * γ * σ ^ 2 / a) := by
    rw [integral_gaussianReal_eq_integral_smul hv_ne]
    have hcongr : (fun x : ℝ ↦ gaussianPDFReal (μ / a) v x • Real.exp (γ * (x - μ / a) ^ 2)) =
        fun x : ℝ ↦ (Real.sqrt (2 * Real.pi * (σ ^ 2 / a)))⁻¹ *
          Real.exp (-b * (x - μ / a) ^ 2) := funext fun x ↦ hpdf_mul x
    rw [hcongr, integral_const_mul, integral_sub_right_eq_self (fun y : ℝ ↦ Real.exp (-b * y ^ 2)),
      integral_gaussian b]
    have hratio : Real.pi / b / (2 * Real.pi * (σ ^ 2 / a)) = (1 - 2 * γ * σ ^ 2 / a)⁻¹ := by
      dsimp only [b]; field_simp [ha.ne', hσ.ne', Real.pi_pos.ne', hb_pos.ne', h1_pos.ne']
    rw [inv_mul_eq_div, ← Real.sqrt_div (by positivity), hratio, Real.sqrt_inv, one_div]
  have hres := integral_comp_sq_radialMeasure_le (f := fun x ↦ Real.exp (γ * (x - μ / a) ^ 2))
    hμ ha hσ (by fun_prop) (fun _ ↦ Real.exp_nonneg _) hgauss_int
  refine ⟨hres.1, ?_⟩
  have hle : (∫ r : Set.Ioi (0 : ℝ), Real.exp (γ * (r.1 ^ 2 - μ / a) ^ 2)
      ∂(radialMeasure μ a σ)) ≤
      2 * ∫ x : ℝ, Real.exp (γ * (x - μ / a) ^ 2) ∂(gaussianReal (μ / a) v) := hres.2
  rw [hgauss_val, mul_one_div] at hle; exact hle

/-! ### Part 6: Low-noise `L¹` concentration and exponential tail decay -/

/-- Low-noise `L¹` concentration of `r²` around `μ / a`: for `0 ≤ μ`, `0 < a`, and `0 < σ`,
`∫ |r² - μ / a| dν_{(μ, a, σ)} ≤ √(2 σ² / a)`. -/
theorem integral_abs_sq_sub_radialMeasure_le {μ a σ : ℝ} (hμ : 0 ≤ μ) (ha : 0 < a) (hσ : 0 < σ) :
    (∫ r : Set.Ioi (0 : ℝ), |r.1 ^ 2 - μ / a| ∂(radialMeasure μ a σ)) ≤
      Real.sqrt (2 * σ ^ 2 / a) := by
  let _ : IsProbabilityMeasure (radialMeasure μ a σ) := isProbabilityMeasure_radialMeasure μ ha hσ
  have hf_int : Integrable (fun r : Set.Ioi (0 : ℝ) ↦ |r.1 ^ 2 - μ / a|) (radialMeasure μ a σ) :=
    ((integrable_sq_radialMeasure μ ha hσ).sub (integrable_const (μ / a))).abs
  have hg_int : Integrable (fun r : Set.Ioi (0 : ℝ) ↦ |r.1 ^ 2 - μ / a| ^ 2)
      (radialMeasure μ a σ) := by
    let v : ℝ≥0 := ⟨σ ^ 2 / a, by positivity⟩
    have hv : Integrable (fun x : ℝ ↦ (x - μ / a) ^ 2) (gaussianReal (μ / a) v) :=
      ((memLp_id_gaussianReal (μ := μ / a) (v := v) 2).sub (memLp_const (μ / a))).integrable_sq
    exact (integral_comp_sq_radialMeasure_le (f := fun x ↦ (x - μ / a) ^ 2) hμ ha hσ
      (by fun_prop) (fun x ↦ sq_nonneg (x - μ / a)) hv).1.congr
      (ae_of_all _ fun _ ↦ (sq_abs _).symm)
  have hjensen := (Even.convexOn_pow (𝕜 := ℝ) ⟨1, rfl⟩).map_integral_le
    (continuous_pow 2).continuousOn isClosed_univ (ae_of_all _ fun _ ↦ Set.mem_univ _)
    hf_int hg_int
  have hg_eq : (∫ r : Set.Ioi (0 : ℝ), |r.1 ^ 2 - μ / a| ^ 2 ∂(radialMeasure μ a σ)) =
      ∫ r : Set.Ioi (0 : ℝ), (r.1 ^ 2 - μ / a) ^ 2 ∂(radialMeasure μ a σ) :=
    integral_congr_ae (ae_of_all _ fun _ ↦ sq_abs _)
  change (∫ r : Set.Ioi (0 : ℝ), |r.1 ^ 2 - μ / a| ∂(radialMeasure μ a σ)) ^ 2 ≤ _ at hjensen
  rw [hg_eq] at hjensen
  exact Real.le_sqrt_of_sq_le (hjensen.trans (integral_sq_sub_radialMeasure_le hμ ha hσ))

private lemma abs_rpow_one_third_sub_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |x ^ ((1 : ℝ) / 3) - y ^ ((1 : ℝ) / 3)| ≤ |x - y| ^ ((1 : ℝ) / 3) := by
  wlog hle : y ≤ x generalizing x y
  · rw [abs_sub_comm, abs_sub_comm x y]
    exact this y x hy hx (le_of_not_ge hle)
  have hdiff_nn : 0 ≤ x - y := sub_nonneg.mpr hle
  rw [abs_of_nonneg (sub_nonneg.mpr (Real.rpow_le_rpow hy hle (by positivity))),
    abs_of_nonneg hdiff_nn, sub_le_iff_le_add]
  calc x ^ ((1 : ℝ) / 3) = ((x - y) + y) ^ ((1 : ℝ) / 3) := by rw [sub_add_cancel]
    _ ≤ (x - y) ^ ((1 : ℝ) / 3) + y ^ ((1 : ℝ) / 3) :=
        Real.rpow_add_le_add_rpow hdiff_nn hy (by positivity) (by norm_num)

/-- Low-noise concentration of `r^{2/3}` around `(μ / a)^{1/3}`: for `0 ≤ μ`, `0 < a`, and `0 < σ`,
`∫ |r^{2/3} - (μ / a)^{1/3}| dν_{(μ, a, σ)} ≤ (2 σ² / a)^{1/6}`. -/
theorem integral_abs_rpow_two_thirds_sub_radialMeasure_le {μ a σ : ℝ} (hμ : 0 ≤ μ) (ha : 0 < a)
    (hσ : 0 < σ) :
    (∫ r : Set.Ioi (0 : ℝ),
        |r.1 ^ ((2 : ℝ) / 3) - (μ / a) ^ ((1 : ℝ) / 3)| ∂(radialMeasure μ a σ)) ≤
      (2 * σ ^ 2 / a) ^ ((1 : ℝ) / 6) := by
  let _ : IsProbabilityMeasure (radialMeasure μ a σ) := isProbabilityMeasure_radialMeasure μ ha hσ
  have hp_lhs : Integrable (fun r : Set.Ioi (0 : ℝ) ↦
      |r.1 ^ ((2 : ℝ) / 3) - (μ / a) ^ ((1 : ℝ) / 3)|) (radialMeasure μ a σ) :=
    ((integrable_rpow_radialMeasure μ ha hσ (by norm_num)).sub (integrable_const _)).abs
  have habs_int : Integrable (fun r : Set.Ioi (0 : ℝ) ↦ |r.1 ^ 2 - μ / a|)
      (radialMeasure μ a σ) :=
    ((integrable_sq_radialMeasure μ ha hσ).sub (integrable_const (μ / a))).abs
  have hp_cube : Integrable (fun r : Set.Ioi (0 : ℝ) ↦ |r.1 ^ 2 - μ / a| ^ ((1 : ℝ) / 3))
      (radialMeasure μ a σ) := by
    refine (habs_int.add (integrable_const 1)).mono'
      (((continuous_subtype_val.pow 2).sub continuous_const).abs.rpow_const
        fun _ ↦ Or.inr (by positivity)).aestronglyMeasurable (ae_of_all _ fun r ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
    by_cases h1 : |r.1 ^ 2 - μ / a| ≤ 1
    · calc |r.1 ^ 2 - μ / a| ^ ((1 : ℝ) / 3) ≤ 1 ^ ((1 : ℝ) / 3) :=
            Real.rpow_le_rpow (abs_nonneg _) h1 (by positivity)
        _ = 1 := Real.one_rpow _
        _ ≤ |r.1 ^ 2 - μ / a| + 1 := le_add_of_nonneg_left (abs_nonneg _)
    · push Not at h1
      calc |r.1 ^ 2 - μ / a| ^ ((1 : ℝ) / 3) ≤ |r.1 ^ 2 - μ / a| ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le h1.le (by norm_num)
        _ = |r.1 ^ 2 - μ / a| := Real.rpow_one _
        _ ≤ |r.1 ^ 2 - μ / a| + 1 := le_add_of_nonneg_right zero_le_one
  have hstep1 : (∫ r : Set.Ioi (0 : ℝ),
        |r.1 ^ ((2 : ℝ) / 3) - (μ / a) ^ ((1 : ℝ) / 3)| ∂(radialMeasure μ a σ)) ≤
      ∫ r : Set.Ioi (0 : ℝ), |r.1 ^ 2 - μ / a| ^ ((1 : ℝ) / 3) ∂(radialMeasure μ a σ) := by
    refine integral_mono hp_lhs hp_cube fun r ↦ ?_
    have hr23 : r.1 ^ ((2 : ℝ) / 3) = (r.1 ^ 2) ^ ((1 : ℝ) / 3) := by
      rw [← Real.rpow_two, ← Real.rpow_mul r.2.le]; norm_num
    rw [hr23]
    exact abs_rpow_one_third_sub_le (r.1 ^ 2) (μ / a) (sq_nonneg r.1) (by positivity)
  have hjensen :=
    (Real.concaveOn_rpow (p := (1 : ℝ) / 3) (by positivity) (by norm_num)).le_map_integral
      (Continuous.rpow_const continuous_id fun _ ↦ Or.inr (by positivity)).continuousOn
      isClosed_Ici (ae_of_all _ fun _ ↦ abs_nonneg _) habs_int hp_cube
  change (∫ r : Set.Ioi (0 : ℝ), |r.1 ^ 2 - μ / a| ^ ((1 : ℝ) / 3) ∂(radialMeasure μ a σ)) ≤
    (∫ r : Set.Ioi (0 : ℝ), |r.1 ^ 2 - μ / a| ∂(radialMeasure μ a σ)) ^ ((1 : ℝ) / 3) at hjensen
  have hpow_le :
      (∫ r : Set.Ioi (0 : ℝ), |r.1 ^ 2 - μ / a| ∂(radialMeasure μ a σ)) ^ ((1 : ℝ) / 3) ≤
        (2 * σ ^ 2 / a) ^ ((1 : ℝ) / 6) := by
    calc (∫ r : Set.Ioi (0 : ℝ), |r.1 ^ 2 - μ / a| ∂(radialMeasure μ a σ)) ^ ((1 : ℝ) / 3)
      _ ≤ (Real.sqrt (2 * σ ^ 2 / a)) ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow (integral_nonneg fun _ ↦ abs_nonneg _)
            (integral_abs_sq_sub_radialMeasure_le hμ ha hσ) (by positivity)
      _ = (2 * σ ^ 2 / a) ^ ((1 : ℝ) / 6) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num
  exact hstep1.trans (hjensen.trans hpow_le)

/-- Exponential tail decay of `1 + r²` outside `[s₁, s₂]` when `0 < s₁ < √(μ / a) < s₂`:
there exist constants `c₃, c₄ > 0` such that for all `0 < σ ≤ σ₀`,
`∫_{r ∉ [s₁, s₂]} (1 + r²) dν_{(μ, a, σ)} ≤ c₃ exp(-c₄ / σ²)`. -/
theorem exists_setIntegral_one_add_sq_radialMeasure_le {μ a s₁ s₂ σ₀ : ℝ}
    (hμ : 0 < μ) (ha : 0 < a) (hs₁ : 0 < s₁) (hs₁_lt : s₁ < Real.sqrt (μ / a))
    (hs₂_gt : Real.sqrt (μ / a) < s₂) (hσ₀ : 0 < σ₀) :
    ∃ c₃ c₄ : ℝ, 0 < c₃ ∧ 0 < c₄ ∧
      ∀ σ, 0 < σ → σ ≤ σ₀ →
        (∫ r : Set.Ioi (0 : ℝ) in {r | r.1 ∉ Set.Icc s₁ s₂}, (1 + r.1 ^ 2)
          ∂(radialMeasure μ a σ)) ≤ c₃ * Real.exp (-c₄ / σ ^ 2) := by
  have hs₁_sq : s₁ ^ 2 < μ / a := by
    calc s₁ ^ 2 < (Real.sqrt (μ / a)) ^ 2 := pow_lt_pow_left₀ hs₁_lt hs₁.le (by norm_num)
      _ = μ / a := Real.sq_sqrt (by positivity)
  have hs₂_sq : μ / a < s₂ ^ 2 := by
    calc μ / a = (Real.sqrt (μ / a)) ^ 2 := (Real.sq_sqrt (by positivity)).symm
      _ < s₂ ^ 2 := pow_lt_pow_left₀ hs₂_gt (Real.sqrt_nonneg _) (by norm_num)
  let δ : ℝ := min (μ / a - s₁ ^ 2) (s₂ ^ 2 - μ / a)
  have hδ_pos : 0 < δ := lt_min (sub_pos.mpr hs₁_sq) (sub_pos.mpr hs₂_sq)
  let c₄ : ℝ := a * δ ^ 2 / 8
  have hc₄_pos : 0 < c₄ := by positivity
  let M : ℝ := 1 + μ / a + Real.sqrt (4 * σ₀ ^ 2 / a)
  have hM_pos : 0 < M := by positivity
  refine ⟨2 * Real.sqrt 2 * M, c₄, by positivity, hc₄_pos, fun σ hσ hσσ₀ ↦ ?_⟩
  let _ : IsProbabilityMeasure (radialMeasure μ a σ) := isProbabilityMeasure_radialMeasure μ ha hσ
  have hγ_lt : a / (4 * σ ^ 2) < a / (2 * σ ^ 2) := by
    have h4 : 0 < a / (4 * σ ^ 2) := by positivity
    have hsum : a / (4 * σ ^ 2) + a / (4 * σ ^ 2) = a / (2 * σ ^ 2) := by ring
    linarith
  have hexp_int := integral_exp_sq_sub_radialMeasure_le (μ := μ) (a := a) (σ := σ)
    (γ := a / (4 * σ ^ 2)) hμ.le ha hσ hγ_lt
  have hbound_val : 2 / Real.sqrt (1 - 2 * (a / (4 * σ ^ 2)) * σ ^ 2 / a) = 2 * Real.sqrt 2 := by
    have h1 : 1 - 2 * (a / (4 * σ ^ 2)) * σ ^ 2 / a = 1 / 2 := by
      field_simp [ha.ne', hσ.ne']; norm_num
    rw [h1, Real.sqrt_div zero_le_one, Real.sqrt_one, div_div_eq_mul_div, div_one]
  have hp_int : Integrable (fun r : Set.Ioi (0 : ℝ) ↦ 1 + r.1 ^ 2) (radialMeasure μ a σ) :=
    (integrable_const 1).add (integrable_sq_radialMeasure μ ha hσ)
  have hdom : ∀ r ∈ ({r : Set.Ioi (0 : ℝ) | r.1 ∉ Set.Icc s₁ s₂}),
      1 + r.1 ^ 2 ≤
        M * Real.exp (-c₄ / σ ^ 2) * Real.exp ((a / (4 * σ ^ 2)) * (r.1 ^ 2 - μ / a) ^ 2) := by
    intro r hr_not
    let u : ℝ := |r.1 ^ 2 - μ / a|
    have hu_ge : δ ≤ u := by
      rcases not_and_or.mp hr_not with hlt1 | hgt2
      · push Not at hlt1
        have hr_sq : r.1 ^ 2 < s₁ ^ 2 := pow_lt_pow_left₀ hlt1 r.2.le (by norm_num)
        exact (min_le_left _ _).trans (by dsimp only [u]; rw [abs_of_neg (by linarith)]; linarith)
      · push Not at hgt2
        have hs₂_pos : 0 < s₂ := lt_trans (Real.sqrt_pos.mpr (by positivity)) hs₂_gt
        have hr_sq : s₂ ^ 2 < r.1 ^ 2 := pow_lt_pow_left₀ hgt2 hs₂_pos.le (by norm_num)
        exact (min_le_right _ _).trans (by dsimp only [u]; rw [abs_of_pos (by linarith)]; linarith)
    have hu_sq : δ ^ 2 ≤ (r.1 ^ 2 - μ / a) ^ 2 := by
      have hpow : δ ^ 2 ≤ u ^ 2 := pow_le_pow_left₀ hδ_pos.le hu_ge 2
      rwa [sq_abs] at hpow
    have hsplit_exp :
        Real.exp ((a / (4 * σ ^ 2)) * (r.1 ^ 2 - μ / a) ^ 2) =
          Real.exp ((a / (8 * σ ^ 2)) * (r.1 ^ 2 - μ / a) ^ 2) *
            Real.exp ((a / (8 * σ ^ 2)) * (r.1 ^ 2 - μ / a) ^ 2) := by
      rw [← Real.exp_add]; congr 1; ring
    have htail_exp : 1 ≤
        Real.exp (-c₄ / σ ^ 2) * Real.exp ((a / (8 * σ ^ 2)) * (r.1 ^ 2 - μ / a) ^ 2) := by
      rw [← Real.exp_add, Real.one_le_exp_iff]
      have hmul := mul_le_mul_of_nonneg_left hu_sq (show 0 ≤ a / (8 * σ ^ 2) by positivity)
      have hid : -c₄ / σ ^ 2 + (a / (8 * σ ^ 2)) * δ ^ 2 = 0 := by
        dsimp only [c₄]; field_simp [hσ.ne']; ring
      linarith
    have hu_exp : u ≤ Real.sqrt (4 * σ₀ ^ 2 / a) *
        Real.exp ((a / (8 * σ ^ 2)) * (r.1 ^ 2 - μ / a) ^ 2) := by
      let t : ℝ := Real.sqrt (a / (4 * σ ^ 2)) * u
      have ht_sq : t ^ 2 / 2 = (a / (8 * σ ^ 2)) * (r.1 ^ 2 - μ / a) ^ 2 := by
        dsimp only [t, u]; rw [mul_pow, Real.sq_sqrt (by positivity), sq_abs]
        field_simp [hσ.ne']; ring
      have ht_exp : t ≤ Real.exp ((a / (8 * σ ^ 2)) * (r.1 ^ 2 - μ / a) ^ 2) := by
        rw [← ht_sq]
        exact (show t ≤ t ^ 2 / 2 + 1 by nlinarith [sq_nonneg (t - 1)]).trans
          (Real.add_one_le_exp (t ^ 2 / 2))
      have hrt : Real.sqrt (4 * σ ^ 2 / a) * t = u := by
        dsimp only [t]
        rw [← mul_assoc, ← Real.sqrt_mul (by positivity),
          show (4 * σ ^ 2 / a) * (a / (4 * σ ^ 2)) = 1 by field_simp [ha.ne', hσ.ne'],
          Real.sqrt_one, one_mul]
      have hrt_le : Real.sqrt (4 * σ ^ 2 / a) ≤ Real.sqrt (4 * σ₀ ^ 2 / a) :=
        Real.sqrt_le_sqrt (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hσ.le hσσ₀ 2) zero_le_four) ha.le)
      calc u = Real.sqrt (4 * σ ^ 2 / a) * t := hrt.symm
        _ ≤ Real.sqrt (4 * σ₀ ^ 2 / a) * t :=
            mul_le_mul_of_nonneg_right hrt_le (by dsimp only [t, u]; positivity)
        _ ≤ Real.sqrt (4 * σ₀ ^ 2 / a) *
            Real.exp ((a / (8 * σ ^ 2)) * (r.1 ^ 2 - μ / a) ^ 2) :=
            mul_le_mul_of_nonneg_left ht_exp (Real.sqrt_nonneg _)
    have h1_exp : 1 ≤ Real.exp ((a / (8 * σ ^ 2)) * (r.1 ^ 2 - μ / a) ^ 2) :=
      Real.one_le_exp (by positivity)
    have hlin_u : 1 + r.1 ^ 2 ≤ (1 + μ / a) + u := by
      dsimp only [u]; linarith [le_abs_self (r.1 ^ 2 - μ / a)]
    calc 1 + r.1 ^ 2
      _ ≤ (1 + μ / a) * Real.exp ((a / (8 * σ ^ 2)) * (r.1 ^ 2 - μ / a) ^ 2) +
          Real.sqrt (4 * σ₀ ^ 2 / a) * Real.exp ((a / (8 * σ ^ 2)) * (r.1 ^ 2 - μ / a) ^ 2) := by
          linarith [le_mul_of_one_le_right (show 0 ≤ 1 + μ / a by positivity) h1_exp, hu_exp]
      _ = M * Real.exp ((a / (8 * σ ^ 2)) * (r.1 ^ 2 - μ / a) ^ 2) := by dsimp only [M]; ring
      _ ≤ M * (Real.exp (-c₄ / σ ^ 2) * Real.exp ((a / (8 * σ ^ 2)) * (r.1 ^ 2 - μ / a) ^ 2)) *
          Real.exp ((a / (8 * σ ^ 2)) * (r.1 ^ 2 - μ / a) ^ 2) :=
          mul_le_mul_of_nonneg_right
            (le_mul_of_one_le_right hM_pos.le htail_exp) (Real.exp_nonneg _)
      _ = M * Real.exp (-c₄ / σ ^ 2) *
          Real.exp ((a / (4 * σ ^ 2)) * (r.1 ^ 2 - μ / a) ^ 2) := by rw [hsplit_exp]; ring
  let S : Set (Set.Ioi (0 : ℝ)) := {r | r.1 ∉ Set.Icc s₁ s₂}
  have hS_meas : MeasurableSet S :=
    (measurableSet_Icc.preimage measurable_subtype_coe).compl
  have hrhs_int : IntegrableOn
      (fun r : Set.Ioi (0 : ℝ) ↦
        M * Real.exp (-c₄ / σ ^ 2) * Real.exp ((a / (4 * σ ^ 2)) * (r.1 ^ 2 - μ / a) ^ 2))
      S (radialMeasure μ a σ) :=
    (hexp_int.1.const_mul (M * Real.exp (-c₄ / σ ^ 2))).integrableOn
  have hmono_int := setIntegral_mono_on hp_int.integrableOn hrhs_int hS_meas hdom
  have hsub_int :
      (∫ r : Set.Ioi (0 : ℝ) in S, Real.exp ((a / (4 * σ ^ 2)) * (r.1 ^ 2 - μ / a) ^ 2)
        ∂(radialMeasure μ a σ)) ≤
      ∫ r : Set.Ioi (0 : ℝ), Real.exp ((a / (4 * σ ^ 2)) * (r.1 ^ 2 - μ / a) ^ 2)
        ∂(radialMeasure μ a σ) :=
    setIntegral_le_integral hexp_int.1 (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
  rw [integral_const_mul] at hmono_int
  calc (∫ r : Set.Ioi (0 : ℝ) in S, (1 + r.1 ^ 2) ∂(radialMeasure μ a σ))
    _ ≤ M * Real.exp (-c₄ / σ ^ 2) *
        ∫ r : Set.Ioi (0 : ℝ) in S, Real.exp ((a / (4 * σ ^ 2)) * (r.1 ^ 2 - μ / a) ^ 2)
          ∂(radialMeasure μ a σ) := hmono_int
    _ ≤ M * Real.exp (-c₄ / σ ^ 2) *
        ∫ r : Set.Ioi (0 : ℝ), Real.exp ((a / (4 * σ ^ 2)) * (r.1 ^ 2 - μ / a) ^ 2)
          ∂(radialMeasure μ a σ) :=
        mul_le_mul_of_nonneg_left hsub_int (by positivity)
    _ ≤ M * Real.exp (-c₄ / σ ^ 2) * (2 * Real.sqrt 2) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        rw [← hbound_val]; exact hexp_int.2
    _ = 2 * Real.sqrt 2 * M * Real.exp (-c₄ / σ ^ 2) := by ring

end Papers.arxiv_2312_03962
