module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giacomo Albi, Federica Ferrarese, Claudia
   Totzeck, "Kinetic based optimization enhanced by genetic dynamics", arXiv:2306.09199 (v2),
   https://arxiv.org/abs/2306.09199v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_09199.MeanField
public import Papers.arxiv_2306_09199.VarianceDecomposition

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-!
# Intended-Domain Non-Vacuity Witnesses for GKBO (`arXiv:2306.09199v2`)

This module constructs explicit, non-degenerate joint witnesses on `EuclideanSpace ℝ (Fin 1)`
establishing intended-domain non-vacuity for both the static moment/Hurwitz hypotheses and the
time-dependent classical PDE solution predicate of Giacomo Albi, Federica Ferrarese, and Claudia
Totzeck, *Kinetic based optimization enhanced by genetic dynamics* (`arXiv:2306.09199v2`),
proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. `intervalBoxDensity` and `exists_nondegenerate_gkbo_regime`: explicit piecewise-constant
   two-species densities `(f₀, f₁)` on `EuclideanSpace ℝ (Fin 1)` with distinct species centers
   of mass `M₀ ≠ M₁`, positive subpopulation variances, and positive parameters
   `(α, π_LF, π_FL, ν_F, σ_F)` jointly satisfying `IsNormalizedTwoSpecies`, Remark 5
   (`totalSubpopVariance < totalPopVariance`), and `IsHurwitzMomentParams`.
2. `exists_meanFieldGCBOSolution`: explicit non-trivial, time-dependent `C^∞` Gaussian trajectory
   `(f₀(t), f₁(t))_{t ≥ 0}` with non-constant smooth objective `witnessE(x) = 2 - exp(-‖x‖^2)`
   satisfying `IsMeanFieldGCBOSolution .anisotropic` in the deterministic zero-diffusion
   (`σ_F = 0`, zeroing `matrixDiffusionLaplacian`), equal-species (`f₀ = f₁`, zeroing
   `transitionFollower`/`transitionLeader`), non-equal-rate (`ν_L = 1/2 ≠ ν_F = 1`) regime
   (since the coupled `σ_F > 0` Fokker–Planck PDE has no elementary closed form, while
   `exists_nondegenerate_gkbo_regime` and `Errata.lean` separately witness `σ_F = 1 > 0`,
   `M₀ ≠ M₁`, and `ν_L = ν_F`).
-/

@[expose] public section

namespace Papers.arxiv_2306_09199

open Filter MeasureTheory Set
open scoped BigOperators Matrix Topology

/-! ### 1. Piecewise-constant interval density and static Hurwitz regime witness -/

/-- Explicit piecewise-constant unit-interval density on `EuclideanSpace ℝ (Fin 1)` supported on
`[a, a + 1]` with total mass `ρ > 0`. -/
noncomputable def intervalBoxDensity (a ρ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  if x.ofLp 0 ∈ Icc a (a + 1) then ρ else 0

private lemma volume_slab_one_fin1 (a b : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Icc a b} = ENNReal.ofReal (b - a) := by
  have heq : {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Icc a b} =
      (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm ⁻¹'
        ((fun y : Fin 1 → ℝ ↦ y 0) ⁻¹' Icc a b) := rfl
  rw [heq,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (ι := Fin 1)).measure_preimage
      ((measurable_pi_apply 0) measurableSet_Icc).nullMeasurableSet]
  have hpi : (fun y : Fin 1 → ℝ ↦ y 0) ⁻¹' Icc a b =
      Set.univ.pi fun _ : Fin 1 ↦ Icc a b := by
    ext y; exact ⟨fun h i _ ↦ by fin_cases i; exact h, fun h ↦ h 0 trivial⟩
  rw [hpi]
  exact (Measure.pi_pi (fun _ : Fin 1 ↦ (volume : Measure ℝ))
    (fun _ ↦ Icc a b)).trans (by simp [Real.volume_Icc])

private lemma measurableSet_slab (a b : ℝ) :
    MeasurableSet {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Icc a b} :=
  ((continuous_apply 0).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 1 ↦ ℝ))).measurable
    measurableSet_Icc

/-- Global Lebesgue integrability of `intervalBoxDensity a ρ` on `EuclideanSpace ℝ (Fin 1)`. -/
lemma integrable_intervalBoxDensity (a ρ : ℝ) :
    Integrable (intervalBoxDensity a ρ) volume := by
  rw [show intervalBoxDensity a ρ =
      {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Icc a (a + 1)}.indicator fun _ ↦ ρ from
    funext fun x ↦ by simp [intervalBoxDensity, Set.indicator]]
  exact (integrableOn_const
    (by rw [volume_slab_one_fin1]; exact ENNReal.ofReal_ne_top)).integrable_indicator
    (measurableSet_slab a (a + 1))

/-- Exact total mass `speciesMass (intervalBoxDensity a ρ) = ρ`. -/
lemma speciesMass_intervalBoxDensity (a ρ : ℝ) :
    speciesMass (intervalBoxDensity a ρ) = ρ := by
  rw [speciesMass_def,
    show intervalBoxDensity a ρ =
      {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Icc a (a + 1)}.indicator fun _ ↦ ρ from
    funext fun x ↦ by simp [intervalBoxDensity, Set.indicator],
    integral_indicator (measurableSet_slab a (a + 1)), setIntegral_const, Measure.real,
    volume_slab_one_fin1, ENNReal.toReal_ofReal (by linarith)]
  simp

/-- Polynomial-weighted integrability of `x ↦ ‖x‖ ^ k * intervalBoxDensity a ρ x`. -/
lemma integrable_norm_pow_intervalBoxDensity (a ρ : ℝ) (k : ℕ) :
    Integrable (fun x ↦ ‖x‖ ^ k * intervalBoxDensity a ρ x) volume := by
  rw [show (fun x ↦ ‖x‖ ^ k * intervalBoxDensity a ρ x) =
      Set.indicator {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Icc a (a + 1)}
        (fun x ↦ ‖x‖ ^ k * ρ) from
    funext fun x ↦ by simp [intervalBoxDensity, Set.indicator]]
  refine IntegrableOn.integrable_indicator ?_ (measurableSet_slab a (a + 1))
  have hcomp : IsCompact {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Icc a (a + 1)} := by
    have himg : {x : EuclideanSpace ℝ (Fin 1) | x.ofLp 0 ∈ Icc a (a + 1)} =
        (EuclideanSpace.equiv (Fin 1) ℝ).symm ''
          (Set.univ.pi fun _ : Fin 1 ↦ Icc a (a + 1)) := by
      ext x
      constructor
      · intro hx; exact ⟨x.ofLp, fun i _ ↦ by fin_cases i; exact hx, rfl⟩
      · rintro ⟨y, hy, rfl⟩; exact hy 0 trivial
    rw [himg]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).image
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.continuous
  exact ((continuous_norm.pow k).mul continuous_const).continuousOn.integrableOn_compact hcomp

private lemma integrable_smul_id_of_norm_mul {f : EuclideanSpace ℝ (Fin 1) → ℝ}
    (hf_nn : ∀ x, 0 ≤ f x) (hf_int : Integrable f volume)
    (hm1 : Integrable (fun x ↦ ‖x‖ * f x) volume) :
    Integrable (fun x ↦ f x • x) volume :=
  hm1.mono' (hf_int.aestronglyMeasurable.smul aestronglyMeasurable_id)
    (ae_of_all _ fun x ↦ by rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hf_nn x), mul_comm])

/-- Joint intended-domain non-vacuity witness: there exist non-degenerate two-species densities
`(f₀, f₁)` on `EuclideanSpace ℝ (Fin 1)` with distinct species means `M₀ ≠ M₁` and positive
parameters `(α, π_LF, π_FL, ν_F, σ_F)` jointly satisfying `IsNormalizedTwoSpecies`, Remark 5
(`totalSubpopVariance < totalPopVariance`), and `IsHurwitzMomentParams`. -/
theorem exists_nondegenerate_gkbo_regime :
    ∃ (f₀ f₁ : EuclideanSpace ℝ (Fin 1) → ℝ)
      (α π_LF π_FL ν_F σ_F eMin eMax : ℝ),
      0 < α ∧ 0 < π_LF ∧ 0 < π_FL ∧ 0 < ν_F ∧ 0 < σ_F ∧
      0 < eMin ∧ eMin ≤ eMax ∧
      IsNormalizedTwoSpecies f₀ f₁
        (stationaryFollowerFraction π_LF π_FL)
        (stationaryLeaderFraction π_LF π_FL) ∧
      normFirstMoment (stationaryFollowerFraction π_LF π_FL) f₀ ≠
        normFirstMoment (stationaryLeaderFraction π_LF π_FL) f₁ ∧
      totalSubpopVariance
          (stationaryFollowerFraction π_LF π_FL)
          (stationaryLeaderFraction π_LF π_FL) f₀ f₁ <
        totalPopVariance f₀ f₁ ∧
      IsHurwitzMomentParams .anisotropic 1 α π_LF π_FL ν_F σ_F eMin eMax := by
  let f₀ : EuclideanSpace ℝ (Fin 1) → ℝ := intervalBoxDensity 0 (1 / 2)
  let f₁ : EuclideanSpace ℝ (Fin 1) → ℝ := intervalBoxDensity 2 (1 / 2)
  have hρ₀ : stationaryFollowerFraction 1 1 = 1 / 2 := by
    rw [stationaryFollowerFraction_def]; norm_num
  have hρ₁ : stationaryLeaderFraction 1 1 = 1 / 2 := by rw [stationaryLeaderFraction_def]; norm_num
  have hnorm : IsNormalizedTwoSpecies f₀ f₁
      (stationaryFollowerFraction 1 1) (stationaryLeaderFraction 1 1) :=
    { ρ₀_pos := by rw [hρ₀]; norm_num
      ρ₁_pos := by rw [hρ₁]; norm_num
      sum_eq_one := by rw [hρ₀, hρ₁]; norm_num
      f₀_nonneg := fun x ↦ by dsimp [f₀, intervalBoxDensity]; split_ifs <;> norm_num
      f₁_nonneg := fun x ↦ by dsimp [f₁, intervalBoxDensity]; split_ifs <;> norm_num
      integrable_f₀ := integrable_intervalBoxDensity 0 (1 / 2)
      integrable_f₁ := integrable_intervalBoxDensity 2 (1 / 2)
      mass_f₀_eq := by rw [hρ₀]; exact speciesMass_intervalBoxDensity 0 (1 / 2)
      mass_f₁_eq := by rw [hρ₁]; exact speciesMass_intervalBoxDensity 2 (1 / 2) }
  have hm1₀ : Integrable (fun x ↦ ‖x‖ * f₀ x) volume := by
    simpa only [pow_one] using integrable_norm_pow_intervalBoxDensity 0 (1 / 2) 1
  have hm1₁ : Integrable (fun x ↦ ‖x‖ * f₁ x) volume := by
    simpa only [pow_one] using integrable_norm_pow_intervalBoxDensity 2 (1 / 2) 1
  have hm2₀ := integrable_norm_pow_intervalBoxDensity 0 (1 / 2) 2
  have hm2₁ := integrable_norm_pow_intervalBoxDensity 2 (1 / 2) 2
  have hne : normFirstMoment (stationaryFollowerFraction 1 1) f₀ ≠
      normFirstMoment (stationaryLeaderFraction 1 1) f₁ := by
    intro heq
    let eval0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0
    have hint0_vec := integrable_smul_id_of_norm_mul hnorm.f₀_nonneg hnorm.integrable_f₀ hm1₀
    have hint1_vec := integrable_smul_id_of_norm_mul hnorm.f₁_nonneg hnorm.integrable_f₁ hm1₁
    have hupper0 : ∫ x, f₀ x * x.ofLp 0 ∂volume ≤ 1 / 2 := by
      calc
        ∫ x, f₀ x * x.ofLp 0 ∂volume ≤ ∫ x, f₀ x ∂volume := by
          refine integral_mono (eval0.integrable_comp hint0_vec) hnorm.integrable_f₀ fun x ↦ ?_
          dsimp [f₀, intervalBoxDensity]
          split_ifs with hx
          · nlinarith [hx.1, hx.2]
          · simp
        _ = 1 / 2 := speciesMass_intervalBoxDensity 0 (1 / 2)
    have hlower1 : (1 : ℝ) ≤ ∫ x, f₁ x * x.ofLp 0 ∂volume := by
      calc
        (1 : ℝ) = ∫ x, 2 * f₁ x ∂volume := by
          rw [integral_const_mul, ← speciesMass_def, speciesMass_intervalBoxDensity]
          norm_num
        _ ≤ ∫ x, f₁ x * x.ofLp 0 ∂volume := by
          refine integral_mono (hnorm.integrable_f₁.const_mul 2)
            (eval0.integrable_comp hint1_vec) fun x ↦ ?_
          dsimp [f₁, intervalBoxDensity]
          split_ifs with hx
          · nlinarith [hx.1]
          · simp
    have hc := congrArg eval0 heq
    rw [normFirstMoment_def, normFirstMoment_def, firstMoment_def, firstMoment_def,
      hρ₀, hρ₁, map_smul, map_smul, ← eval0.integral_comp_comm hint0_vec,
      ← eval0.integral_comp_comm hint1_vec] at hc
    dsimp [eval0] at hc
    linarith
  refine ⟨f₀, f₁, 1 / 10, 1, 1, 10, 1, 1, 2,
    by norm_num, zero_lt_one, zero_lt_one, by norm_num, zero_lt_one,
    zero_lt_one, by norm_num, hnorm, hne,
    remark5_totalSubpopVariance_lt_totalPopVariance hnorm hm1₀ hm1₁ hm2₀ hm2₁ hne, ?_⟩
  have hb : gibbsUpperFactor (1 / 10) 1 2 = Real.exp (1 / 10) := by
    rw [gibbsUpperFactor_def]; norm_num
  have hb_gt : 1 < Real.exp (1 / 10) := Real.one_lt_exp_iff.mpr (by norm_num)
  have hb_le : Real.exp (1 / 10) ≤ 10 / 9 := by
    have h1 : (9 / 10 : ℝ) ≤ Real.exp (-(1 / 10)) := by
      linarith [Real.add_one_le_exp (-(1 / 10 : ℝ))]
    rw [show Real.exp (1 / 10) = (Real.exp (-(1 / 10)))⁻¹ by rw [Real.exp_neg, inv_inv]]
    exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
  have hσ : effectiveDiffusionCoeff .anisotropic 1 1 (1 / 10) 1 2 = Real.exp (1 / 10) := by
    rw [effectiveDiffusionCoeff_def, gibbsUpperFactor_def, diffusionDimFactor_anisotropic]
    norm_num
  refine
    { diag_variance_pos := by rw [hσ]; linarith
      diag_mean_pos := by norm_num
      det_pos := by
        rw [hσ, hρ₀, hρ₁, hb]
        have h1 : 0 ≤ Real.exp (1 / 10) * (1 / 2) * (1 / 2) + 1 * (1 / 2) + 1 * (1 / 2) ∧
            Real.exp (1 / 10) * (1 / 2) * (1 / 2) + 1 * (1 / 2) + 1 * (1 / 2) < 2 := by
          constructor <;> linarith
        have h2 : 0 ≤ 10 ^ 2 * (Real.exp (1 / 10) - 1) / ((1 + 1 + 10) * (1 / 2) ^ 2) ∧
            10 ^ 2 * (Real.exp (1 / 10) - 1) / ((1 + 1 + 10) * (1 / 2) ^ 2) < 4 := by
          constructor <;> linarith
        nlinarith [h1.1, h1.2, h2.1, h2.2] }

private noncomputable def proj0 : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 1 ↦ ℝ) 0

private lemma norm_proj0_le : ‖proj0‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by
    rw [one_mul]; exact PiLp.norm_apply_le x 0

/-- Smooth bounded non-constant positive objective `E(x) = 1 + δ sin(x₀)` on
`EuclideanSpace ℝ (Fin 1)` used to witness well-preparedness in Proposition 2. -/
noncomputable def sinPerturbedEnergy (δ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  1 + δ * Real.sin (x.ofLp 0)

private lemma hasFDerivAt_sinPerturbedEnergy (δ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (sinPerturbedEnergy δ) ((δ * Real.cos (proj0 x)) • proj0) x :=
  (((Real.hasDerivAt_sin (proj0 x)).const_mul δ).const_add 1).comp_hasFDerivAt x
    proj0.hasFDerivAt

/-- Uniform amplitude bounds `1 - |δ| ≤ sinPerturbedEnergy δ x ≤ 1 + |δ|`. -/
lemma sinPerturbedEnergy_bounds (δ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    1 - |δ| ≤ sinPerturbedEnergy δ x ∧ sinPerturbedEnergy δ x ≤ 1 + |δ| := by
  have hmul : |δ * Real.sin (x.ofLp 0)| ≤ |δ| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg δ) (Real.abs_sin_le_one (x.ofLp 0))
  obtain ⟨hlo, hhi⟩ := abs_le.mp hmul
  dsimp [sinPerturbedEnergy]
  exact ⟨by linarith, by linarith⟩

/-- Second-order continuous differentiability of `sinPerturbedEnergy δ`. -/
lemma contDiff_sinPerturbedEnergy (δ : ℝ) : ContDiff ℝ 2 (sinPerturbedEnergy δ) := by
  change ContDiff ℝ 2 (fun x ↦ 1 + δ * Real.sin (proj0 x))
  exact contDiff_const.add (contDiff_const.mul (Real.contDiff_sin.comp proj0.contDiff))

/-- First-derivative operator norm bound `‖D(sinPerturbedEnergy δ)(x)‖ ≤ |δ|`. -/
lemma norm_fderiv_sinPerturbedEnergy_le (δ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ‖fderiv ℝ (sinPerturbedEnergy δ) x‖ ≤ |δ| := by
  rw [(hasFDerivAt_sinPerturbedEnergy δ x).fderiv]
  refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
  rw [Real.norm_eq_abs, abs_mul]
  calc
    |δ| * |Real.cos (proj0 x)| * ‖proj0‖
      ≤ |δ| * 1 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (abs_nonneg δ))
          norm_proj0_le (norm_nonneg _) (by positivity)
    _ = |δ| := by ring

/-- Second-derivative operator norm bound `‖D²(sinPerturbedEnergy δ)(x)‖ ≤ |δ|`. -/
lemma norm_fderiv2_sinPerturbedEnergy_le (δ : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    ‖fderiv ℝ (fderiv ℝ (sinPerturbedEnergy δ)) x‖ ≤ |δ| := by
  have hf : fderiv ℝ (sinPerturbedEnergy δ) = fun y ↦ (δ * Real.cos (proj0 y)) • proj0 :=
    funext fun y ↦ (hasFDerivAt_sinPerturbedEnergy δ y).fderiv
  have hcos : HasFDerivAt (fun y ↦ δ * Real.cos (proj0 y))
      ((-(δ * Real.sin (proj0 x))) • proj0) x := by
    have hd := ((Real.hasDerivAt_cos (proj0 x)).const_mul δ).comp_hasFDerivAt x proj0.hasFDerivAt
    rwa [show δ * -Real.sin (proj0 x) = -(δ * Real.sin (proj0 x)) by ring] at hd
  have h2 : HasFDerivAt (fderiv ℝ (sinPerturbedEnergy δ))
      (((-(δ * Real.sin (proj0 x))) • proj0).smulRight proj0) x := by
    rw [hf]
    exact hcos.smul_const proj0
  rw [h2.fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg δ) fun u ↦ ?_
  rw [ContinuousLinearMap.smulRight_apply, smul_apply, smul_eq_mul, norm_smul,
    Real.norm_eq_abs, abs_mul, abs_neg, abs_mul]
  calc
    |δ| * |Real.sin (proj0 x)| * |proj0 u| * ‖proj0‖
      ≤ |δ| * 1 * ‖u‖ * 1 := by
        refine mul_le_mul ?_ norm_proj0_le (norm_nonneg _) (by positivity)
        refine mul_le_mul ?_ (PiLp.norm_apply_le u 0) (abs_nonneg _) (by positivity)
        exact mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg δ)
    _ = |δ| * ‖u‖ := by ring

/-- Non-constancy of `sinPerturbedEnergy δ` whenever `δ ≠ 0`. -/
lemma sinPerturbedEnergy_nontrivial {δ : ℝ} (hδ : δ ≠ 0) :
    ∃ x y : EuclideanSpace ℝ (Fin 1), sinPerturbedEnergy δ x ≠ sinPerturbedEnergy δ y := by
  refine ⟨0, (Real.pi / 2) • EuclideanSpace.single (0 : Fin 1) (1 : ℝ), ?_⟩
  simp only [sinPerturbedEnergy, Fin.isValue, PiLp.zero_apply, Real.sin_zero, mul_zero, add_zero,
    EuclideanSpace.single, PiLp.smul_apply, PiLp.single_eq_same, smul_eq_mul, mul_one,
    Real.sin_pi_div_two, ne_eq, left_eq_add]
  exact hδ

/-! ### 2. Non-trivial time-dependent `C^∞` Gaussian PDE witness -/

/-- Non-constant smooth bounded objective `E(x) = 2 - exp(-‖x‖^2)` on `EuclideanSpace ℝ (Fin 1)`. -/
noncomputable def witnessE (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  2 - Real.exp (-‖x‖ ^ 2)

/-- Time-varying Gaussian density `f(t, x) = (1/2) exp(t) (2π)^{-1/2} exp(-exp(2t) ‖x‖^2 / 2)`. -/
noncomputable def witnessF (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : ℝ :=
  (1 / 2 : ℝ) * Real.exp t * (1 / Real.sqrt (2 * Real.pi)) *
    Real.exp (-(Real.exp (2 * t)) * ‖x‖ ^ 2 / 2)

private def e1 : EuclideanSpace ℝ (Fin 1) ≃ᵐ ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 1 → ℝ)).symm.trans (MeasurableEquiv.funUnique (Fin 1) ℝ)

private lemma measurePreserving_e1 : MeasurePreserving e1 volume volume :=
  (MeasureTheory.volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

private lemma norm_sq_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ ^ 2 = (e1 x) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]; rfl

private lemma norm_fin1 (x : EuclideanSpace ℝ (Fin 1)) : ‖x‖ = |e1 x| := by
  calc
    ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
    _ = Real.sqrt ((e1 x) ^ 2) := by rw [norm_sq_fin1]
    _ = |e1 x| := Real.sqrt_sq_eq_abs _

private lemma integrable_norm_pow_mul_exp_neg_mul_sq {b : ℝ} (hb : 0 < b) (m : ℕ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ m * Real.exp (-b * ‖x‖ ^ 2)) volume := by
  have hm_gt : (-1 : ℝ) < (m : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) m]
  have hIoi : IntegrableOn (fun u : ℝ ↦ |u| ^ m * Real.exp (-b * u ^ 2)) (Ioi 0) :=
    (integrableOn_rpow_mul_exp_neg_mul_sq hb hm_gt).congr_fun
      (fun u (hu : 0 < u) ↦ by dsimp only; rw [Real.rpow_natCast, abs_of_pos hu]) measurableSet_Ioi
  have h1 : Integrable (fun u : ℝ ↦ |u| ^ m * Real.exp (-b * u ^ 2)) volume := by
    rw [← integrableOn_univ, ← @Iio_union_Ici _ _ (0 : ℝ), integrableOn_union,
      integrableOn_Ici_iff_integrableOn_Ioi]
    refine ⟨?_, hIoi⟩
    rw [← (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (Homeomorph.neg ℝ).measurableEmbedding]
    simpa only [Function.comp_def, abs_neg, neg_sq, neg_preimage, neg_Iio, neg_zero] using hIoi
  exact ((measurePreserving_e1.integrable_comp_emb e1.measurableEmbedding).mpr h1).congr
    (ae_of_all _ fun x ↦ by simp only [Function.comp_apply, norm_fin1, sq_abs])

private lemma witnessF_nonneg (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) : 0 ≤ witnessF t x := by
  unfold witnessF; positivity

private lemma witnessF_eq_mul_exp (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    witnessF t x =
      ((1 / 2 : ℝ) * Real.exp t * (1 / Real.sqrt (2 * Real.pi))) *
        Real.exp (-(Real.exp (2 * t) / 2) * ‖x‖ ^ 2) := by
  unfold witnessF; ring_nf

private lemma integrable_poly_witnessF (t : ℝ) (m : ℕ) :
    Integrable (fun x ↦ ‖x‖ ^ m * witnessF t x) volume := by
  refine ((integrable_norm_pow_mul_exp_neg_mul_sq (by positivity : 0 < Real.exp (2 * t) / 2)
    m).const_mul ((1 / 2 : ℝ) * Real.exp t * (1 / Real.sqrt (2 * Real.pi)))).congr
    (ae_of_all _ fun x ↦ ?_)
  dsimp only; rw [witnessF_eq_mul_exp t x]; ring

private lemma integrable_one_add_pow_witnessF (t : ℝ) (m : ℕ) :
    Integrable (fun x ↦ (1 + ‖x‖ ^ m) * witnessF t x) volume :=
  ((integrable_poly_witnessF t 0).add (integrable_poly_witnessF t m)).congr
    (ae_of_all _ fun x ↦ by dsimp only [Pi.add_apply]; ring)

private lemma integrable_poly_mul_of_le_quad_witnessF (t : ℝ) {k : ℕ} (hk : k ≤ 4)
    {g : EuclideanSpace ℝ (Fin 1) → ℝ} (hm : AEStronglyMeasurable g volume)
    (M : ℝ) (hM : 0 ≤ M) (hle : ∀ x, |g x| ≤ M * (1 + ‖x‖ ^ 2) * witnessF t x) :
    Integrable (fun x ↦ (1 + ‖x‖ ^ k) * g x) volume := by
  have hm' : AEStronglyMeasurable (fun x ↦ (1 + ‖x‖ ^ k) * g x) volume :=
    (continuous_const.add (continuous_norm.pow k)).aestronglyMeasurable.mul hm
  refine ((integrable_one_add_pow_witnessF t 6).const_mul (4 * M)).mono' hm'
    (ae_of_all _ fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 + ‖x‖ ^ k)]
  have hk6 : ‖x‖ ^ k ≤ 1 + ‖x‖ ^ 6 := pow_le_one_add_pow (norm_nonneg x) (by omega)
  have h26 : ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ 6 := pow_le_one_add_pow (norm_nonneg x) (by norm_num)
  have hk2 : ‖x‖ ^ (k + 2) ≤ 1 + ‖x‖ ^ 6 := pow_le_one_add_pow (norm_nonneg x) (by omega)
  have h6nn : 0 ≤ ‖x‖ ^ 6 := pow_nonneg (norm_nonneg x) 6
  have hpoly : (1 + ‖x‖ ^ k) * (1 + ‖x‖ ^ 2) ≤ 4 * (1 + ‖x‖ ^ 6) := by
    rw [show (1 + ‖x‖ ^ k) * (1 + ‖x‖ ^ 2) = 1 + ‖x‖ ^ k + ‖x‖ ^ 2 + ‖x‖ ^ (k + 2) from by
      rw [pow_add]; ring]
    linarith
  have h1 := mul_le_mul_of_nonneg_left (hle x) (by positivity : 0 ≤ 1 + ‖x‖ ^ k)
  have h2 := mul_le_mul_of_nonneg_right hpoly (mul_nonneg hM (witnessF_nonneg t x))
  linarith

private lemma speciesMass_witnessF (t : ℝ) : speciesMass (witnessF t) = 1 / 2 := by
  rw [speciesMass_def]
  set c : ℝ := (1 / 2 : ℝ) * Real.exp t * (1 / Real.sqrt (2 * Real.pi))
  set b : ℝ := Real.exp (2 * t) / 2
  have hcomp : ∫ x, witnessF t x ∂volume = ∫ u : ℝ, c * Real.exp (-b * u ^ 2) ∂volume := by
    simpa only [witnessF_eq_mul_exp, norm_sq_fin1] using
      measurePreserving_e1.integral_comp' (fun u : ℝ ↦ c * Real.exp (-b * u ^ 2))
  rw [hcomp, integral_const_mul, integral_gaussian b]
  have hsqrt : Real.sqrt (Real.pi / b) = Real.sqrt (2 * Real.pi) * (Real.exp t)⁻¹ := by
    have hdiv : Real.pi / b = (2 * Real.pi) * (Real.exp t)⁻¹ ^ 2 := by
      have hexp2 : Real.exp (2 * t) = Real.exp t ^ 2 := by rw [two_mul, Real.exp_add, sq]
      simp only [b, hexp2]; field_simp
    rw [hdiv, Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  have hexp_ne : Real.exp t ≠ 0 := Real.exp_ne_zero t
  have hpi_ne : Real.sqrt (2 * Real.pi) ≠ 0 := Real.sqrt_ne_zero'.mpr (by positivity)
  simp only [c]; field_simp

private lemma isNormalizedTwoSpecies_witness (t : ℝ) :
    IsNormalizedTwoSpecies (witnessF t) (witnessF t)
      (stationaryFollowerFraction 1 1) (stationaryLeaderFraction 1 1) := by
  have hρ₀ : stationaryFollowerFraction 1 1 = 1 / 2 := by
    rw [stationaryFollowerFraction_def]; norm_num
  have hρ₁ : stationaryLeaderFraction 1 1 = 1 / 2 := by
    rw [stationaryLeaderFraction_def]; norm_num
  have hint : Integrable (witnessF t) volume := by
    simpa only [pow_zero, one_mul] using integrable_poly_witnessF t 0
  exact
    { ρ₀_pos := by rw [hρ₀]; norm_num
      ρ₁_pos := by rw [hρ₁]; norm_num
      sum_eq_one := by rw [hρ₀, hρ₁]; norm_num
      f₀_nonneg := witnessF_nonneg t
      f₁_nonneg := witnessF_nonneg t
      integrable_f₀ := hint
      integrable_f₁ := hint
      mass_f₀_eq := by rw [hρ₀]; exact speciesMass_witnessF t
      mass_f₁_eq := by rw [hρ₁]; exact speciesMass_witnessF t }

private lemma integral_eq_zero_of_neg_eq {d : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    {h : EuclideanSpace ℝ (Fin d) → F} (hneg : ∀ x, h (-x) = -h x) :
    ∫ x, h x ∂volume = 0 := by
  have h1 : ∫ x, h (-x) ∂volume = ∫ x, h x ∂volume := by
    have hs := Measure.integral_comp_smul (volume : Measure (EuclideanSpace ℝ (Fin d))) h (-1 : ℝ)
    simp only [neg_one_smul, abs_inv, abs_pow, abs_neg, abs_one, one_pow, inv_one, one_smul] at hs
    exact hs
  have h2 : ∫ x, h (-x) ∂volume = - ∫ x, h x ∂volume := by
    simp_rw [hneg]; exact integral_neg h
  have hsum : (2 : ℝ) • ∫ x, h x ∂volume = 0 := by
    rw [two_smul]
    calc
      (∫ x, h x ∂volume) + ∫ x, h x ∂volume
        = (∫ x, h x ∂volume) + ∫ x, h (-x) ∂volume := by rw [h1]
      _ = (∫ x, h x ∂volume) + -(∫ x, h x ∂volume) := by rw [h2]
      _ = 0 := add_neg_cancel _
  exact (smul_eq_zero.mp hsum).resolve_left (by norm_num)

private lemma witnessF_neg (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    witnessF t (-x) = witnessF t x := by simp only [witnessF, norm_neg]

private lemma witnessE_neg (x : EuclideanSpace ℝ (Fin 1)) :
    witnessE (-x) = witnessE x := by simp only [witnessE, norm_neg]

private lemma firstMoment_witnessF_eq_zero (t : ℝ) : firstMoment (witnessF t) = 0 :=
  firstMoment_def (witnessF t) ▸
    integral_eq_zero_of_neg_eq fun x ↦ by rw [witnessF_neg, smul_neg]

private lemma weightedConsensusPoint_witness_eq_zero (t : ℝ) :
    weightedConsensusPoint witnessE 1 (totalDensity (witnessF t) (witnessF t)) = 0 := by
  rw [weightedConsensusPoint_def,
    integral_eq_zero_of_neg_eq fun x ↦ by
      simp only [totalDensity_def, witnessE_neg, witnessF_neg, smul_neg],
    smul_zero]

private lemma contDiff_witnessF (t : ℝ) : ContDiff ℝ ⊤ (witnessF t) := by
  rw [show witnessF t = fun x : EuclideanSpace ℝ (Fin 1) ↦
      ((1 / 2 : ℝ) * Real.exp t * (1 / Real.sqrt (2 * Real.pi))) *
        Real.exp (-(Real.exp (2 * t) / 2) * ‖x‖ ^ 2) from funext (witnessF_eq_mul_exp t)]
  exact contDiff_const.mul ((contDiff_const.mul (contDiff_id.norm_sq (𝕜 := ℝ))).exp)

private lemma hasFDerivAt_witnessF (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    HasFDerivAt (witnessF t) ((-Real.exp (2 * t) * witnessF t x) • innerSL ℝ x) x := by
  have hd_sq : Differentiable ℝ (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2) :=
    (contDiff_id.norm_sq (𝕜 := ℝ) (n := 2)).differentiable (by norm_num)
  have hsq : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ ‖y‖ ^ 2) (2 • innerSL ℝ x) x := by
    simpa only [fderiv_norm_sq_apply] using (hd_sq x).hasFDerivAt
  have hmul : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 1) ↦ -(Real.exp (2 * t) / 2) * ‖y‖ ^ 2)
      ((-Real.exp (2 * t)) • innerSL ℝ x) x := by
    have hsm := hsq.const_smul (-(Real.exp (2 * t) / 2))
    rwa [show (-(Real.exp (2 * t) / 2)) • (2 • innerSL ℝ x) = (-Real.exp (2 * t)) • innerSL ℝ x
      by ext v; simp only [smul_apply, smul_eq_mul]; ring] at hsm
  have hfull := hmul.exp.const_smul ((1 / 2 : ℝ) * Real.exp t * (1 / Real.sqrt (2 * Real.pi)))
  have hfun :
      ((1 / 2 : ℝ) * Real.exp t * (1 / Real.sqrt (2 * Real.pi))) •
        (fun y : EuclideanSpace ℝ (Fin 1) ↦ Real.exp (-(Real.exp (2 * t) / 2) * ‖y‖ ^ 2)) =
      witnessF t :=
    funext fun y ↦ (witnessF_eq_mul_exp t y).symm
  have hder :
      ((1 / 2 : ℝ) * Real.exp t * (1 / Real.sqrt (2 * Real.pi))) •
        (Real.exp (-(Real.exp (2 * t) / 2) * ‖x‖ ^ 2) • ((-Real.exp (2 * t)) • innerSL ℝ x)) =
      (-Real.exp (2 * t) * witnessF t x) • innerSL ℝ x := by
    ext v; rw [witnessF_eq_mul_exp t x]; simp only [smul_apply, smul_eq_mul]; ring
  rwa [hfun, hder] at hfull

private lemma fderiv_witnessF_eq (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    fderiv ℝ (witnessF t) x = (-Real.exp (2 * t) * witnessF t x) • innerSL ℝ x :=
  (hasFDerivAt_witnessF t x).fderiv

private lemma integrable_fderiv_witnessF_weighted (t : ℝ) {k : ℕ} (hk : k ≤ 4) :
    Integrable (fun x ↦ (1 + ‖x‖ ^ k) * ‖fderiv ℝ (witnessF t) x‖) volume := by
  refine integrable_poly_mul_of_le_quad_witnessF t hk
    (((contDiff_witnessF t).continuous_fderiv (by norm_num)).norm).aestronglyMeasurable
    (Real.exp (2 * t)) (Real.exp_pos _).le fun x ↦ ?_
  rw [abs_of_nonneg (norm_nonneg _), fderiv_witnessF_eq t x, norm_smul, innerSL_apply_norm,
    Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (witnessF_nonneg t x)]
  have hx : ‖x‖ ≤ 1 + ‖x‖ ^ 2 := by
    simpa only [pow_one] using pow_le_one_add_pow (norm_nonneg x) (by norm_num : 1 ≤ 2)
  have he : 0 ≤ Real.exp (2 * t) := (Real.exp_pos _).le
  have hw : 0 ≤ witnessF t x := witnessF_nonneg t x
  calc
    Real.exp (2 * t) * witnessF t x * ‖x‖
      ≤ Real.exp (2 * t) * witnessF t x * (1 + ‖x‖ ^ 2) := by gcongr
    _ = Real.exp (2 * t) * (1 + ‖x‖ ^ 2) * witnessF t x := by ring

private lemma integrable_fderiv2_witnessF (t : ℝ) :
    Integrable (fun x ↦ (1 + ‖x‖ ^ 4) * ‖fderiv ℝ (fderiv ℝ (witnessF t)) x‖) volume := by
  let E1 := EuclideanSpace ℝ (Fin 1)
  let innerL : E1 →L[ℝ] E1 →L[ℝ] ℝ :=
    { toFun := fun y ↦ innerSL ℝ y
      map_add' := fun x y ↦ map_add (innerSL ℝ) x y
      map_smul' := fun r x ↦ by ext v; simp
      cont := (innerSL ℝ).continuous }
  have hinnerL_norm : ‖innerL‖ ≤ 1 :=
    ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u ↦ by
      rw [one_mul]; exact (innerSL_apply_norm (𝕜 := ℝ) (E := E1) u).le
  have hsmulRight_le : ∀ (L : E1 →L[ℝ] ℝ) (v : E1 →L[ℝ] ℝ), ‖L.smulRight v‖ ≤ ‖L‖ * ‖v‖ :=
    fun L v ↦ ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun u ↦ by
      simp only [ContinuousLinearMap.smulRight_apply, norm_smul]
      exact (mul_le_mul_of_nonneg_right (L.le_opNorm u) (norm_nonneg v)).trans_eq (by ring)
  have h1 : ContDiff ℝ 1 (fderiv ℝ (witnessF t)) :=
    ((contDiff_witnessF t).of_le (by norm_num)).fderiv_right
      (by norm_num : (1 : WithTop ℕ∞) + 1 ≤ 2)
  refine integrable_poly_mul_of_le_quad_witnessF t le_rfl
    ((h1.continuous_fderiv (by norm_num)).norm).aestronglyMeasurable
    (Real.exp (2 * t) ^ 2 + Real.exp (2 * t)) (by positivity) fun x ↦ ?_
  have hprod := ((hasFDerivAt_witnessF t x).const_smul (-Real.exp (2 * t))).smul innerL.hasFDerivAt
  have hfd2 : fderiv ℝ (fderiv ℝ (witnessF t)) x =
      ((-Real.exp (2 * t) * witnessF t x) • innerL) +
        ((-Real.exp (2 * t)) • fderiv ℝ (witnessF t) x).smulRight (innerSL ℝ x) := by
    rw [show fderiv ℝ (witnessF t) =
        fun y : E1 ↦ (-Real.exp (2 * t) * witnessF t y) • innerL y from
      funext (fderiv_witnessF_eq t)]
    exact hprod.fderiv
  have ha : ‖((-Real.exp (2 * t)) • fderiv ℝ (witnessF t) x).smulRight (innerSL ℝ x)‖ ≤
      Real.exp (2 * t) ^ 2 * witnessF t x * ‖x‖ ^ 2 := by
    refine (hsmulRight_le _ _).trans ?_
    simp only [norm_smul, fderiv_witnessF_eq t x, innerSL_apply_norm, Real.norm_eq_abs, abs_mul,
      abs_neg, abs_of_pos (Real.exp_pos _), abs_of_nonneg (witnessF_nonneg t x)]
    nlinarith [witnessF_nonneg t x, sq_nonneg ‖x‖]
  have hbn : ‖(-Real.exp (2 * t) * witnessF t x) • innerL‖ ≤ Real.exp (2 * t) * witnessF t x := by
    refine (ContinuousLinearMap.opNorm_smul_le _ _).trans ?_
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (witnessF_nonneg t x)]
    exact mul_le_of_le_one_right (mul_nonneg (Real.exp_pos _).le (witnessF_nonneg t x))
      hinnerL_norm
  rw [abs_of_nonneg (norm_nonneg (fderiv ℝ (fderiv ℝ (witnessF t)) x)), hfd2, add_comm]
  have hw := witnessF_nonneg t x
  have h1' : Real.exp (2 * t) ^ 2 * witnessF t x * ‖x‖ ^ 2 ≤
      Real.exp (2 * t) ^ 2 * witnessF t x * (1 + ‖x‖ ^ 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (sq_nonneg _) hw)
  have h2' : Real.exp (2 * t) * witnessF t x ≤
      Real.exp (2 * t) * witnessF t x * (1 + ‖x‖ ^ 2) :=
    le_mul_of_one_le_right (mul_nonneg (Real.exp_pos _).le hw) (by linarith [sq_nonneg ‖x‖])
  have hadd : ‖((-Real.exp (2 * t)) • fderiv ℝ (witnessF t) x).smulRight (innerSL ℝ x) +
      (-Real.exp (2 * t) * witnessF t x) • innerL‖ ≤
      Real.exp (2 * t) ^ 2 * witnessF t x * ‖x‖ ^ 2 + Real.exp (2 * t) * witnessF t x :=
    (norm_add_le _ _).trans (add_le_add ha hbn)
  linarith

private lemma divergenceField_witness (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    divergenceField (fun y ↦ witnessF t y • ((0 : EuclideanSpace ℝ (Fin 1)) - y)) x =
      -(witnessF t x * (1 - Real.exp (2 * t) * ‖x‖ ^ 2)) := by
  let E1 := EuclideanSpace ℝ (Fin 1)
  let e₀ : E1 := EuclideanSpace.single (0 : Fin 1) (1 : ℝ)
  have hsub : HasFDerivAt (fun y : E1 ↦ (0 : E1) - y) (-ContinuousLinearMap.id ℝ E1) x := by
    simpa using (hasFDerivAt_id x).const_sub (0 : E1)
  have hV : HasFDerivAt (fun y : E1 ↦ witnessF t y • ((0 : E1) - y))
      (witnessF t x • (-ContinuousLinearMap.id ℝ E1) +
        (fderiv ℝ (witnessF t) x).smulRight ((0 : E1) - x)) x :=
    (hasFDerivAt_witnessF t x).fderiv ▸ (hasFDerivAt_witnessF t x).smul hsub
  have he₀_sq : inner ℝ e₀ e₀ = (1 : ℝ) := by
    rw [EuclideanSpace.inner_single_right]; simp [e₀]
  have hxe₀ : (inner ℝ x e₀) ^ 2 = ‖x‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
      EuclideanSpace.inner_single_right]
    simp
  rw [divergenceField_def, Fin.sum_univ_one, hV.fderiv]
  change inner ℝ
      ((witnessF t x • (-ContinuousLinearMap.id ℝ E1) +
        (fderiv ℝ (witnessF t) x).smulRight ((0 : E1) - x)) e₀) e₀ =
    -(witnessF t x * (1 - Real.exp (2 * t) * ‖x‖ ^ 2))
  simp only [add_apply, smul_apply, neg_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply, inner_add_left, inner_smul_left, inner_neg_left,
    conj_trivial, zero_sub, smul_neg, he₀_sq]
  rw [fderiv_witnessF_eq t x]
  simp only [smul_apply, innerSL_apply_apply, smul_eq_mul]
  rw [mul_assoc, ← sq (inner ℝ x e₀), hxe₀]
  ring

private lemma witness_followerRHS_eq (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    followerRHS .anisotropic (fun _ ↦ 1) (fun _ ↦ 1) 1 0
      (normFirstMoment (stationaryLeaderFraction 1 1) (witnessF t))
      (weightedConsensusPoint witnessE 1 (totalDensity (witnessF t) (witnessF t)))
      (witnessF t) (witnessF t) x =
    witnessF t x * (1 - Real.exp (2 * t) * ‖x‖ ^ 2) := by
  rw [followerRHS_def, transitionFollower_def, normFirstMoment_def, firstMoment_witnessF_eq_zero,
    smul_zero, weightedConsensusPoint_witness_eq_zero, divergenceField_witness]
  ring

private lemma witness_leaderRHS_eq (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    leaderRHS (fun _ ↦ 1) (fun _ ↦ 1) (1 / 2)
      (stationaryLeaderFraction 1 1)
      (weightedConsensusPoint witnessE 1 (totalDensity (witnessF t) (witnessF t)))
      (witnessF t) (witnessF t) x =
    witnessF t x * (1 - Real.exp (2 * t) * ‖x‖ ^ 2) := by
  rw [leaderRHS_def, transitionLeader_def,
    show stationaryLeaderFraction 1 1 = 1 / 2 by rw [stationaryLeaderFraction_def]; norm_num,
    weightedConsensusPoint_witness_eq_zero, divergenceField_witness]
  ring

private lemma hasDerivAt_witnessF (t : ℝ) (x : EuclideanSpace ℝ (Fin 1)) :
    HasDerivAt (fun s ↦ witnessF s x) (witnessF t x * (1 - Real.exp (2 * t) * ‖x‖ ^ 2)) t := by
  have h2 : HasDerivAt (fun s : ℝ ↦ -(Real.exp (2 * s)) * ‖x‖ ^ 2 / 2)
      (-Real.exp (2 * t) * ‖x‖ ^ 2) t := by
    have h2s : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by simpa using (hasDerivAt_id t).const_mul 2
    exact ((h2s.exp.const_mul (-‖x‖ ^ 2 / 2)).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by dsimp only; ring)
  have hprod :=
    ((Real.hasDerivAt_exp t).mul h2.exp).const_mul ((1 / 2 : ℝ) * (1 / Real.sqrt (2 * Real.pi)))
  exact (hprod.congr_deriv (by unfold witnessF; ring)).congr_of_eventuallyEq
    (Eventually.of_forall fun s ↦ by simp only [Pi.mul_apply]; unfold witnessF; ring)

private lemma dominated_witness_rhs (t : ℝ) (_ht : 0 ≤ t) :
    ∃ δ > 0, ∃ B : EuclideanSpace ℝ (Fin 1) → ℝ, Integrable B volume ∧
      ∀ s ∈ Metric.ball t δ ∩ Ici 0, ∀ x : EuclideanSpace ℝ (Fin 1),
        (1 + ‖x‖ ^ 2) * |witnessF s x * (1 - Real.exp (2 * s) * ‖x‖ ^ 2)| ≤ B x := by
  let C : ℝ := 4 * Real.exp (t + 1) * (1 + Real.exp (2 * (t + 1)))
  let B : EuclideanSpace ℝ (Fin 1) → ℝ := fun x ↦ C * ((1 + ‖x‖ ^ 4) * witnessF 0 x)
  refine ⟨1, zero_lt_one, B, (integrable_one_add_pow_witnessF 0 4).const_mul C, fun s hs x ↦ ?_⟩
  have hs_nn : 0 ≤ s := hs.2
  have hs_le : s ≤ t + 1 := by
    have hball : |s - t| < 1 := by simpa [Metric.mem_ball, Real.dist_eq] using hs.1
    linarith [(abs_lt.mp hball).2]
  have hexp_s : Real.exp s ≤ Real.exp (t + 1) := Real.exp_le_exp.mpr hs_le
  have hexp_2s_ge : 1 ≤ Real.exp (2 * s) := Real.one_le_exp (by linarith)
  have hexp_2s_le : Real.exp (2 * s) ≤ Real.exp (2 * (t + 1)) := by gcongr
  have hx2 : 0 ≤ ‖x‖ ^ 2 := sq_nonneg ‖x‖
  have he2 : 0 ≤ Real.exp (2 * (t + 1)) := (Real.exp_pos _).le
  have hf_le : witnessF s x ≤ Real.exp (t + 1) * witnessF 0 x := by
    have hexp_gauss : Real.exp (-(Real.exp (2 * s)) * ‖x‖ ^ 2 / 2) ≤
        Real.exp (-(Real.exp (2 * 0)) * ‖x‖ ^ 2 / 2) :=
      Real.exp_le_exp.mpr (by rw [mul_zero, Real.exp_zero]; nlinarith)
    have hpi : 0 ≤ (1 / 2 : ℝ) * (1 / Real.sqrt (2 * Real.pi)) := by positivity
    have hpre : (1 / 2 : ℝ) * Real.exp s * (1 / Real.sqrt (2 * Real.pi)) ≤
        (1 / 2 : ℝ) * Real.exp (t + 1) * (1 / Real.sqrt (2 * Real.pi)) := by gcongr
    unfold witnessF
    exact (mul_le_mul hpre hexp_gauss (Real.exp_pos _).le (by positivity)).trans_eq
      (by rw [Real.exp_zero]; ring)
  have hpoly_le :
      |1 - Real.exp (2 * s) * ‖x‖ ^ 2| ≤ (1 + Real.exp (2 * (t + 1))) * (1 + ‖x‖ ^ 2) := by
    have h1 : |1 - Real.exp (2 * s) * ‖x‖ ^ 2| ≤ 1 + Real.exp (2 * s) * ‖x‖ ^ 2 :=
      (abs_sub _ _).trans_eq (by rw [abs_one, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hx2)])
    have h2 : 1 + Real.exp (2 * s) * ‖x‖ ^ 2 ≤ 1 + Real.exp (2 * (t + 1)) * ‖x‖ ^ 2 := by gcongr
    exact h1.trans (h2.trans (by nlinarith))
  have h24 : ‖x‖ ^ 2 ≤ 1 + ‖x‖ ^ 4 := pow_le_one_add_pow (norm_nonneg x) (by norm_num)
  have h4nn : 0 ≤ ‖x‖ ^ 4 := pow_nonneg (norm_nonneg x) 4
  have hsq_le : (1 + ‖x‖ ^ 2) * (1 + ‖x‖ ^ 2) ≤ 4 * (1 + ‖x‖ ^ 4) := by nlinarith
  rw [abs_mul, abs_of_nonneg (witnessF_nonneg s x)]
  have h1 := mul_le_mul_of_nonneg_left
    (mul_le_mul hf_le hpoly_le (abs_nonneg _)
      (mul_nonneg (Real.exp_pos _).le (witnessF_nonneg 0 x)))
    (by positivity : 0 ≤ 1 + ‖x‖ ^ 2)
  have h2 := mul_le_mul_of_nonneg_left hsq_le
    (mul_nonneg (by positivity : 0 ≤ Real.exp (t + 1) * (1 + Real.exp (2 * (t + 1))))
      (witnessF_nonneg 0 x))
  dsimp only [B, C]; linarith

/-- Direct producer witness showing `(witnessF, witnessF)` solves
`IsMeanFieldGCBOSolution .anisotropic` for the non-constant objective
`witnessE(x) = 2 - exp(-‖x‖^2)` in the deterministic zero-diffusion (`σ_F = 0`), equal-species
(`f₀ = f₁`), non-equal-rate (`(α, π_LF, π_FL, ν_F, ν_L) = (1, 1, 1, 1, 1/2)`) regime. -/
theorem isMeanFieldGCBOSolution_witness :
    IsMeanFieldGCBOSolution .anisotropic witnessE 1 1 1 1 (1 / 2) 0 witnessF witnessF :=
  { π_LF_pos := zero_lt_one
    π_FL_pos := zero_lt_one
    α_pos := zero_lt_one
    ν_F_nonneg := zero_le_one
    ν_L_nonneg := by norm_num
    measurable_E :=
      (continuous_const.sub (Real.continuous_exp.comp (continuous_norm.pow 2).neg)).measurable
    normalized := fun t _ ↦ isNormalizedTwoSpecies_witness t
    contDiff_f₀ := fun t _ ↦ (contDiff_witnessF t).of_le (by norm_num)
    contDiff_f₁ := fun t _ ↦ (contDiff_witnessF t).of_le (by norm_num)
    integrable_poly_f₀ := fun t _ k _ ↦ integrable_poly_witnessF t k
    integrable_poly_f₁ := fun t _ k _ ↦ integrable_poly_witnessF t k
    integrable_fderiv_f₀ := fun t _ ↦ integrable_fderiv_witnessF_weighted t le_rfl
    integrable_fderiv2_f₀ := fun t _ ↦ integrable_fderiv2_witnessF t
    integrable_fderiv_f₁ := fun t _ ↦ integrable_fderiv_witnessF_weighted t (by norm_num)
    pde_f₀ := fun t _ x ↦ by
      rw [witness_followerRHS_eq t x]
      exact (hasDerivAt_witnessF t x).hasDerivWithinAt
    pde_f₁ := fun t _ x ↦ by
      rw [witness_leaderRHS_eq t x]
      exact (hasDerivAt_witnessF t x).hasDerivWithinAt
    dominated_deriv_f₀ := fun t ht ↦ by
      obtain ⟨δ, hδ, B, hB_int, hB⟩ := dominated_witness_rhs t ht
      refine ⟨δ, hδ, B, hB_int, fun s hs x ↦ ?_⟩
      rw [witness_followerRHS_eq s x]
      exact hB s hs x
    dominated_deriv_f₁ := fun t ht ↦ by
      obtain ⟨δ, hδ, B, hB_int, hB⟩ := dominated_witness_rhs t ht
      refine ⟨δ, hδ, B, hB_int, fun s hs x ↦ ?_⟩
      rw [witness_leaderRHS_eq s x]
      exact hB s hs x }

/-- Non-trivial time-dependent classical `C^∞` PDE witness of `IsMeanFieldGCBOSolution` on
`EuclideanSpace ℝ (Fin 1)` for the non-constant smooth objective `E(x) = 2 - exp(-‖x‖^2)` and
time-varying Gaussian densities `f₀(t, x) = f₁(t, x) = (1 / 2) exp(t) (2π)^{-1/2} exp(-exp(2t)
‖x‖^2 / 2)` in the deterministic zero-diffusion (`σ_F = 0`), equal-species (`f₀ = f₁`),
non-equal-rate (`(α, π_LF, π_FL, ν_F, ν_L) = (1, 1, 1, 1, 1/2)`) regime. -/
theorem exists_meanFieldGCBOSolution :
    ∃ (E : EuclideanSpace ℝ (Fin 1) → ℝ) (α π_LF π_FL ν_F ν_L σ_F : ℝ)
      (f₀ f₁ : ℝ → EuclideanSpace ℝ (Fin 1) → ℝ),
      0 < α ∧ 0 < π_LF ∧ 0 < π_FL ∧ 0 < ν_F ∧ 0 < ν_L ∧
      (∃ x y, E x ≠ E y) ∧
      (∃ t s x, f₀ t x ≠ f₀ s x) ∧
      IsMeanFieldGCBOSolution .anisotropic E α π_LF π_FL ν_F ν_L σ_F f₀ f₁ := by
  refine ⟨witnessE, 1, 1, 1, 1, 1 / 2, 0, witnessF, witnessF,
    zero_lt_one, zero_lt_one, zero_lt_one, zero_lt_one, by norm_num, ?_, ?_,
    isMeanFieldGCBOSolution_witness⟩
  · refine ⟨0, EuclideanSpace.single (0 : Fin 1) (1 : ℝ), ?_⟩
    have hnorm1 : ‖EuclideanSpace.single (0 : Fin 1) (1 : ℝ)‖ = 1 := by simp [PiLp.norm_single]
    simp only [witnessE, norm_zero, hnorm1, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow, neg_zero, Real.exp_zero, one_pow]
    exact fun heq ↦ (Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)).ne (by linarith)
  · refine ⟨0, 1, 0, ?_⟩
    simp only [witnessF, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
      mul_zero, zero_div, Real.exp_zero, mul_one]
    have hpos : 0 < (1 / 2 : ℝ) * (1 / Real.sqrt (2 * Real.pi)) := by positivity
    have hexp1 : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    exact fun heq ↦ (by nlinarith : (1 / 2 : ℝ) * (1 / Real.sqrt (2 * Real.pi)) ≠
      (1 / 2 : ℝ) * Real.exp 1 * (1 / Real.sqrt (2 * Real.pi))) heq

end Papers.arxiv_2306_09199
