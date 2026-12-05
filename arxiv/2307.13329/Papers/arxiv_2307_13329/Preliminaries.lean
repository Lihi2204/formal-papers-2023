module

/- Source paper attribution (adapted work):
   Creators/Authors: Ryo Ikehata, Xiaoyan Li.
   Title: L^2-growth property for wave equations with higher derivative terms.
   Source: arXiv:2307.13329 (2023-07-25), https://arxiv.org/abs/2307.13329.
   Copyright (c) 2023 Ryo Ikehata and Xiaoyan Li (retained under the license).
   License: Creative Commons Attribution 4.0 International (CC BY 4.0),
   https://creativecommons.org/licenses/by/4.0/
   (legalcode: https://creativecommons.org/licenses/by/4.0/legalcode).
   Distributed without warranties (Section 5 of CC BY 4.0).
   Modifications: This Lean 4 file is an AI-generated formalization adapted
   from the source preprint; no endorsement by the original authors is implied. -/

public import PaperLib.Analysis.Fourier.BochnerPlancherel
public import Mathlib.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.Sobolev.W1p.Basic

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import TauCeti.Geometry.Euclidean.Volume.Sphere
import TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# Analytical Preliminaries for Wave Equations with Higher Derivative Terms

Functional-analytic spaces, Fourier transform conventions, dispersion symbol, wave kernel, basic
trigonometric/norm bounds, weighted `L^{1,γ}` remainder bounds, and frequency cutoff regions for
`u_tt - Δu - Δu_tt = 0` on `ℝⁿ`.

## Main declarations

* `Papers.arxiv_2307_13329.H1Space`, `Papers.arxiv_2307_13329.EnergySpace`,
  `Papers.arxiv_2307_13329.totalEnergy`, `Papers.arxiv_2307_13329.totalEnergy_nonneg`,
  `Papers.arxiv_2307_13329.totalEnergy_eq_half_norm_sq`,
  `Papers.arxiv_2307_13329.totalEnergy_add_half_norm_value_fst_sq`.
* `Papers.arxiv_2307_13329.MemWeightedL1Gamma`, `Papers.arxiv_2307_13329.weightedL1GammaNorm`,
  `Papers.arxiv_2307_13329.MemWeightedL1Gamma.integrable`,
  `Papers.arxiv_2307_13329.integral_abs_le_weightedL1GammaNorm`,
  `Papers.arxiv_2307_13329.initialVelocityNorm`, `Papers.arxiv_2307_13329.sphereArea`,
  `Papers.arxiv_2307_13329.sphereArea_one`, `Papers.arxiv_2307_13329.sphereArea_two`,
  `Papers.arxiv_2307_13329.sphereArea_pos`.
* `Papers.arxiv_2307_13329.paperFourier`, `Papers.arxiv_2307_13329.paperFourierL2`,
  `Papers.arxiv_2307_13329.paperFourierL2_norm_sq`,
  `Papers.arxiv_2307_13329.norm_paperFourier_le_integral_abs`,
  `Papers.arxiv_2307_13329.coeFn_paperFourierL2_toLp_ae`,
  `Papers.arxiv_2307_13329.continuous_paperFourier`.
* `Papers.arxiv_2307_13329.dispersionSymbol`, `Papers.arxiv_2307_13329.waveKernel`,
  `Papers.arxiv_2307_13329.waveFreqMultiplier`, `Papers.arxiv_2307_13329.abs_sin_div_le_one`,
  `Papers.arxiv_2307_13329.deltaZero`, `Papers.arxiv_2307_13329.abs_sin_div_ge_half_of_mem_Ioc`,
  `Papers.arxiv_2307_13329.sq_norm_add_ge_half_sub`.
* `Papers.arxiv_2307_13329.fourierCosPart`, `Papers.arxiv_2307_13329.fourierSinPart`,
  `Papers.arxiv_2307_13329.paperFourier_real_eq_split`,
  `Papers.arxiv_2307_13329.norm_fourierRemainder_le`, `Papers.arxiv_2307_13329.lowFreqRadius`,
  `Papers.arxiv_2307_13329.lowFreqSet`,
  `Papers.arxiv_2307_13329.mem_lowFreqSet_iff_mul_dispersionSymbol_mem_Icc`,
  `Papers.arxiv_2307_13329.highDimLowSet`,
  `Papers.arxiv_2307_13329.mem_highDimLowSet_iff_dispersionSymbol_le_half`.

## Source correspondence

`main.tex` (`arXiv:2307.13329`, 2023-07-25): lines 85–95,
`\eqref{i-1}`, lines 126–135, `\eqref{7}`–`\eqref{8}`, `\eqref{i-2}`–`\eqref{i-4}`, `\eqref{9-1}`,
`\eqref{i-8}`, `\eqref{ike-10}`, and lines 638–644.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2307_13329

open MeasureTheory Filter Topology Real
open scoped ENNReal FourierTransform InnerProductSpace

/-! ### Spaces and Energy -/

section SpacesAndEnergy

/-- The whole-space Sobolev space `H¹(ℝⁿ)` modeled on `TauCeti.W1p`. -/
abbrev H1Space (n : ℕ) :=
  TauCeti.W1p (volume : Measure (EuclideanSpace ℝ (Fin n))) ⊤ 2

/-- The Hilbert energy phase space `H¹(ℝⁿ) × H¹(ℝⁿ)` with the `ℓ²` product norm. -/
abbrev EnergySpace (n : ℕ) :=
  WithLp 2 (H1Space n × H1Space n)

/-- The total wave energy `(1 / 2) * (‖u_t‖_{L²}² + ‖∇u_t‖_{L²}² + ‖∇u‖_{L²}²)` of
`U = (u, u_t)` in `EnergySpace n`. -/
def totalEnergy {n : ℕ} (U : EnergySpace n) : ℝ :=
  (1 / 2 : ℝ) * (‖TauCeti.W1p.value (WithLp.ofLp U).2‖ ^ 2 +
    ‖TauCeti.W1p.gradient (WithLp.ofLp U).2‖ ^ 2 + ‖TauCeti.W1p.gradient (WithLp.ofLp U).1‖ ^ 2)

/-- Definitional unfolding of `totalEnergy`. -/
theorem totalEnergy_def {n : ℕ} (U : EnergySpace n) :
    totalEnergy U = (1 / 2 : ℝ) * (‖TauCeti.W1p.value (WithLp.ofLp U).2‖ ^ 2 +
      ‖TauCeti.W1p.gradient (WithLp.ofLp U).2‖ ^ 2 +
      ‖TauCeti.W1p.gradient (WithLp.ofLp U).1‖ ^ 2) := rfl

/-- The total energy of the zero state vanishes. -/
@[simp]
theorem totalEnergy_zero (n : ℕ) : totalEnergy (0 : EnergySpace n) = 0 := by
  rw [totalEnergy_def]
  simp only [WithLp.ofLp_zero, Prod.fst_zero, Prod.snd_zero, ← TauCeti.W1p.valueL_apply,
    ← TauCeti.W1p.gradientL_apply, map_zero, norm_zero]
  norm_num

/-- The total energy is nonnegative for every state in `EnergySpace n`. -/
theorem totalEnergy_nonneg {n : ℕ} (U : EnergySpace n) : 0 ≤ totalEnergy U := by
  rw [totalEnergy_def]; positivity

/-- Exact relation `totalEnergy U + (1 / 2) * ‖U.1‖_{L²}² = (1 / 2) * ‖U‖²`. -/
theorem totalEnergy_add_half_norm_value_fst_sq {n : ℕ} (U : EnergySpace n) :
    totalEnergy U + (1 / 2 : ℝ) * ‖TauCeti.W1p.value (WithLp.ofLp U).1‖ ^ 2 =
      (1 / 2 : ℝ) * ‖U‖ ^ 2 := by
  rw [totalEnergy_def, WithLp.prod_norm_sq_eq_of_L2 U, WithLp.fst, WithLp.snd,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (WithLp.ofLp U).1,
    TauCeti.W1p.norm_sq_eq_norm_value_sq_add_norm_gradient_sq (WithLp.ofLp U).2]
  ring

/-- When the displacement value component vanishes, `totalEnergy U` equals `(1 / 2) * ‖U‖²`. -/
theorem totalEnergy_eq_half_norm_sq {n : ℕ} {U : EnergySpace n}
    (h : TauCeti.W1p.value (WithLp.ofLp U).1 = 0) : totalEnergy U = (1 / 2 : ℝ) * ‖U‖ ^ 2 := by
  have h1 := totalEnergy_add_half_norm_value_fst_sq U
  rw [h, norm_zero] at h1
  linarith

end SpacesAndEnergy

/-! ### Weighted `L^{1,γ}` Space and Paper Notations -/

section WeightedL1Gamma

/-- Membership predicate for `L^{1,γ}(ℝⁿ)`: `f` is a.e. strongly measurable and
`(1 + ‖x‖ ^ γ) * |f x|` is Lebesgue integrable. -/
def MemWeightedL1Gamma (n : ℕ) (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  AEStronglyMeasurable f volume ∧ Integrable (fun x ↦ (1 + ‖x‖ ^ γ) * |f x|) volume

/-- Definitional equivalence for `MemWeightedL1Gamma`. -/
theorem memWeightedL1Gamma_iff (n : ℕ) (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    MemWeightedL1Gamma n γ f ↔
      AEStronglyMeasurable f volume ∧ Integrable (fun x ↦ (1 + ‖x‖ ^ γ) * |f x|) volume :=
  Iff.rfl

/-- The weighted `L^{1,γ}(ℝⁿ)` norm `∫ x, (1 + ‖x‖ ^ γ) * |f x|`. -/
def weightedL1GammaNorm (n : ℕ) (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin n), (1 + ‖x‖ ^ γ) * |f x|

/-- Definitional unfolding of `weightedL1GammaNorm`. -/
theorem weightedL1GammaNorm_def (n : ℕ) (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    weightedL1GammaNorm n γ f = ∫ x : EuclideanSpace ℝ (Fin n), (1 + ‖x‖ ^ γ) * |f x| := rfl

/-- The weighted `L^{1,γ}` norm of the zero function is `0`. -/
@[simp]
theorem weightedL1GammaNorm_zero (n : ℕ) (γ : ℝ) : weightedL1GammaNorm n γ 0 = 0 := by
  simp [weightedL1GammaNorm]

/-- The weighted `L^{1,γ}` norm is always nonnegative. -/
theorem weightedL1GammaNorm_nonneg (n : ℕ) (γ : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ) :
    0 ≤ weightedL1GammaNorm n γ f :=
  integral_nonneg fun x ↦
    mul_nonneg (add_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg x) γ)) (abs_nonneg _)

/-- Every function in `L^{1,γ}(ℝⁿ)` is Lebesgue integrable on `ℝⁿ` (for all `γ : ℝ`, including
`0 ≤ γ`). -/
theorem MemWeightedL1Gamma.integrable {n : ℕ} {γ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemWeightedL1Gamma n γ f) : Integrable f volume := by
  refine hf.2.mono hf.1 (.of_forall fun x ↦ ?_)
  have hwt : (1 : ℝ) ≤ 1 + ‖x‖ ^ γ := le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg x) γ)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (mul_nonneg (zero_le_one.trans hwt) (abs_nonneg _))]
  exact le_mul_of_one_le_left (abs_nonneg _) hwt

/-- For `f ∈ L^{1,γ}(ℝⁿ)`, the `L¹` norm `∫ |f|` is bounded by `weightedL1GammaNorm n γ f`. -/
theorem integral_abs_le_weightedL1GammaNorm {n : ℕ} {γ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemWeightedL1Gamma n γ f) :
    ∫ x : EuclideanSpace ℝ (Fin n), |f x| ≤ weightedL1GammaNorm n γ f :=
  integral_mono hf.integrable.abs hf.2 fun x ↦
    le_mul_of_one_le_left (abs_nonneg _)
      (le_add_of_nonneg_right (Real.rpow_nonneg (norm_nonneg x) γ))

/-- The zero function belongs to `L^{1,γ}(ℝⁿ)`. -/
theorem memWeightedL1Gamma_zero (n : ℕ) (γ : ℝ) : MemWeightedL1Gamma n γ 0 :=
  ⟨aestronglyMeasurable_zero, by simp⟩

/-- `MemWeightedL1Gamma` is closed under pointwise addition. -/
theorem MemWeightedL1Gamma.add {n : ℕ} {γ : ℝ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemWeightedL1Gamma n γ f) (hg : MemWeightedL1Gamma n γ g) :
    MemWeightedL1Gamma n γ (f + g) := by
  have hmeas : AEStronglyMeasurable
      (fun x : EuclideanSpace ℝ (Fin n) ↦ (1 + ‖x‖ ^ γ) * |f x + g x|) volume :=
    ((measurable_const.add (continuous_norm.measurable.pow_const γ)).aestronglyMeasurable).mul
      (continuous_abs.comp_aestronglyMeasurable (hf.1.add hg.1))
  refine ⟨hf.1.add hg.1, (hf.2.add hg.2).mono' hmeas (.of_forall fun x ↦ ?_)⟩
  have hwt : 0 ≤ 1 + ‖x‖ ^ γ := add_nonneg zero_le_one (Real.rpow_nonneg (norm_nonneg x) γ)
  rw [Real.norm_of_nonneg (mul_nonneg hwt (abs_nonneg _)), Pi.add_apply]
  exact (mul_le_mul_of_nonneg_left (abs_add_le _ _) hwt).trans_eq (mul_add _ _ _)

/-- `MemWeightedL1Gamma` is closed under pointwise negation. -/
theorem MemWeightedL1Gamma.neg {n : ℕ} {γ : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemWeightedL1Gamma n γ f) : MemWeightedL1Gamma n γ (-f) :=
  ⟨hf.1.neg, hf.2.congr (.of_forall fun x ↦ by simp [abs_neg])⟩

/-- `MemWeightedL1Gamma` is closed under pointwise subtraction. -/
theorem MemWeightedL1Gamma.sub {n : ℕ} {γ : ℝ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemWeightedL1Gamma n γ f) (hg : MemWeightedL1Gamma n γ g) :
    MemWeightedL1Gamma n γ (f - g) := by
  simpa only [sub_eq_add_neg] using hf.add hg.neg

/-- `MemWeightedL1Gamma` is closed under scalar multiplication by `ℝ`. -/
theorem MemWeightedL1Gamma.smul {n : ℕ} {γ : ℝ} (c : ℝ) {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemWeightedL1Gamma n γ f) : MemWeightedL1Gamma n γ (c • f) :=
  ⟨hf.1.const_smul c, (hf.2.const_mul |c|).congr (.of_forall fun x ↦ by
    simp [Pi.smul_apply, smul_eq_mul, abs_mul, mul_left_comm])⟩

/-- `MemWeightedL1Gamma` is invariant under almost-everywhere equality. -/
theorem MemWeightedL1Gamma.congr_ae {n : ℕ} {γ : ℝ} {f g : EuclideanSpace ℝ (Fin n) → ℝ}
    (hf : MemWeightedL1Gamma n γ f) (hfg : f =ᵐ[volume] g) : MemWeightedL1Gamma n γ g :=
  ⟨hf.1.congr hfg, hf.2.congr (hfg.mono fun _ hx ↦ by simp [hx])⟩

/-- The paper's initial velocity norm `I_{0,n} = ‖u₁‖_{L²(ℝⁿ)} + ‖u₁‖_{L¹(ℝⁿ)}`. -/
def initialVelocityNorm (n : ℕ) (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) : ℝ :=
  (eLpNorm u₁ 2 volume).toReal + ∫ x : EuclideanSpace ℝ (Fin n), |u₁ x|

/-- Definitional unfolding of `initialVelocityNorm`. -/
theorem initialVelocityNorm_def (n : ℕ) (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) :
    initialVelocityNorm n u₁ =
      (eLpNorm u₁ 2 volume).toReal + ∫ x : EuclideanSpace ℝ (Fin n), |u₁ x| := rfl

/-- The initial velocity norm is always nonnegative. -/
theorem initialVelocityNorm_nonneg (n : ℕ) (u₁ : EuclideanSpace ℝ (Fin n) → ℝ) :
    0 ≤ initialVelocityNorm n u₁ :=
  add_nonneg ENNReal.toReal_nonneg (integral_nonneg fun _ ↦ abs_nonneg _)

/-- Surface area `ωₙ` of the `(n - 1)`-dimensional unit sphere in `ℝⁿ`. -/
def sphereArea (n : ℕ) : ℝ :=
  (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ

/-- Definitional unfolding of `sphereArea`. -/
theorem sphereArea_def (n : ℕ) :
    sphereArea n = (volume : Measure (EuclideanSpace ℝ (Fin n))).toSphere.real Set.univ := rfl

/-- Exact Gamma-function formula `ωₙ = 2 π^{n/2} / Γ(n/2)`. -/
theorem sphereArea_eq (n : ℕ) :
    sphereArea n = 2 * Real.pi ^ ((n : ℝ) / 2) / Real.Gamma ((n : ℝ) / 2) := by
  rw [sphereArea_def, Measure.real, TauCeti.toSphere_volume_apply_univ, finrank_euclideanSpace_fin]
  have hgam : 0 ≤ Real.Gamma ((n : ℝ) / 2) := Real.Gamma_nonneg_of_nonneg (by positivity)
  exact ENNReal.toReal_ofReal (by positivity)

/-- In dimension `1`, the unit sphere `{±1}` has surface measure `ω₁ = 2`. -/
theorem sphereArea_one : sphereArea 1 = 2 := by
  rw [sphereArea_eq]
  norm_num [Real.Gamma_one_half_eq, Real.sqrt_eq_rpow]
  field_simp [(Real.rpow_pos_of_pos Real.pi_pos _).ne']

/-- In dimension `2`, the unit circle has circumference `ω₂ = 2π`. -/
theorem sphereArea_two : sphereArea 2 = 2 * Real.pi := by
  rw [sphereArea_eq]; norm_num [Real.Gamma_one]

/-- For `1 ≤ n`, the unit sphere area `ωₙ` is strictly positive. -/
theorem sphereArea_pos {n : ℕ} (hn : 1 ≤ n) : 0 < sphereArea n := by
  rw [sphereArea_eq]
  have hgam : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  positivity

end WeightedL1Gamma

/-! ### Paper Fourier Transform -/

section PaperFourier

/-- The unnormalized angular-frequency Fourier integral `∫ x, exp (-i ⟪x, ξ⟫) f(x)`. -/
def paperFourier {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ x : EuclideanSpace ℝ (Fin n), Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) • f x

/-- Definitional unfolding of `paperFourier`. -/
theorem paperFourier_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    paperFourier f ξ =
      ∫ x : EuclideanSpace ℝ (Fin n), Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) • f x := rfl

private lemma two_pi_rpow_half_mul_neg (n : ℕ) :
    (2 * Real.pi) ^ ((n : ℝ) / 2) * (2 * Real.pi) ^ (-(n : ℝ) / 2) = 1 := by
  rw [← Real.rpow_add (by positivity), show (n : ℝ) / 2 + -(n : ℝ) / 2 = 0 by ring, Real.rpow_zero]

/-- Rescaling relation between `paperFourier` and `MeasureTheory.bochnerFourier`. -/
theorem paperFourier_eq_smul_bochnerFourier {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    paperFourier f ξ =
      (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) • MeasureTheory.bochnerFourier f ξ := by
  rw [paperFourier_def, MeasureTheory.bochnerFourier_def, finrank_euclideanSpace_fin,
    Complex.coe_smul, smul_smul, two_pi_rpow_half_mul_neg, one_smul]
  exact integral_congr_ae (.of_forall fun x ↦ by simp [neg_mul])

/-- Exact rescaling relation between `paperFourier` and Mathlib's `𝓕`. -/
theorem paperFourier_eq_fourier {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) : paperFourier f ξ = 𝓕 f ((2 * Real.pi)⁻¹ • ξ) := by
  rw [paperFourier_eq_smul_bochnerFourier, MeasureTheory.bochnerFourier_eq_smul_fourier,
    finrank_euclideanSpace_fin, Complex.coe_smul, smul_smul, two_pi_rpow_half_mul_neg, one_smul]

/-- Uniform `L¹ → L^∞` bound `‖paperFourier f ξ‖ ≤ ∫ x, ‖f x‖`. -/
theorem norm_paperFourier_le_integral_abs {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖paperFourier f ξ‖ ≤ ∫ x : EuclideanSpace ℝ (Fin n), ‖f x‖ := by
  rw [paperFourier_def]
  refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
  refine integral_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  rw [smul_eq_mul, norm_mul,
    show -((⟪x, ξ⟫_ℝ : ℂ) * Complex.I) = ((-⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, one_mul]

/-- The paper Fourier transform of an integrable function is continuous. -/
theorem continuous_paperFourier {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f volume) : Continuous (paperFourier f) := by
  have heq : paperFourier f = fun ξ ↦ 𝓕 f ((2 * Real.pi)⁻¹ • ξ) :=
    funext (paperFourier_eq_fourier f)
  rw [heq]
  exact (MeasureTheory.Integrable.continuous_fourier hf).comp (continuous_const_smul _)

/-- The `L²(ℝⁿ)` extension of `paperFourier`, scaling `bochnerPlancherelEquiv` by `(2π)^{n/2}`. -/
def paperFourierL2 (n : ℕ) :
    Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) •
    (MeasureTheory.Lp.bochnerPlancherelEquiv
      (EuclideanSpace ℝ (Fin n)) ℂ).toContinuousLinearEquiv.toContinuousLinearMap

/-- Definitional unfolding of `paperFourierL2`. -/
theorem paperFourierL2_def (n : ℕ) :
    paperFourierL2 n =
      (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) •
        (MeasureTheory.Lp.bochnerPlancherelEquiv
          (EuclideanSpace ℝ (Fin n)) ℂ).toContinuousLinearEquiv.toContinuousLinearMap := rfl

/-- Pointwise operator action of `paperFourierL2`. -/
theorem paperFourierL2_apply (n : ℕ)
    (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    paperFourierL2 n f =
      (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ) •
        MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ f := rfl

/-- Plancherel squared-norm identity: `‖paperFourierL2 n f‖² = (2π)ⁿ * ‖f‖²`. -/
theorem paperFourierL2_norm_sq (n : ℕ) (f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin n)))) :
    ‖paperFourierL2 n f‖ ^ 2 = (2 * Real.pi) ^ n * ‖f‖ ^ 2 := by
  rw [paperFourierL2_apply, norm_smul, Complex.norm_real,
    Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _),
    MeasureTheory.Lp.norm_bochnerPlancherelEquiv, mul_pow,
    ← Real.rpow_natCast ((2 * Real.pi) ^ ((n : ℝ) / 2)), ← Real.rpow_mul (by positivity),
    show ((n : ℝ) / 2) * ((2 : ℕ) : ℝ) = (n : ℝ) by norm_num, Real.rpow_natCast]

/-- On `L¹(ℝⁿ) ∩ L²(ℝⁿ)`, `paperFourierL2` agrees almost everywhere with `paperFourier`. -/
theorem coeFn_paperFourierL2_toLp_ae {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    (⇑(paperFourierL2 n (hf₂.toLp f)) : EuclideanSpace ℝ (Fin n) → ℂ) =ᵐ[volume]
      paperFourier f := by
  rw [paperFourierL2_apply]
  have hsmul := Lp.coeFn_smul (((2 * Real.pi) ^ ((n : ℝ) / 2) : ℝ) : ℂ)
    (MeasureTheory.Lp.bochnerPlancherelEquiv (EuclideanSpace ℝ (Fin n)) ℂ (hf₂.toLp f))
  filter_upwards [hsmul, hf.coeFn_bochnerPlancherelEquiv_toLp hf₂] with ξ hξ1 hξ2
  rw [hξ1, Pi.smul_apply, hξ2, paperFourier_eq_smul_bochnerFourier]

/-- Plancherel integral identity for `paperFourier` on `L¹(ℝⁿ) ∩ L²(ℝⁿ)`. -/
theorem integral_norm_sq_paperFourier_eq {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℂ}
    (hf : Integrable f volume) (hf₂ : MemLp f 2 volume) :
    ∫ ξ : EuclideanSpace ℝ (Fin n), ‖paperFourier f ξ‖ ^ 2 =
      (2 * Real.pi) ^ n * ∫ x : EuclideanSpace ℝ (Fin n), ‖f x‖ ^ 2 := by
  have h1 : ∫ ξ : EuclideanSpace ℝ (Fin n), ‖paperFourier f ξ‖ ^ 2 =
      ‖paperFourierL2 n (hf₂.toLp f)‖ ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae ((coeFn_paperFourierL2_toLp_ae hf hf₂).symm.mono fun _ h ↦ by simp [h])
  have h2 : ‖hf₂.toLp f‖ ^ 2 = ∫ x : EuclideanSpace ℝ (Fin n), ‖f x‖ ^ 2 := by
    rw [← MeasureTheory.Lp.integral_norm_sq_eq_norm_sq]
    exact integral_congr_ae (hf₂.coeFn_toLp.mono fun _ h ↦ by simp [h])
  rw [h1, paperFourierL2_norm_sq, h2]

end PaperFourier

/-! ### Dispersion Symbol, Wave Kernel, and Basic Bounds -/

section DispersionAndWaveKernel

/-- The dispersion symbol `f(r) = r / √(1 + r²)`. -/
def dispersionSymbol (r : ℝ) : ℝ := r / Real.sqrt (1 + r ^ 2)

/-- Definitional unfolding of `dispersionSymbol`. -/
theorem dispersionSymbol_def (r : ℝ) : dispersionSymbol r = r / Real.sqrt (1 + r ^ 2) := rfl

/-- At `r = 0`, `dispersionSymbol 0 = 0`. -/
@[simp]
theorem dispersionSymbol_zero : dispersionSymbol 0 = 0 := by simp [dispersionSymbol]

/-- For `0 ≤ r`, `0 ≤ dispersionSymbol r`. -/
theorem dispersionSymbol_nonneg {r : ℝ} (hr : 0 ≤ r) : 0 ≤ dispersionSymbol r :=
  div_nonneg hr (Real.sqrt_nonneg _)

/-- The dispersion symbol satisfies `dispersionSymbol r < 1` for all `r : ℝ`. -/
theorem dispersionSymbol_lt_one (r : ℝ) : dispersionSymbol r < 1 := by
  rw [dispersionSymbol_def]
  have hsqrt : 0 < Real.sqrt (1 + r ^ 2) := Real.sqrt_pos.mpr (by positivity)
  refine (div_lt_one hsqrt).mpr ?_
  calc r ≤ |r| := le_abs_self r
    _ < Real.sqrt (1 + r ^ 2) := by
      rw [← sq_lt_sq₀ (abs_nonneg r) hsqrt.le, sq_abs, Real.sq_sqrt (by positivity)]; linarith

/-- `dispersionSymbol` is continuous on `ℝ`. -/
theorem continuous_dispersionSymbol : Continuous dispersionSymbol :=
  continuous_id.div (Real.continuous_sqrt.comp (by fun_prop)) fun _ ↦
    (Real.sqrt_pos.mpr (by positivity)).ne'

/-- Derivative of `dispersionSymbol`: `f'(r) = 1 / ((1 + r²) √(1 + r²))`. -/
theorem hasDerivAt_dispersionSymbol (r : ℝ) :
    HasDerivAt dispersionSymbol (1 / ((1 + r ^ 2) * Real.sqrt (1 + r ^ 2))) r := by
  have hbase : HasDerivAt (fun x : ℝ ↦ 1 + x ^ 2) (2 * r) r := by
    convert (hasDerivAt_const r (1 : ℝ)).add (hasDerivAt_pow 2 r) using 1; ring
  have hne : 1 + r ^ 2 ≠ 0 := by positivity
  have hsqrt_ne : Real.sqrt (1 + r ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  refine ((hasDerivAt_id r).div (hbase.sqrt hne) hsqrt_ne).congr_deriv ?_
  have hsq : Real.sqrt (1 + r ^ 2) ^ 2 = 1 + r ^ 2 := Real.sq_sqrt (by positivity)
  simp only [id_eq]; field_simp [hsqrt_ne, hne]; nlinarith [hsq]

/-- `dispersionSymbol` is strictly monotone on `[0, ∞)`. -/
theorem strictMonoOn_dispersionSymbol : StrictMonoOn dispersionSymbol (Set.Ici 0) :=
  (strictMono_of_deriv_pos fun r ↦ by
    rw [(hasDerivAt_dispersionSymbol r).deriv]
    have hpos : 0 < Real.sqrt (1 + r ^ 2) := Real.sqrt_pos.mpr (by positivity)
    positivity).strictMonoOn (Set.Ici 0)

/-- Relation `(1 + r²) / r² = 1 / (dispersionSymbol r)²`. -/
theorem one_add_sq_div_sq_eq_inv_dispersionSymbol_sq (r : ℝ) :
    (1 + r ^ 2) / r ^ 2 = (dispersionSymbol r ^ 2)⁻¹ := by
  rw [dispersionSymbol_def, div_pow, Real.sq_sqrt (by positivity), inv_div]

/-- The Fourier wave kernel `waveKernel t r = t * Real.sinc (t * dispersionSymbol r)`. -/
def waveKernel (t r : ℝ) : ℝ := t * Real.sinc (t * dispersionSymbol r)

/-- Definitional unfolding of `waveKernel`. -/
theorem waveKernel_def (t r : ℝ) : waveKernel t r = t * Real.sinc (t * dispersionSymbol r) := rfl

/-- At `r = 0`, `waveKernel t 0 = t`. -/
@[simp]
theorem waveKernel_zero_right (t : ℝ) : waveKernel t 0 = t := by simp [waveKernel]

/-- For `r ≠ 0`, `waveKernel t r = sin (t * f(r)) / f(r)`. -/
theorem waveKernel_eq_sin_div {t r : ℝ} (hr : r ≠ 0) :
    waveKernel t r = Real.sin (t * dispersionSymbol r) / dispersionSymbol r := by
  by_cases ht : t = 0
  · simp [waveKernel_def, ht]
  · have hd : dispersionSymbol r ≠ 0 := by
      rw [dispersionSymbol_def]; exact div_ne_zero hr (Real.sqrt_pos.mpr (by positivity)).ne'
    rw [waveKernel_def, Real.sinc_of_ne_zero (mul_ne_zero ht hd)]; field_simp [ht, hd]

/-- Global uniform bound `|waveKernel t r| ≤ |t|`. -/
theorem abs_waveKernel_le (t r : ℝ) : |waveKernel t r| ≤ |t| := by
  rw [waveKernel_def, abs_mul]
  exact mul_le_of_le_one_right (abs_nonneg t) (Real.abs_sinc_le_one _)

private lemma abs_waveKernel_le_inv_of_sq {t r c : ℝ} (hc : 0 < c) (hr : 0 < r)
    (hsq : c ^ 2 * (1 + r ^ 2) ≤ r ^ 2) : |waveKernel t r| ≤ c⁻¹ := by
  have hsqrt : c * Real.sqrt (1 + r ^ 2) ≤ r := by
    calc c * Real.sqrt (1 + r ^ 2)
        = Real.sqrt (c ^ 2) * Real.sqrt (1 + r ^ 2) := by rw [Real.sqrt_sq hc.le]
      _ = Real.sqrt (c ^ 2 * (1 + r ^ 2)) := (Real.sqrt_mul (sq_nonneg c) _).symm
      _ ≤ Real.sqrt (r ^ 2) := Real.sqrt_le_sqrt hsq
      _ = r := Real.sqrt_sq hr.le
  have hd : c ≤ dispersionSymbol r := by
    rw [dispersionSymbol_def, le_div_iff₀ (Real.sqrt_pos.mpr (by positivity))]; exact hsqrt
  have hd_pos : 0 < dispersionSymbol r := div_pos hr (Real.sqrt_pos.mpr (by positivity))
  rw [waveKernel_eq_sin_div hr.ne', abs_div, abs_of_pos hd_pos]
  exact (div_le_div_of_nonneg_right (Real.abs_sin_le_one _) hd_pos.le).trans
    (by rw [one_div]; exact inv_anti₀ hc hd)

/-- For `1 ≤ r`, `|waveKernel t r| ≤ √2`. -/
theorem abs_waveKernel_le_sqrt_two {t r : ℝ} (hr : 1 ≤ r) : |waveKernel t r| ≤ Real.sqrt 2 := by
  have h := abs_waveKernel_le_inv_of_sq (t := t) (r := r) (c := (Real.sqrt 2)⁻¹)
    (by positivity) (zero_lt_one.trans_le hr) (by
      rw [inv_pow, Real.sq_sqrt (by norm_num), inv_mul_le_iff₀ (by positivity)]; nlinarith)
  simpa only [inv_inv] using h

/-- For `1 / √3 ≤ r`, `|waveKernel t r| ≤ 2`. -/
theorem abs_waveKernel_le_two {t r : ℝ} (hr : 1 / Real.sqrt 3 ≤ r) : |waveKernel t r| ≤ 2 := by
  have hr_pos : 0 < r := (one_div_pos.mpr (Real.sqrt_pos.mpr (by norm_num))).trans_le hr
  have hr_sq : 1 / 3 ≤ r ^ 2 := by
    rw [← show (1 / Real.sqrt 3) ^ 2 = 1 / 3 by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]]
    exact pow_le_pow_left₀ (by positivity) hr 2
  simpa using abs_waveKernel_le_inv_of_sq (t := t) (r := r) (c := 1 / 2)
    (by norm_num) hr_pos (by linarith)

/-- Continuity of `r ↦ waveKernel t r` for fixed `t`. -/
theorem continuous_waveKernel_snd (t : ℝ) : Continuous (waveKernel t) :=
  continuous_const.mul
    (Real.continuous_sinc.comp (continuous_const.mul continuous_dispersionSymbol))

/-- Time derivative of `waveKernel`: `∂_t waveKernel t r = cos (t * f(r))`. -/
theorem hasDerivAt_waveKernel_fst (t r : ℝ) :
    HasDerivAt (fun s ↦ waveKernel s r) (Real.cos (t * dispersionSymbol r)) t := by
  by_cases hr : r = 0
  · subst hr
    simpa [waveKernel] using (hasDerivAt_id t).congr_of_eventuallyEq
      (.of_forall fun s ↦ waveKernel_zero_right s)
  · have hd : dispersionSymbol r ≠ 0 := by
      rw [dispersionSymbol_def]; exact div_ne_zero hr (Real.sqrt_pos.mpr (by positivity)).ne'
    have hmul : HasDerivAt (fun s ↦ s * dispersionSymbol r) (dispersionSymbol r) t := by
      simpa using (hasDerivAt_id t).mul_const (dispersionSymbol r)
    have hdiv := ((Real.hasDerivAt_sin (t * dispersionSymbol r)).comp t hmul).div_const
      (dispersionSymbol r)
    refine (hdiv.congr_of_eventuallyEq (.of_forall fun s ↦ by
      dsimp only [Function.comp_apply]; exact waveKernel_eq_sin_div (t := s) hr)).congr_deriv ?_
    field_simp [hd]

/-- The complex-valued wave Fourier multiplier `(waveKernel t ‖ξ‖ : ℂ)` on `ℝⁿ`. -/
def waveFreqMultiplier (n : ℕ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) : ℂ :=
  (waveKernel t ‖ξ‖ : ℂ)

/-- Definitional unfolding of `waveFreqMultiplier`. -/
theorem waveFreqMultiplier_def (n : ℕ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    waveFreqMultiplier n t ξ = (waveKernel t ‖ξ‖ : ℂ) := rfl

/-- Continuity of `ξ ↦ waveFreqMultiplier n t ξ` on `ℝⁿ`. -/
theorem continuous_waveFreqMultiplier (n : ℕ) (t : ℝ) : Continuous (waveFreqMultiplier n t) :=
  Complex.continuous_ofReal.comp ((continuous_waveKernel_snd t).comp continuous_norm)

/-- Pointwise bound `‖waveFreqMultiplier n t ξ‖ ≤ |t|`. -/
theorem norm_waveFreqMultiplier_le (n : ℕ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖waveFreqMultiplier n t ξ‖ ≤ |t| := by
  rw [waveFreqMultiplier_def, Complex.norm_real, Real.norm_eq_abs]; exact abs_waveKernel_le t ‖ξ‖

/-- `waveFreqMultiplier n t` belongs to `L^∞(ℝⁿ)` for every `t : ℝ`. -/
theorem memLp_waveFreqMultiplier_top (n : ℕ) (t : ℝ) :
    MemLp (waveFreqMultiplier n t) ⊤ (volume : Measure (EuclideanSpace ℝ (Fin n))) :=
  memLp_top_of_bound (continuous_waveFreqMultiplier n t).aestronglyMeasurable |t|
    (.of_forall (norm_waveFreqMultiplier_le n t))

/-- Basic fact `\eqref{i-2}`: `|sin θ / θ| ≤ 1` for all `θ : ℝ` (with `L = 1`). -/
theorem abs_sin_div_le_one (θ : ℝ) : |Real.sin θ / θ| ≤ 1 := by
  by_cases hθ : θ = 0
  · simp [hθ]
  · rw [← Real.sinc_of_ne_zero hθ]; exact Real.abs_sinc_le_one θ

/-- Threshold `δ₀ := 1 / 2 ∈ (0, 1)` used in `\eqref{i-3}` and low-frequency region `L₀`. -/
def deltaZero : ℝ := (1 / 2 : ℝ)

/-- Definitional unfolding of `deltaZero`. -/
theorem deltaZero_def : deltaZero = (1 / 2 : ℝ) := rfl

/-- `deltaZero ∈ (0, 1)`. -/
theorem deltaZero_mem_Ioo : deltaZero ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [deltaZero_def]; exact ⟨by norm_num, by norm_num⟩

/-- Basic fact `\eqref{i-3}`: `|sin θ / θ| ≥ 1 / 2` for `θ ∈ (0, δ₀]`. -/
theorem abs_sin_div_ge_half_of_mem_Ioc {θ : ℝ} (hθ : θ ∈ Set.Ioc 0 deltaZero) :
    (1 / 2 : ℝ) ≤ |Real.sin θ / θ| := by
  have hθ_lt : θ < Real.pi / 3 := hθ.2.trans_lt (by rw [deltaZero_def]; linarith [Real.pi_gt_three])
  have habs : |θ| < Real.pi / 2 := by rw [abs_of_nonneg hθ.1.le]; linarith [Real.pi_pos]
  have hcos : Real.cos (Real.pi / 3) ≤ Real.cos θ :=
    Real.strictAntiOn_cos.antitoneOn ⟨hθ.1.le, hθ_lt.le.trans (by linarith [Real.pi_pos])⟩
      ⟨by positivity, by linarith [Real.pi_pos]⟩ hθ_lt.le
  have hsinc := (Real.cos_pi_div_three.symm.trans_le hcos).trans (Real.cos_le_sinc habs)
  rw [Real.sinc_of_ne_zero hθ.1.ne'] at hsinc; exact hsinc.trans (le_abs_self _)

/-- Basic fact `\eqref{i-4}`: `‖a + b‖² ≥ (1 / 2) ‖a‖² - ‖b‖²` in any seminormed group. -/
theorem sq_norm_add_ge_half_sub {E : Type*} [SeminormedAddCommGroup E] (a b : E) :
    (1 / 2 : ℝ) * ‖a‖ ^ 2 - ‖b‖ ^ 2 ≤ ‖a + b‖ ^ 2 := by
  have htri : ‖a‖ ≤ ‖a + b‖ + ‖b‖ := by simpa [add_sub_cancel_right] using norm_sub_le (a + b) b
  have hsq : ‖a‖ ^ 2 ≤ (‖a + b‖ + ‖b‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg a) htri 2
  nlinarith [sq_nonneg (‖a + b‖ - ‖b‖)]

end DispersionAndWaveKernel

/-! ### Fourier Decomposition, Remainder Bound, and Frequency Regions -/

section FourierSplitAndRegions

/-- Cosine remainder part `A(ξ) = ∫ x, (cos ⟪x, ξ⟫ - 1) u₁(x)` in `\eqref{9-1}`. -/
def fourierCosPart {n : ℕ} (u₁ : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin n), (Real.cos ⟪x, ξ⟫_ℝ - 1) * u₁ x

/-- Definitional unfolding of `fourierCosPart`. -/
theorem fourierCosPart_def {n : ℕ} (u₁ : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    fourierCosPart u₁ ξ = ∫ x : EuclideanSpace ℝ (Fin n), (Real.cos ⟪x, ξ⟫_ℝ - 1) * u₁ x := rfl

/-- Sine remainder part `B(ξ) = ∫ x, sin ⟪x, ξ⟫ u₁(x)` in `\eqref{9-1}`. -/
def fourierSinPart {n : ℕ} (u₁ : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ x : EuclideanSpace ℝ (Fin n), Real.sin ⟪x, ξ⟫_ℝ * u₁ x

/-- Definitional unfolding of `fourierSinPart`. -/
theorem fourierSinPart_def {n : ℕ} (u₁ : EuclideanSpace ℝ (Fin n) → ℝ)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    fourierSinPart u₁ ξ = ∫ x : EuclideanSpace ℝ (Fin n), Real.sin ⟪x, ξ⟫_ℝ * u₁ x := rfl

private theorem integrable_cos_sub_one_mul {n : ℕ} {u₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : Integrable u₁ volume) (ξ : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ (Real.cos ⟪x, ξ⟫_ℝ - 1) * u₁ x) volume := by
  refine hu₁.bdd_mul (c := 2)
    ((Real.continuous_cos.comp (continuous_id.inner continuous_const)).sub
      continuous_const).aestronglyMeasurable (.of_forall fun x ↦ ?_)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> linarith [Real.neg_one_le_cos ⟪x, ξ⟫_ℝ, Real.cos_le_one ⟪x, ξ⟫_ℝ]

private theorem integrable_sin_mul {n : ℕ} {u₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : Integrable u₁ volume) (ξ : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦ Real.sin ⟪x, ξ⟫_ℝ * u₁ x) volume :=
  hu₁.bdd_mul (c := 1)
    (Real.continuous_sin.comp (continuous_id.inner continuous_const)).aestronglyMeasurable
    (.of_forall fun _ ↦ by simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _)

private lemma cexp_neg_mul_I_sub_one_mul (θ u : ℝ) :
    (((Real.cos θ - 1) * u : ℝ) : ℂ) - Complex.I * ((Real.sin θ * u : ℝ) : ℂ) =
      (Complex.exp (-((θ : ℂ) * Complex.I)) - 1) * (u : ℂ) := by
  rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I, Real.cos_neg, Real.sin_neg]
  push_cast; ring

private lemma fourierRemainder_eq_integral {n : ℕ} {u₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : Integrable u₁ volume) (ξ : EuclideanSpace ℝ (Fin n)) :
    (fourierCosPart u₁ ξ : ℂ) - Complex.I * (fourierSinPart u₁ ξ : ℂ) =
      ∫ x : EuclideanSpace ℝ (Fin n),
        (Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) - 1) * (u₁ x : ℂ) := by
  have hcos := integrable_cos_sub_one_mul hu₁ ξ; have hsin := integrable_sin_mul hu₁ ξ
  have h1 : (fourierCosPart u₁ ξ : ℂ) =
      ∫ x : EuclideanSpace ℝ (Fin n), (((Real.cos ⟪x, ξ⟫_ℝ - 1) * u₁ x : ℝ) : ℂ) := by
    rw [fourierCosPart_def]
    exact (integral_ofReal (f := fun x ↦ (Real.cos ⟪x, ξ⟫_ℝ - 1) * u₁ x)).symm
  have h2 : Complex.I * (fourierSinPart u₁ ξ : ℂ) =
      ∫ x : EuclideanSpace ℝ (Fin n), Complex.I * ((Real.sin ⟪x, ξ⟫_ℝ * u₁ x : ℝ) : ℂ) := by
    rw [fourierSinPart_def, integral_const_mul]
    exact congrArg (Complex.I * ·)
      (integral_ofReal (f := fun x ↦ Real.sin ⟪x, ξ⟫_ℝ * u₁ x)).symm
  have hsub := (integral_sub hcos.ofReal (hsin.ofReal.const_mul Complex.I)).symm
  rw [h1, h2]
  exact hsub.trans (integral_congr_ae (.of_forall fun x ↦
    cexp_neg_mul_I_sub_one_mul ⟪x, ξ⟫_ℝ (u₁ x)))

/-- Low-frequency Fourier decomposition `\eqref{9-1}`:
`\hat{u}_1(ξ) = ∫ u₁ + (A(ξ) - i B(ξ))`. -/
theorem paperFourier_real_eq_split {n : ℕ} {u₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hu₁ : Integrable u₁ volume) (ξ : EuclideanSpace ℝ (Fin n)) :
    paperFourier (fun x ↦ (u₁ x : ℂ)) ξ =
      ((∫ x : EuclideanSpace ℝ (Fin n), u₁ x : ℝ) : ℂ) +
        ((fourierCosPart u₁ ξ : ℂ) - Complex.I * (fourierSinPart u₁ ξ : ℂ)) := by
  have hint : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      (Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) - 1) * (u₁ x : ℂ)) volume :=
    ((integrable_cos_sub_one_mul hu₁ ξ).ofReal.sub
      ((integrable_sin_mul hu₁ ξ).ofReal.const_mul Complex.I)).congr
      (.of_forall fun x ↦ cexp_neg_mul_I_sub_one_mul ⟪x, ξ⟫_ℝ (u₁ x))
  have h0 : ((∫ x : EuclideanSpace ℝ (Fin n), u₁ x : ℝ) : ℂ) =
      ∫ x : EuclideanSpace ℝ (Fin n), (u₁ x : ℂ) := by convert (integral_ofReal (f := u₁)).symm
  have hadd : ((∫ x : EuclideanSpace ℝ (Fin n), u₁ x : ℝ) : ℂ) +
        ((fourierCosPart u₁ ξ : ℂ) - Complex.I * (fourierSinPart u₁ ξ : ℂ)) =
      ∫ x : EuclideanSpace ℝ (Fin n),
        (u₁ x : ℂ) + (Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) - 1) * (u₁ x : ℂ) := by
    rw [h0, fourierRemainder_eq_integral hu₁ ξ]; convert (integral_add hu₁.ofReal hint).symm
  rw [paperFourier_def, hadd]
  exact integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [smul_eq_mul]; ring)

private theorem norm_exp_neg_mul_I_sub_one_le_rpow {θ γ : ℝ} (hγ : γ ∈ Set.Ioc 0 1) :
    ‖Complex.exp (-((θ : ℂ) * Complex.I)) - 1‖ ≤ 2 * |θ| ^ γ := by
  have hlin : ‖Complex.exp (-((θ : ℂ) * Complex.I)) - 1‖ ≤ |θ| := by
    rw [show -((θ : ℂ) * Complex.I) = Complex.I * ((-θ : ℝ) : ℂ) by push_cast; ring]
    simpa [Real.norm_eq_abs, abs_neg] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := -θ)
  have hbdd : ‖Complex.exp (-((θ : ℂ) * Complex.I)) - 1‖ ≤ 2 := by
    calc ‖Complex.exp (-((θ : ℂ) * Complex.I)) - 1‖
        ≤ ‖Complex.exp (-((θ : ℂ) * Complex.I))‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = 2 := by
        rw [show -((θ : ℂ) * Complex.I) = ((-θ : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num
  rcases le_or_gt |θ| 1 with hle | hgt
  · have hrpow : |θ| ≤ |θ| ^ γ := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge' (abs_nonneg θ) hle hγ.1.le hγ.2
    linarith [Real.rpow_nonneg (abs_nonneg θ) γ]
  · linarith [(Real.one_lt_rpow hgt hγ.1).le]

/-- Weighted `L^{1,γ}` Fourier remainder bound `\eqref{i-8}`:
for `γ ∈ (0, 1]` and `u₁ ∈ L^{1,γ}(ℝⁿ)`, `‖A(ξ) - i B(ξ)‖ ≤ 2 ‖ξ‖^γ ‖u₁‖_{1,γ}`. -/
theorem norm_fourierRemainder_le {n : ℕ} {γ : ℝ} {u₁ : EuclideanSpace ℝ (Fin n) → ℝ}
    (hγ : γ ∈ Set.Ioc 0 1) (hu₁ : MemWeightedL1Gamma n γ u₁)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ‖(fourierCosPart u₁ ξ : ℂ) - Complex.I * (fourierSinPart u₁ ξ : ℂ)‖ ≤
      2 * ‖ξ‖ ^ γ * weightedL1GammaNorm n γ u₁ := by
  have hu₁_int : Integrable u₁ volume := hu₁.integrable
  have hint_norm : Integrable (fun x : EuclideanSpace ℝ (Fin n) ↦
      ‖(Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) - 1) * (u₁ x : ℂ)‖) volume :=
    (((integrable_cos_sub_one_mul hu₁_int ξ).ofReal.sub
      ((integrable_sin_mul hu₁_int ξ).ofReal.const_mul Complex.I)).norm).congr
      (.of_forall fun x ↦ congrArg norm (cexp_neg_mul_I_sub_one_mul ⟪x, ξ⟫_ℝ (u₁ x)))
  rw [fourierRemainder_eq_integral hu₁_int ξ]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hmono : ∫ x : EuclideanSpace ℝ (Fin n),
        ‖(Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) - 1) * (u₁ x : ℂ)‖ ≤
      ∫ x : EuclideanSpace ℝ (Fin n), 2 * ‖ξ‖ ^ γ * ((1 + ‖x‖ ^ γ) * |u₁ x|) := by
    refine integral_mono hint_norm (hu₁.2.const_mul (2 * ‖ξ‖ ^ γ)) fun x ↦ ?_
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hcs : |⟪x, ξ⟫_ℝ| ^ γ ≤ ‖x‖ ^ γ * ‖ξ‖ ^ γ := by
      rw [← Real.mul_rpow (norm_nonneg x) (norm_nonneg ξ)]
      exact Real.rpow_le_rpow (abs_nonneg _) (abs_real_inner_le_norm x ξ) hγ.1.le
    have h2 : ‖Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) - 1‖ ≤
        2 * ‖ξ‖ ^ γ * (1 + ‖x‖ ^ γ) := by
      calc ‖Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) - 1‖ ≤ 2 * |⟪x, ξ⟫_ℝ| ^ γ :=
            norm_exp_neg_mul_I_sub_one_le_rpow hγ
        _ ≤ 2 * ‖ξ‖ ^ γ * ‖x‖ ^ γ := by linarith
        _ ≤ 2 * ‖ξ‖ ^ γ * (1 + ‖x‖ ^ γ) :=
          mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) (by positivity)
    calc ‖Complex.exp (-((⟪x, ξ⟫_ℝ : ℂ) * Complex.I)) - 1‖ * |u₁ x|
        ≤ 2 * ‖ξ‖ ^ γ * (1 + ‖x‖ ^ γ) * |u₁ x| := mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
      _ = 2 * ‖ξ‖ ^ γ * ((1 + ‖x‖ ^ γ) * |u₁ x|) := by ring
  exact hmono.trans_eq (by rw [integral_const_mul, weightedL1GammaNorm_def])

/-- Low-frequency cutoff radius `A(t) = δ₀ / √(t² - δ₀²)` in `\eqref{ike-10}` and `\eqref{155-1}`.
-/
def lowFreqRadius (t : ℝ) : ℝ := deltaZero / Real.sqrt (t ^ 2 - deltaZero ^ 2)

/-- Definitional unfolding of `lowFreqRadius`. -/
theorem lowFreqRadius_def (t : ℝ) :
    lowFreqRadius t = deltaZero / Real.sqrt (t ^ 2 - deltaZero ^ 2) := rfl

/-- For `δ₀ < t`, `0 < lowFreqRadius t`. -/
theorem lowFreqRadius_pos {t : ℝ} (ht : deltaZero < t) : 0 < lowFreqRadius t :=
  div_pos deltaZero_mem_Ioo.1 (Real.sqrt_pos.mpr (by nlinarith [deltaZero_mem_Ioo.1]))

/-- Low-frequency ball `L₀(t) = {ξ ∈ ℝⁿ | ‖ξ‖ ≤ lowFreqRadius t}` from `\eqref{ike-10}`. -/
def lowFreqSet (n : ℕ) (t : ℝ) : Set (EuclideanSpace ℝ (Fin n)) := {ξ | ‖ξ‖ ≤ lowFreqRadius t}

/-- Definitional unfolding of `lowFreqSet`. -/
theorem lowFreqSet_def (n : ℕ) (t : ℝ) :
    lowFreqSet n t = {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ lowFreqRadius t} := rfl

/-- Membership characterization for `lowFreqSet`. -/
@[simp, grind =]
theorem mem_lowFreqSet_iff (n : ℕ) (t : ℝ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ξ ∈ lowFreqSet n t ↔ ‖ξ‖ ≤ lowFreqRadius t := Iff.rfl

/-- `lowFreqSet n t` is measurable. -/
theorem measurableSet_lowFreqSet (n : ℕ) (t : ℝ) : MeasurableSet (lowFreqSet n t) :=
  (isClosed_le continuous_norm continuous_const).measurableSet

/-- `lowFreqSet n t` is compact. -/
theorem isCompact_lowFreqSet (n : ℕ) (t : ℝ) : IsCompact (lowFreqSet n t) := by
  simpa [lowFreqSet, Metric.closedBall, dist_zero_right] using
    isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (lowFreqRadius t)

/-- Frequency equivalence for `\eqref{ike-10}`: for `t > δ₀`,
`ξ ∈ L₀(t) ↔ t * f(‖ξ‖) ∈ [0, δ₀]`. -/
theorem mem_lowFreqSet_iff_mul_dispersionSymbol_mem_Icc {n : ℕ} {t : ℝ} (ht : deltaZero < t)
    (ξ : EuclideanSpace ℝ (Fin n)) :
    ξ ∈ lowFreqSet n t ↔ t * dispersionSymbol ‖ξ‖ ∈ Set.Icc 0 deltaZero := by
  have hδ := deltaZero_mem_Ioo.1; have ht_pos : 0 < t := hδ.trans ht
  have hsub : 0 < t ^ 2 - deltaZero ^ 2 := by nlinarith
  have hsqrt : 0 < Real.sqrt (1 + ‖ξ‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hnonneg : 0 ≤ t * dispersionSymbol ‖ξ‖ :=
    mul_nonneg ht_pos.le (dispersionSymbol_nonneg (norm_nonneg ξ))
  rw [mem_lowFreqSet_iff, Set.mem_Icc, and_iff_right hnonneg, lowFreqRadius_def,
    dispersionSymbol_def, ← mul_div_assoc, div_le_iff₀ hsqrt,
    ← sq_le_sq₀ (mul_nonneg ht_pos.le (norm_nonneg ξ)) (mul_nonneg hδ.le hsqrt.le),
    ← sq_le_sq₀ (norm_nonneg ξ) (div_nonneg hδ.le (Real.sqrt_nonneg _)),
    mul_pow, mul_pow, div_pow, Real.sq_sqrt hsub.le,
    Real.sq_sqrt (by positivity : 0 ≤ 1 + ‖ξ‖ ^ 2)]
  exact ⟨fun h ↦ by rw [le_div_iff₀ hsub] at h; nlinarith,
    fun h ↦ by rw [le_div_iff₀ hsub]; nlinarith⟩

/-- High-dimensional low-frequency region `M₀ = {ξ ∈ ℝⁿ | ‖ξ‖ ≤ 1 / √3}` from Section 5. -/
def highDimLowSet (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) := {ξ | ‖ξ‖ ≤ 1 / Real.sqrt 3}

/-- Definitional unfolding of `highDimLowSet`. -/
theorem highDimLowSet_def (n : ℕ) :
    highDimLowSet n = {ξ : EuclideanSpace ℝ (Fin n) | ‖ξ‖ ≤ 1 / Real.sqrt 3} := rfl

/-- Membership characterization for `highDimLowSet`. -/
@[simp, grind =]
theorem mem_highDimLowSet_iff (n : ℕ) (ξ : EuclideanSpace ℝ (Fin n)) :
    ξ ∈ highDimLowSet n ↔ ‖ξ‖ ≤ (Real.sqrt 3)⁻¹ := by simp [highDimLowSet, one_div]

/-- `highDimLowSet n` is measurable. -/
theorem measurableSet_highDimLowSet (n : ℕ) : MeasurableSet (highDimLowSet n) :=
  (isClosed_le continuous_norm continuous_const).measurableSet

/-- `highDimLowSet n` is compact. -/
theorem isCompact_highDimLowSet (n : ℕ) : IsCompact (highDimLowSet n) := by
  simpa [highDimLowSet, Metric.closedBall, dist_zero_right] using
    isCompact_closedBall (0 : EuclideanSpace ℝ (Fin n)) (1 / Real.sqrt 3)

/-- Frequency equivalence for `M₀`: `ξ ∈ M₀ ↔ f(‖ξ‖) ≤ 1 / 2`. -/
theorem mem_highDimLowSet_iff_dispersionSymbol_le_half {n : ℕ} (ξ : EuclideanSpace ℝ (Fin n)) :
    ξ ∈ highDimLowSet n ↔ dispersionSymbol ‖ξ‖ ≤ 1 / 2 := by
  have hsqrt : 0 < Real.sqrt (1 + ‖ξ‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [mem_highDimLowSet_iff, dispersionSymbol_def, div_le_iff₀ hsqrt, ← one_div,
    ← sq_le_sq₀ (norm_nonneg ξ) (by positivity),
    ← sq_le_sq₀ (norm_nonneg ξ) (mul_nonneg (by norm_num) hsqrt.le),
    div_pow, one_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity)]
  constructor <;> intro h <;> linarith

end FourierSplitAndRegions

end Papers.arxiv_2307_13329
