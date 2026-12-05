module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Soumik Purkayastha, Peter X. -K. Song,
   "Quantification and cross-fitting inference of asymmetric relations under generative exposure
   mapping models", arXiv:2311.04696 (v7), https://arxiv.org/abs/2311.04696. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import PaperLib.InformationTheory.Entropy.Euclidean
public import Mathlib.Probability.Moments.Covariance
public import TauCeti.Probability.Distributions.Beta.Basic
public import TauCeti.Probability.Distributions.Uniform.Basic

import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Measure.WithDensity

/-!
# GEM Dynamics, Functional Orthogonality, and Asymmetry Coefficient

Formalization of Sections 2–3 of Purkayastha & Song (`arXiv:2311.04696v7`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):
* `HasContractingDynamics` (`def:contract`) and `HasExpandingDynamics` (`rem:dynamics`).
* `IsFunctionallyOrthogonal` (`ass:Iden1`), `isFunctionallyOrthogonal_uniformZeroOne`
  (`rem:strong_1`), power (`k > 1`, `0 < k < 1`), logarithmic, and `Beta(2, b)` characterizations
  (Remark 3, plus boundary non-differentiability at `0` and `[a, 1]` compact forms), covariance
  links (Remark 4), and concrete counterexample context in `Counterexamples.lean`.
* `asymmetryCoeff` (`def:pac_alt`), change-of-variables entropy identity (`eq:igci`), positivity /
  negativity under contracting/expanding dynamics (`eq:pointwise`, `rem:expand`, `eq:pointwise2`),
  and concrete `x ^ 2` / `Real.exp` witnesses on `TauCeti.Probability.uniformMeasure 0 1`.
-/

public section

namespace Papers.arxiv_2311_04696

open Filter InformationTheory MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal Topology ProbabilityTheory

/-! ### 1. Contracting and expanding GEM dynamics -/

section Dynamics

/-- Contracting dynamics: on a compact positive-measure support `γ ⊂ ℝ`, `g` is differentiable on
`γ`, `x ↦ Real.log |deriv g x|` is integrable on `γ`, and the geometric mean
`Real.exp ((volume.real γ)⁻¹ * ∫ x in γ, Real.log |deriv g x|)` is strictly less than `1`. -/
def HasContractingDynamics (g : ℝ → ℝ) (γ : Set ℝ) : Prop :=
  IsCompact γ ∧ 0 < volume.real γ ∧ DifferentiableOn ℝ g γ ∧
    IntegrableOn (fun x ↦ Real.log |deriv g x|) γ volume ∧
    Real.exp ((volume.real γ)⁻¹ * ∫ x in γ, Real.log |deriv g x|) < 1

/-- Unapplied definitional equality for `HasContractingDynamics`. -/
theorem hasContractingDynamics_def : HasContractingDynamics = fun g γ ↦
    IsCompact γ ∧ 0 < volume.real γ ∧ DifferentiableOn ℝ g γ ∧
      IntegrableOn (fun x ↦ Real.log |deriv g x|) γ volume ∧
      Real.exp ((volume.real γ)⁻¹ * ∫ x in γ, Real.log |deriv g x|) < 1 := by rfl

/-- Characterization of `HasContractingDynamics`. -/
@[simp, grind =]
theorem hasContractingDynamics_iff (g : ℝ → ℝ) (γ : Set ℝ) :
    HasContractingDynamics g γ ↔ IsCompact γ ∧ 0 < volume.real γ ∧ DifferentiableOn ℝ g γ ∧
      IntegrableOn (fun x ↦ Real.log |deriv g x|) γ volume ∧
      Real.exp ((volume.real γ)⁻¹ * ∫ x in γ, Real.log |deriv g x|) < 1 := by rfl

section
variable {g : ℝ → ℝ} {γ : Set ℝ}
theorem HasContractingDynamics.isCompact (h : HasContractingDynamics g γ) : IsCompact γ := h.1
theorem HasContractingDynamics.volume_real_pos (h : HasContractingDynamics g γ) :
    0 < volume.real γ := h.2.1
theorem HasContractingDynamics.differentiableOn (h : HasContractingDynamics g γ) :
    DifferentiableOn ℝ g γ := h.2.2.1
theorem HasContractingDynamics.integrableOn_log_abs_deriv (h : HasContractingDynamics g γ) :
    IntegrableOn (fun x ↦ Real.log |deriv g x|) γ volume := h.2.2.2.1
theorem HasContractingDynamics.exp_mean_log_deriv_lt_one (h : HasContractingDynamics g γ) :
    Real.exp ((volume.real γ)⁻¹ * ∫ x in γ, Real.log |deriv g x|) < 1 := h.2.2.2.2
theorem HasContractingDynamics.mean_log_deriv_lt_zero (h : HasContractingDynamics g γ) :
    (volume.real γ)⁻¹ * ∫ x in γ, Real.log |deriv g x| < 0 :=
  Real.exp_lt_one_iff.mp h.exp_mean_log_deriv_lt_one
theorem HasContractingDynamics.integral_log_deriv_lt_zero (h : HasContractingDynamics g γ) :
    ∫ x in γ, Real.log |deriv g x| < 0 := by
  have := h.mean_log_deriv_lt_zero; have := h.volume_real_pos; nlinarith [mul_inv_cancel₀ this.ne']
end

/-- Equivalence of contracting dynamics with negativity of the mean log-derivative. -/
theorem hasContractingDynamics_iff_mean_lt_zero (g : ℝ → ℝ) (γ : Set ℝ) :
    HasContractingDynamics g γ ↔ IsCompact γ ∧ 0 < volume.real γ ∧ DifferentiableOn ℝ g γ ∧
      IntegrableOn (fun x ↦ Real.log |deriv g x|) γ volume ∧
      (volume.real γ)⁻¹ * ∫ x in γ, Real.log |deriv g x| < 0 := by
  rw [hasContractingDynamics_iff, Real.exp_lt_one_iff]

/-- Equivalence of contracting dynamics with negativity of `∫ x in γ, Real.log |deriv g x|`. -/
theorem hasContractingDynamics_iff_integral_lt_zero (g : ℝ → ℝ) (γ : Set ℝ) :
    HasContractingDynamics g γ ↔ IsCompact γ ∧ 0 < volume.real γ ∧ DifferentiableOn ℝ g γ ∧
      IntegrableOn (fun x ↦ Real.log |deriv g x|) γ volume ∧
      ∫ x in γ, Real.log |deriv g x| < 0 := by
  rw [hasContractingDynamics_iff_mean_lt_zero]
  refine ⟨fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, ?_⟩,
    fun ⟨h1, h2, h3, h4, h5⟩ ↦ ⟨h1, h2, h3, h4, mul_neg_of_pos_of_neg (inv_pos.mpr h2) h5⟩⟩
  by_contra! hnn; have := mul_nonneg (inv_nonneg.mpr h2.le) hnn; linarith

/-- Expanding dynamics: on a compact positive-measure support `γ ⊂ ℝ`, `g` is differentiable on
`γ`, `x ↦ Real.log |deriv g x|` is integrable on `γ`, and the geometric mean
`Real.exp ((volume.real γ)⁻¹ * ∫ x in γ, Real.log |deriv g x|)` is strictly greater than `1`. -/
def HasExpandingDynamics (g : ℝ → ℝ) (γ : Set ℝ) : Prop :=
  IsCompact γ ∧ 0 < volume.real γ ∧ DifferentiableOn ℝ g γ ∧
    IntegrableOn (fun x ↦ Real.log |deriv g x|) γ volume ∧
    1 < Real.exp ((volume.real γ)⁻¹ * ∫ x in γ, Real.log |deriv g x|)

/-- Unapplied definitional equality for `HasExpandingDynamics`. -/
theorem hasExpandingDynamics_def : HasExpandingDynamics = fun g γ ↦
    IsCompact γ ∧ 0 < volume.real γ ∧ DifferentiableOn ℝ g γ ∧
      IntegrableOn (fun x ↦ Real.log |deriv g x|) γ volume ∧
      1 < Real.exp ((volume.real γ)⁻¹ * ∫ x in γ, Real.log |deriv g x|) := by rfl

/-- Characterization of `HasExpandingDynamics`. -/
@[simp, grind =]
theorem hasExpandingDynamics_iff (g : ℝ → ℝ) (γ : Set ℝ) :
    HasExpandingDynamics g γ ↔ IsCompact γ ∧ 0 < volume.real γ ∧ DifferentiableOn ℝ g γ ∧
      IntegrableOn (fun x ↦ Real.log |deriv g x|) γ volume ∧
      1 < Real.exp ((volume.real γ)⁻¹ * ∫ x in γ, Real.log |deriv g x|) := by rfl

section
variable {g : ℝ → ℝ} {γ : Set ℝ}
theorem HasExpandingDynamics.isCompact (h : HasExpandingDynamics g γ) : IsCompact γ := h.1
theorem HasExpandingDynamics.volume_real_pos (h : HasExpandingDynamics g γ) :
    0 < volume.real γ := h.2.1
theorem HasExpandingDynamics.differentiableOn (h : HasExpandingDynamics g γ) :
    DifferentiableOn ℝ g γ := h.2.2.1
theorem HasExpandingDynamics.integrableOn_log_abs_deriv (h : HasExpandingDynamics g γ) :
    IntegrableOn (fun x ↦ Real.log |deriv g x|) γ volume := h.2.2.2.1
theorem HasExpandingDynamics.one_lt_exp_mean_log_deriv (h : HasExpandingDynamics g γ) :
    1 < Real.exp ((volume.real γ)⁻¹ * ∫ x in γ, Real.log |deriv g x|) := h.2.2.2.2
theorem HasExpandingDynamics.mean_log_deriv_pos (h : HasExpandingDynamics g γ) :
    0 < (volume.real γ)⁻¹ * ∫ x in γ, Real.log |deriv g x| :=
  Real.one_lt_exp_iff.mp h.one_lt_exp_mean_log_deriv
theorem HasExpandingDynamics.integral_log_deriv_pos (h : HasExpandingDynamics g γ) :
    0 < ∫ x in γ, Real.log |deriv g x| :=
  (mul_pos_iff_of_pos_left (inv_pos.mpr h.volume_real_pos)).mp h.mean_log_deriv_pos
end

/-- Equivalence of expanding dynamics with positivity of the mean log-derivative. -/
theorem hasExpandingDynamics_iff_mean_pos (g : ℝ → ℝ) (γ : Set ℝ) :
    HasExpandingDynamics g γ ↔ IsCompact γ ∧ 0 < volume.real γ ∧ DifferentiableOn ℝ g γ ∧
      IntegrableOn (fun x ↦ Real.log |deriv g x|) γ volume ∧
      0 < (volume.real γ)⁻¹ * ∫ x in γ, Real.log |deriv g x| := by
  rw [hasExpandingDynamics_iff, Real.one_lt_exp_iff]

/-- Equivalence of expanding dynamics with positivity of `∫ x in γ, Real.log |deriv g x|`. -/
theorem hasExpandingDynamics_iff_integral_pos (g : ℝ → ℝ) (γ : Set ℝ) :
    HasExpandingDynamics g γ ↔ IsCompact γ ∧ 0 < volume.real γ ∧ DifferentiableOn ℝ g γ ∧
      IntegrableOn (fun x ↦ Real.log |deriv g x|) γ volume ∧
      0 < ∫ x in γ, Real.log |deriv g x| := by
  rw [hasExpandingDynamics_iff_mean_pos]
  exact and_congr_right fun _ ↦ and_congr_right fun h2 ↦ and_congr_right fun _ ↦
    and_congr_right fun _ ↦ mul_pos_iff_of_pos_left (inv_pos.mpr h2)

/-- Contracting and expanding dynamics are mutually exclusive. -/
theorem HasContractingDynamics.not_hasExpandingDynamics {g : ℝ → ℝ} {γ : Set ℝ}
    (hc : HasContractingDynamics g γ) : ¬ HasExpandingDynamics g γ := fun he ↦
  lt_asymm hc.integral_log_deriv_lt_zero he.integral_log_deriv_pos

end Dynamics

/-! ### 2. Functional orthogonality -/

section FunctionalOrthogonality

/-- Functional orthogonality: on a compact positive-measure support `𝒳 ⊂ ℝ`, `g` is
differentiable on `𝒳`, both `log |deriv g x| * f_X x` and `log |deriv g x|` are integrable on `𝒳`,
and `∫ x in 𝒳, Real.log |deriv g x| * f_X x = (volume.real 𝒳)⁻¹ * ∫ x in 𝒳, Real.log
|deriv g x|`. -/
def IsFunctionallyOrthogonal (g : ℝ → ℝ) (f_X : ℝ → ℝ) (𝒳 : Set ℝ) : Prop :=
  IsCompact 𝒳 ∧ 0 < volume.real 𝒳 ∧ DifferentiableOn ℝ g 𝒳 ∧
    IntegrableOn (fun x ↦ Real.log |deriv g x| * f_X x) 𝒳 volume ∧
    IntegrableOn (fun x ↦ Real.log |deriv g x|) 𝒳 volume ∧
    ∫ x in 𝒳, Real.log |deriv g x| * f_X x = (volume.real 𝒳)⁻¹ * ∫ x in 𝒳, Real.log |deriv g x|

/-- Unapplied definitional equality for `IsFunctionallyOrthogonal`. -/
theorem isFunctionallyOrthogonal_def : IsFunctionallyOrthogonal = fun g f_X 𝒳 ↦
    IsCompact 𝒳 ∧ 0 < volume.real 𝒳 ∧ DifferentiableOn ℝ g 𝒳 ∧
      IntegrableOn (fun x ↦ Real.log |deriv g x| * f_X x) 𝒳 volume ∧
      IntegrableOn (fun x ↦ Real.log |deriv g x|) 𝒳 volume ∧
      ∫ x in 𝒳, Real.log |deriv g x| * f_X x =
        (volume.real 𝒳)⁻¹ * ∫ x in 𝒳, Real.log |deriv g x| := by rfl

/-- Characterization of `IsFunctionallyOrthogonal`. -/
@[simp, grind =]
theorem isFunctionallyOrthogonal_iff (g : ℝ → ℝ) (f_X : ℝ → ℝ) (𝒳 : Set ℝ) :
    IsFunctionallyOrthogonal g f_X 𝒳 ↔
      IsCompact 𝒳 ∧ 0 < volume.real 𝒳 ∧ DifferentiableOn ℝ g 𝒳 ∧
        IntegrableOn (fun x ↦ Real.log |deriv g x| * f_X x) 𝒳 volume ∧
        IntegrableOn (fun x ↦ Real.log |deriv g x|) 𝒳 volume ∧
        ∫ x in 𝒳, Real.log |deriv g x| * f_X x =
          (volume.real 𝒳)⁻¹ * ∫ x in 𝒳, Real.log |deriv g x| := by rfl

section
variable {g f_X : ℝ → ℝ} {𝒳 : Set ℝ}
theorem IsFunctionallyOrthogonal.isCompact (h : IsFunctionallyOrthogonal g f_X 𝒳) :
    IsCompact 𝒳 := h.1
theorem IsFunctionallyOrthogonal.volume_real_pos (h : IsFunctionallyOrthogonal g f_X 𝒳) :
    0 < volume.real 𝒳 := h.2.1
theorem IsFunctionallyOrthogonal.differentiableOn (h : IsFunctionallyOrthogonal g f_X 𝒳) :
    DifferentiableOn ℝ g 𝒳 := h.2.2.1
theorem IsFunctionallyOrthogonal.integrableOn_log_abs_deriv_mul
    (h : IsFunctionallyOrthogonal g f_X 𝒳) :
    IntegrableOn (fun x ↦ Real.log |deriv g x| * f_X x) 𝒳 volume := h.2.2.2.1
theorem IsFunctionallyOrthogonal.integrableOn_log_abs_deriv
    (h : IsFunctionallyOrthogonal g f_X 𝒳) :
    IntegrableOn (fun x ↦ Real.log |deriv g x|) 𝒳 volume := h.2.2.2.2.1
theorem IsFunctionallyOrthogonal.integral_eq (h : IsFunctionallyOrthogonal g f_X 𝒳) :
    ∫ x in 𝒳, Real.log |deriv g x| * f_X x =
      (volume.real 𝒳)⁻¹ * ∫ x in 𝒳, Real.log |deriv g x| := h.2.2.2.2.2
end

private lemma ae_Ioo_Icc_zero_one :
    (Set.Ioo (0 : ℝ) 1 : Set ℝ) ∈ ae (volume.restrict (Set.Icc 0 1)) := by
  rw [mem_ae_iff, Measure.restrict_apply' measurableSet_Icc]
  refine measure_mono_null (fun x ⟨hnot, h0, h1⟩ ↦ by_contra fun hm ↦ hnot ⟨lt_of_le_of_ne h0
    fun h ↦ hm (Or.inl h.symm), lt_of_le_of_ne h1 fun h ↦ hm (Or.inr h)⟩)
    ((Set.toFinite ({0, 1} : Set ℝ)).measure_zero volume)

private lemma isFunctionallyOrthogonal_of_ae_one {g f_X : ℝ → ℝ}
    (hg_diff : DifferentiableOn ℝ g (Set.Icc 0 1))
    (hg_int : IntegrableOn (fun x ↦ Real.log |deriv g x|) (Set.Icc 0 1) volume)
    (hf_ae : f_X =ᵐ[volume.restrict (Set.Icc 0 1)] fun _ ↦ (1 : ℝ)) :
    IsFunctionallyOrthogonal g f_X (Set.Icc 0 1) := by
  have hvol : volume.real (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_real_Icc]
  have hae : (fun x ↦ Real.log |deriv g x| * f_X x) =ᵐ[volume.restrict (Set.Icc 0 1)]
      fun x ↦ Real.log |deriv g x| := by filter_upwards [hf_ae] with x hx; simp [hx]
  exact ⟨isCompact_Icc, by simp [hvol], hg_diff, hg_int.congr_fun_ae hae.symm, hg_int,
    by rw [hvol, inv_one, one_mul, integral_congr_ae hae]⟩

/-- On `𝒳 = [0, 1]`, the uniform indicator density `Set.indicator (Icc 0 1) (fun _ ↦ 1)` is
functionally orthogonal to every differentiable `g` with integrable `log |deriv g|`. -/
theorem isFunctionallyOrthogonal_indicator_Icc_zero_one {g : ℝ → ℝ}
    (hg_diff : DifferentiableOn ℝ g (Set.Icc 0 1))
    (hg_int : IntegrableOn (fun x ↦ Real.log |deriv g x|) (Set.Icc 0 1) volume) :
    IsFunctionallyOrthogonal g (Set.indicator (Set.Icc 0 1) (fun _ ↦ (1 : ℝ))) (Set.Icc 0 1) :=
  isFunctionallyOrthogonal_of_ae_one hg_diff hg_int (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx; simp [Set.indicator_of_mem hx])

/-- `TauCeti.Probability.uniformPDFReal 0 1` is functionally orthogonal to every differentiable `g`
on `[0, 1]` with integrable `log |deriv g|`. -/
theorem isFunctionallyOrthogonal_uniformZeroOne {g : ℝ → ℝ}
    (hg_diff : DifferentiableOn ℝ g (Set.Icc 0 1))
    (hg_int : IntegrableOn (fun x ↦ Real.log |deriv g x|) (Set.Icc 0 1) volume) :
    IsFunctionallyOrthogonal g (TauCeti.Probability.uniformPDFReal 0 1) (Set.Icc 0 1) :=
  isFunctionallyOrthogonal_of_ae_one hg_diff hg_int (by
    filter_upwards [ae_Ioo_Icc_zero_one] with x hx
    rw [TauCeti.Probability.uniformPDFReal_of_mem ⟨hx.1, hx.2.le⟩]; norm_num)

/-- Covariance integral identity: when `∫ x in 𝒳, f_X x = 1`, functional orthogonality is
equivalent to vanishing of
`(∫_𝒳 log |deriv g x| * f_X x) - |𝒳|⁻¹ * (∫_𝒳 log |deriv g x|) * (∫_𝒳 f_X x)`. -/
theorem isFunctionallyOrthogonal_iff_cov_eq_zero {g f_X : ℝ → ℝ} {𝒳 : Set ℝ}
    (h𝒳 : IsCompact 𝒳) (hvol : 0 < volume.real 𝒳) (hg_diff : DifferentiableOn ℝ g 𝒳)
    (hint_mul : IntegrableOn (fun x ↦ Real.log |deriv g x| * f_X x) 𝒳 volume)
    (hint_log : IntegrableOn (fun x ↦ Real.log |deriv g x|) 𝒳 volume)
    (hf_mass : ∫ x in 𝒳, f_X x = 1) :
    IsFunctionallyOrthogonal g f_X 𝒳 ↔
      (∫ x in 𝒳, Real.log |deriv g x| * f_X x) -
        (volume.real 𝒳)⁻¹ * (∫ x in 𝒳, Real.log |deriv g x|) * (∫ x in 𝒳, f_X x) = 0 := by
  rw [isFunctionallyOrthogonal_iff]
  simp only [h𝒳, hvol, hg_diff, hint_mul, hint_log, hf_mass, mul_one, true_and, sub_eq_zero]

/-- Uniform-measure covariance formulation: with respect to `μ_unif := (volume 𝒳)⁻¹ •
volume.restrict 𝒳` on `𝒳`, functional orthogonality holds iff
`cov[fun x ↦ Real.log |deriv g x|, f_X; μ_unif] = 0`. -/
theorem isFunctionallyOrthogonal_iff_covariance_uniform_eq_zero {g f_X : ℝ → ℝ} {𝒳 : Set ℝ}
    (h𝒳 : IsCompact 𝒳) (hvol : 0 < volume.real 𝒳) (hg_diff : DifferentiableOn ℝ g 𝒳)
    (hlog_mem : MemLp (fun x ↦ Real.log |deriv g x|) 2 (volume.restrict 𝒳))
    (hf_mem : MemLp f_X 2 (volume.restrict 𝒳)) (hf_mass : ∫ x in 𝒳, f_X x = 1) :
    IsFunctionallyOrthogonal g f_X 𝒳 ↔
      cov[fun x ↦ Real.log |deriv g x|, f_X; (volume 𝒳)⁻¹ • volume.restrict 𝒳] = 0 := by
  have hfin : volume 𝒳 ≠ ⊤ := h𝒳.measure_lt_top.ne
  have hne0 : volume 𝒳 ≠ 0 := fun h0 ↦ by simp [Measure.real, h0] at hvol
  let μ_unif : Measure ℝ := (volume 𝒳)⁻¹ • volume.restrict 𝒳
  have : IsProbabilityMeasure μ_unif := ⟨by simp [μ_unif, ENNReal.inv_mul_cancel hne0 hfin]⟩
  have hcov : cov[fun x ↦ Real.log |deriv g x|, f_X; μ_unif] =
      (volume.real 𝒳)⁻¹ * ((∫ x in 𝒳, Real.log |deriv g x| * f_X x) -
        (volume.real 𝒳)⁻¹ * (∫ x in 𝒳, Real.log |deriv g x|) * (∫ x in 𝒳, f_X x)) := by
    rw [covariance_eq_sub (hlog_mem.smul_measure (by simp [hne0]))
      (hf_mem.smul_measure (by simp [hne0]))]
    simp only [Pi.mul_apply, integral_smul_measure, Measure.real, ENNReal.toReal_inv, smul_eq_mul]
    ring
  have : IsFiniteMeasure (volume.restrict 𝒳) := ⟨by simp [hfin.lt_top]⟩
  rw [isFunctionallyOrthogonal_iff_cov_eq_zero h𝒳 hvol hg_diff
    (hlog_mem.integrable_mul hf_mem) (hlog_mem.integrable (by simp)) hf_mass, hcov,
    mul_eq_zero, or_iff_right (inv_ne_zero hvol.ne')]

/-! #### Remark 3: power maps and Beta distributions -/

private lemma intervalIntegrable_pow_mul_log (m : ℕ) :
    IntervalIntegrable (fun x : ℝ ↦ x ^ m * Real.log x) volume 0 1 :=
  ((intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).continuousOn_mul
    (continuous_pow m).continuousOn).congr (fun _ _ ↦ by ring)

private lemma integral_pow_mul_log_zero_one (m : ℕ) :
    ∫ x in (0 : ℝ)..1, x ^ m * Real.log x = -(1 / ((m + 1 : ℝ) ^ 2)) := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  let F : ℝ → ℝ := fun x ↦
    x ^ (m + 1) * Real.log x / ((m : ℝ) + 1) - x ^ (m + 1) / (((m : ℝ) + 1) ^ 2)
  have hderiv : ∀ x ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt F (x ^ m * Real.log x) x := fun x hx ↦ by
    have hpow : HasDerivAt (fun t : ℝ ↦ t ^ (m + 1)) (((m : ℝ) + 1) * x ^ m) x := by
      simpa [Nat.cast_add, Nat.cast_one] using hasDerivAt_pow (m + 1) x
    convert ((hpow.mul (Real.hasDerivAt_log hx.1.ne')).div_const ((m : ℝ) + 1)).sub
      (hpow.div_const (((m : ℝ) + 1) ^ 2)) using 1
    rw [pow_succ]; field_simp [hm1.ne', hx.1.ne']; ring
  have ht0 : Tendsto F (𝓝[>] 0) (𝓝 0) := by
    have ht1 : Tendsto (fun x : ℝ ↦ x ^ (m + 1) * Real.log x) (𝓝[>] 0) (𝓝 0) :=
      (tendsto_log_mul_rpow_nhdsGT_zero hm1).congr' (by
        filter_upwards [self_mem_nhdsWithin] with x _
        rw [mul_comm, ← Nat.cast_one (R := ℝ), ← Nat.cast_add, Real.rpow_natCast])
    simpa [zero_div, sub_zero] using (ht1.div_const ((m : ℝ) + 1)).sub
      ((((continuous_pow (m + 1)).tendsto' 0 0 (by simp)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0))).div_const (((m : ℝ) + 1) ^ 2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one hderiv
    (intervalIntegrable_pow_mul_log m) ht0 (by simpa [F] using (ContinuousAt.continuousWithinAt
      (by fun_prop (disch := exact one_ne_zero)) : ContinuousWithinAt F (Set.Iio 1) 1).tendsto),
    sub_zero, one_div]

private lemma rpow_log_abs_deriv_ae {k : ℝ} (hk : 0 < k) :
    (fun x ↦ Real.log |deriv (fun t : ℝ ↦ t ^ k) x|) =ᵐ[volume.restrict (Set.Icc 0 1)]
      fun x ↦ Real.log k + (k - 1) * Real.log x := by
  filter_upwards [ae_Ioo_Icc_zero_one] with x hx
  rw [(Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')).deriv,
    abs_of_pos (mul_pos hk (Real.rpow_pos_of_pos hx.1 _)),
    Real.log_mul hk.ne' (Real.rpow_pos_of_pos hx.1 _).ne', Real.log_rpow hx.1]

private lemma integrableOn_rpow_deriv_Icc {k : ℝ} (hk : 0 < k) :
    IntegrableOn (fun x ↦ Real.log |deriv (fun t : ℝ ↦ t ^ k) x|) (Set.Icc 0 1) volume :=
  ((_root_.intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
    (intervalIntegrable_const.add ((intervalIntegral.intervalIntegrable_log'
      (a := 0) (b := 1)).const_mul (k - 1)))).congr_fun_ae (rpow_log_abs_deriv_ae hk).symm

private lemma integral_rpow_deriv_Icc {k : ℝ} (hk : 0 < k) :
    ∫ x in Set.Icc (0 : ℝ) 1, Real.log |deriv (fun t : ℝ ↦ t ^ k) x| = Real.log k - (k - 1) := by
  have hint := (_root_.intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp
    ((intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).const_mul (k - 1))
  rw [integral_congr_ae (rpow_log_abs_deriv_ae hk),
    integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne)) hint, setIntegral_const,
    smul_eq_mul, Real.volume_real_Icc_of_le zero_le_one, sub_zero, one_mul, integral_const_mul,
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_log_from_zero]; simp; ring

private lemma differentiableOn_rpow_Icc {k : ℝ} (hk : 1 < k) :
    DifferentiableOn ℝ (fun x : ℝ ↦ x ^ k) (Set.Icc 0 1) := fun x hx ↦ by
  rcases eq_or_lt_of_le hx.1 with rfl | hx_pos
  · exact (Real.hasDerivAt_rpow_const (Or.inr hk.le)).differentiableAt.differentiableWithinAt
  · exact (Real.hasDerivAt_rpow_const (Or.inl hx_pos.ne')).differentiableAt.differentiableWithinAt

/-- For `k > 1`, `g(x) = x ^ k` and a unit-mass density `f_X` on `[0, 1]` are functionally
orthogonal iff `∫ x in Icc 0 1, Real.log x * f_X x = -1`. -/
theorem isFunctionallyOrthogonal_rpow_iff_integral_log {k : ℝ} (hk : 1 < k) {f_X : ℝ → ℝ}
    (hf_int : IntegrableOn f_X (Set.Icc 0 1) volume)
    (hf_mass : ∫ x in Set.Icc (0 : ℝ) 1, f_X x = 1)
    (hlog_int : IntegrableOn (fun x ↦ Real.log x * f_X x) (Set.Icc 0 1) volume) :
    IsFunctionallyOrthogonal (fun x ↦ x ^ k) f_X (Set.Icc 0 1) ↔
      ∫ x in Set.Icc (0 : ℝ) 1, Real.log x * f_X x = -1 := by
  have hvol : volume.real (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_real_Icc]
  have hk0 : 0 < k := zero_lt_one.trans hk
  have hae_mul : (fun x ↦ Real.log |deriv (fun t : ℝ ↦ t ^ k) x| * f_X x)
      =ᵐ[volume.restrict (Set.Icc 0 1)]
      fun x ↦ Real.log k * f_X x + (k - 1) * (Real.log x * f_X x) := by
    filter_upwards [rpow_log_abs_deriv_ae hk0] with x hx; rw [hx]; ring
  have hlhs : ∫ x in Set.Icc (0 : ℝ) 1, Real.log |deriv (fun t : ℝ ↦ t ^ k) x| * f_X x =
      Real.log k + (k - 1) * ∫ x in Set.Icc (0 : ℝ) 1, Real.log x * f_X x := by
    rw [integral_congr_ae hae_mul, integral_add (hf_int.const_mul _) (hlog_int.const_mul _),
      integral_const_mul, integral_const_mul, hf_mass, mul_one]
  rw [isFunctionallyOrthogonal_iff]
  refine ⟨fun h ↦ mul_left_cancel₀ (sub_ne_zero.mpr hk.ne') ?_, fun h ↦ ⟨isCompact_Icc,
    by rw [hvol]; exact zero_lt_one, differentiableOn_rpow_Icc hk,
    IntegrableOn.congr_fun_ae ((hf_int.const_mul _).add (hlog_int.const_mul _)) hae_mul.symm,
    integrableOn_rpow_deriv_Icc hk0,
    by rw [hlhs, integral_rpow_deriv_Icc hk0, hvol, inv_one, one_mul, h]; ring⟩⟩
  have := h.2.2.2.2.2; rw [hlhs, integral_rpow_deriv_Icc hk0, hvol, inv_one, one_mul] at this
  linarith

/-- For any positive `k ≠ 1` (covering both `0 < k < 1` and `1 < k`), the functional orthogonality
integral equation on `[0, 1]` for `g(x) = x ^ k` holds iff
`∫ x in Icc 0 1, Real.log x * f_X x = -1`. -/
theorem integral_log_abs_deriv_rpow_mul_eq_iff {k : ℝ} (hk0 : 0 < k) (hk1 : k ≠ 1) {f_X : ℝ → ℝ}
    (hf_int : IntegrableOn f_X (Set.Icc 0 1) volume)
    (hf_mass : ∫ x in Set.Icc (0 : ℝ) 1, f_X x = 1)
    (hlog_int : IntegrableOn (fun x ↦ Real.log x * f_X x) (Set.Icc 0 1) volume) :
    (∫ x in Set.Icc (0 : ℝ) 1, Real.log |deriv (fun t : ℝ ↦ t ^ k) x| * f_X x =
        (volume.real (Set.Icc (0 : ℝ) 1))⁻¹ *
          ∫ x in Set.Icc (0 : ℝ) 1, Real.log |deriv (fun t : ℝ ↦ t ^ k) x|) ↔
      ∫ x in Set.Icc (0 : ℝ) 1, Real.log x * f_X x = -1 := by
  have hvol : volume.real (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_real_Icc]
  have hae_mul : (fun x ↦ Real.log |deriv (fun t : ℝ ↦ t ^ k) x| * f_X x)
      =ᵐ[volume.restrict (Set.Icc 0 1)]
      fun x ↦ Real.log k * f_X x + (k - 1) * (Real.log x * f_X x) := by
    filter_upwards [rpow_log_abs_deriv_ae hk0] with x hx; rw [hx]; ring
  have hlhs : ∫ x in Set.Icc (0 : ℝ) 1, Real.log |deriv (fun t : ℝ ↦ t ^ k) x| * f_X x =
      Real.log k + (k - 1) * ∫ x in Set.Icc (0 : ℝ) 1, Real.log x * f_X x := by
    rw [integral_congr_ae hae_mul, integral_add (hf_int.const_mul _) (hlog_int.const_mul _),
      integral_const_mul, integral_const_mul, hf_mass, mul_one]
  rw [hlhs, integral_rpow_deriv_Icc hk0, hvol, inv_one, one_mul]
  constructor
  · intro h
    have hmul : (k - 1) * ∫ x in Set.Icc (0 : ℝ) 1, Real.log x * f_X x = (k - 1) * (-1) := by
      linarith
    exact mul_left_cancel₀ (sub_ne_zero.mpr hk1) hmul
  · intro h; rw [h]; ring

/-- For `0 < k < 1`, `x ↦ x ^ k` fails differentiability within `[0, 1]` at the endpoint `0`. -/
theorem not_differentiableWithinAt_rpow_Icc_zero {k : ℝ} (hk0 : 0 < k) (hk1 : k < 1) :
    ¬ DifferentiableWithinAt ℝ (fun x : ℝ ↦ x ^ k) (Set.Icc 0 1) 0 := by
  intro hdiff
  have hlim : Tendsto (fun x : ℝ ↦ x ^ (k - 1)) (𝓝[>] 0) atTop := by
    refine ((tendsto_rpow_atTop (sub_pos.mpr hk1)).comp tendsto_inv_nhdsGT_zero).congr' ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    dsimp only [Function.comp_def]
    rw [Real.inv_rpow hx.1.le, ← Real.rpow_neg hx.1.le, neg_sub]
  have h_le : (𝓝[>] (0 : ℝ)) ≤ 𝓝[Set.Icc 0 1] 0 ⊓ 𝓟 ({0}ᶜ : Set ℝ) :=
    le_inf (nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one)
      Set.Ioo_subset_Icc_self)) (le_principal_iff.mpr (mem_of_superset
        (Ioo_mem_nhdsGT zero_lt_one) fun _ hx ↦ hx.1.ne'))
  have h_tend_slope : Tendsto (slope (fun x : ℝ ↦ x ^ k) 0) (𝓝[>] 0)
      (𝓝 (derivWithin (fun x : ℝ ↦ x ^ k) (Set.Icc 0 1) 0)) :=
    hdiff.hasDerivWithinAt.tendsto_slope.mono_left h_le
  have h_eq : slope (fun x : ℝ ↦ x ^ k) 0 =ᶠ[𝓝[>] 0] fun x ↦ x ^ (k - 1) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
    simp only [slope_def_field, sub_zero, Real.zero_rpow hk0.ne']
    rw [Real.rpow_sub hx.1, Real.rpow_one, div_eq_inv_mul]
  exact not_tendsto_atTop_of_tendsto_nhds (h_tend_slope.congr' h_eq) hlim

/-- On every compact interval `[a, 1]` with `0 < a < 1`, `g(x) = x ^ k` (`k ≠ 1`, including
`0 < k < 1`) is differentiable on `[a, 1]` and functionally orthogonal to a unit-mass density `f_X`
iff `∫ x in Icc a 1, Real.log x * f_X x = (volume.real (Icc a 1))⁻¹ * ∫ x in Icc a 1, Real.log x`.
-/
theorem isFunctionallyOrthogonal_rpow_Icc_iff_integral_log {a k : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hk0 : 0 < k) (hk1 : k ≠ 1) {f_X : ℝ → ℝ} (hf_int : IntegrableOn f_X (Set.Icc a 1) volume)
    (hf_mass : ∫ x in Set.Icc a 1, f_X x = 1)
    (hlog_int : IntegrableOn (fun x ↦ Real.log x * f_X x) (Set.Icc a 1) volume) :
    IsFunctionallyOrthogonal (fun x ↦ x ^ k) f_X (Set.Icc a 1) ↔
      ∫ x in Set.Icc a 1, Real.log x * f_X x =
        (volume.real (Set.Icc a 1))⁻¹ * ∫ x in Set.Icc a 1, Real.log x := by
  have hvol : 0 < volume.real (Set.Icc a 1) := by
    rw [Real.volume_real_Icc_of_le ha1.le]; exact sub_pos.mpr ha1
  have hdiff : DifferentiableOn ℝ (fun x : ℝ ↦ x ^ k) (Set.Icc a 1) := fun x hx ↦
    (Real.hasDerivAt_rpow_const (Or.inl (ha0.trans_le hx.1).ne')).differentiableAt
      |>.differentiableWithinAt
  have hderiv_eq : ∀ x ∈ Set.Icc a 1,
      Real.log |deriv (fun t : ℝ ↦ t ^ k) x| = Real.log k + (k - 1) * Real.log x := fun x hx ↦ by
    have hx0 : 0 < x := ha0.trans_le hx.1
    rw [(Real.hasDerivAt_rpow_const (Or.inl hx0.ne')).deriv,
      abs_of_pos (mul_pos hk0 (Real.rpow_pos_of_pos hx0 _)),
      Real.log_mul hk0.ne' (Real.rpow_pos_of_pos hx0 _).ne', Real.log_rpow hx0]
  have hint_log : IntegrableOn Real.log (Set.Icc a 1) volume :=
    (Real.continuousOn_log.mono (t := Set.Icc a 1) fun x (hx : x ∈ Set.Icc a 1) ↦
      (ha0.trans_le hx.1).ne').integrableOn_Icc
  have hint_deriv :
      IntegrableOn (fun x ↦ Real.log |deriv (fun t : ℝ ↦ t ^ k) x|) (Set.Icc a 1) volume :=
    IntegrableOn.congr_fun
      ((integrableOn_const (hs := measure_Icc_lt_top.ne)).add (hint_log.const_mul (k - 1)))
      (fun x hx ↦ (hderiv_eq x hx).symm) measurableSet_Icc
  have hint_mul :
      IntegrableOn (fun x ↦ Real.log |deriv (fun t : ℝ ↦ t ^ k) x| * f_X x) (Set.Icc a 1)
        volume :=
    IntegrableOn.congr_fun ((hf_int.const_mul (Real.log k)).add (hlog_int.const_mul (k - 1)))
      (fun x hx ↦ by dsimp only [Pi.add_apply]; rw [hderiv_eq x hx]; ring) measurableSet_Icc
  have hlhs : ∫ x in Set.Icc a 1, Real.log |deriv (fun t : ℝ ↦ t ^ k) x| * f_X x =
      Real.log k + (k - 1) * ∫ x in Set.Icc a 1, Real.log x * f_X x := by
    rw [setIntegral_congr_fun measurableSet_Icc
        (g := fun x ↦ Real.log k * f_X x + (k - 1) * (Real.log x * f_X x))
        (fun x hx ↦ by rw [hderiv_eq x hx]; ring),
      integral_add (hf_int.const_mul _) (hlog_int.const_mul _),
      integral_const_mul, integral_const_mul, hf_mass, mul_one]
  have hrhs : (volume.real (Set.Icc a 1))⁻¹ *
      ∫ x in Set.Icc a 1, Real.log |deriv (fun t : ℝ ↦ t ^ k) x| =
      Real.log k + (k - 1) *
        ((volume.real (Set.Icc a 1))⁻¹ * ∫ x in Set.Icc a 1, Real.log x) := by
    rw [setIntegral_congr_fun measurableSet_Icc (g := fun x ↦ Real.log k + (k - 1) * Real.log x)
        hderiv_eq,
      integral_add (integrableOn_const (hs := measure_Icc_lt_top.ne)) (hint_log.const_mul _),
      setIntegral_const, smul_eq_mul, integral_const_mul, mul_add,
      show (volume.real (Set.Icc a 1))⁻¹ * (volume.real (Set.Icc a 1) * Real.log k) =
        Real.log k by field_simp [hvol.ne']]; ring
  rw [isFunctionallyOrthogonal_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨isCompact_Icc, hvol, hdiff, hint_mul, hint_deriv, ?_⟩⟩
  · have := h.2.2.2.2.2; rw [hlhs, hrhs] at this
    exact mul_left_cancel₀ (sub_ne_zero.mpr hk1) (by linarith)
  · rw [hlhs, hrhs, h]

private lemma log_log_abs_deriv_ae :
    (fun x ↦ Real.log |deriv Real.log x|) =ᵐ[volume.restrict (Set.Icc 0 1)]
      fun x ↦ -Real.log x := by
  filter_upwards [ae_Ioo_Icc_zero_one] with x hx
  rw [(Real.hasDerivAt_log hx.1.ne').deriv, abs_of_pos (inv_pos.mpr hx.1), Real.log_inv]

/-- The functional orthogonality integral equation on `[0, 1]` for `g(x) = Real.log x` holds iff
`∫ x in Icc 0 1, Real.log x * f_X x = -1`. -/
theorem integral_log_abs_deriv_log_mul_eq_iff (f_X : ℝ → ℝ) :
    (∫ x in Set.Icc (0 : ℝ) 1, Real.log |deriv Real.log x| * f_X x =
        (volume.real (Set.Icc (0 : ℝ) 1))⁻¹ *
          ∫ x in Set.Icc (0 : ℝ) 1, Real.log |deriv Real.log x|) ↔
      ∫ x in Set.Icc (0 : ℝ) 1, Real.log x * f_X x = -1 := by
  have hvol : volume.real (Set.Icc (0 : ℝ) 1) = 1 := by simp [Real.volume_real_Icc]
  have hae_mul : (fun x ↦ Real.log |deriv Real.log x| * f_X x)
      =ᵐ[volume.restrict (Set.Icc 0 1)] fun x ↦ -(Real.log x * f_X x) := by
    filter_upwards [log_log_abs_deriv_ae] with x hx; rw [hx]; ring
  have hlhs : ∫ x in Set.Icc (0 : ℝ) 1, Real.log |deriv Real.log x| * f_X x =
      -∫ x in Set.Icc (0 : ℝ) 1, Real.log x * f_X x := by
    rw [integral_congr_ae hae_mul, integral_neg]
  have hrhs : ∫ x in Set.Icc (0 : ℝ) 1, Real.log |deriv Real.log x| = 1 := by
    rw [integral_congr_ae log_log_abs_deriv_ae, integral_neg, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le zero_le_one, integral_log_from_zero]; norm_num
  rw [hlhs, hrhs, hvol, inv_one, one_mul, neg_eq_iff_eq_neg]

/-- `Real.log` fails continuity (hence differentiability) within `[0, 1]` at the endpoint `0`. -/
theorem not_differentiableWithinAt_log_Icc_zero :
    ¬ DifferentiableWithinAt ℝ Real.log (Set.Icc 0 1) 0 := by
  intro hdiff
  have hlim : Tendsto (fun x : ℝ ↦ Real.log x) (𝓝[>] 0) atBot := Real.tendsto_log_nhdsGT_zero
  have h_le : (𝓝[>] (0 : ℝ)) ≤ 𝓝[Set.Icc 0 1] 0 :=
    nhdsWithin_le_iff.mpr (mem_of_superset (Ioo_mem_nhdsGT zero_lt_one) Set.Ioo_subset_Icc_self)
  have hc : Tendsto Real.log (𝓝[>] 0) (𝓝 (Real.log 0)) :=
    hdiff.continuousWithinAt.tendsto.mono_left h_le
  exact not_tendsto_atBot_of_tendsto_nhds hc hlim

/-- On every compact interval `[a, 1]` with `0 < a < 1`, `g(x) = Real.log x` is differentiable on
`[a, 1]` and functionally orthogonal to a density `f_X` on `[a, 1]` iff
`∫ x in Icc a 1, Real.log x * f_X x = (volume.real (Icc a 1))⁻¹ * ∫ x in Icc a 1, Real.log x`.
-/
theorem isFunctionallyOrthogonal_log_Icc_iff_integral_log {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {f_X : ℝ → ℝ} (hlog_int : IntegrableOn (fun x ↦ Real.log x * f_X x) (Set.Icc a 1) volume) :
    IsFunctionallyOrthogonal Real.log f_X (Set.Icc a 1) ↔
      ∫ x in Set.Icc a 1, Real.log x * f_X x =
        (volume.real (Set.Icc a 1))⁻¹ * ∫ x in Set.Icc a 1, Real.log x := by
  have hvol : 0 < volume.real (Set.Icc a 1) := by
    rw [Real.volume_real_Icc_of_le ha1.le]; exact sub_pos.mpr ha1
  have hdiff : DifferentiableOn ℝ Real.log (Set.Icc a 1) := fun x hx ↦
    (Real.hasDerivAt_log (ha0.trans_le hx.1).ne').differentiableAt.differentiableWithinAt
  have hderiv_eq : ∀ x ∈ Set.Icc a 1, Real.log |deriv Real.log x| = -Real.log x := fun x hx ↦ by
    have hx0 : 0 < x := ha0.trans_le hx.1
    rw [(Real.hasDerivAt_log hx0.ne').deriv, abs_of_pos (inv_pos.mpr hx0), Real.log_inv]
  have hint_log : IntegrableOn Real.log (Set.Icc a 1) volume :=
    (Real.continuousOn_log.mono (t := Set.Icc a 1) fun x (hx : x ∈ Set.Icc a 1) ↦
      (ha0.trans_le hx.1).ne').integrableOn_Icc
  have hint_deriv : IntegrableOn (fun x ↦ Real.log |deriv Real.log x|) (Set.Icc a 1) volume :=
    IntegrableOn.congr_fun hint_log.neg (fun x hx ↦ (hderiv_eq x hx).symm) measurableSet_Icc
  have hint_mul :
      IntegrableOn (fun x ↦ Real.log |deriv Real.log x| * f_X x) (Set.Icc a 1) volume :=
    IntegrableOn.congr_fun hlog_int.neg
      (fun x hx ↦ by dsimp only [Pi.neg_apply]; rw [hderiv_eq x hx]; ring) measurableSet_Icc
  have hlhs : ∫ x in Set.Icc a 1, Real.log |deriv Real.log x| * f_X x =
      -∫ x in Set.Icc a 1, Real.log x * f_X x := by
    rw [setIntegral_congr_fun measurableSet_Icc (g := fun x ↦ -(Real.log x * f_X x))
        (fun x hx ↦ by rw [hderiv_eq x hx]; ring),
      integral_neg]
  have hrhs : (volume.real (Set.Icc a 1))⁻¹ * ∫ x in Set.Icc a 1, Real.log |deriv Real.log x| =
      -((volume.real (Set.Icc a 1))⁻¹ * ∫ x in Set.Icc a 1, Real.log x) := by
    rw [setIntegral_congr_fun measurableSet_Icc (g := fun x ↦ -Real.log x) hderiv_eq,
      integral_neg, mul_neg]
  rw [isFunctionallyOrthogonal_iff]
  refine ⟨fun h ↦ ?_, fun h ↦ ⟨isCompact_Icc, hvol, hdiff, hint_mul, hint_deriv, ?_⟩⟩
  · have := h.2.2.2.2.2; rw [hlhs, hrhs] at this; linarith
  · rw [hlhs, hrhs, h]

/-- For `k : ℕ` with `2 ≤ k`, `g(x) = x ^ k` and a unit-mass density `f_X` on `[0, 1]` are
functionally orthogonal iff `∫ x in Icc 0 1, Real.log x * f_X x = -1`. -/
theorem isFunctionallyOrthogonal_pow_iff_integral_log {k : ℕ} (hk : 2 ≤ k) {f_X : ℝ → ℝ}
    (hf_int : IntegrableOn f_X (Set.Icc 0 1) volume)
    (hf_mass : ∫ x in Set.Icc (0 : ℝ) 1, f_X x = 1)
    (hlog_int : IntegrableOn (fun x ↦ Real.log x * f_X x) (Set.Icc 0 1) volume) :
    IsFunctionallyOrthogonal (fun x ↦ x ^ k) f_X (Set.Icc 0 1) ↔
      ∫ x in Set.Icc (0 : ℝ) 1, Real.log x * f_X x = -1 := by
  rw [show (fun x : ℝ ↦ x ^ k) = fun x : ℝ ↦ x ^ (k : ℝ) from
    funext fun x ↦ (Real.rpow_natCast x k).symm]
  exact isFunctionallyOrthogonal_rpow_iff_integral_log (by exact_mod_cast (by omega : 1 < k))
    hf_int hf_mass hlog_int

private lemma beta_two_eq {b : ℝ} (hb : 0 < b) :
    ProbabilityTheory.beta 2 b = 1 / (b * (b + 1)) := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, ProbabilityTheory.beta_add_one_left one_ne_zero
    (by linarith), ProbabilityTheory.beta_one_left hb]
  field_simp [hb.ne', (by linarith : b + 1 ≠ 0)]; ring

private lemma integral_log_betaMeasure_two_eq {b : ℝ} (hb : 0 < b) :
    ∫ x, Real.log x ∂betaMeasure 2 b =
      b * (b + 1) * ∫ x in Set.Ioo (0 : ℝ) 1, x * (1 - x) ^ (b - 1) * Real.log x := by
  rw [TauCeti.Probability.integral_betaMeasure_eq_one_div_beta_smul two_pos hb,
    beta_two_eq hb, one_div_one_div, smul_eq_mul]
  exact congrArg _ (setIntegral_congr_fun measurableSet_Ioo fun x _ ↦ by norm_num [Real.rpow_one])

private lemma integral_log_betaMeasure_two_two :
    ∫ x, Real.log x ∂betaMeasure 2 2 = -(5 / 6 : ℝ) := by
  rw [integral_log_betaMeasure_two_eq two_pos, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_congr (g := fun x ↦ x ^ 1 * Real.log x - x ^ 2 * Real.log x)
      fun x _ ↦ by rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one]; ring,
    intervalIntegral.integral_sub (intervalIntegrable_pow_mul_log 1)
      (intervalIntegrable_pow_mul_log 2),
    integral_pow_mul_log_zero_one 1, integral_pow_mul_log_zero_one 2]; norm_num

private lemma integral_log_betaMeasure_two_three :
    ∫ x, Real.log x ∂betaMeasure 2 3 = -(13 / 12 : ℝ) := by
  have hi2 := (intervalIntegrable_pow_mul_log 2).const_mul 2
  rw [integral_log_betaMeasure_two_eq (by norm_num), ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le zero_le_one, intervalIntegral.integral_congr
      (g := fun x ↦ x ^ 1 * Real.log x - 2 * (x ^ 2 * Real.log x) + x ^ 3 * Real.log x)
      fun x _ ↦ by rw [show (3 : ℝ) - 1 = (2 : ℕ) by norm_num, Real.rpow_natCast]; ring,
    intervalIntegral.integral_add ((intervalIntegrable_pow_mul_log 1).sub hi2)
      (intervalIntegrable_pow_mul_log 3),
    intervalIntegral.integral_sub (intervalIntegrable_pow_mul_log 1) hi2,
    intervalIntegral.integral_const_mul, integral_pow_mul_log_zero_one 1,
    integral_pow_mul_log_zero_one 2, integral_pow_mul_log_zero_one 3]; norm_num

private lemma integrableOn_abs_log_Icc :
    IntegrableOn (fun x : ℝ ↦ |Real.log x|) (Set.Icc 0 1) volume := by
  simpa [Real.norm_eq_abs] using (_root_.intervalIntegrable_iff_integrableOn_Icc_of_le
    zero_le_one).mp (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1)).norm

private lemma integrableOn_log_betaPDFReal_two {b : ℝ} (hb : 1 ≤ b) :
    IntegrableOn (fun x ↦ Real.log x * betaPDFReal 2 b x) (Set.Icc 0 1) volume := by
  have hβ : 0 ≤ 1 / ProbabilityTheory.beta 2 b :=
    (one_div_pos.mpr (ProbabilityTheory.beta_pos two_pos (by linarith))).le
  refine (integrableOn_abs_log_Icc.const_mul (1 / ProbabilityTheory.beta 2 b)).mono'
    ((Real.measurable_log.mul (measurable_betaPDFReal 2 b)).aestronglyMeasurable.restrict) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with x _
  rw [Real.norm_eq_abs, betaPDFReal]; split_ifs with hx'
  · have h1 : |x ^ ((2 : ℝ) - 1)| ≤ 1 := by
      rw [show (2 : ℝ) - 1 = 1 by norm_num, Real.rpow_one, abs_of_pos hx'.1]; exact hx'.2.le
    have h2 : |(1 - x) ^ (b - 1)| ≤ 1 := by
      rw [abs_of_nonneg (Real.rpow_nonneg (by linarith [hx'.2]) _)]
      exact Real.rpow_le_one (by linarith [hx'.2]) (by linarith [hx'.1]) (by linarith)
    rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg hβ]
    calc _ ≤ |Real.log x| * ((1 / ProbabilityTheory.beta 2 b * 1) * 1) := by gcongr
      _ = 1 / ProbabilityTheory.beta 2 b * |Real.log x| := by ring
  · simp only [mul_zero, abs_zero]; exact mul_nonneg hβ (abs_nonneg _)

private lemma continuousOn_integral_log_betaMeasure_two :
    ContinuousOn (fun b : ℝ ↦ ∫ x, Real.log x ∂betaMeasure 2 b) (Set.Icc 2 3) := by
  refine ContinuousOn.congr (ContinuousOn.mul (by fun_prop) ?_)
    (fun b hb ↦ integral_log_betaMeasure_two_eq (by linarith [hb.1]))
  rw [continuousOn_iff_continuous_domRestrict]
  refine continuous_of_dominated
    (F := fun (b : Set.Icc (2 : ℝ) 3) (x : ℝ) ↦ x * (1 - x) ^ (b.1 - 1) * Real.log x)
    (bound := fun x : ℝ ↦ |Real.log x|)
    (fun b ↦ (by fun_prop : Measurable _).aestronglyMeasurable)
    (fun b ↦ by
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
      have hnn : 0 ≤ (1 - x) ^ (b.1 - 1) := Real.rpow_nonneg (by linarith [hx.2]) _
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos hx.1, abs_of_nonneg hnn]
      simpa using mul_le_mul_of_nonneg_right (mul_le_mul hx.2.le
        (Real.rpow_le_one (by linarith [hx.2]) (by linarith [hx.1]) (by linarith [b.2.1])) hnn
        zero_le_one) (abs_nonneg (Real.log x)))
    (integrableOn_abs_log_Icc.mono_set Set.Ioo_subset_Icc_self)
    ((ae_restrict_iff' measurableSet_Ioo).mpr (ae_of_all _ fun x hx ↦
      (continuous_const.mul (continuous_const.rpow (continuous_subtype_val.sub continuous_const)
        (fun _ ↦ Or.inl (by linarith [hx.2])))).mul continuous_const))

private lemma isProbabilityDensity_betaPDFReal {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IsProbabilityDensity (betaPDFReal a b) := by
  let _ : IsProbabilityMeasure (betaMeasure a b) := isProbabilityMeasureBeta ha hb
  exact ⟨TauCeti.Probability.betaPDFReal_nonneg ha hb,
    by simpa [smul_eq_mul] using (TauCeti.Probability.integrable_betaMeasure_iff ha hb
      (g := fun _ : ℝ ↦ (1 : ℝ))).mp (integrable_const _),
    by simpa [smul_eq_mul] using
      (TauCeti.Probability.integral_betaMeasure_eq ha hb (fun _ : ℝ ↦ (1 : ℝ))).symm⟩

/-- Asymmetric Beta witness: there exists `b ∈ (2, 3)` such that `Beta(2, b)` has `E[log X] = -1`
and therefore satisfies functional orthogonality on `[0, 1]` for every `x ↦ x ^ k` (`k > 1`, real,
and `k ≥ 2`, natural), as well as the `[0, 1]` orthogonality integral identity for all `k > 0`
with `k ≠ 1` (including `0 < k < 1`) and for `Real.log`. -/
theorem exists_betaMeasure_isFunctionallyOrthogonal_rpow :
    ∃ b ∈ Set.Ioo (2 : ℝ) 3,
      IsProbabilityDensity (betaPDFReal 2 b) ∧
      ∫ x, Real.log x ∂betaMeasure 2 b = -1 ∧
      (∀ {k : ℝ}, 1 < k →
        IsFunctionallyOrthogonal (fun x ↦ x ^ k) (betaPDFReal 2 b) (Set.Icc 0 1)) ∧
      (∀ {k : ℕ}, 2 ≤ k →
        IsFunctionallyOrthogonal (fun x ↦ x ^ k) (betaPDFReal 2 b) (Set.Icc 0 1)) ∧
      (∀ {k : ℝ}, 0 < k → k ≠ 1 →
        ∫ x in Set.Icc (0 : ℝ) 1, Real.log |deriv (fun t : ℝ ↦ t ^ k) x| * betaPDFReal 2 b x =
          (volume.real (Set.Icc (0 : ℝ) 1))⁻¹ *
            ∫ x in Set.Icc (0 : ℝ) 1, Real.log |deriv (fun t : ℝ ↦ t ^ k) x|) ∧
      (∫ x in Set.Icc (0 : ℝ) 1, Real.log |deriv Real.log x| * betaPDFReal 2 b x =
        (volume.real (Set.Icc (0 : ℝ) 1))⁻¹ *
          ∫ x in Set.Icc (0 : ℝ) 1, Real.log |deriv Real.log x|) := by
  obtain ⟨b, hb_Icc, hb_eq⟩ := intermediate_value_Icc' (show (2 : ℝ) ≤ 3 by norm_num)
    continuousOn_integral_log_betaMeasure_two (show (-1 : ℝ) ∈ Set.Icc _ _ from by
      rw [integral_log_betaMeasure_two_three, integral_log_betaMeasure_two_two]; norm_num)
  dsimp only at hb_eq
  have hb2 : b ≠ 2 := fun h ↦ by subst h; norm_num [integral_log_betaMeasure_two_two] at hb_eq
  have hb3 : b ≠ 3 := fun h ↦ by subst h; norm_num [integral_log_betaMeasure_two_three] at hb_eq
  have hb_pos : 0 < b := by linarith [hb_Icc.1]
  have hpdf := isProbabilityDensity_betaPDFReal two_pos hb_pos
  have hzero : ∀ x ∉ Set.Icc (0 : ℝ) 1, betaPDFReal 2 b x = 0 := fun x hx ↦ by
    rw [betaPDFReal, ite_eq_right_iff.mpr fun ⟨h0, h1⟩ ↦ False.elim (hx ⟨h0.le, h1.le⟩)]
  have hf_mass : ∫ x in Set.Icc (0 : ℝ) 1, betaPDFReal 2 b x = 1 :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero hzero).trans hpdf.integral_eq_one
  have hlog_eq : ∫ x in Set.Icc (0 : ℝ) 1, Real.log x * betaPDFReal 2 b x = -1 := by
    rwa [setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx ↦ by simp [hzero x hx],
      show (fun x ↦ Real.log x * betaPDFReal 2 b x) = fun x ↦ betaPDFReal 2 b x • Real.log x
        from funext fun x ↦ by simp [smul_eq_mul, mul_comm],
      ← TauCeti.Probability.integral_betaMeasure_eq two_pos hb_pos]
  have hlog_int := integrableOn_log_betaPDFReal_two (b := b) (by linarith [hb_Icc.1])
  exact ⟨b, ⟨lt_of_le_of_ne hb_Icc.1 hb2.symm, lt_of_le_of_ne hb_Icc.2 hb3⟩, hpdf, hb_eq,
    fun hk ↦ (isFunctionallyOrthogonal_rpow_iff_integral_log hk hpdf.integrable.integrableOn
      hf_mass hlog_int).mpr hlog_eq,
    fun hk ↦ (isFunctionallyOrthogonal_pow_iff_integral_log hk hpdf.integrable.integrableOn
      hf_mass hlog_int).mpr hlog_eq,
    fun hk0 hk1 ↦ (integral_log_abs_deriv_rpow_mul_eq_iff hk0 hk1 hpdf.integrable.integrableOn
      hf_mass hlog_int).mpr hlog_eq,
    (integral_log_abs_deriv_log_mul_eq_iff (betaPDFReal 2 b)).mpr hlog_eq⟩

end FunctionalOrthogonality

/-! ### 3. Asymmetry coefficient and change-of-variables entropy identity -/

section AsymmetryCoeff

/-- Differential entropy asymmetry coefficient `C_{X → Y} := H(X) - H(Y)`. -/
noncomputable def asymmetryCoeff (μ_X μ_Y : Measure ℝ) : ℝ :=
  (diffEntropy μ_X).toReal - (diffEntropy μ_Y).toReal

/-- Unapplied definitional equality for `asymmetryCoeff`. -/
theorem asymmetryCoeff_def :
    asymmetryCoeff = fun μ_X μ_Y ↦ (diffEntropy μ_X).toReal - (diffEntropy μ_Y).toReal := by rfl

/-- Applied definitional equality for `asymmetryCoeff`. -/
@[simp, grind =]
theorem asymmetryCoeff_apply (μ_X μ_Y : Measure ℝ) :
    asymmetryCoeff μ_X μ_Y = (diffEntropy μ_X).toReal - (diffEntropy μ_Y).toReal := by rfl

theorem asymmetryCoeff_self (μ : Measure ℝ) : asymmetryCoeff μ μ = 0 := by simp

theorem asymmetryCoeff_swap (μ_X μ_Y : Measure ℝ) :
    asymmetryCoeff μ_X μ_Y = -asymmetryCoeff μ_Y μ_X := by simp [asymmetryCoeff_apply]

/-- Expression of `asymmetryCoeff` in terms of `shannonDiffEntropy` for probability densities. -/
theorem asymmetryCoeff_shannonDiffEntropy {f_X f_Y : ℝ → ℝ} (hf_X : IsProbabilityDensity f_X)
    (hf_Y : IsProbabilityDensity f_Y)
    (hlog_X : Integrable (fun x ↦ f_X x * Real.log (f_X x)) volume)
    (hlog_Y : Integrable (fun x ↦ f_Y x * Real.log (f_Y x)) volume) :
    asymmetryCoeff (volume.withDensity fun x ↦ ENNReal.ofReal (f_X x))
        (volume.withDensity fun x ↦ ENNReal.ofReal (f_Y x)) =
      shannonDiffEntropy f_X - shannonDiffEntropy f_Y := by
  rw [asymmetryCoeff_apply, shannonDiffEntropy_eq_toReal_diffEntropy_real hf_X hlog_X,
    shannonDiffEntropy_eq_toReal_diffEntropy_real hf_Y hlog_Y]

/-- Helper equality between indicator `withDensity` and restricted `withDensity`. -/
theorem withDensity_ofReal_indicator_eq_restrict {s : Set ℝ} (hs : MeasurableSet s)
    (f : ℝ → ℝ) :
    volume.withDensity (fun x ↦ ENNReal.ofReal (s.indicator f x)) =
      (volume.restrict s).withDensity (fun x ↦ ENNReal.ofReal (f x)) := by
  ext A hA
  rw [withDensity_apply _ hA, withDensity_apply _ hA, Measure.restrict_restrict hA,
    inter_comm A s, show (fun x ↦ ENNReal.ofReal (s.indicator f x)) =
      s.indicator (fun x ↦ ENNReal.ofReal (f x)) from
      funext fun x ↦ by by_cases hx : x ∈ s <;> simp [hx], setLIntegral_indicator hs]

/-- Differential entropy of `volume.withDensity (ENNReal.ofReal ∘ f)` in `EReal` equals
`((shannonDiffEntropy f : ℝ) : EReal)`. -/
theorem diffEntropy_withDensity_ofReal_eq_shannonDiffEntropy {f : ℝ → ℝ}
    (hf : IsProbabilityDensity f)
    (hlog : Integrable (fun x ↦ f x * Real.log (f x)) volume) :
    diffEntropy (volume.withDensity fun x ↦ ENNReal.ofReal (f x)) =
      ((shannonDiffEntropy f : ℝ) : EReal) := by
  let μ := volume.withDensity fun x ↦ ENNReal.ofReal (f x)
  have hrn : μ.rnDeriv volume =ᵐ[volume] fun x ↦ ENNReal.ofReal (f x) :=
    Measure.rnDeriv_withDensity₀ volume
      hf.integrable.aestronglyMeasurable.aemeasurable.ennreal_ofReal
  have hrn_real : (fun x ↦ (μ.rnDeriv volume x).toReal * Real.log (μ.rnDeriv volume x).toReal)
      =ᵐ[volume] fun x ↦ f x * Real.log (f x) := by
    filter_upwards [hrn] with x hx; rw [hx, ENNReal.toReal_ofReal (hf.nonneg x)]
  rw [diffEntropy_def, relDiffEntropy_of_integrable (withDensity_absolutelyContinuous _ _)
    (hlog.congr hrn_real.symm), integral_congr_ae hrn_real, ← shannonDiffEntropy_def]

private lemma mul_log_div_eq {a b : ℝ} (hb : b ≠ 0) :
    a * Real.log (a / b) = a * Real.log a - Real.log b * a := by
  rcases eq_or_ne a 0 with rfl | ha; · simp
  · rw [Real.log_div ha hb]; ring

/-- Core change-of-variables differential entropy identity: if `s ⊆ 𝒳` is measurable with
`volume (𝒳 \ s) = 0`, `g` has derivative `deriv g x ≠ 0` within `s` and is injective on `s`, and
`f_X` is a probability density supported on `𝒳` with finite entropy and integrable
`log |deriv g| * f_X`, then pushing forward `μ_X` along `g` shifts differential entropy by
`∫ x in 𝒳, Real.log |deriv g x| * f_X x`. -/
theorem diffEntropy_map_eq_diffEntropy_add_integral_log_deriv_of_subset
    {𝒳 s : Set ℝ} {g f_X : ℝ → ℝ} (h𝒳 : MeasurableSet 𝒳) (hs : MeasurableSet s)
    (hs_sub : s ⊆ 𝒳) (hs_ae : volume (𝒳 \ s) = 0)
    (hf_nn : ∀ x ∈ 𝒳, 0 ≤ f_X x) (hf_int : IntegrableOn f_X 𝒳 volume)
    (hf_mass : ∫ x in 𝒳, f_X x = 1)
    (hf_log : IntegrableOn (fun x ↦ f_X x * Real.log (f_X x)) 𝒳 volume)
    (hg_deriv : ∀ x ∈ s, HasDerivWithinAt g (deriv g x) s x)
    (hg_ne : ∀ x ∈ s, deriv g x ≠ 0) (hg_inj : InjOn g s)
    (hg_log : IntegrableOn (fun x ↦ Real.log |deriv g x| * f_X x) 𝒳 volume) :
    let μ_X := (volume.restrict 𝒳).withDensity (fun x ↦ ENNReal.ofReal (f_X x))
    diffEntropy (μ_X.map g) =
      diffEntropy μ_X + ((∫ x in 𝒳, Real.log |deriv g x| * f_X x : ℝ) : EReal) ∧
      asymmetryCoeff μ_X (μ_X.map g) = -∫ x in 𝒳, Real.log |deriv g x| * f_X x := by
  intro μ_X
  have hset_ae : (s : Set ℝ) =ᵐ[volume] 𝒳 :=
    ae_eq_set.mpr ⟨by simp [Set.sdiff_eq_empty.mpr hs_sub], hs_ae⟩
  have hX_ind_log : (fun x ↦ 𝒳.indicator f_X x * Real.log (𝒳.indicator f_X x)) =
      𝒳.indicator (fun x ↦ f_X x * Real.log (f_X x)) :=
    funext fun x ↦ by by_cases hx : x ∈ 𝒳 <;> simp [hx]
  have hX_ent : diffEntropy μ_X = ((shannonDiffEntropy (𝒳.indicator f_X) : ℝ) : EReal) := by
    rw [show μ_X = volume.withDensity (fun x ↦ ENNReal.ofReal (𝒳.indicator f_X x)) from
      (withDensity_ofReal_indicator_eq_restrict h𝒳 f_X).symm]
    exact diffEntropy_withDensity_ofReal_eq_shannonDiffEntropy ⟨Set.indicator_nonneg hf_nn,
      (integrable_indicator_iff h𝒳).mpr hf_int, by rw [integral_indicator h𝒳, hf_mass]⟩
      (hX_ind_log ▸ (integrable_indicator_iff h𝒳).mpr hf_log)
  let g_inv := Function.invFunOn g s
  let w_Y : ℝ → ℝ := fun y ↦ f_X (g_inv y) / |deriv g (g_inv y)|
  let f_Y : ℝ → ℝ := (g '' s).indicator w_Y
  have hgs_meas : MeasurableSet (g '' s) :=
    hs.image_of_continuousOn_injOn (fun x hx ↦ (hg_deriv x hx).continuousWithinAt) hg_inj
  have h_inv : ∀ t ∈ s, g_inv (g t) = t := fun t ht ↦
    hg_inj (Function.invFunOn_mem ⟨t, ht, rfl⟩) ht (Function.invFunOn_eq ⟨t, ht, rfl⟩)
  have hf_Y_at : ∀ t ∈ s, f_Y (g t) = f_X t / |deriv g t| := fun t ht ↦ by
    simp only [f_Y, Set.indicator_of_mem (Set.mem_image_of_mem g ht), w_Y, h_inv t ht]
  have h_mul : ∀ t ∈ s, |deriv g t| * f_Y (g t) = f_X t := fun t ht ↦ by
    rw [hf_Y_at t ht, mul_div_cancel₀ _ (abs_ne_zero.mpr (hg_ne t ht))]
  have hf_Y_log_at : ∀ t ∈ s, |deriv g t| * (f_Y (g t) * Real.log (f_Y (g t))) =
      f_X t * Real.log (f_X t) - Real.log |deriv g t| * f_X t := fun t ht ↦ by
    have hne := abs_ne_zero.mpr (hg_ne t ht)
    rw [hf_Y_at t ht, ← mul_assoc, mul_div_cancel₀ _ hne, mul_log_div_eq hne]
  have hμ_Y_eq : μ_X.map g = volume.withDensity (fun y ↦ ENNReal.ofReal (f_Y y)) := by
    rw [show μ_X = (volume.restrict s).withDensity (fun t ↦ ENNReal.ofReal (f_X t)) from by
        simp [μ_X, Measure.restrict_congr_set hset_ae.symm],
      withDensity_congr_ae (show (fun t ↦ ENNReal.ofReal (f_X t)) =ᵐ[volume.restrict s]
          fun t ↦ ENNReal.ofReal |deriv g t| * ENNReal.ofReal (w_Y (g t)) by
        filter_upwards [ae_restrict_mem hs] with t ht
        rw [show w_Y (g t) = f_X t / |deriv g t| by simp [w_Y, h_inv t ht],
          ← ENNReal.ofReal_mul (abs_nonneg _), mul_div_cancel₀ _ (abs_ne_zero.mpr (hg_ne t ht))]),
      TauCeti.MeasureTheory.map_withDensity_abs_deriv_mul hs hg_deriv hg_inj
        (f := fun y ↦ ENNReal.ofReal (w_Y y)),
      ← withDensity_ofReal_indicator_eq_restrict hgs_meas]
  have hf_Y_ind : f_Y = (g '' s).indicator f_Y := by simp [f_Y, Set.indicator_indicator]
  have hf_Y_nn : ∀ y, 0 ≤ f_Y y := Set.indicator_nonneg fun z ⟨t, ht, hgt⟩ ↦ by
    dsimp only [w_Y]; rw [← hgt, h_inv t ht]; exact div_nonneg (hf_nn t (hs_sub ht)) (abs_nonneg _)
  have hf_Y_int : Integrable f_Y volume := by
    rw [hf_Y_ind, integrable_indicator_iff hgs_meas,
      integrableOn_image_iff_integrableOn_abs_deriv_smul hs hg_deriv hg_inj]
    exact (hf_int.mono_set hs_sub).congr_fun (fun t ht ↦ by simp [smul_eq_mul, h_mul t ht]) hs
  have hf_Y_mass : ∫ y, f_Y y = 1 := by
    rw [hf_Y_ind, integral_indicator hgs_meas, integral_image_eq_integral_abs_deriv_smul hs
      hg_deriv hg_inj, setIntegral_congr_fun hs (g := f_X) fun t ht ↦ by
        simp [smul_eq_mul, h_mul t ht], setIntegral_congr_set hset_ae, hf_mass]
  have hf_Y_log_ind : (fun y ↦ f_Y y * Real.log (f_Y y)) =
      (g '' s).indicator (fun y ↦ f_Y y * Real.log (f_Y y)) :=
    funext fun y ↦ by by_cases hy : y ∈ g '' s <;> simp [f_Y, hy]
  have hf_Y_log : Integrable (fun y ↦ f_Y y * Real.log (f_Y y)) volume := by
    rw [hf_Y_log_ind, integrable_indicator_iff hgs_meas,
      integrableOn_image_iff_integrableOn_abs_deriv_smul hs hg_deriv hg_inj]
    exact ((hf_log.mono_set hs_sub).sub (hg_log.mono_set hs_sub)).congr_fun
      (fun t ht ↦ by simp only [Pi.sub_apply, smul_eq_mul]; exact (hf_Y_log_at t ht).symm) hs
  have hY_ent : diffEntropy (μ_X.map g) =
      diffEntropy μ_X + ((∫ x in 𝒳, Real.log |deriv g x| * f_X x : ℝ) : EReal) := by
    rw [hμ_Y_eq, diffEntropy_withDensity_ofReal_eq_shannonDiffEntropy
      ⟨hf_Y_nn, hf_Y_int, hf_Y_mass⟩ hf_Y_log, hX_ent, ← EReal.coe_add]
    congr 1; rw [shannonDiffEntropy_def, shannonDiffEntropy_def,
      show ∫ y, f_Y y * Real.log (f_Y y) =
        ∫ x in s, (f_X x * Real.log (f_X x) - Real.log |deriv g x| * f_X x) from by
        rw [hf_Y_log_ind, integral_indicator hgs_meas,
          integral_image_eq_integral_abs_deriv_smul hs hg_deriv hg_inj]
        exact setIntegral_congr_fun hs hf_Y_log_at,
      hX_ind_log, integral_indicator h𝒳, ← setIntegral_congr_set hset_ae,
      integral_sub (hf_log.mono_set hs_sub) (hg_log.mono_set hs_sub)]
    simp only [setIntegral_congr_set hset_ae]; ring
  exact ⟨hY_ent, by
    rw [asymmetryCoeff_apply, hY_ent, hX_ent, ← EReal.coe_add, EReal.toReal_coe,
      EReal.toReal_coe]; ring⟩

/-- Change-of-variables asymmetry coefficient formula when `g` is injective on `𝒳`,
`HasDerivWithinAt g (deriv g x) 𝒳 x` holds on `𝒳`, and `deriv g x ≠ 0` almost everywhere on `𝒳`.
-/
theorem asymmetryCoeff_eq_neg_integral_log_deriv_of_injOn
    {𝒳 : Set ℝ} {g f_X : ℝ → ℝ} (h𝒳 : MeasurableSet 𝒳)
    (hf_nn : ∀ x ∈ 𝒳, 0 ≤ f_X x) (hf_int : IntegrableOn f_X 𝒳 volume)
    (hf_mass : ∫ x in 𝒳, f_X x = 1)
    (hf_log : IntegrableOn (fun x ↦ f_X x * Real.log (f_X x)) 𝒳 volume)
    (hg_deriv : ∀ x ∈ 𝒳, HasDerivWithinAt g (deriv g x) 𝒳 x)
    (hg_ne : ∀ᵐ x ∂volume.restrict 𝒳, deriv g x ≠ 0) (hg_inj : InjOn g 𝒳)
    (hg_log : IntegrableOn (fun x ↦ Real.log |deriv g x| * f_X x) 𝒳 volume) :
    let μ_X := (volume.restrict 𝒳).withDensity (fun x ↦ ENNReal.ofReal (f_X x))
    asymmetryCoeff μ_X (μ_X.map g) = -∫ x in 𝒳, Real.log |deriv g x| * f_X x := by
  let s : Set ℝ := {x ∈ 𝒳 | deriv g x ≠ 0}
  have hs_sub : s ⊆ 𝒳 := fun _ hx ↦ hx.1
  rw [ae_iff, Measure.restrict_apply' h𝒳] at hg_ne
  exact (diffEntropy_map_eq_diffEntropy_add_integral_log_deriv_of_subset h𝒳
    (h𝒳.inter ((measurable_deriv g) (measurableSet_singleton (0 : ℝ)).compl)) hs_sub
    (measure_mono_null (fun _ hx ↦ show _ ∈ {x | ¬ deriv g x ≠ 0} ∩ 𝒳 from
      ⟨fun hne ↦ hx.2 ⟨hx.1, hne⟩, hx.1⟩) hg_ne)
    hf_nn hf_int hf_mass hf_log (fun x hx ↦ (hg_deriv x hx.1).mono hs_sub)
    (fun _ hx ↦ hx.2) (hg_inj.mono hs_sub) hg_log).2

/-- Change-of-variables asymmetry coefficient formula on a compact interval `[a, b]` requiring
only `DifferentiableOn ℝ g (Icc a b)` and `deriv g ≠ 0` a.e. on `[a, b]`. -/
theorem asymmetryCoeff_eq_neg_integral_log_deriv_of_Icc
    {a b : ℝ} {g f_X : ℝ → ℝ}
    (hf_nn : ∀ x ∈ Set.Icc a b, 0 ≤ f_X x) (hf_int : IntegrableOn f_X (Set.Icc a b) volume)
    (hf_mass : ∫ x in Set.Icc a b, f_X x = 1)
    (hf_log : IntegrableOn (fun x ↦ f_X x * Real.log (f_X x)) (Set.Icc a b) volume)
    (hg_diff : DifferentiableOn ℝ g (Set.Icc a b))
    (hg_ne : ∀ᵐ x ∂volume.restrict (Set.Icc a b), deriv g x ≠ 0) (hg_inj : InjOn g (Set.Icc a b))
    (hg_log : IntegrableOn (fun x ↦ Real.log |deriv g x| * f_X x) (Set.Icc a b) volume) :
    let μ_X := (volume.restrict (Set.Icc a b)).withDensity (fun x ↦ ENNReal.ofReal (f_X x))
    asymmetryCoeff μ_X (μ_X.map g) = -∫ x in Set.Icc a b, Real.log |deriv g x| * f_X x := by
  let s : Set ℝ := {x ∈ Set.Ioo a b | deriv g x ≠ 0}
  have hs_sub : s ⊆ Set.Icc a b := fun _ hx ↦ Set.Ioo_subset_Icc_self hx.1
  have hs_ae : volume (Set.Icc a b \ s) = 0 := by
    rw [ae_iff, Measure.restrict_apply' measurableSet_Icc] at hg_ne
    refine measure_mono_null (fun x hx ↦ ?_)
      (measure_union_null ((Set.toFinite ({a, b} : Set ℝ)).measure_zero volume) hg_ne)
    by_cases hIoo : x ∈ Set.Ioo a b; · exact Or.inr ⟨fun hne ↦ hx.2 ⟨hIoo, hne⟩, hx.1⟩
    · rcases eq_or_lt_of_le hx.1.1 with rfl | hgt <;> [simp;
        rcases eq_or_lt_of_le hx.1.2 with rfl | hlt <;> [simp; exact (hIoo ⟨hgt, hlt⟩).elim]]
  exact (diffEntropy_map_eq_diffEntropy_add_integral_log_deriv_of_subset measurableSet_Icc
    (measurableSet_Ioo.inter ((measurable_deriv g) (measurableSet_singleton (0 : ℝ)).compl))
    hs_sub hs_ae hf_nn hf_int hf_mass hf_log
    (fun x hx ↦ (((hg_diff.mono Set.Ioo_subset_Icc_self) x hx.1).differentiableAt
      (isOpen_Ioo.mem_nhds hx.1)).hasDerivAt.hasDerivWithinAt)
    (fun _ hx ↦ hx.2) (hg_inj.mono hs_sub) hg_log).2

/-- Mean log-derivative asymmetry formula: under `IsFunctionallyOrthogonal g f_X 𝒳`,
`C_{X → Y} = -(|𝒳|⁻¹ * ∫_𝒳 log |deriv g x| dx)`. -/
theorem asymmetryCoeff_eq_neg_mean_log_deriv
    {𝒳 : Set ℝ} {g f_X : ℝ → ℝ}
    (hf_nn : ∀ x ∈ 𝒳, 0 ≤ f_X x) (hf_int : IntegrableOn f_X 𝒳 volume)
    (hf_mass : ∫ x in 𝒳, f_X x = 1)
    (hf_log : IntegrableOn (fun x ↦ f_X x * Real.log (f_X x)) 𝒳 volume)
    (hg_deriv : ∀ x ∈ 𝒳, HasDerivWithinAt g (deriv g x) 𝒳 x)
    (hg_ne : ∀ᵐ x ∂volume.restrict 𝒳, deriv g x ≠ 0) (hg_inj : InjOn g 𝒳)
    (horth : IsFunctionallyOrthogonal g f_X 𝒳) :
    let μ_X := (volume.restrict 𝒳).withDensity (fun x ↦ ENNReal.ofReal (f_X x))
    asymmetryCoeff μ_X (μ_X.map g) = -((volume.real 𝒳)⁻¹ * ∫ x in 𝒳, Real.log |deriv g x|) := by
  have heq := asymmetryCoeff_eq_neg_integral_log_deriv_of_injOn horth.isCompact.measurableSet
    hf_nn hf_int hf_mass hf_log hg_deriv hg_ne hg_inj horth.integrableOn_log_abs_deriv_mul
  dsimp only at heq ⊢; rw [heq, horth.integral_eq]

/-- Positivity of `C_{X → Y}` under functional orthogonality, injectivity, and contracting
dynamics `HasContractingDynamics g 𝒳`. -/
theorem asymmetryCoeff_pos_of_contracting
    {𝒳 : Set ℝ} {g f_X : ℝ → ℝ}
    (hf_nn : ∀ x ∈ 𝒳, 0 ≤ f_X x) (hf_int : IntegrableOn f_X 𝒳 volume)
    (hf_mass : ∫ x in 𝒳, f_X x = 1)
    (hf_log : IntegrableOn (fun x ↦ f_X x * Real.log (f_X x)) 𝒳 volume)
    (hg_deriv : ∀ x ∈ 𝒳, HasDerivWithinAt g (deriv g x) 𝒳 x)
    (hg_ne : ∀ᵐ x ∂volume.restrict 𝒳, deriv g x ≠ 0) (hg_inj : InjOn g 𝒳)
    (horth : IsFunctionallyOrthogonal g f_X 𝒳) (hcontract : HasContractingDynamics g 𝒳) :
    let μ_X := (volume.restrict 𝒳).withDensity (fun x ↦ ENNReal.ofReal (f_X x))
    0 < asymmetryCoeff μ_X (μ_X.map g) := by
  dsimp only; rw [asymmetryCoeff_eq_neg_mean_log_deriv hf_nn hf_int hf_mass hf_log hg_deriv
    hg_ne hg_inj horth]; exact neg_pos.mpr hcontract.mean_log_deriv_lt_zero

/-- Negativity of `C_{X → Y}` under functional orthogonality, injectivity, and expanding dynamics
`HasExpandingDynamics g 𝒳`. -/
theorem asymmetryCoeff_neg_of_expanding
    {𝒳 : Set ℝ} {g f_X : ℝ → ℝ}
    (hf_nn : ∀ x ∈ 𝒳, 0 ≤ f_X x) (hf_int : IntegrableOn f_X 𝒳 volume)
    (hf_mass : ∫ x in 𝒳, f_X x = 1)
    (hf_log : IntegrableOn (fun x ↦ f_X x * Real.log (f_X x)) 𝒳 volume)
    (hg_deriv : ∀ x ∈ 𝒳, HasDerivWithinAt g (deriv g x) 𝒳 x)
    (hg_ne : ∀ᵐ x ∂volume.restrict 𝒳, deriv g x ≠ 0) (hg_inj : InjOn g 𝒳)
    (horth : IsFunctionallyOrthogonal g f_X 𝒳) (hexpand : HasExpandingDynamics g 𝒳) :
    let μ_X := (volume.restrict 𝒳).withDensity (fun x ↦ ENNReal.ofReal (f_X x))
    asymmetryCoeff μ_X (μ_X.map g) < 0 := by
  dsimp only; rw [asymmetryCoeff_eq_neg_mean_log_deriv hf_nn hf_int hf_mass hf_log hg_deriv
    hg_ne hg_inj horth]; exact neg_lt_zero.mpr hexpand.mean_log_deriv_pos

end AsymmetryCoeff

/-! ### 4. Concrete contracting and expanding GEM witnesses -/

section ConcreteWitnesses

private lemma asymmetryCoeff_uniformZeroOne_eq {g : ℝ → ℝ}
    (hg_diff : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g (deriv g x) (Set.Icc 0 1) x)
    (hg_ne : ∀ᵐ x ∂volume.restrict (Set.Icc 0 1), deriv g x ≠ 0)
    (hg_inj : InjOn g (Set.Icc 0 1))
    (horth : IsFunctionallyOrthogonal g (TauCeti.Probability.uniformPDFReal 0 1)
      (Set.Icc 0 1)) :
    asymmetryCoeff (TauCeti.Probability.uniformMeasure 0 1)
        ((TauCeti.Probability.uniformMeasure 0 1).map g) =
      -∫ x in Set.Icc (0 : ℝ) 1, Real.log |deriv g x| := by
  have hμ : TauCeti.Probability.uniformMeasure 0 1 = volume.restrict (Set.Icc (0 : ℝ) 1) := by
    rw [TauCeti.Probability.uniformMeasure_eq_smul, sub_zero, ENNReal.ofReal_one, inv_one,
      one_smul]
    exact Measure.restrict_congr_set (ae_eq_set.mpr
      ⟨by simp [Set.sdiff_eq_empty.mpr Set.Ioc_subset_Icc_self],
        measure_mono_null (fun x ⟨hx1, hx2⟩ ↦ show x ∈ ({0} : Set ℝ) by
          by_contra hne; exact hx2 ⟨lt_of_le_of_ne hx1.1 (Ne.symm hne), hx1.2⟩)
          (measure_singleton 0)⟩)
  have heq := asymmetryCoeff_eq_neg_mean_log_deriv (f_X := fun _ ↦ (1 : ℝ))
    (fun _ _ ↦ zero_le_one) (integrableOn_const (hs := measure_Icc_lt_top.ne))
    (by simp [Real.volume_real_Icc]) (by simp) hg_diff hg_ne hg_inj
    (isFunctionallyOrthogonal_of_ae_one horth.differentiableOn
      horth.integrableOn_log_abs_deriv EventuallyEq.rfl)
  dsimp only at heq
  rw [Real.volume_real_Icc_of_le zero_le_one, sub_zero, inv_one, one_mul, ENNReal.ofReal_one,
    show (fun _ : ℝ ↦ (1 : ℝ≥0∞)) = (1 : ℝ → ℝ≥0∞) from rfl, withDensity_one] at heq
  rwa [hμ]

private lemma sq_eq_rpow : (fun x : ℝ ↦ x ^ 2) = fun x : ℝ ↦ x ^ (2 : ℝ) :=
  funext fun x ↦ (Real.rpow_natCast x 2).symm

/-- Contracting dynamics witness: `g(x) = x ^ 2` has contracting dynamics on `[0, 1]`. -/
theorem hasContractingDynamics_sq_Icc_zero_one :
    HasContractingDynamics (fun x : ℝ ↦ x ^ 2) (Set.Icc 0 1) := by
  rw [hasContractingDynamics_iff_integral_lt_zero]
  refine ⟨isCompact_Icc, by simp [Real.volume_real_Icc], (differentiable_pow 2).differentiableOn,
    sq_eq_rpow ▸ integrableOn_rpow_deriv_Icc two_pos, ?_⟩
  rw [sq_eq_rpow, integral_rpow_deriv_Icc two_pos]
  linarith [(Real.log_lt_log two_pos Real.exp_one_gt_two).trans_eq (Real.log_exp 1)]

/-- Contracting witness functional orthogonality: `g(x) = x ^ 2` is functionally orthogonal to
`uniformPDFReal 0 1` on `[0, 1]`. -/
theorem isFunctionallyOrthogonal_sq_uniformZeroOne :
    IsFunctionallyOrthogonal (fun x : ℝ ↦ x ^ 2)
      (TauCeti.Probability.uniformPDFReal 0 1) (Set.Icc 0 1) :=
  isFunctionallyOrthogonal_uniformZeroOne (differentiable_pow 2).differentiableOn
    (sq_eq_rpow ▸ integrableOn_rpow_deriv_Icc two_pos)

/-- Exact asymmetry coefficient for the contracting witness `X ~ U(0, 1)`, `Y = X ^ 2`:
`C_{X → Y} = 1 - Real.log 2 > 0`. -/
theorem asymmetryCoeff_uniformZeroOne_sq :
    asymmetryCoeff (TauCeti.Probability.uniformMeasure 0 1)
        ((TauCeti.Probability.uniformMeasure 0 1).map (fun x ↦ x ^ 2)) = 1 - Real.log 2 ∧
      0 < asymmetryCoeff (TauCeti.Probability.uniformMeasure 0 1)
        ((TauCeti.Probability.uniformMeasure 0 1).map (fun x ↦ x ^ 2)) := by
  have hval := asymmetryCoeff_uniformZeroOne_eq
    (fun x _ ↦ ((differentiable_pow 2).differentiableAt).hasDerivAt.hasDerivWithinAt)
    (by filter_upwards [ae_Ioo_Icc_zero_one] with x hx
        rw [show deriv (fun t : ℝ ↦ t ^ 2) x = 2 * x by simp]; exact mul_ne_zero two_ne_zero
          hx.1.ne')
    (fun x hx y hy hxy ↦ by have : x ^ 2 = y ^ 2 := hxy; nlinarith [hx.1, hy.1])
    isFunctionallyOrthogonal_sq_uniformZeroOne
  rw [show ∫ x in Set.Icc (0 : ℝ) 1, Real.log |deriv (fun t : ℝ ↦ t ^ 2) x| = Real.log 2 - 1 by
    rw [sq_eq_rpow, integral_rpow_deriv_Icc two_pos]; ring, neg_sub] at hval
  exact ⟨hval, by
    rw [hval]; linarith [(Real.log_lt_log two_pos Real.exp_one_gt_two).trans_eq (Real.log_exp 1)]⟩

private lemma log_abs_deriv_exp :
    (fun x : ℝ ↦ Real.log |deriv Real.exp x|) = fun x ↦ x :=
  funext fun x ↦ by rw [Real.deriv_exp, abs_of_pos (Real.exp_pos x), Real.log_exp]

private lemma integral_log_abs_deriv_exp_Icc_zero_one :
    ∫ x in Set.Icc (0 : ℝ) 1, Real.log |deriv Real.exp x| = 1 / 2 := by
  rw [log_abs_deriv_exp, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one, integral_id]; norm_num

/-- Expanding dynamics witness: `Real.exp` has expanding dynamics on `[0, 1]`. -/
theorem hasExpandingDynamics_exp_Icc_zero_one :
    HasExpandingDynamics Real.exp (Set.Icc 0 1) := by
  rw [hasExpandingDynamics_iff_integral_pos]
  refine ⟨isCompact_Icc, by simp [Real.volume_real_Icc], Real.differentiable_exp.differentiableOn,
    log_abs_deriv_exp ▸ continuousOn_id.integrableOn_Icc,
    by rw [integral_log_abs_deriv_exp_Icc_zero_one]; norm_num⟩

/-- Expanding witness functional orthogonality: `Real.exp` is functionally orthogonal to
`uniformPDFReal 0 1` on `[0, 1]`. -/
theorem isFunctionallyOrthogonal_exp_uniformZeroOne :
    IsFunctionallyOrthogonal Real.exp (TauCeti.Probability.uniformPDFReal 0 1) (Set.Icc 0 1) :=
  isFunctionallyOrthogonal_uniformZeroOne Real.differentiable_exp.differentiableOn
    (log_abs_deriv_exp ▸ continuousOn_id.integrableOn_Icc)

/-- Exact asymmetry coefficient for the expanding witness `X ~ U(0, 1)`, `Y = exp X`:
`C_{X → Y} = -(1 / 2) < 0`. -/
theorem asymmetryCoeff_uniformZeroOne_exp :
    asymmetryCoeff (TauCeti.Probability.uniformMeasure 0 1)
        ((TauCeti.Probability.uniformMeasure 0 1).map Real.exp) = -(1 / 2 : ℝ) ∧
      asymmetryCoeff (TauCeti.Probability.uniformMeasure 0 1)
        ((TauCeti.Probability.uniformMeasure 0 1).map Real.exp) < 0 := by
  have heq := asymmetryCoeff_uniformZeroOne_eq
    (fun x _ ↦ (Real.differentiable_exp.differentiableAt).hasDerivAt.hasDerivWithinAt)
    (ae_of_all _ fun x ↦ by rw [Real.deriv_exp]; exact (Real.exp_pos x).ne')
    Real.exp_injective.injOn isFunctionallyOrthogonal_exp_uniformZeroOne
  rw [integral_log_abs_deriv_exp_Icc_zero_one] at heq; exact ⟨heq, by rw [heq]; norm_num⟩

end ConcreteWitnesses

end Papers.arxiv_2311_04696
