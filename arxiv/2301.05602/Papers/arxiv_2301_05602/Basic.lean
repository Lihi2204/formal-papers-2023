module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfredo Alegría, Fabián Ramírez, Emilio
   Porcu, "Hybrid Parametric Classes of Isotropic Covariance Functions for Spatial Random
   Fields", arXiv:2301.05602, https://arxiv.org/abs/2301.05602. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompletelyMonotone.Schoenberg
public import PaperLib.Analysis.Fourier.MaternKernel
public import PaperLib.Analysis.SpecialFunctions.GeneralizedIncompleteGamma
public import PaperLib.Probability.StochasticProcess.GaussianMixtureRegularity
public import PaperLib.Probability.StochasticProcess.MeanSquareDifferentiable
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
public import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
public import TauCeti.Analysis.PositiveDefinite.AddGroup

import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import TauCeti.Analysis.CompletelyMonotone.Power

/-!
# Background: Isotropic Covariance Kernels, Classical Families, and Mixtures

This module formalizes Section 2 of Alegría, Ramírez, and Porcu
(`arXiv:2301.05602`):

1. **Isotropic positive definiteness & Schoenberg representation**: quadratic-form and
   `ProbabilityTheory.IsCovarianceKernel` bridges for `TauCeti.IsPositiveDefiniteSub`, Schoenberg's
   1938 Gaussian-scale-mixture equivalence (`schoenberg_isotropic_measure_iff`), and general
   positive-definite kernel mixtures.
2. **Matérn family**: `maternProfile` and
   `maternKernel` bridged to `Real.maternCorrelation`, `nu = 1 / 2` exponential reduction,
   inverse-Gamma scale mixture identity, and the `ν → ∞` Gaussian covariance limit.
3. **Cauchy family**: `cauchyProfile`, `cauchyKernel`,
   `gCauchy`, Gamma scale-mixture identity, positive definiteness, and polynomial decay.
4. **Generalized Cauchy family**: `genCauchyProfile`, `genCauchyKernel`,
   all-dimension positive definiteness for `δ ∈ (0, 2]` via Bernstein subordination, polynomial
   decay, and the sharp mean-square differentiability dichotomy (`δ < 2` vs `δ = 2`).

## Main declarations

* `Papers.arxiv_2301_05602.maternProfile`, `Papers.arxiv_2301_05602.maternKernel`,
  `Papers.arxiv_2301_05602.gMatern`, `Papers.arxiv_2301_05602.tendsto_maternProfile_gaussian`.
* `Papers.arxiv_2301_05602.cauchyProfile`, `Papers.arxiv_2301_05602.cauchyKernel`,
  `Papers.arxiv_2301_05602.gCauchy`,
  `Papers.arxiv_2301_05602.cauchyProfile_eq_gaussianMixtureProfile`.
* `Papers.arxiv_2301_05602.genCauchyProfile`, `Papers.arxiv_2301_05602.genCauchyKernel`,
  `Papers.arxiv_2301_05602.isPositiveDefiniteSub_genCauchyKernel`,
  `Papers.arxiv_2301_05602.isMeanSquareDifferentiable_genCauchy_of_eq_two`,
  `Papers.arxiv_2301_05602.not_isMeanSquareDifferentiable_genCauchy_of_lt_two`.
* `Papers.arxiv_2301_05602.schoenberg_isotropic_measure_iff`,
  `Papers.arxiv_2301_05602.kernelMixture`,
  `Papers.arxiv_2301_05602.isPositiveDefiniteSub_kernelMixture`,
  `Papers.arxiv_2301_05602.isCovarianceKernel_kernelMixture`.

## Source correspondence

* `ARP2022-updated.tex`, Section 2,
  lines 176–248 and Equations `(\ref{gamma})`, `(\ref{inverse_gamma})`, lines 343–350.

## Formalization Notes

None for Section 2.
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder InnerProductSpace NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2301_05602

/-! ### 1. Isotropic Positive Definiteness and Schoenberg Representation -/

section IsotropicBridges

/-- Every subtraction-form positive-definite real kernel `x ↦ (φ ‖x‖ : ℂ)` on a real normed
additive commutative group induces a real `ProbabilityTheory.IsCovarianceKernel`. -/
theorem isCovarianceKernel_radial_of_isPositiveDefiniteSub {E : Type*} [NormedAddCommGroup E]
    {φ : ℝ → ℝ} (hpd : TauCeti.IsPositiveDefiniteSub (fun x : E ↦ (φ ‖x‖ : ℂ))) :
    IsCovarianceKernel (fun x y : E ↦ φ ‖x - y‖) := by
  rw [isCovarianceKernel_iff]
  intro I
  have hpsd_sub : (Matrix.of fun i j : I ↦ (φ ‖i.1 - j.1‖ : ℂ)).PosSemidef :=
    hpd.posSemidef.submatrix (fun i : I ↦ i.1)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    have hij := hpsd_sub.isHermitian.apply j i
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def,
      Complex.conj_ofReal] at hij ⊢
    exact Complex.ofReal_injective hij.symm
  · have hnn := (Complex.nonneg_iff.mp
      (hpsd_sub.dotProduct_mulVec_nonneg (fun i : I ↦ (v i : ℂ)))).1
    have hre : (star (fun i : I ↦ (v i : ℂ)) ⬝ᵥ
        ((Matrix.of fun i j : I ↦ (φ ‖i.1 - j.1‖ : ℂ)).mulVec (fun i : I ↦ (v i : ℂ)))).re =
        star v ⬝ᵥ ((Matrix.of fun i j : I ↦ φ ‖i.1 - j.1‖).mulVec v) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, RCLike.star_def,
        Complex.conj_ofReal, star_trivial, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
        Complex.ofReal_re]
    linarith

/-- Real quadratic-form nonnegativity `∑ i j, a i * a j * φ ‖s i - s j‖ ≥ 0` from
`IsCovarianceKernel`. -/
theorem sum_mul_radial_nonneg_of_isCovarianceKernel {E : Type*} [NormedAddCommGroup E]
    {φ : ℝ → ℝ} (hK : IsCovarianceKernel (fun x y : E ↦ φ ‖x - y‖))
    {k : ℕ} (a : Fin k → ℝ) (s : Fin k → E) :
    0 ≤ ∑ i : Fin k, ∑ j : Fin k, a i * a j * φ ‖s i - s j‖ := by
  have hcomp : IsCovarianceKernel (fun i j : Fin k ↦ φ ‖s i - s j‖) := hK.comp s
  have hpsd := (isCovarianceKernel_iff.mp hcomp) Finset.univ
  have hdot := hpsd.dotProduct_mulVec_nonneg (fun i : (Finset.univ : Finset (Fin k)) ↦ a i.1)
  have hdot' : star (fun i : (Finset.univ : Finset (Fin k)) ↦ a i.1) ⬝ᵥ
      ((Matrix.of fun i j : (Finset.univ : Finset (Fin k)) ↦ φ ‖s i.1 - s j.1‖).mulVec
        (fun i : (Finset.univ : Finset (Fin k)) ↦ a i.1)) =
      ∑ i : (Finset.univ : Finset (Fin k)), ∑ j : (Finset.univ : Finset (Fin k)),
        a i.1 * a j.1 * φ ‖s i.1 - s j.1‖ := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, star_trivial, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
  let e : (Finset.univ : Finset (Fin k)) ≃ Fin k :=
    ⟨Subtype.val, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have hsum : star (fun i : (Finset.univ : Finset (Fin k)) ↦ a i.1) ⬝ᵥ
      ((Matrix.of fun i j : (Finset.univ : Finset (Fin k)) ↦ φ ‖s i.1 - s j.1‖).mulVec
        (fun i : (Finset.univ : Finset (Fin k)) ↦ a i.1)) =
      ∑ i : Fin k, ∑ j : Fin k, a i * a j * φ ‖s i - s j‖ := by
    rw [hdot']
    exact Fintype.sum_equiv e _ _ fun i ↦ Fintype.sum_equiv e _ _ fun j ↦ rfl
  linarith

/-- Equivalence between `TauCeti.IsPositiveDefiniteSub` and `ProbabilityTheory.IsCovarianceKernel`
for real radial kernels `x ↦ φ ‖x‖`. -/
theorem isPositiveDefiniteSub_radial_iff_isCovarianceKernel {E : Type*} [NormedAddCommGroup E]
    (φ : ℝ → ℝ) :
    TauCeti.IsPositiveDefiniteSub (fun x : E ↦ (φ ‖x‖ : ℂ)) ↔
      IsCovarianceKernel (fun x y : E ↦ φ ‖x - y‖) := by
  refine ⟨isCovarianceKernel_radial_of_isPositiveDefiniteSub, fun hK ↦ ?_⟩
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro n c v
  have hpos := fun x : Fin n → ℝ ↦ sum_mul_radial_nonneg_of_isCovarianceKernel hK x v
  have hre : 0 ≤ (∑ i : Fin n, ∑ j : Fin n,
      c i * conj (c j) * (φ ‖v i - v j‖ : ℂ)).re := by
    have hsplit : (∑ i : Fin n, ∑ j : Fin n,
          c i * conj (c j) * (φ ‖v i - v j‖ : ℂ)).re =
        (∑ i : Fin n, ∑ j : Fin n, (c i).re * (c j).re * φ ‖v i - v j‖) +
          (∑ i : Fin n, ∑ j : Fin n, (c i).im * (c j).im * φ ‖v i - v j‖) := by
      simp only [Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_neg, sub_neg_eq_add]
      simp_rw [add_mul, Finset.sum_add_distrib]
    rw [hsplit]
    exact add_nonneg (hpos (fun i ↦ (c i).re)) (hpos (fun i ↦ (c i).im))
  have him : (∑ i : Fin n, ∑ j : Fin n,
      c i * conj (c j) * (φ ‖v i - v j‖ : ℂ)).im = 0 := by
    simp only [Complex.im_sum, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    have hswap : (∑ i : Fin n, ∑ j : Fin n,
          ((c i).re * -(c j).im + (c i).im * (c j).re) * φ ‖v i - v j‖) =
        -(∑ i : Fin n, ∑ j : Fin n,
          ((c i).re * -(c j).im + (c i).im * (c j).re) * φ ‖v i - v j‖) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [norm_sub_rev]
      ring
    linarith
  exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩

/-- **Schoenberg's theorem**: a continuous radial function `x ↦ f (‖x‖^2)` is positive definite
in `EuclideanSpace ℝ (Fin d)` for every `d : ℕ` iff `f` is the Laplace transform of a unique finite
Borel measure `μ` on `ℝ≥0` (the Schoenberg measure). -/
theorem schoenberg_isotropic_measure_iff (f : ℝ → ℝ) :
    (∀ d : ℕ, Continuous (fun x : EuclideanSpace ℝ (Fin d) ↦ f (‖x‖ ^ 2)) ∧
        TauCeti.IsPositiveDefiniteSub
          (fun x : EuclideanSpace ℝ (Fin d) ↦ (f (‖x‖ ^ 2) : ℂ))) ↔
      ∃! μ : Measure ℝ≥0, TauCeti.RepresentsLaplace μ f := by
  rw [← TauCeti.exists_representsLaplace_iff_isPositiveDefiniteSub_euclidean]
  refine ⟨fun ⟨μ, hμ⟩ ↦ ⟨μ, hμ, fun ν hν ↦ hν.unique hμ⟩, fun ⟨μ, hμ, _⟩ ↦ ⟨μ, hμ⟩⟩

end IsotropicBridges

/-! ### 2. Matérn Covariance Family and `ν → ∞` Gaussian Limit -/

section MaternFamily

/-- Radial Matérn correlation profile `φ_M(r; α, ν) = Real.maternCorrelation ν α⁻¹ r`. -/
def maternProfile (α ν r : ℝ) : ℝ :=
  Real.maternCorrelation ν α⁻¹ r

/-- Unfolding lemma for `maternProfile`. -/
theorem maternProfile_def (α ν r : ℝ) :
    maternProfile α ν r = Real.maternCorrelation ν α⁻¹ r := by rfl

/-- Symmetry of `maternProfile`. -/
@[simp, grind =]
theorem maternProfile_neg (α ν r : ℝ) : maternProfile α ν (-r) = maternProfile α ν r := by
  simp [maternProfile_def]

/-- Value at the origin `maternProfile α ν 0 = 1`. -/
@[simp, grind =]
theorem maternProfile_zero (α ν : ℝ) : maternProfile α ν 0 = 1 := by
  simp [maternProfile_def]

/-- Isotropic Matérn correlation kernel on a real normed group `E`. -/
def maternKernel {E : Type*} [NormedAddCommGroup E] (α ν : ℝ) (h : E) : ℝ :=
  Real.maternCorrelation ν α⁻¹ h

/-- Unfolding lemma for `maternKernel`. -/
theorem maternKernel_def {E : Type*} [NormedAddCommGroup E] (α ν : ℝ) (h : E) :
    maternKernel α ν h = Real.maternCorrelation ν α⁻¹ h := by rfl

/-- Identification of `maternKernel α ν h` with `maternProfile α ν ‖h‖`. -/
@[simp, grind =]
theorem maternKernel_eq_profile {E : Type*} [NormedAddCommGroup E] (α ν : ℝ) (h : E) :
    maternKernel α ν h = maternProfile α ν ‖h‖ := by
  rw [maternKernel_def, maternProfile_def, Real.maternCorrelation_def, Real.maternCorrelation_def,
    Real.norm_eq_abs, abs_norm]

/-- Exponential specialization at `ν = 1 / 2`: `φ_M(r; α, 1 / 2) = exp (-|r| / α)`. -/
theorem maternProfile_one_half {α : ℝ} (hα : 0 < α) (r : ℝ) :
    maternProfile α (1 / 2) r = Real.exp (-|r| / α) := by
  rw [maternProfile_def, Real.maternCorrelation_one_half (inv_pos.mpr hα), Real.norm_eq_abs]
  congr 1; ring

/-- Continuity of `maternKernel α ν` for `0 < α, 0 < ν`. -/
theorem continuous_maternKernel {E : Type*} [NormedAddCommGroup E] {α ν : ℝ}
    (hα : 0 < α) (hν : 0 < ν) : Continuous (maternKernel α ν : E → ℝ) :=
  Real.continuous_maternCorrelation hν (inv_pos.mpr hα)

/-- Positive definiteness of `maternKernel α ν` on any finite-dimensional real inner-product space.
-/
theorem isPositiveDefiniteSub_maternKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) :
    TauCeti.IsPositiveDefiniteSub (fun h : E ↦ (maternKernel α ν h : ℂ)) :=
  Real.isPositiveDefiniteSub_maternCorrelation hν (inv_pos.mpr hα)

/-- Covariance-kernel validity of `maternKernel α ν` on any finite-dimensional real inner-product
space. -/
theorem isCovarianceKernel_maternKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) :
    IsCovarianceKernel (fun x y : E ↦ maternKernel α ν (x - y)) := by
  simpa [maternKernel_eq_profile] using
    isCovarianceKernel_radial_of_isPositiveDefiniteSub (φ := maternProfile α ν) (E := E)
      (by simpa [maternKernel_eq_profile] using isPositiveDefiniteSub_maternKernel (E := E) hα hν)

/-- Inverse-Gamma mixing density
`g_M(u; α, ν) = 1 / Γ(ν) * (1 / (2 * α))^(2*ν) * u^(-ν - 1) * exp (-1 / (4 * u * α^2))`. -/
def gMatern (α ν u : ℝ) : ℝ :=
  1 / Real.Gamma ν * (1 / (2 * α)) ^ (2 * ν) * u ^ (-ν - 1) * Real.exp (-(1 / (4 * u * α ^ 2)))

/-- Unfolding lemma for `gMatern`. -/
theorem gMatern_def (α ν u : ℝ) :
    gMatern α ν u =
      1 / Real.Gamma ν * (1 / (2 * α)) ^ (2 * ν) * u ^ (-ν - 1) *
        Real.exp (-(1 / (4 * u * α ^ 2))) := by rfl

/-- Standard inverse-Gamma normalization form of `gMatern` for `0 < α`. -/
theorem gMatern_eq_invGamma {α : ℝ} (hα : 0 < α) (ν u : ℝ) :
    gMatern α ν u =
      (1 / (4 * α ^ 2)) ^ ν / Real.Gamma ν * u ^ (-ν - 1) *
        Real.exp (-(1 / (4 * α ^ 2)) / u) := by
  rw [gMatern_def]
  have hpow : (1 / (2 * α)) ^ (2 * ν) = (1 / (4 * α ^ 2)) ^ ν := by
    rw [show 1 / (4 * α ^ 2) = (1 / (2 * α)) ^ 2 by ring,
      ← Real.rpow_natCast (1 / (2 * α)) 2, ← Real.rpow_mul (by positivity)]; norm_cast
  have hexp : -(1 / (4 * u * α ^ 2)) = -(1 / (4 * α ^ 2)) / u := by ring
  rw [hpow, hexp]
  ring

/-- Nonnegativity of `gMatern α ν u` for `0 ≤ α, 0 ≤ ν, 0 ≤ u`. -/
theorem gMatern_nonneg {α ν u : ℝ} (hα : 0 ≤ α) (hν : 0 ≤ ν) (hu : 0 ≤ u) :
    0 ≤ gMatern α ν u := by
  rw [gMatern_def]
  have hγ := Real.Gamma_nonneg_of_nonneg hν
  have h2α : 0 ≤ 1 / (2 * α) := by positivity
  exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg h2α _))
    (Real.rpow_nonneg hu _)) (Real.exp_pos _).le

/-- Integrability of `gMatern α ν` on `(0, ∞)` for `0 < α, 0 < ν`. -/
theorem integrableOn_gMatern_Ioi {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) :
    IntegrableOn (gMatern α ν) (Ioi 0) := by
  have hint := Real.integrableOn_exp_neg_mul_invGamma_kernel_Ioi_zero
    (ν := ν) (β := 1 / (4 * α ^ 2)) (c := 0) hν (by positivity) le_rfl
  refine hint.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, gMatern_eq_invGamma hα ν u]

/-- Gaussian scale-mixture representation of `maternProfile`:
`φ_M(r; α, ν) = gaussianMixtureProfile (gMatern α ν) r`. -/
theorem maternProfile_eq_gaussianMixtureProfile {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) (r : ℝ) :
    maternProfile α ν r = gaussianMixtureProfile (gMatern α ν) r := by
  rw [maternProfile_def,
    ← Real.integral_Ioi_zero_exp_neg_norm_sq_mul_invGamma_kernel_inv_four_sq hν hα r,
    gaussianMixtureProfile_def]
  refine setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ ?_
  rw [gMatern_eq_invGamma hα ν u, Real.norm_eq_abs, sq_abs]

/-- `gMatern α ν` is a probability density on `(0, ∞)`: `∫ u in Ioi 0, gMatern α ν u = 1`. -/
theorem integral_gMatern_Ioi_eq_one {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) :
    ∫ u in Ioi (0 : ℝ), gMatern α ν u = 1 := by
  have h0 := maternProfile_eq_gaussianMixtureProfile hα hν 0
  rw [maternProfile_zero, gaussianMixtureProfile_def] at h0
  simpa using h0.symm

/-- Gaussian scale-mixture representation of `maternKernel`. -/
theorem maternKernel_eq_gaussianMixtureKernel {E : Type*} [NormedAddCommGroup E]
    {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) (h : E) :
    maternKernel α ν h = gaussianMixtureKernel (gMatern α ν) h := by
  rw [maternKernel_eq_profile, gaussianMixtureKernel_eq_profile,
    maternProfile_eq_gaussianMixtureProfile hα hν]

private lemma gMatern_mul_u_eq {α ν u : ℝ} (hα : 0 < α) (hν : 1 < ν) (hu : 0 < u) :
    u * gMatern α ν u = (1 / (4 * α ^ 2) / (ν - 1)) * gMatern α (ν - 1) u := by
  rw [gMatern_eq_invGamma hα ν u, gMatern_eq_invGamma hα (ν - 1) u]
  set β : ℝ := 1 / (4 * α ^ 2)
  have hβ : 0 < β := by positivity
  have hγ : Real.Gamma ν = (ν - 1) * Real.Gamma (ν - 1) := by
    conv_lhs => rw [show ν = (ν - 1) + 1 by ring]
    exact Real.Gamma_add_one (by linarith)
  have hpowβ : β ^ ν = β * β ^ (ν - 1) := by
    conv_lhs => rw [show ν = 1 + (ν - 1) by ring, Real.rpow_add hβ, Real.rpow_one]
  have hpowu : u * u ^ (-ν - 1) = u ^ (-(ν - 1) - 1) := by
    nth_rw 1 [← Real.rpow_one u]
    rw [← Real.rpow_add hu]
    congr 1; ring
  have h1 : β * β ^ (ν - 1) / ((ν - 1) * Real.Gamma (ν - 1)) =
      (β / (ν - 1)) * (β ^ (ν - 1) / Real.Gamma (ν - 1)) := by
    simp only [div_eq_mul_inv, mul_inv_rev]; ring
  rw [hγ, hpowβ, h1]
  calc u * (β / (ν - 1) * (β ^ (ν - 1) / Real.Gamma (ν - 1)) * u ^ (-ν - 1) *
          Real.exp (-β / u))
      = (β / (ν - 1)) * (β ^ (ν - 1) / Real.Gamma (ν - 1) * (u * u ^ (-ν - 1)) *
          Real.exp (-β / u)) := by ring
    _ = β / (ν - 1) * (β ^ (ν - 1) / Real.Gamma (ν - 1) * u ^ (-(ν - 1) - 1) *
          Real.exp (-β / u)) := by rw [hpowu]

/-- **Matérn to Gaussian limit as `ν → ∞`**: under the reparameterization
`α_ν = √(α / (4 * ν))`, `φ_M(r; α_ν, ν) → exp (-r^2 / α)` as `ν → ∞`. -/
theorem tendsto_maternProfile_gaussian {α : ℝ} (hα : 0 < α) (r : ℝ) :
    Tendsto (fun ν : ℝ ↦ maternProfile (Real.sqrt (α / (4 * ν))) ν r)
      atTop (𝓝 (Real.exp (-r ^ 2 / α))) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  by_cases hr : r = 0
  · subst hr
    refine ⟨1, fun ν _ ↦ ?_⟩
    simp [hε]
  · have hr2 : 0 < r ^ 2 := sq_pos_of_ne_zero hr
    let δ : ℝ := ε / (2 * r ^ 2)
    have hδ : 0 < δ := by positivity
    have hlim : Tendsto (fun ν : ℝ ↦ (ν + 2) / (α ^ 2 * (ν - 1) * (ν - 2))) atTop (𝓝 0) := by
      have hrewrite : (fun ν : ℝ ↦ (ν + 2) / (α ^ 2 * (ν - 1) * (ν - 2))) =ᶠ[atTop]
          fun ν ↦ (1 + 2 / ν) / (α ^ 2 * (1 - 1 / ν) * (ν - 2)) := by
        filter_upwards [eventually_gt_atTop (2 : ℝ)] with ν hν
        have hν0 : ν ≠ 0 := by linarith
        field_simp [hν0]
      rw [tendsto_congr' hrewrite]
      have htop : Tendsto (fun ν : ℝ ↦ 1 + 2 / ν) atTop (𝓝 (1 + 0)) :=
        tendsto_const_nhds.add (tendsto_const_nhds.div_atTop tendsto_id)
      have hbot : Tendsto (fun ν : ℝ ↦ α ^ 2 * (1 - 1 / ν) * (ν - 2)) atTop atTop :=
        ((tendsto_const_nhds.mul (tendsto_const_nhds.sub
          (tendsto_const_nhds.div_atTop tendsto_id))).congr' (Eventually.of_forall fun _ ↦ rfl)
          |>.pos_mul_atTop (by positivity : 0 < α ^ 2 * (1 - 0))
            (tendsto_id.atTop_add (tendsto_const_nhds)))
      simpa using htop.div_atTop hbot
    obtain ⟨N₀, hN₀⟩ := (Metric.tendsto_atTop.mp hlim) (ε * δ / (2 * r ^ 2)) (by positivity)
    refine ⟨max N₀ 3, fun ν hν ↦ ?_⟩
    have hνN₀ : N₀ ≤ ν := (le_max_left N₀ 3).trans hν
    have hν3 : 3 ≤ ν := (le_max_right N₀ 3).trans hν
    have hνpos : 0 < ν := by linarith
    have hν1 : 1 < ν := by linarith
    have hν2 : 2 < ν := by linarith
    set aν : ℝ := Real.sqrt (α / (4 * ν))
    have haν : 0 < aν := Real.sqrt_pos.mpr (by positivity)
    have hβν : 1 / (4 * aν ^ 2) = ν / α := by
      dsimp [aν]; rw [Real.sq_sqrt (by positivity)]; field_simp [hα.ne', hνpos.ne']
    have hint0 : IntegrableOn (gMatern aν ν) (Ioi 0) := integrableOn_gMatern_Ioi haν hνpos
    have hint1 : IntegrableOn (fun u ↦ u * gMatern aν ν u) (Ioi 0) :=
      IntegrableOn.congr_fun
        ((integrableOn_gMatern_Ioi haν (by linarith : 0 < ν - 1)).const_mul
          (1 / (4 * aν ^ 2) / (ν - 1)))
        (fun u hu ↦ (gMatern_mul_u_eq haν hν1 hu).symm) measurableSet_Ioi
    have hint2 : IntegrableOn (fun u ↦ u ^ 2 * gMatern aν ν u) (Ioi 0) := by
      refine IntegrableOn.congr_fun
        ((integrableOn_gMatern_Ioi haν (by linarith : 0 < ν - 2)).const_mul
          ((1 / (4 * aν ^ 2) / (ν - 1)) * (1 / (4 * aν ^ 2) / (ν - 2))))
        (fun u hu ↦ ?_) measurableSet_Ioi
      symm
      rw [sq, mul_assoc, gMatern_mul_u_eq haν hν1 hu, mul_left_comm,
        gMatern_mul_u_eq haν (by linarith : 1 < ν - 1) hu, show ν - 1 - 1 = ν - 2 by ring]
      ring
    have hm0 : ∫ u in Ioi (0 : ℝ), gMatern aν ν u = 1 := integral_gMatern_Ioi_eq_one haν hνpos
    have hm1 : ∫ u in Ioi (0 : ℝ), u * gMatern aν ν u = ν / (α * (ν - 1)) := by
      rw [setIntegral_congr_fun measurableSet_Ioi (fun u hu ↦ gMatern_mul_u_eq haν hν1 hu),
        integral_const_mul, integral_gMatern_Ioi_eq_one haν (by linarith), mul_one, hβν]
      field_simp [hα.ne', (show ν - 1 ≠ 0 by linarith)]
    have hm2 : ∫ u in Ioi (0 : ℝ), u ^ 2 * gMatern aν ν u =
        ν ^ 2 / (α ^ 2 * (ν - 1) * (ν - 2)) := by
      have hcongr : EqOn (fun u ↦ u ^ 2 * gMatern aν ν u)
          (fun u ↦ (1 / (4 * aν ^ 2) / (ν - 1)) * (1 / (4 * aν ^ 2) / (ν - 2)) *
            gMatern aν (ν - 2) u) (Ioi 0) := fun u hu ↦ by
        dsimp only
        rw [sq, mul_assoc, gMatern_mul_u_eq haν hν1 hu, mul_left_comm,
          gMatern_mul_u_eq haν (by linarith : 1 < ν - 1) hu, show ν - 1 - 1 = ν - 2 by ring]
        ring
      rw [setIntegral_congr_fun measurableSet_Ioi hcongr, integral_const_mul,
        integral_gMatern_Ioi_eq_one haν (by linarith), mul_one, hβν]
      field_simp [hα.ne', (show ν - 1 ≠ 0 by linarith), (show ν - 2 ≠ 0 by linarith)]
    have hint_sub1 : IntegrableOn (fun u ↦ u ^ 2 * gMatern aν ν u -
        2 * α⁻¹ * (u * gMatern aν ν u)) (Ioi 0) := hint2.sub (hint1.const_mul (2 * α⁻¹))
    have hint_var : IntegrableOn (fun u ↦ (u - α⁻¹) ^ 2 * gMatern aν ν u) (Ioi 0) := by
      refine (hint_sub1.add (hint0.const_mul (α⁻¹ ^ 2))).congr_fun (fun u _ ↦ ?_)
        measurableSet_Ioi
      simp only [Pi.add_apply]
      ring
    have hvar : ∫ u in Ioi (0 : ℝ), (u - α⁻¹) ^ 2 * gMatern aν ν u =
        (ν + 2) / (α ^ 2 * (ν - 1) * (ν - 2)) := by
      have hexp : ∀ u, (u - α⁻¹) ^ 2 * gMatern aν ν u =
          (u ^ 2 * gMatern aν ν u - 2 * α⁻¹ * (u * gMatern aν ν u)) +
            (α⁻¹ ^ 2) * gMatern aν ν u := fun u ↦ by ring
      simp_rw [hexp]
      rw [MeasureTheory.integral_add hint_sub1 (hint0.const_mul (α⁻¹ ^ 2)),
        MeasureTheory.integral_sub hint2 (hint1.const_mul (2 * α⁻¹)), integral_const_mul,
        integral_const_mul, hm2, hm1, hm0]
      field_simp [hα.ne', (show ν - 1 ≠ 0 by linarith), (show ν - 2 ≠ 0 by linarith)]
      ring
    have hbound_int : ∀ u ∈ Ioi (0 : ℝ),
        ‖(Real.exp (-u * r ^ 2) - Real.exp (-r ^ 2 / α)) * gMatern aν ν u‖ ≤
          (r ^ 2 * δ) * gMatern aν ν u + (r ^ 2 / δ) * ((u - α⁻¹) ^ 2 * gMatern aν ν u) := by
      intro u hu
      have hg_nn : 0 ≤ gMatern aν ν u := gMatern_nonneg haν.le hνpos.le (le_of_lt hu)
      have hexp_diff : |Real.exp (-u * r ^ 2) - Real.exp (-r ^ 2 / α)| ≤ r ^ 2 * |u - α⁻¹| := by
        have hderiv : ∀ t : ℝ, HasDerivAt (fun x : ℝ ↦ Real.exp (-x * r ^ 2))
            (-r ^ 2 * Real.exp (-t * r ^ 2)) t := fun t ↦ by
          simpa [neg_mul, mul_comm] using (((hasDerivAt_id t).neg.mul_const (r ^ 2)).exp)
        have hbound_d : ∀ t ∈ Icc (min u α⁻¹) (max u α⁻¹),
            ‖-r ^ 2 * Real.exp (-t * r ^ 2)‖ ≤ r ^ 2 := fun t ht ↦ by
          have ht0 : 0 ≤ t := (le_min hu.le (inv_pos.mpr hα).le).trans ht.1
          rw [norm_mul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hr2.le,
            Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_right hr2.le
            (Real.exp_le_one_iff.mpr (by nlinarith))
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
          (fun t _ ↦ (hderiv t).hasDerivWithinAt) hbound_d (convex_Icc _ _)
          (mem_Icc.mpr ⟨min_le_right _ _, le_max_right _ _⟩)
          (mem_Icc.mpr ⟨min_le_left _ _, le_max_left _ _⟩)
        simpa [Real.norm_eq_abs, show -(r ^ 2 / α) = -α⁻¹ * r ^ 2 by ring,
          show -r ^ 2 / α = -α⁻¹ * r ^ 2 by ring] using hmvt
      have hquad : |u - α⁻¹| ≤ δ + (u - α⁻¹) ^ 2 / δ :=
        by nlinarith [sq_nonneg (|u - α⁻¹| - δ), sq_abs (u - α⁻¹),
          div_mul_cancel₀ ((u - α⁻¹) ^ 2) hδ.ne']
      rw [norm_mul, Real.norm_of_nonneg hg_nn, Real.norm_eq_abs]
      calc |Real.exp (-u * r ^ 2) - Real.exp (-r ^ 2 / α)| * gMatern aν ν u
          ≤ (r ^ 2 * |u - α⁻¹|) * gMatern aν ν u := by gcongr
        _ ≤ (r ^ 2 * (δ + (u - α⁻¹) ^ 2 / δ)) * gMatern aν ν u := by gcongr
        _ = (r ^ 2 * δ) * gMatern aν ν u + (r ^ 2 / δ) * ((u - α⁻¹) ^ 2 * gMatern aν ν u) := by
          ring
    have hint_mix : IntegrableOn (fun u ↦ Real.exp (-u * r ^ 2) * gMatern aν ν u) (Ioi 0) :=
      hint0.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        hint0.aestronglyMeasurable) (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ by
          rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
          exact mul_le_of_le_one_left (norm_nonneg _)
            (Real.exp_le_one_iff.mpr (by nlinarith [hu.le, hr2.le])))
    have hmatern_sub : maternProfile aν ν r - Real.exp (-r ^ 2 / α) =
        ∫ u in Ioi (0 : ℝ), (Real.exp (-u * r ^ 2) - Real.exp (-r ^ 2 / α)) * gMatern aν ν u := by
      rw [maternProfile_eq_gaussianMixtureProfile haν hνpos, gaussianMixtureProfile_def]
      have heq_sub : ∀ u, (Real.exp (-u * r ^ 2) - Real.exp (-r ^ 2 / α)) * gMatern aν ν u =
          Real.exp (-u * r ^ 2) * gMatern aν ν u - Real.exp (-r ^ 2 / α) * gMatern aν ν u :=
        fun u ↦ by ring
      simp_rw [heq_sub]
      rw [MeasureTheory.integral_sub hint_mix (hint0.const_mul (Real.exp (-r ^ 2 / α))),
        integral_const_mul, hm0, mul_one]
    have hint_diff : IntegrableOn
        (fun u ↦ (Real.exp (-u * r ^ 2) - Real.exp (-r ^ 2 / α)) * gMatern aν ν u) (Ioi 0) :=
      (hint_mix.sub (hint0.const_mul (Real.exp (-r ^ 2 / α)))).congr_fun
        (fun u _ ↦ by simp only [Pi.sub_apply]; ring) measurableSet_Ioi
    have hint_maj : IntegrableOn (fun u ↦
        (r ^ 2 * δ) * gMatern aν ν u + (r ^ 2 / δ) * ((u - α⁻¹) ^ 2 * gMatern aν ν u)) (Ioi 0) :=
      (hint0.const_mul (r ^ 2 * δ)).add (hint_var.const_mul (r ^ 2 / δ))
    have hnorm_le : ‖∫ u in Ioi (0 : ℝ),
          (Real.exp (-u * r ^ 2) - Real.exp (-r ^ 2 / α)) * gMatern aν ν u‖ ≤
        ∫ u in Ioi (0 : ℝ),
          (r ^ 2 * δ) * gMatern aν ν u + (r ^ 2 / δ) * ((u - α⁻¹) ^ 2 * gMatern aν ν u) :=
      (norm_integral_le_integral_norm _).trans
        (setIntegral_mono_on hint_diff.norm hint_maj measurableSet_Ioi hbound_int)
    have hrhs : ∫ u in Ioi (0 : ℝ),
          ((r ^ 2 * δ) * gMatern aν ν u + (r ^ 2 / δ) * ((u - α⁻¹) ^ 2 * gMatern aν ν u)) =
        (r ^ 2 * δ) + (r ^ 2 / δ) * ((ν + 2) / (α ^ 2 * (ν - 1) * (ν - 2))) := by
      rw [MeasureTheory.integral_add (hint0.const_mul (r ^ 2 * δ))
        (hint_var.const_mul (r ^ 2 / δ)), integral_const_mul, integral_const_mul, hm0, hvar,
        mul_one]
    rw [Real.dist_eq, ← Real.norm_eq_abs, hmatern_sub]
    have hN₀' := hN₀ ν hνN₀
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hN₀'
    have h1 : r ^ 2 * δ = ε / 2 := by dsimp [δ]; field_simp [hr2.ne']
    have h2 : (r ^ 2 / δ) * ((ν + 2) / (α ^ 2 * (ν - 1) * (ν - 2))) < ε / 2 := by
      have hdiv_pos : 0 < r ^ 2 / δ := by positivity
      calc (r ^ 2 / δ) * ((ν + 2) / (α ^ 2 * (ν - 1) * (ν - 2)))
          < (r ^ 2 / δ) * (ε * δ / (2 * r ^ 2)) := mul_lt_mul_of_pos_left hN₀' hdiv_pos
        _ = ε / 2 := by field_simp [hr2.ne', hδ.ne']
    linarith

end MaternFamily

/-! ### 3. Cauchy and Generalized Cauchy Families -/

section CauchyFamilies

/-- Radial Cauchy covariance profile `φ_C(r; α, ν) = (1 + r^2 / α)^(-ν / 2)`. -/
def cauchyProfile (α ν r : ℝ) : ℝ :=
  (1 + r ^ 2 / α) ^ (-ν / 2)

/-- Unfolding lemma for `cauchyProfile`. -/
theorem cauchyProfile_def (α ν r : ℝ) :
    cauchyProfile α ν r = (1 + r ^ 2 / α) ^ (-ν / 2) := by rfl

/-- Symmetry of `cauchyProfile`. -/
@[simp, grind =]
theorem cauchyProfile_neg (α ν r : ℝ) : cauchyProfile α ν (-r) = cauchyProfile α ν r := by
  simp [cauchyProfile_def]

/-- Value at the origin `cauchyProfile α ν 0 = 1`. -/
@[simp, grind =]
theorem cauchyProfile_zero (α ν : ℝ) : cauchyProfile α ν 0 = 1 := by
  simp [cauchyProfile_def]

/-- Isotropic Cauchy covariance kernel on a real normed group `E`. -/
def cauchyKernel {E : Type*} [NormedAddCommGroup E] (α ν : ℝ) (h : E) : ℝ :=
  cauchyProfile α ν ‖h‖

/-- Unfolding lemma for `cauchyKernel`. -/
theorem cauchyKernel_def {E : Type*} [NormedAddCommGroup E] (α ν : ℝ) (h : E) :
    cauchyKernel α ν h = (1 + ‖h‖ ^ 2 / α) ^ (-ν / 2) := by rfl

/-- Identification of `cauchyKernel α ν h` with `cauchyProfile α ν ‖h‖`. -/
@[simp, grind =]
theorem cauchyKernel_eq_profile {E : Type*} [NormedAddCommGroup E] (α ν : ℝ) (h : E) :
    cauchyKernel α ν h = cauchyProfile α ν ‖h‖ := by rfl

/-- Gamma mixing density `g_C(u; α, ν) = α^(ν/2) / Γ(ν/2) * u^(ν/2 - 1) * exp (-α * u)`. -/
def gCauchy (α ν u : ℝ) : ℝ :=
  α ^ (ν / 2) / Real.Gamma (ν / 2) * u ^ (ν / 2 - 1) * Real.exp (-α * u)

/-- Unfolding lemma for `gCauchy`. -/
theorem gCauchy_def (α ν u : ℝ) :
    gCauchy α ν u = α ^ (ν / 2) / Real.Gamma (ν / 2) * u ^ (ν / 2 - 1) * Real.exp (-α * u) := by
  rfl

/-- Nonnegativity of `gCauchy α ν u` for `0 ≤ α, 0 ≤ ν, 0 ≤ u`. -/
theorem gCauchy_nonneg {α ν u : ℝ} (hα : 0 ≤ α) (hν : 0 ≤ ν) (hu : 0 ≤ u) :
    0 ≤ gCauchy α ν u := by
  rw [gCauchy_def]
  have hγ := Real.Gamma_nonneg_of_nonneg (div_nonneg hν zero_le_two)
  exact mul_nonneg (mul_nonneg (div_nonneg (Real.rpow_nonneg hα _) hγ) (Real.rpow_nonneg hu _))
    (Real.exp_pos _).le

/-- Integrability of `gCauchy α ν` on `(0, ∞)` for `0 < α, 0 < ν`. -/
theorem integrableOn_gCauchy_Ioi {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) :
    IntegrableOn (gCauchy α ν) (Ioi 0) := by
  have hint := Real.integrableOn_exp_neg_mul_gamma_kernel_Ioi
    (ν := ν / 2) (α := α) (c := 0) (half_pos hν) (by linarith) le_rfl
  refine hint.congr_fun (fun u _ ↦ ?_) measurableSet_Ioi
  simp [gCauchy_def, mul_assoc]

/-- Gaussian scale-mixture representation of `cauchyProfile`:
`φ_C(r; α, ν) = gaussianMixtureProfile (gCauchy α ν) r`. -/
theorem cauchyProfile_eq_gaussianMixtureProfile {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) (r : ℝ) :
    cauchyProfile α ν r = gaussianMixtureProfile (gCauchy α ν) r := by
  rw [cauchyProfile_def, show -ν / 2 = -(ν / 2) by ring,
    ← Real.integral_Ioi_zero_exp_neg_mul_sq_gamma_kernel (half_pos hν) hα r,
    gaussianMixtureProfile_def]
  exact setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by rw [gCauchy_def]

/-- `gCauchy α ν` is a probability density on `(0, ∞)`. -/
theorem integral_gCauchy_Ioi_eq_one {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) :
    ∫ u in Ioi (0 : ℝ), gCauchy α ν u = 1 := by
  have h0 := cauchyProfile_eq_gaussianMixtureProfile hα hν 0
  rw [cauchyProfile_zero, gaussianMixtureProfile_def] at h0
  simpa using h0.symm

/-- Gaussian scale-mixture representation of `cauchyKernel`. -/
theorem cauchyKernel_eq_gaussianMixtureKernel {E : Type*} [NormedAddCommGroup E]
    {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) (h : E) :
    cauchyKernel α ν h = gaussianMixtureKernel (gCauchy α ν) h := by
  rw [cauchyKernel_eq_profile, gaussianMixtureKernel_eq_profile,
    cauchyProfile_eq_gaussianMixtureProfile hα hν]

/-- Continuity of `cauchyKernel α ν` on any normed group `E` for `0 < α`. -/
theorem continuous_cauchyKernel {E : Type*} [NormedAddCommGroup E] {α : ℝ} (hα : 0 < α) (ν : ℝ) :
    Continuous (cauchyKernel α ν : E → ℝ) := by
  have hpos : ∀ h : E, 1 + ‖h‖ ^ 2 / α ≠ 0 := fun h ↦ by positivity
  exact ((continuous_const.add ((continuous_norm.pow 2).div_const α)).rpow_const
    (fun h ↦ Or.inl (hpos h)))

/-- Positive definiteness of `cauchyKernel α ν` on any real inner-product space `E`. -/
theorem isPositiveDefiniteSub_cauchyKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) :
    TauCeti.IsPositiveDefiniteSub (fun h : E ↦ (cauchyKernel α ν h : ℂ)) := by
  simp_rw [cauchyKernel_eq_gaussianMixtureKernel hα hν]
  exact isPositiveDefiniteSub_gaussianMixtureKernel
    (fun u hu ↦ gCauchy_nonneg hα.le hν.le (le_of_lt hu)) (integrableOn_gCauchy_Ioi hα hν)

/-- Covariance-kernel validity of `cauchyKernel α ν` on any real inner-product space `E`. -/
theorem isCovarianceKernel_cauchyKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) :
    IsCovarianceKernel (fun x y : E ↦ cauchyKernel α ν (x - y)) :=
  isCovarianceKernel_radial_of_isPositiveDefiniteSub (by
    simpa [cauchyKernel_eq_profile] using isPositiveDefiniteSub_cauchyKernel (E := E) hα hν)

/-- Polynomial decay of `cauchyProfile`: `φ_C(h; α, ν) / h^(-ν) → α^(ν/2)` as `h → ∞`. -/
theorem tendsto_cauchyProfile_div_rpow {α ν : ℝ} (hα : 0 < α) :
    Tendsto (fun h : ℝ ↦ cauchyProfile α ν h / h ^ (-ν)) atTop (𝓝 (α ^ (ν / 2))) := by
  have hrew : (fun h : ℝ ↦ cauchyProfile α ν h / h ^ (-ν)) =ᶠ[atTop]
      fun h ↦ (h ^ (-2 : ℝ) + α⁻¹) ^ (-ν / 2) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
    rw [cauchyProfile_def]
    have h1 : 1 + h ^ 2 / α = h ^ 2 * (h ^ (-2 : ℝ) + α⁻¹) := by
      rw [Real.rpow_neg hh.le, Real.rpow_two]; field_simp [hh.ne', hα.ne']
    have h2 : (h ^ 2) ^ (-ν / 2) = h ^ (-ν) := by
      rw [← Real.rpow_natCast h 2, ← Real.rpow_mul hh.le]
      congr 1; push_cast; ring
    rw [h1, Real.mul_rpow (sq_nonneg h) (by positivity), h2, mul_div_cancel_left₀ _
      (Real.rpow_pos_of_pos hh _).ne']
  rw [tendsto_congr' hrew]
  have hlim : Tendsto (fun h : ℝ ↦ h ^ (-2 : ℝ) + α⁻¹) atTop (𝓝 (0 + α⁻¹)) :=
    (tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 2)).add tendsto_const_nhds
  have hpow := (Real.continuousAt_rpow_const (0 + α⁻¹) (-ν / 2)
    (Or.inl (by positivity))).tendsto.comp hlim
  have heq : (0 + α⁻¹) ^ (-ν / 2) = α ^ (ν / 2) := by
    rw [zero_add, Real.inv_rpow hα.le, neg_div, Real.rpow_neg hα.le, inv_inv]
  exact heq ▸ hpow

/-- Radial Generalized Cauchy profile `φ_GC(r; α, ν, δ) = (1 + |r|^δ / α)^(-ν / δ)`. -/
def genCauchyProfile (α ν δ r : ℝ) : ℝ :=
  (1 + |r| ^ δ / α) ^ (-ν / δ)

/-- Unfolding lemma for `genCauchyProfile`. -/
theorem genCauchyProfile_def (α ν δ r : ℝ) :
    genCauchyProfile α ν δ r = (1 + |r| ^ δ / α) ^ (-ν / δ) := by rfl

/-- Symmetry of `genCauchyProfile`. -/
@[simp, grind =]
theorem genCauchyProfile_neg (α ν δ r : ℝ) :
    genCauchyProfile α ν δ (-r) = genCauchyProfile α ν δ r := by
  simp [genCauchyProfile_def]

/-- Value at the origin `genCauchyProfile α ν δ 0 = 1` for `δ ≠ 0`. -/
@[simp, grind =]
theorem genCauchyProfile_zero (α ν : ℝ) {δ : ℝ} (hδ : δ ≠ 0) :
    genCauchyProfile α ν δ 0 = 1 := by
  simp [genCauchyProfile_def, abs_zero, Real.zero_rpow hδ]

/-- Reduction of `genCauchyProfile` at `δ = 2` to `cauchyProfile`. -/
theorem genCauchyProfile_eq_cauchyProfile_of_eq_two (α ν r : ℝ) :
    genCauchyProfile α ν 2 r = cauchyProfile α ν r := by
  simp [genCauchyProfile_def, cauchyProfile_def, sq_abs]

/-- Isotropic Generalized Cauchy covariance kernel on a real normed group `E`. -/
def genCauchyKernel {E : Type*} [NormedAddCommGroup E] (α ν δ : ℝ) (h : E) : ℝ :=
  genCauchyProfile α ν δ ‖h‖

/-- Unfolding lemma for `genCauchyKernel`. -/
theorem genCauchyKernel_def {E : Type*} [NormedAddCommGroup E] (α ν δ : ℝ) (h : E) :
    genCauchyKernel α ν δ h = (1 + ‖h‖ ^ δ / α) ^ (-ν / δ) := by
  rw [genCauchyKernel, genCauchyProfile_def, abs_norm]

/-- Identification of `genCauchyKernel α ν δ h` with `genCauchyProfile α ν δ ‖h‖`. -/
@[simp, grind =]
theorem genCauchyKernel_eq_profile {E : Type*} [NormedAddCommGroup E] (α ν δ : ℝ) (h : E) :
    genCauchyKernel α ν δ h = genCauchyProfile α ν δ ‖h‖ := by rfl

/-- Continuity of `genCauchyKernel α ν δ` on any normed group `E` for `0 < α, 0 < δ`. -/
theorem continuous_genCauchyKernel {E : Type*} [NormedAddCommGroup E] {α : ℝ} (hα : 0 < α)
    (ν : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Continuous (genCauchyKernel α ν δ : E → ℝ) := by
  have h1 : Continuous (fun h : E ↦ 1 + ‖h‖ ^ δ / α) :=
    continuous_const.add ((continuous_norm.rpow_const (fun _ ↦ Or.inr hδ.le)).div_const α)
  have h2 : Continuous (fun h : E ↦ (1 + ‖h‖ ^ δ / α) ^ (-ν / δ)) :=
    h1.rpow_const fun h ↦ Or.inl (by positivity : 1 + ‖h‖ ^ δ / α ≠ 0)
  simpa only [funext (genCauchyKernel_def α ν δ)] using h2

/-- Positive definiteness of `genCauchyKernel α ν δ` on any real inner-product space `E` for
`0 < α, 0 < ν, 0 < δ ≤ 2` (by Bernstein subordination `t ↦ t ^ (δ / 2)` and Schoenberg). -/
theorem isPositiveDefiniteSub_genCauchyKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {α ν δ : ℝ} (hα : 0 < α) (hν : 0 < ν) (hδ₀ : 0 < δ)
    (hδ₂ : δ ≤ 2) :
    TauCeti.IsPositiveDefiniteSub (fun h : E ↦ (genCauchyKernel α ν δ h : ℂ)) := by
  set s : ℝ := ν / δ
  have hs : 0 ≤ s := div_nonneg hν.le hδ₀.le
  have hcm_add : TauCeti.IsCompletelyMonotone (fun t : ℝ ↦ (t + α) ^ (-s)) :=
    (TauCeti.isCompletelyMonotoneOnIoi_rpow_neg hs).isCompletelyMonotone_comp_add_const hα
  have hcm_base : TauCeti.IsContinuousCompletelyMonotoneOnIoi (fun t : ℝ ↦ (1 + t / α) ^ (-s)) := by
    refine (TauCeti.IsContinuousCompletelyMonotoneOnIoi.of_isCompletelyMonotone
      (hcm_add.smul (Real.rpow_pos_of_pos hα s).le)).congr fun t ht ↦ ?_
    have h1 : 1 + t / α = α⁻¹ * (t + α) := by field_simp [hα.ne']; ring
    have hta : 0 < t + α := by linarith [mem_Ici.mp ht]
    rw [h1, Real.mul_rpow (inv_nonneg.mpr hα.le) hta.le, Real.inv_rpow hα.le,
      Real.rpow_neg hα.le, Pi.smul_apply, smul_eq_mul, inv_inv]
  have hcm_comp : TauCeti.IsContinuousCompletelyMonotoneOnIoi
      (fun t : ℝ ↦ (1 + t ^ (δ / 2) / α) ^ (-ν / δ)) := by
    have hcomp := hcm_base.comp_isBernsteinFunction
      (TauCeti.isBernsteinFunction_rpow (s := δ / 2) (by linarith) (by linarith))
    simpa [Function.comp_def, s, neg_div] using hcomp
  have hpd := hcm_comp.isPositiveDefiniteSub_norm_sq (V := E)
  convert hpd using 2 with h
  have hrpow : ‖h‖ ^ δ = (‖h‖ ^ 2) ^ (δ / 2) := by
    rw [← Real.rpow_natCast ‖h‖ 2, ← Real.rpow_mul (norm_nonneg h)]
    congr 1; push_cast; ring
  rw [genCauchyKernel_def, hrpow]

/-- Covariance-kernel validity of `genCauchyKernel α ν δ` for `0 < α, 0 < ν, 0 < δ ≤ 2`. -/
theorem isCovarianceKernel_genCauchyKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {α ν δ : ℝ} (hα : 0 < α) (hν : 0 < ν) (hδ₀ : 0 < δ)
    (hδ₂ : δ ≤ 2) :
    IsCovarianceKernel (fun x y : E ↦ genCauchyKernel α ν δ (x - y)) :=
  isCovarianceKernel_radial_of_isPositiveDefiniteSub (by
    simpa [genCauchyKernel_eq_profile] using
      isPositiveDefiniteSub_genCauchyKernel (E := E) hα hν hδ₀ hδ₂)

/-- Polynomial decay of `genCauchyProfile`: `φ_GC(h; α, ν, δ) / h^(-ν) → α^(ν/δ)` as `h → ∞`. -/
theorem tendsto_genCauchyProfile_div_rpow {α ν δ : ℝ} (hα : 0 < α) (hδ : 0 < δ) :
    Tendsto (fun h : ℝ ↦ genCauchyProfile α ν δ h / h ^ (-ν)) atTop (𝓝 (α ^ (ν / δ))) := by
  have hrew : (fun h : ℝ ↦ genCauchyProfile α ν δ h / h ^ (-ν)) =ᶠ[atTop]
      fun h ↦ (h ^ (-δ) + α⁻¹) ^ (-ν / δ) := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with h hh
    rw [genCauchyProfile_def, abs_of_pos hh]
    have h1 : 1 + h ^ δ / α = h ^ δ * (h ^ (-δ) + α⁻¹) := by
      rw [Real.rpow_neg hh.le, mul_add, mul_inv_cancel₀ (Real.rpow_pos_of_pos hh δ).ne',
        div_eq_mul_inv]
    have h2 : (h ^ δ) ^ (-ν / δ) = h ^ (-ν) := by
      rw [← Real.rpow_mul hh.le, mul_div_cancel₀ (-ν) hδ.ne']
    rw [h1, Real.mul_rpow (Real.rpow_nonneg hh.le δ) (by positivity), h2,
      mul_div_cancel_left₀ _ (Real.rpow_pos_of_pos hh _).ne']
  rw [tendsto_congr' hrew]
  have hlim : Tendsto (fun h : ℝ ↦ h ^ (-δ) + α⁻¹) atTop (𝓝 (0 + α⁻¹)) :=
    (tendsto_rpow_neg_atTop hδ).add tendsto_const_nhds
  have hpow := (Real.continuousAt_rpow_const (0 + α⁻¹) (-ν / δ)
    (Or.inl (by positivity))).tendsto.comp hlim
  have heq : (0 + α⁻¹) ^ (-ν / δ) = α ^ (ν / δ) := by
    rw [zero_add, Real.inv_rpow hα.le, neg_div, Real.rpow_neg hα.le, inv_inv]
  exact heq ▸ hpow

/-- At `δ = 2`, `genCauchyProfile α ν 2` is globally `C^n` on `ℝ` for every `n : WithTop ℕ∞`. -/
theorem contDiff_genCauchyProfile_of_eq_two {α : ℝ} (hα : 0 < α) (ν : ℝ) (n : WithTop ℕ∞) :
    ContDiff ℝ n (genCauchyProfile α ν 2) := by
  have heq : genCauchyProfile α ν 2 = fun r : ℝ ↦ (1 + r ^ 2 / α) ^ (-ν / 2) :=
    funext (genCauchyProfile_eq_cauchyProfile_of_eq_two α ν)
  rw [heq]
  have hpos : ∀ r : ℝ, 0 < 1 + r ^ 2 / α := fun r ↦ by positivity
  exact (contDiff_const.add ((contDiff_id.pow 2).div_const α)).rpow_const_of_ne
    (fun r ↦ (hpos r).ne')

/-- At `δ = 2`, any stationary square-integrable field with Generalized Cauchy covariance is
`κ`-times mean-square differentiable for every `κ : ℕ`. -/
theorem isMeanSquareDifferentiable_genCauchy_of_eq_two {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] {Z : E → Ω → ℝ} (hZ : ∀ x, MemLp (Z x) 2 P) {m : ℝ}
    (hm : ∀ x, ∫ ω, Z x ω ∂P = m) {α ν : ℝ} (hα : 0 < α)
    (hcov : ∀ x y, cov[Z x, Z y; P] = genCauchyKernel α ν 2 (x - y)) (κ : ℕ) :
    IsMeanSquareDifferentiable P Z κ := by
  rw [isMeanSquareDifferentiable_iff_radial_covariance hZ hm hcov
    (genCauchyKernel_eq_profile α ν 2) (genCauchyProfile_neg α ν 2)]
  exact (contDiff_genCauchyProfile_of_eq_two hα ν (2 * κ)).contDiffAt.iteratedDifferentiableAt

private lemma genCauchyProfile_sub_one_le {α ν δ r : ℝ} (hα : 0 < α) (hν : 0 < ν) (hδ : 0 < δ)
    (hr0 : 0 ≤ r) (hr1 : r ^ δ ≤ α) :
    genCauchyProfile α ν δ r - 1 ≤
      -((ν / δ) * (2 : ℝ) ^ (-ν / δ - 1) / α) * r ^ δ := by
  rw [genCauchyProfile_def, abs_of_nonneg hr0]
  set x : ℝ := r ^ δ / α
  have hx0 : 0 ≤ x := div_nonneg (Real.rpow_nonneg hr0 δ) hα.le
  have hx1 : x ≤ 1 := (div_le_one hα).mpr hr1
  have hderiv : ∀ t ∈ Icc (0 : ℝ) x,
      HasDerivAt (fun y : ℝ ↦ (1 + y) ^ (-ν / δ)) ((-ν / δ) * (1 + t) ^ (-ν / δ - 1)) t := by
    intro t ht
    have ht1 : 0 < 1 + t := by linarith [ht.1]
    exact ((hasDerivAt_id t).const_add 1).rpow_const (Or.inl ht1.ne') |>.congr_deriv
      (by dsimp; ring)
  rcases hx0.eq_or_lt with hx0' | hx0'
  · have hr_zero : r ^ δ = 0 := by
      have : r ^ δ / α = 0 := hx0'.symm
      exact (div_eq_zero_iff.mp this).resolve_right hα.ne'
    simp [x, hx0'.symm, hr_zero]
  · obtain ⟨c, hc, hmv⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ (1 + y) ^ (-ν / δ))
      (fun t ↦ (-ν / δ) * (1 + t) ^ (-ν / δ - 1)) hx0'
      (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
      (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
    have hc1 : 1 + c ≤ 2 := by linarith [hc.2, hx1]
    have hc0 : 0 < 1 + c := by linarith [hc.1]
    have hpow_le : (2 : ℝ) ^ (-ν / δ - 1) ≤ (1 + c) ^ (-ν / δ - 1) := by
      rw [show (-ν / δ - 1 : ℝ) = -(ν / δ + 1) by ring, Real.rpow_neg hc0.le,
        Real.rpow_neg zero_le_two]
      exact inv_anti₀ (Real.rpow_pos_of_pos hc0 _)
        (Real.rpow_le_rpow hc0.le hc1 (by positivity))
    have hneg_le : (-ν / δ) * (1 + c) ^ (-ν / δ - 1) ≤ -(ν / δ) * (2 : ℝ) ^ (-ν / δ - 1) := by
      rw [neg_div] at hpow_le ⊢
      exact mul_le_mul_of_nonpos_left hpow_le (neg_nonpos.mpr (div_pos hν hδ).le)
    have hslope : ((1 + x) ^ (-ν / δ) - 1) / x ≤ -(ν / δ) * (2 : ℝ) ^ (-ν / δ - 1) := by
      simpa using hmv.symm.trans_le hneg_le
    calc (1 + x) ^ (-ν / δ) - 1 = (((1 + x) ^ (-ν / δ) - 1) / x) * x := by
          field_simp [hx0'.ne']
      _ ≤ (-(ν / δ) * (2 : ℝ) ^ (-ν / δ - 1)) * x := mul_le_mul_of_nonneg_right hslope hx0'.le
      _ = -((ν / δ) * (2 : ℝ) ^ (-ν / δ - 1) / α) * r ^ δ := by dsimp [x]; ring

/-- For `0 < δ < 2`, `genCauchyProfile α ν δ` is never twice differentiable at `0`. -/
theorem not_iteratedDifferentiableAt_two_genCauchyProfile_zero_of_lt_two {α ν δ : ℝ}
    (hα : 0 < α) (hν : 0 < ν) (hδ₀ : 0 < δ) (hδ₂ : δ < 2) :
    ¬ IteratedDifferentiableAt ℝ 2 (genCauchyProfile α ν δ) 0 := by
  intro h2
  have h1 : DifferentiableAt ℝ (genCauchyProfile α ν δ) 0 := h2.differentiableAt (by omega)
  have hd0 : deriv (genCauchyProfile α ν δ) 0 = 0 := by
    have hA : HasDerivAt (genCauchyProfile α ν δ) (deriv (genCauchyProfile α ν δ) 0) 0 :=
      h1.hasDerivAt
    have hB : HasDerivAt (fun r ↦ genCauchyProfile α ν δ (-r))
        (-deriv (genCauchyProfile α ν δ) 0) 0 := by
      have h0 := hA.comp_of_eq (0 : ℝ) (hasDerivAt_id (0 : ℝ)).neg neg_zero.symm
      simpa only [Function.comp_def, Pi.neg_apply, id_eq, smul_eq_mul, mul_neg, mul_one,
        neg_mul, one_mul] using h0
    rw [show (fun r ↦ genCauchyProfile α ν δ (-r)) = genCauchyProfile α ν δ from
      funext (genCauchyProfile_neg α ν δ)] at hB
    linarith [hA.unique hB]
  have htay : (fun r : ℝ ↦ genCauchyProfile α ν δ r - (1 + deriv (genCauchyProfile α ν δ) 0 * r +
      (iteratedDeriv 2 (genCauchyProfile α ν δ) 0 / 2) * r ^ 2)) =o[𝓝 0] (fun r : ℝ ↦ r ^ 2) := by
    have h2' := iteratedDifferentiableAt_succ_succ.mp h2
    have hderiv_diff : DifferentiableAt ℝ (deriv (genCauchyProfile α ν δ)) 0 :=
      iteratedDifferentiableAt_one.mp h2'.2
    have hnhds := h2'.1
    set c₂ : ℝ := deriv (deriv (genCauchyProfile α ν δ)) 0 / 2
    let R : ℝ → ℝ := fun r ↦ genCauchyProfile α ν δ r - (1 + 0 * r + c₂ * r ^ 2)
    have hR0 : R 0 = 0 := by dsimp [R]; simp [genCauchyProfile_zero α ν hδ₀.ne']
    have ho : R =o[𝓝 0] (fun r : ℝ ↦ r ^ 2) := by
      obtain ⟨r₀, hr₀, hr₀_diff⟩ := Metric.eventually_nhds_iff.mp hnhds
      have hderivR : ∀ r ∈ Metric.ball (0 : ℝ) r₀,
          HasDerivWithinAt R (deriv (genCauchyProfile α ν δ) r - 2 * c₂ * r)
            (Metric.ball (0 : ℝ) r₀) r := fun r hr ↦ by
        have hpoly : HasDerivAt (fun t : ℝ ↦ 1 + 0 * t + c₂ * t ^ 2) (2 * c₂ * r) r :=
          ((hasDerivAt_const r 1).add ((hasDerivAt_id r).const_mul 0)).add
            (((hasDerivAt_id r).pow 2).const_mul c₂) |>.congr_deriv (by dsimp; ring)
        exact ((hr₀_diff hr).hasDerivAt.sub hpoly).hasDerivWithinAt
      have ho1 : (fun r : ℝ ↦ deriv (genCauchyProfile α ν δ) r - 2 * c₂ * r) =o[𝓝 0]
          (fun r : ℝ ↦ r ^ 1) := by
        have hlo := hderiv_diff.hasDerivAt.isLittleO
        simp only [hd0, sub_zero, smul_eq_mul] at hlo
        refine hlo.congr' (Eventually.of_forall fun r ↦ ?_) (Eventually.of_forall fun r ↦ ?_)
        · dsimp [c₂]; ring
        · simp [pow_one]
      have hnb : 𝓝[Metric.ball (0 : ℝ) r₀] 0 = 𝓝 0 :=
        nhdsWithin_eq_nhds.mpr (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hr₀))
      have hmvt := (convex_ball 0 r₀).isLittleO_pow_succ_real (Metric.mem_ball_self hr₀)
        hderivR (by rw [hnb]; simpa only [sub_zero] using ho1)
      have hpow2 : (fun x : ℝ ↦ (x - 0) ^ (1 + 1)) = fun x ↦ x ^ 2 :=
        funext fun x ↦ by rw [sub_zero]
      rw [hnb, show (fun x : ℝ ↦ R x - R 0) = R from funext fun x ↦ by rw [hR0, sub_zero],
        hpow2] at hmvt
      exact hmvt
    simpa [R, hd0, c₂, iteratedDeriv_succ', iteratedDeriv_one] using ho
  have hbounded : ∃ M : ℝ, ∀ᶠ r : ℝ in 𝓝[>] 0,
      |(genCauchyProfile α ν δ r - 1) / r ^ 2| ≤ M := by
    set C₂ : ℝ := |iteratedDeriv 2 (genCauchyProfile α ν δ) 0 / 2| + 1
    refine ⟨C₂, ?_⟩
    have hb := htay.bound one_pos
    filter_upwards [hb.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin]
      with r hr (hrpos : 0 < r)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hd0, zero_mul, add_zero, one_mul] at hr
    have htri : |genCauchyProfile α ν δ r - 1| ≤
        |genCauchyProfile α ν δ r - (1 + iteratedDeriv 2 (genCauchyProfile α ν δ) 0 / 2 * r ^ 2)| +
          |iteratedDeriv 2 (genCauchyProfile α ν δ) 0 / 2 * r ^ 2| := by
      calc |genCauchyProfile α ν δ r - 1|
          = |(genCauchyProfile α ν δ r - (1 + iteratedDeriv 2 (genCauchyProfile α ν δ) 0 / 2 *
              r ^ 2)) + (iteratedDeriv 2 (genCauchyProfile α ν δ) 0 / 2 * r ^ 2)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have hle : |genCauchyProfile α ν δ r - 1| ≤ C₂ * |r ^ 2| := by
      rw [abs_mul] at htri; dsimp [C₂]; linarith
    rw [abs_div, abs_of_pos (sq_pos_of_pos hrpos)]
    rw [abs_of_pos (sq_pos_of_pos hrpos)] at hle
    exact (div_le_iff₀ (sq_pos_of_pos hrpos)).mpr hle
  obtain ⟨M, hM⟩ := hbounded
  set K : ℝ := (ν / δ) * (2 : ℝ) ^ (-ν / δ - 1) / α
  have hK : 0 < K := by positivity
  have hev_r : ∀ᶠ r : ℝ in 𝓝[>] 0, r ^ δ ≤ α := by
    have hc : ContinuousWithinAt (fun r : ℝ ↦ r ^ δ) (Ioi 0) 0 :=
      (Real.continuousAt_rpow_const 0 δ (Or.inr hδ₀.le)).continuousWithinAt
    have ht := hc.tendsto.eventually
      (Iic_mem_nhds (by simpa [Real.zero_rpow hδ₀.ne'] using hα))
    exact ht
  have hev_small : ∀ᶠ r : ℝ in 𝓝[>] 0, r ^ δ ≤ α ∧ |(genCauchyProfile α ν δ r - 1) / r ^ 2| ≤ M :=
    hev_r.and hM
  have hev_bound : ∀ᶠ r : ℝ in 𝓝[>] 0, K * r ^ (δ - 2) ≤ M := by
    filter_upwards [hev_small, self_mem_nhdsWithin] with r ⟨hrα, hrM⟩ (hrpos : 0 < r)
    have hlow := genCauchyProfile_sub_one_le hα hν hδ₀ hrpos.le hrα
    have hdiv_le : K * r ^ (δ - 2) ≤ -(genCauchyProfile α ν δ r - 1) / r ^ 2 := by
      have hr2 : r ^ δ / r ^ 2 = r ^ (δ - 2) := by
        rw [← Real.rpow_natCast r 2, ← Real.rpow_sub hrpos]
        rfl
      calc K * r ^ (δ - 2) = K * r ^ δ / r ^ 2 := by rw [← hr2]; ring
        _ ≤ (-(genCauchyProfile α ν δ r - 1)) / r ^ 2 :=
            div_le_div_of_nonneg_right (by linarith) (sq_nonneg r)
    exact hdiv_le.trans (by rw [neg_div]; exact (neg_le_abs _).trans hrM)
  have htop : Tendsto (fun r : ℝ ↦ K * r ^ (δ - 2)) (𝓝[>] 0) atTop := by
    have hpow : Tendsto (fun r : ℝ ↦ r ^ (δ - 2)) (𝓝[>] 0) atTop := by
      have hinv : Tendsto (fun r : ℝ ↦ r⁻¹ ^ (2 - δ)) (𝓝[>] 0) atTop :=
        (tendsto_rpow_atTop (by linarith : 0 < 2 - δ)).comp tendsto_inv_nhdsGT_zero
      refine hinv.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r (hrpos : 0 < r)
      rw [Real.inv_rpow hrpos.le, ← Real.rpow_neg hrpos.le]; congr 1; ring
    exact hpow.const_mul_atTop hK
  obtain ⟨r, hr⟩ := (hev_bound.and (htop.eventually (eventually_gt_atTop M))).exists
  linarith [hr.1, hr.2]

/-- For `0 < δ < 2`, no nontrivial stationary field with Generalized Cauchy covariance is
`κ`-times mean-square differentiable for any `κ ≥ 1`. -/
theorem not_isMeanSquareDifferentiable_genCauchy_of_lt_two {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] {Z : E → Ω → ℝ} (hZ : ∀ x, MemLp (Z x) 2 P) {m : ℝ}
    (hm : ∀ x, ∫ ω, Z x ω ∂P = m) {α ν δ : ℝ} (hα : 0 < α) (hν : 0 < ν) (hδ₀ : 0 < δ)
    (hδ₂ : δ < 2) (hcov : ∀ x y, cov[Z x, Z y; P] = genCauchyKernel α ν δ (x - y))
    {κ : ℕ} (hκ : 1 ≤ κ) : ¬ IsMeanSquareDifferentiable P Z κ := by
  intro hmsd
  have h1 := hmsd.of_le hκ
  rw [isMeanSquareDifferentiable_iff_radial_covariance hZ hm hcov
    (genCauchyKernel_eq_profile α ν δ) (genCauchyProfile_neg α ν δ), mul_one] at h1
  exact not_iteratedDifferentiableAt_two_genCauchyProfile_zero_of_lt_two hα hν hδ₀ hδ₂ h1

end CauchyFamilies

/-! ### 4. General Kernel Mixtures -/

section KernelMixtures

/-- General positive-definite kernel mixture `φ(h) = ∫ u in Ioi 0, ϕ h u * g u`. -/
def kernelMixture {E : Type*} (ϕ : E → ℝ → ℝ) (g : ℝ → ℝ) (h : E) : ℝ :=
  ∫ u in Ioi (0 : ℝ), ϕ h u * g u

/-- Unfolding lemma for `kernelMixture`. -/
theorem kernelMixture_def {E : Type*} (ϕ : E → ℝ → ℝ) (g : ℝ → ℝ) (h : E) :
    kernelMixture ϕ g h = ∫ u in Ioi (0 : ℝ), ϕ h u * g u := by rfl

/-- Continuity of `kernelMixture ϕ g` on `E` when `ϕ · u` is continuous, bounded by `B : ℝ → ℝ`
with `B` integrable on `Ioi 0`, and `ϕ x · * g` is measurable on `Ioi 0`. -/
theorem continuous_kernelMixture {E : Type*} [TopologicalSpace E] [FirstCountableTopology E]
    {ϕ : E → ℝ → ℝ} {g : ℝ → ℝ} {B : ℝ → ℝ}
    (hm : ∀ x : E, AEStronglyMeasurable (fun u : ℝ ↦ ϕ x u * g u) (volume.restrict (Ioi 0)))
    (hB_int : IntegrableOn B (Ioi 0))
    (hbound : ∀ x : E, ∀ᵐ u ∂(volume.restrict (Ioi 0)), ‖ϕ x u * g u‖ ≤ B u)
    (hcont : ∀ᵐ u ∂(volume.restrict (Ioi 0)), Continuous (fun x : E ↦ ϕ x u * g u)) :
    Continuous (kernelMixture ϕ g) :=
  continuous_of_dominated hm hbound hB_int hcont

/-- Positive definiteness (`TauCeti.IsPositiveDefiniteSub`) of `kernelMixture ϕ g` on an additive
group `E` when `g ≥ 0` on `Ioi 0`, each `ϕ · u` is positive definite on `E`, and `ϕ h · * g` is
integrable on `Ioi 0` for each `h : E`. -/
theorem isPositiveDefiniteSub_kernelMixture {E : Type*} [AddCommGroup E]
    {ϕ : E → ℝ → ℝ} {g : ℝ → ℝ}
    (hg_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u)
    (hpd : ∀ u ∈ Ioi (0 : ℝ), TauCeti.IsPositiveDefiniteSub (fun h : E ↦ (ϕ h u : ℂ)))
    (hint : ∀ h : E, IntegrableOn (fun u : ℝ ↦ ϕ h u * g u) (Ioi 0)) :
    TauCeti.IsPositiveDefiniteSub (fun h : E ↦ (kernelMixture ϕ g h : ℂ)) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg]
  intro n c v
  have hsum_re : (∑ i : Fin n, ∑ j : Fin n,
      c i * conj (c j) * (kernelMixture ϕ g (v i - v j) : ℂ)).re =
      ∫ u in Ioi (0 : ℝ), ∑ i : Fin n, ∑ j : Fin n,
        ((c i).re * (c j).re + (c i).im * (c j).im) * (ϕ (v i - v j) u * g u) := by
    have hterm : ∀ i j : Fin n, IntegrableOn
        (fun u : ℝ ↦ ((c i).re * (c j).re + (c i).im * (c j).im) * (ϕ (v i - v j) u * g u))
        (Ioi 0) := fun i j ↦ (hint (v i - v j)).const_mul _
    have houter : ∀ i : Fin n,
        (∑ j : Fin n, ((c i).re * (c j).re + (c i).im * (c j).im) *
          kernelMixture ϕ g (v i - v j)) =
        ∫ u in Ioi (0 : ℝ), ∑ j : Fin n,
          ((c i).re * (c j).re + (c i).im * (c j).im) * (ϕ (v i - v j) u * g u) := fun i ↦ by
      rw [MeasureTheory.integral_finsetSum Finset.univ (fun j _ ↦ hterm i j)]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [kernelMixture_def, ← integral_const_mul]
    rw [Complex.re_sum]
    simp_rw [Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero, mul_neg, sub_neg_eq_add, houter]
    exact (MeasureTheory.integral_finsetSum Finset.univ fun i _ ↦
      MeasureTheory.integrable_finsetSum Finset.univ fun j _ ↦ hterm i j).symm
  have hsum_im : (∑ i : Fin n, ∑ j : Fin n,
      c i * conj (c j) * (kernelMixture ϕ g (v i - v j) : ℂ)).im = 0 := by
    simp only [Complex.im_sum, Complex.mul_im, Complex.conj_re, Complex.conj_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add]
    have hsymm : ∀ u ∈ Ioi (0 : ℝ), ∀ i j : Fin n, ϕ (v i - v j) u = ϕ (v j - v i) u :=
      fun u hu i j ↦ by
      have hneg := (hpd u hu).map_neg (v i - v j)
      rw [neg_sub] at hneg
      simpa using congrArg Complex.re hneg.symm
    have hker_symm : ∀ i j : Fin n, kernelMixture ϕ g (v i - v j) = kernelMixture ϕ g (v j - v i) :=
      fun i j ↦ setIntegral_congr_fun measurableSet_Ioi fun u hu ↦ by rw [hsymm u hu i j]
    have hswap : (∑ i : Fin n, ∑ j : Fin n,
          ((c i).re * -(c j).im + (c i).im * (c j).re) * kernelMixture ϕ g (v i - v j)) =
        -(∑ i : Fin n, ∑ j : Fin n,
          ((c i).re * -(c j).im + (c i).im * (c j).re) * kernelMixture ϕ g (v i - v j)) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hker_symm j i]
      ring
    linarith
  have hpt : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ ∑ i : Fin n, ∑ j : Fin n,
      ((c i).re * (c j).re + (c i).im * (c j).im) * (ϕ (v i - v j) u * g u) := fun u hu ↦ by
    have hq := (Complex.nonneg_iff.mp
      ((TauCeti.isPositiveDefiniteSub_iff_forall_sum_nonneg.mp (hpd u hu)) n c v)).1
    have hre : (∑ i : Fin n, ∑ j : Fin n, c i * conj (c j) * (ϕ (v i - v j) u : ℂ)).re =
        ∑ i : Fin n, ∑ j : Fin n,
          ((c i).re * (c j).re + (c i).im * (c j).im) * ϕ (v i - v j) u := by
      simp only [Complex.re_sum, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, mul_neg, sub_neg_eq_add]
    have heq : ∑ i : Fin n, ∑ j : Fin n,
          ((c i).re * (c j).re + (c i).im * (c j).im) * (ϕ (v i - v j) u * g u) =
        (∑ i : Fin n, ∑ j : Fin n,
          ((c i).re * (c j).re + (c i).im * (c j).im) * ϕ (v i - v j) u) * g u := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [heq]
    exact mul_nonneg (hre ▸ hq) (hg_nn u hu)
  exact Complex.nonneg_iff.mpr ⟨hsum_re ▸ setIntegral_nonneg measurableSet_Ioi hpt, hsum_im.symm⟩

/-- Covariance-kernel validity of `kernelMixture ϕ g` on any normed additive group `E`. -/
theorem isCovarianceKernel_kernelMixture {E : Type*} [NormedAddCommGroup E]
    {ϕ : E → ℝ → ℝ} {g : ℝ → ℝ}
    (hg_nn : ∀ u ∈ Ioi (0 : ℝ), 0 ≤ g u)
    (hpd : ∀ u ∈ Ioi (0 : ℝ), TauCeti.IsPositiveDefiniteSub (fun h : E ↦ (ϕ h u : ℂ)))
    (hint : ∀ h : E, IntegrableOn (fun u : ℝ ↦ ϕ h u * g u) (Ioi 0)) :
    IsCovarianceKernel (fun x y : E ↦ kernelMixture ϕ g (x - y)) := by
  rw [isCovarianceKernel_iff]
  intro I
  have hpsd_sub : (Matrix.of fun i j : I ↦ (kernelMixture ϕ g (i.1 - j.1) : ℂ)).PosSemidef :=
    (isPositiveDefiniteSub_kernelMixture hg_nn hpd hint).posSemidef.submatrix (fun i : I ↦ i.1)
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · ext i j
    have hij := hpsd_sub.isHermitian.apply j i
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply, RCLike.star_def,
      Complex.conj_ofReal] at hij ⊢
    exact Complex.ofReal_injective hij.symm
  · have hnn := (Complex.nonneg_iff.mp
      (hpsd_sub.dotProduct_mulVec_nonneg (fun i : I ↦ (v i : ℂ)))).1
    have hre : (star (fun i : I ↦ (v i : ℂ)) ⬝ᵥ
        ((Matrix.of fun i j : I ↦ (kernelMixture ϕ g (i.1 - j.1) : ℂ)).mulVec
          (fun i : I ↦ (v i : ℂ)))).re =
        star v ⬝ᵥ ((Matrix.of fun i j : I ↦ kernelMixture ϕ g (i.1 - j.1)).mulVec v) := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, RCLike.star_def,
        Complex.conj_ofReal, star_trivial, ← Complex.ofReal_mul, ← Complex.ofReal_sum,
        Complex.ofReal_re]
    linarith

end KernelMixtures

end Papers.arxiv_2301_05602

end
