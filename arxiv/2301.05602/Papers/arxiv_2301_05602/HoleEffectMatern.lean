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

public import Papers.arxiv_2301_05602.Basic
public import Papers.arxiv_2301_05602.GeneralHybrid
public import Papers.arxiv_2301_05602.HoleEffectPosa

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic
import TauCeti.Analysis.Bochner.BochnerTheorem
import TauCeti.Analysis.Bochner.Fourier.Convention
import TauCeti.Analysis.Bochner.Fourier.Nonneg
import TauCeti.Analysis.Bochner.Gaussian.Basic

/-!
# Hybrid Hole-Effect–Matérn Covariance Class

This module formalizes Section 3.3 of Alegría, Ramírez, and Porcu (`arXiv:2301.05602`), covering
Equations `(\ref{closed_hm})`, `(\ref{h_p1})`, `(\ref{aa})`, `(\ref{lower_bound})`, Propositions
`\label{new_thm}` and `\label{botellazo3}`, the parsimonious variant, hole-effect negativity, and
disproofs with sharp repairs for Proposition `\label{new_thm}` and Equation `(\ref{lower_bound})`:

1. **Closed-form models and mixture representation**: `hybridHolePieceProfile`,
   `hybridHolePieceKernel`, `hybridHoleMaternProfile`, `hybridHoleMaternKernel`,
   `parsimoniousHMProfile`, `parsimoniousHMKernel`, scale-mixture identities, and continuity.
2. **Repaired Proposition `\label{new_thm}` and three-way disproof**: sufficiency of
   `1 ≤ η ∧ η ≤ τ ^ (2 / d)` on `ℝ^d` (`d ≥ 1`), sharp `iff` on the first piece alone
   (`isPositiveDefiniteSub_hybridHolePieceKernel_iff`), and counterexamples in `ℝ^1` at `η = 1`,
   `η = τ ^ 2 = 4`, and `η = 5 > τ ^ 2 = 4` (`ω₂ = 20000`).
3. **Mean-square differentiability**: sharp equivalence
   `IsMeanSquareDifferentiable P Z κ ↔ (κ : ℝ) < ν₂`.
4. **Repaired lower bound, Equation `(\ref{lower_bound})` disproof, asymptotics, and witnesses**:
   global lower bound with `1 / (4 * ξ₁ * α₁ ^ 2)`, concrete/universal disproofs of the literal
   bound with `α₁ / ξ₁`, limits (`ξ₁ → ∞`, `ξ₁ → 0+`, `η → 1+`), general and parsimonious
   hole-effect negativity, and canonical `gaussianProcessLaw` witnesses.

## Source correspondence & errata

* `ARP2022-updated.tex`, Section 3.3, lines 418–512.
* **Proposition `\label{new_thm}` (line 433)**: Claims `hybridHoleMaternKernel` is positive
  definite on `ℝ^d` iff `1 < η < τ ^ (2 / d)`. Sufficiency holds on `1 ≤ η ≤ τ ^ (2 / d)`, while
  necessity fails at both endpoints (`η = 1, 4`) and strictly outside (`d = 1, τ = 2, η = 5`,
  `ω₂ = 20000`).
* **Equation `(\ref{lower_bound})` (lines 479, 492)**: Writes `1 - γ(ν₁, α₁ / ξ₁) / Γ(ν₁)`
  instead of `1 - γ(ν₁, 1 / (4 * ξ₁ * α₁ ^ 2)) / Γ(ν₁)`; the literal inequality fails at
  `α₁ = 100, ν₁ = ν₂ = α₂ = ω₁ = ω₂ = ξ₁ = ξ₂ = 1, τ = 2, η = 2, h = 800`.
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory ProbabilityTheory Set
open scoped ComplexOrder FourierTransform InnerProductSpace NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2301_05602

/-! ### 1. Closed-Form Hybrid Hole-Effect–Matérn Definitions and Mixture Identities -/

section ClosedFormAndMixture

/-- First truncated hole-effect piece profile. -/
def hybridHolePieceProfile (α₁ ν₁ ξ₁ τ η r : ℝ) : ℝ :=
  τ * Real.regularizedGeneralizedGamma ν₁ (1 / (4 * ξ₁ * α₁ ^ 2)) (η * r ^ 2 / (4 * α₁ ^ 2)) -
    Real.regularizedGeneralizedGamma ν₁ (1 / (4 * ξ₁ * α₁ ^ 2)) (r ^ 2 / (4 * α₁ ^ 2))

/-- Unfolding lemma for `hybridHolePieceProfile`. -/
theorem hybridHolePieceProfile_def (α₁ ν₁ ξ₁ τ η r : ℝ) :
    hybridHolePieceProfile α₁ ν₁ ξ₁ τ η r = τ * Real.regularizedGeneralizedGamma ν₁
        (1 / (4 * ξ₁ * α₁ ^ 2)) (η * r ^ 2 / (4 * α₁ ^ 2)) -
      Real.regularizedGeneralizedGamma ν₁ (1 / (4 * ξ₁ * α₁ ^ 2)) (r ^ 2 / (4 * α₁ ^ 2)) := by
  rfl

/-- Evenness of `hybridHolePieceProfile`. -/
@[simp, grind =] theorem hybridHolePieceProfile_neg (α₁ ν₁ ξ₁ τ η r : ℝ) :
    hybridHolePieceProfile α₁ ν₁ ξ₁ τ η (-r) = hybridHolePieceProfile α₁ ν₁ ξ₁ τ η r := by
  simp [hybridHolePieceProfile_def]

/-- Value of `hybridHolePieceProfile` at the origin. -/
theorem hybridHolePieceProfile_zero (α₁ ν₁ ξ₁ τ η : ℝ) :
    hybridHolePieceProfile α₁ ν₁ ξ₁ τ η 0 =
      (τ - 1) * Real.regularizedUpperGamma ν₁ (1 / (4 * ξ₁ * α₁ ^ 2)) := by
  rw [hybridHolePieceProfile_def]; simp [Real.regularizedGeneralizedGamma_zero_right]; ring

/-- Radial first-piece hole-effect kernel on a real normed commutative group `E`. -/
def hybridHolePieceKernel {E : Type*} [NormedAddCommGroup E] (α₁ ν₁ ξ₁ τ η : ℝ) (h : E) : ℝ :=
  hybridHolePieceProfile α₁ ν₁ ξ₁ τ η ‖h‖

/-- Unfolding lemma for `hybridHolePieceKernel`. -/
theorem hybridHolePieceKernel_def {E : Type*} [NormedAddCommGroup E] (α₁ ν₁ ξ₁ τ η : ℝ)
    (h : E) : hybridHolePieceKernel α₁ ν₁ ξ₁ τ η h = τ * Real.regularizedGeneralizedGamma ν₁
        (1 / (4 * ξ₁ * α₁ ^ 2)) (η * ‖h‖ ^ 2 / (4 * α₁ ^ 2)) -
      Real.regularizedGeneralizedGamma ν₁ (1 / (4 * ξ₁ * α₁ ^ 2)) (‖h‖ ^ 2 / (4 * α₁ ^ 2)) := by
  rfl

/-- Identification of `hybridHolePieceKernel` with `hybridHolePieceProfile` at `‖h‖`. -/
@[simp, grind =] theorem hybridHolePieceKernel_eq_profile {E : Type*} [NormedAddCommGroup E]
    (α₁ ν₁ ξ₁ τ η : ℝ) (h : E) :
    hybridHolePieceKernel α₁ ν₁ ξ₁ τ η h = hybridHolePieceProfile α₁ ν₁ ξ₁ τ η ‖h‖ := by rfl

/-- Symmetry of `hybridHolePieceKernel`. -/
theorem hybridHolePieceKernel_neg {E : Type*} [NormedAddCommGroup E] (α₁ ν₁ ξ₁ τ η : ℝ)
    (h : E) :
    hybridHolePieceKernel α₁ ν₁ ξ₁ τ η (-h) = hybridHolePieceKernel α₁ ν₁ ξ₁ τ η h := by simp

/-- Radial Hybrid Hole-Effect–Matérn covariance profile. -/
def hybridHoleMaternProfile (α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η r : ℝ) : ℝ :=
  ω₁ * hybridHolePieceProfile α₁ ν₁ ξ₁ τ η r + ω₂ * (maternProfile α₂ ν₂ r -
    Real.regularizedGeneralizedGamma ν₂ (1 / (4 * ξ₂ * α₂ ^ 2)) (r ^ 2 / (4 * α₂ ^ 2)))

/-- Unfolding lemma for `hybridHoleMaternProfile`. -/
theorem hybridHoleMaternProfile_def (α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η r : ℝ) :
    hybridHoleMaternProfile α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η r =
      ω₁ * hybridHolePieceProfile α₁ ν₁ ξ₁ τ η r + ω₂ * (maternProfile α₂ ν₂ r -
        Real.regularizedGeneralizedGamma ν₂ (1 / (4 * ξ₂ * α₂ ^ 2)) (r ^ 2 / (4 * α₂ ^ 2))) := by
  rfl

/-- Evenness of `hybridHoleMaternProfile`. -/
@[simp, grind =] theorem hybridHoleMaternProfile_neg (α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η r : ℝ) :
    hybridHoleMaternProfile α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η (-r) =
      hybridHoleMaternProfile α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η r := by
  simp [hybridHoleMaternProfile_def]

/-- Value of `hybridHoleMaternProfile` at the origin. -/
theorem hybridHoleMaternProfile_zero (α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η : ℝ) :
    hybridHoleMaternProfile α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η 0 =
      ω₁ * ((τ - 1) * Real.regularizedUpperGamma ν₁ (1 / (4 * ξ₁ * α₁ ^ 2))) +
        ω₂ * (1 - Real.regularizedUpperGamma ν₂ (1 / (4 * ξ₂ * α₂ ^ 2))) := by
  rw [hybridHoleMaternProfile_def, hybridHolePieceProfile_zero, maternProfile_zero]
  simp [Real.regularizedGeneralizedGamma_zero_right]

/-- Isotropic Hybrid Hole-Effect–Matérn covariance kernel on `E`. -/
def hybridHoleMaternKernel {E : Type*} [NormedAddCommGroup E]
    (α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η : ℝ) (h : E) : ℝ :=
  hybridHoleMaternProfile α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η ‖h‖

/-- Unfolding lemma for `hybridHoleMaternKernel`. -/
theorem hybridHoleMaternKernel_def {E : Type*} [NormedAddCommGroup E]
    (α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η : ℝ) (h : E) :
    hybridHoleMaternKernel α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η h =
      ω₁ * hybridHolePieceProfile α₁ ν₁ ξ₁ τ η ‖h‖ + ω₂ * (maternProfile α₂ ν₂ ‖h‖ -
        Real.regularizedGeneralizedGamma ν₂ (1 / (4 * ξ₂ * α₂ ^ 2))
          (‖h‖ ^ 2 / (4 * α₂ ^ 2))) := by rfl

/-- Identification of `hybridHoleMaternKernel` with `hybridHoleMaternProfile` at `‖h‖`. -/
@[simp, grind =] theorem hybridHoleMaternKernel_eq_profile {E : Type*} [NormedAddCommGroup E]
    (α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η : ℝ) (h : E) :
    hybridHoleMaternKernel α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η h =
      hybridHoleMaternProfile α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η ‖h‖ := by rfl

/-- Symmetry of `hybridHoleMaternKernel`. -/
theorem hybridHoleMaternKernel_neg {E : Type*} [NormedAddCommGroup E]
    (α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η : ℝ) (h : E) :
    hybridHoleMaternKernel α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η (-h) =
      hybridHoleMaternKernel α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η h := by simp

/-- Radial parsimonious Hybrid Hole-Effect–Matérn covariance profile. -/
def parsimoniousHMProfile (α ν ω ξ τ η r : ℝ) : ℝ :=
  hybridHoleMaternProfile α ν α ν ω ω ξ ξ τ η r

/-- Unfolding lemma for `parsimoniousHMProfile`. -/
theorem parsimoniousHMProfile_def (α ν ω ξ τ η r : ℝ) :
    parsimoniousHMProfile α ν ω ξ τ η r =
      hybridHoleMaternProfile α ν α ν ω ω ξ ξ τ η r := by rfl

/-- Evenness of `parsimoniousHMProfile`. -/
@[simp, grind =] theorem parsimoniousHMProfile_neg (α ν ω ξ τ η r : ℝ) :
    parsimoniousHMProfile α ν ω ξ τ η (-r) = parsimoniousHMProfile α ν ω ξ τ η r := by
  simp [parsimoniousHMProfile_def]

/-- Isotropic parsimonious Hybrid Hole-Effect–Matérn covariance kernel on `E`. -/
def parsimoniousHMKernel {E : Type*} [NormedAddCommGroup E] (α ν ω ξ τ η : ℝ) (h : E) : ℝ :=
  parsimoniousHMProfile α ν ω ξ τ η ‖h‖

/-- Unfolding lemma for `parsimoniousHMKernel`. -/
theorem parsimoniousHMKernel_def {E : Type*} [NormedAddCommGroup E] (α ν ω ξ τ η : ℝ) (h : E) :
    parsimoniousHMKernel α ν ω ξ τ η h = hybridHoleMaternKernel α ν α ν ω ω ξ ξ τ η h := by rfl

/-- Identification of `parsimoniousHMKernel` with `parsimoniousHMProfile` at `‖h‖`. -/
@[simp, grind =] theorem parsimoniousHMKernel_eq_profile {E : Type*} [NormedAddCommGroup E]
    (α ν ω ξ τ η : ℝ) (h : E) :
    parsimoniousHMKernel α ν ω ξ τ η h = parsimoniousHMProfile α ν ω ξ τ η ‖h‖ := by rfl

private lemma integrableOn_exp_neg_mul_gMatern_Ioc {α : ℝ} (ν : ℝ) {ξ : ℝ} (hα : 0 < α)
    (hξ : 0 < ξ) (c : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-c * u) * gMatern α ν u) (Ioc 0 ξ) :=
  (Real.integrableOn_exp_neg_mul_invGamma_kernel_Ioc ν c (β := 1 / (4 * α ^ 2))
    (by positivity) hξ).congr_fun (fun u _ ↦ by rw [gMatern_eq_invGamma hα ν u]) measurableSet_Ioc

private lemma integrableOn_holeGaussian_mul_gMatern_Ioc {α : ℝ} (ν : ℝ) {ξ : ℝ} (hα : 0 < α)
    (hξ : 0 < ξ) (τ η r : ℝ) :
    IntegrableOn (fun u : ℝ ↦ holeGaussianProfile τ η u r * gMatern α ν u) (Ioc 0 ξ) :=
  IntegrableOn.congr_fun (((integrableOn_exp_neg_mul_gMatern_Ioc ν hα hξ (η * r ^ 2)).const_mul
    τ).sub (integrableOn_exp_neg_mul_gMatern_Ioc ν hα hξ (r ^ 2))) (fun u _ ↦ by
      simp only [Pi.sub_apply, holeGaussianProfile_eq]
      rw [show -u * η * r ^ 2 = -(η * r ^ 2) * u by ring,
        show -u * r ^ 2 = -(r ^ 2) * u by ring]; ring) measurableSet_Ioc

private lemma integral_Ioc_exp_neg_mul_gMatern {α ν ξ : ℝ} (hα : 0 < α) (hν : 0 < ν)
    (hξ : 0 < ξ) (c : ℝ) :
    ∫ u in Ioc 0 ξ, Real.exp (-c * u) * gMatern α ν u =
      Real.regularizedGeneralizedGamma ν (1 / (4 * ξ * α ^ 2)) (c / (4 * α ^ 2)) := by
  simp_rw [gMatern_eq_invGamma hα ν]
  rw [Real.integral_Ioc_exp_neg_mul_invGamma_kernel hν (by positivity : 0 < 1 / (4 * α ^ 2)) hξ c,
    show 1 / (4 * α ^ 2) / ξ = 1 / (4 * ξ * α ^ 2) by ring,
    show 1 / (4 * α ^ 2) * c = c / (4 * α ^ 2) by ring]

private lemma integrableOn_exp_neg_sq_mul_gMatern_Ioi {α ν ξ : ℝ} (hα : 0 < α) (hν : 0 < ν)
    (hξ : 0 ≤ ξ) (r : ℝ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-u * r ^ 2) * gMatern α ν u) (Ioi ξ) :=
  (Real.integrableOn_exp_neg_mul_invGamma_kernel_Ioi hν (β := 1 / (4 * α ^ 2)) (by positivity) hξ
    (sq_nonneg r)).congr_fun (fun u _ ↦ by
      rw [gMatern_eq_invGamma hα ν u, show -u * r ^ 2 = -(r ^ 2) * u by ring]) measurableSet_Ioi

private lemma integral_Ioi_exp_neg_sq_mul_gMatern {α ν ξ : ℝ} (hα : 0 < α) (hν : 0 < ν)
    (hξ : 0 < ξ) (r : ℝ) :
    ∫ u in Ioi ξ, Real.exp (-u * r ^ 2) * gMatern α ν u = maternProfile α ν r -
      Real.regularizedGeneralizedGamma ν (1 / (4 * ξ * α ^ 2)) (r ^ 2 / (4 * α ^ 2)) := by
  rw [show (fun u : ℝ ↦ Real.exp (-u * r ^ 2) * gMatern α ν u) = fun u ↦ Real.exp (-u * ‖r‖ ^ 2) *
      ((1 / (4 * α ^ 2)) ^ ν / Real.Gamma ν * u ^ (-ν - 1) * Real.exp (-(1 / (4 * α ^ 2)) / u))
      from funext fun u ↦ by rw [gMatern_eq_invGamma hα ν u, Real.norm_eq_abs, sq_abs],
    Real.integral_Ioi_exp_neg_norm_sq_mul_invGamma_kernel_inv_four_sq (E := ℝ) hν hα hξ r,
    maternProfile_def, Real.norm_eq_abs, sq_abs]

/-- Split scale-mixture identity for `hybridHolePieceProfile`. -/
theorem hybridHolePieceProfile_eq_sub_integrals {α₁ ν₁ ξ₁ : ℝ} (hα₁ : 0 < α₁) (hν₁ : 0 < ν₁)
    (hξ₁ : 0 < ξ₁) (τ η r : ℝ) :
    τ * (∫ u in Ioc 0 ξ₁, Real.exp (-u * η * r ^ 2) * gMatern α₁ ν₁ u) -
        (∫ u in Ioc 0 ξ₁, Real.exp (-u * r ^ 2) * gMatern α₁ ν₁ u) =
      hybridHolePieceProfile α₁ ν₁ ξ₁ τ η r := by
  simp_rw [show ∀ u : ℝ, -u * η * r ^ 2 = -(η * r ^ 2) * u from fun _ ↦ by ring,
    show ∀ u : ℝ, -u * r ^ 2 = -(r ^ 2) * u from fun _ ↦ by ring,
    integral_Ioc_exp_neg_mul_gMatern hα₁ hν₁ hξ₁, hybridHolePieceProfile_def]

/-- Scale-mixture integral representation of `hybridHolePieceProfile` against
`holeGaussianProfile`. -/
theorem hybridHolePieceProfile_eq_integral {α₁ ν₁ ξ₁ : ℝ} (hα₁ : 0 < α₁) (hν₁ : 0 < ν₁)
    (hξ₁ : 0 < ξ₁) (τ η r : ℝ) :
    ∫ u in Ioc 0 ξ₁, holeGaussianProfile τ η u r * gMatern α₁ ν₁ u =
      hybridHolePieceProfile α₁ ν₁ ξ₁ τ η r := by
  have hcongr : ∀ c : ℝ, IntegrableOn (fun u ↦ Real.exp (-u * c) * gMatern α₁ ν₁ u)
      (Ioc 0 ξ₁) := fun c ↦ (integrableOn_exp_neg_mul_gMatern_Ioc ν₁ hα₁ hξ₁ c).congr_fun
    (fun u _ ↦ congrArg (· * gMatern α₁ ν₁ u) (congrArg Real.exp (by ring))) measurableSet_Ioc
  rw [← hybridHolePieceProfile_eq_sub_integrals hα₁ hν₁ hξ₁ τ η r, ← integral_const_mul,
    ← MeasureTheory.integral_sub (((hcongr (η * r ^ 2)).congr_fun (fun _ _ ↦ congrArg (· * _)
      (congrArg Real.exp (by ring))) measurableSet_Ioc).const_mul τ) (hcongr (r ^ 2))]
  exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by rw [holeGaussianProfile_eq]; ring

/-- Scale-mixture integral representation of `hybridHoleMaternProfile`. -/
theorem hybridHoleMaternProfile_eq_integrals {α₁ ν₁ α₂ ν₂ ξ₁ ξ₂ : ℝ} (hα₁ : 0 < α₁)
    (hν₁ : 0 < ν₁) (hα₂ : 0 < α₂) (hν₂ : 0 < ν₂) (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂)
    (ω₁ ω₂ τ η r : ℝ) :
    hybridHoleMaternProfile α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η r =
      ω₁ * (∫ u in Ioc 0 ξ₁, holeGaussianProfile τ η u r * gMatern α₁ ν₁ u) +
        ω₂ * (∫ u in Ioi ξ₂, Real.exp (-u * r ^ 2) * gMatern α₂ ν₂ u) := by
  rw [hybridHoleMaternProfile_def, hybridHolePieceProfile_eq_integral hα₁ hν₁ hξ₁,
    integral_Ioi_exp_neg_sq_mul_gMatern hα₂ hν₂ hξ₂]

/-- Identification of `hybridHoleMaternKernel` with `hybridGeneralKernel`. -/
theorem hybridHoleMaternKernel_eq_hybridGeneralKernel {E : Type*} [NormedAddCommGroup E]
    {α₁ ν₁ α₂ ν₂ ξ₁ ξ₂ : ℝ} (hα₁ : 0 < α₁) (hν₁ : 0 < ν₁) (hα₂ : 0 < α₂) (hν₂ : 0 < ν₂)
    (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂) (ω₁ ω₂ τ η : ℝ) (h : E) :
    hybridHoleMaternKernel α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η h =
      hybridGeneralKernel ω₁ ω₂ ξ₁ ξ₂ (fun x u ↦ holeGaussianKernel τ η u x)
        (fun x u ↦ Real.exp (-u * ‖x‖ ^ 2)) (gMatern α₁ ν₁) (gMatern α₂ ν₂) h := by
  rw [hybridHoleMaternKernel_eq_profile, hybridGeneralKernel_def,
    hybridHoleMaternProfile_eq_integrals hα₁ hν₁ hα₂ hν₂ hξ₁ hξ₂]
  simp_rw [holeGaussianKernel_eq_profile]

private lemma continuous_regularizedGeneralizedGamma_right (ν : ℝ) {b : ℝ} (hb : 0 < b) :
    Continuous (Real.regularizedGeneralizedGamma ν b) := by
  by_cases hν : 0 < ν
  · simp_rw [funext (Real.regularizedGeneralizedGamma_of_pos_left hν b)]
    exact (Real.continuous_generalizedIncompleteGamma_right_of_pos_mid ν hb).div_const _
  · simp_rw [funext (Real.regularizedGeneralizedGamma_of_nonpos_left (not_lt.mp hν) b)]
    exact continuous_const

/-- Continuity of `hybridHolePieceProfile` on `ℝ`. -/
theorem continuous_hybridHolePieceProfile {α₁ ξ₁ : ℝ} (hα₁ : 0 < α₁) (hξ₁ : 0 < ξ₁)
    (ν₁ τ η : ℝ) : Continuous (hybridHolePieceProfile α₁ ν₁ ξ₁ τ η) := by
  have hreg := continuous_regularizedGeneralizedGamma_right ν₁
    (by positivity : 0 < 1 / (4 * ξ₁ * α₁ ^ 2))
  simp_rw [funext (hybridHolePieceProfile_def α₁ ν₁ ξ₁ τ η)]
  exact ((hreg.comp ((continuous_const.mul (continuous_pow 2)).div_const _)).const_mul τ).sub
    (hreg.comp ((continuous_pow 2).div_const _))

/-- Continuity of `hybridHoleMaternProfile` on `ℝ`. -/
theorem continuous_hybridHoleMaternProfile {α₁ α₂ ν₂ ξ₁ ξ₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂)
    (hν₂ : 0 < ν₂) (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂) (ν₁ ω₁ ω₂ τ η : ℝ) :
    Continuous (hybridHoleMaternProfile α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η) := by
  have hreg₂ := continuous_regularizedGeneralizedGamma_right ν₂
    (by positivity : 0 < 1 / (4 * ξ₂ * α₂ ^ 2))
  have hmat : Continuous (maternProfile α₂ ν₂) :=
    (show maternProfile α₂ ν₂ = maternKernel α₂ ν₂ from funext fun r ↦ by
      rw [maternProfile_def, maternKernel_def]) ▸ continuous_maternKernel (E := ℝ) hα₂ hν₂
  simp_rw [funext (hybridHoleMaternProfile_def α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η)]
  exact ((continuous_hybridHolePieceProfile hα₁ hξ₁ ν₁ τ η).const_mul ω₁).add
    ((hmat.sub (hreg₂.comp ((continuous_pow 2).div_const _))).const_mul ω₂)

/-- Continuity of `hybridHoleMaternKernel` on any real normed commutative group `E`. -/
theorem continuous_hybridHoleMaternKernel {E : Type*} [NormedAddCommGroup E]
    {α₁ α₂ ν₂ ξ₁ ξ₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hν₂ : 0 < ν₂) (hξ₁ : 0 < ξ₁)
    (hξ₂ : 0 < ξ₂) (ν₁ ω₁ ω₂ τ η : ℝ) :
    Continuous (hybridHoleMaternKernel α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η : E → ℝ) :=
  (continuous_hybridHoleMaternProfile hα₁ hα₂ hν₂ hξ₁ hξ₂ ν₁ ω₁ ω₂ τ η).comp continuous_norm

/-- Continuity of `parsimoniousHMKernel` on any real normed commutative group `E`. -/
theorem continuous_parsimoniousHMKernel {E : Type*} [NormedAddCommGroup E] {α ν ξ : ℝ}
    (hα : 0 < α) (hν : 0 < ν) (hξ : 0 < ξ) (ω τ η : ℝ) :
    Continuous (parsimoniousHMKernel α ν ω ξ τ η : E → ℝ) :=
  continuous_hybridHoleMaternKernel hα hα hν hξ hξ ν ω ω τ η

end ClosedFormAndMixture

/-! ### 2. Repaired Positive-Definiteness Criterion and Three-Way Disproof -/

section PositiveDefinitenessAndErrata

private lemma isPositiveDefiniteSub_exp_neg_mul_sq_norm {d : ℕ} {u : ℝ} (hu : 0 ≤ u) :
    TauCeti.IsPositiveDefiniteSub
      (fun h : EuclideanSpace ℝ (Fin d) ↦ (Real.exp (-u * ‖h‖ ^ 2) : ℂ)) := by
  rw [TauCeti.isPositiveDefiniteSub_iff_posSemidef,
    show (fun a b : EuclideanSpace ℝ (Fin d) ↦ (Real.exp (-u * ‖a - b‖ ^ 2) : ℂ)) =
      fun a b ↦ Complex.exp (-(u * ‖a - b‖ ^ 2 : ℝ)) from by
        ext a b; rw [← Complex.ofReal_neg, ← Complex.ofReal_exp, neg_mul]]
  exact TauCeti.posSemidef_cexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin d)) hu

/-- **Repaired sufficiency of positive definiteness**: for `d ≥ 1`, positive shape/scale/cutoff
parameters, `0 ≤ ω₁, ω₂`, and `1 ≤ η ≤ τ ^ (2 / d)`, `hybridHoleMaternKernel` is positive
definite (`TauCeti.IsPositiveDefiniteSub`) on `EuclideanSpace ℝ (Fin d)`. -/
theorem isPositiveDefiniteSub_hybridHoleMaternKernel {d : ℕ} (hd : 1 ≤ d)
    {α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η : ℝ} (hα₁ : 0 < α₁) (hν₁ : 0 < ν₁) (hα₂ : 0 < α₂)
    (hν₂ : 0 < ν₂) (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂) (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂)
    (hτ : 0 < τ) (hη : 0 < η) (hη_range : 1 ≤ η ∧ η ≤ τ ^ ((2 : ℝ) / d)) :
    TauCeti.IsPositiveDefiniteSub (fun h : EuclideanSpace ℝ (Fin d) ↦
      (hybridHoleMaternKernel α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η h : ℂ)) := by
  rw [show (fun h : EuclideanSpace ℝ (Fin d) ↦
      (hybridHoleMaternKernel α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η h : ℂ)) =
      fun h ↦ (hybridGeneralKernel ω₁ ω₂ ξ₁ ξ₂ (fun x u ↦ holeGaussianKernel τ η u x)
        (fun x u ↦ Real.exp (-u * ‖x‖ ^ 2)) (gMatern α₁ ν₁) (gMatern α₂ ν₂) h : ℂ) from
    funext fun h ↦ by rw [hybridHoleMaternKernel_eq_hybridGeneralKernel hα₁ hν₁ hα₂ hν₂ hξ₁ hξ₂]]
  exact isPositiveDefiniteSub_hybridGeneralKernel hω₁ hω₂
    (fun u hu ↦ gMatern_nonneg hα₁.le hν₁.le hu.1.le)
    (fun u hu ↦ gMatern_nonneg hα₂.le hν₂.le (hξ₂.le.trans hu.le))
    (fun u hu ↦ (isPositiveDefiniteSub_holeGaussianKernel_iff hd hτ hη hu.1).mpr hη_range)
    (fun u hu ↦ isPositiveDefiniteSub_exp_neg_mul_sq_norm (hξ₂.le.trans hu.le))
    (fun h ↦ (integrableOn_holeGaussian_mul_gMatern_Ioc ν₁ hα₁ hξ₁ τ η ‖h‖).congr_fun
      (fun u _ ↦ by rw [holeGaussianKernel_eq_profile]) measurableSet_Ioc)
    (fun h ↦ integrableOn_exp_neg_sq_mul_gMatern_Ioi hα₂ hν₂ hξ₂.le ‖h‖)

/-- Covariance-kernel validity of `hybridHoleMaternKernel` on `EuclideanSpace ℝ (Fin d)` for
`d ≥ 1` and `1 ≤ η ≤ τ ^ (2 / d)`. -/
theorem isCovarianceKernel_hybridHoleMaternKernel {d : ℕ} (hd : 1 ≤ d)
    {α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η : ℝ} (hα₁ : 0 < α₁) (hν₁ : 0 < ν₁) (hα₂ : 0 < α₂)
    (hν₂ : 0 < ν₂) (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂) (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂)
    (hτ : 0 < τ) (hη : 0 < η) (hη_range : 1 ≤ η ∧ η ≤ τ ^ ((2 : ℝ) / d)) :
    IsCovarianceKernel (fun x y : EuclideanSpace ℝ (Fin d) ↦
      hybridHoleMaternKernel α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η (x - y)) := by
  simpa [hybridHoleMaternKernel_eq_profile] using
    isCovarianceKernel_radial_of_isPositiveDefiniteSub
      (isPositiveDefiniteSub_hybridHoleMaternKernel hd hα₁ hν₁ hα₂ hν₂ hω₁ hω₂ hξ₁ hξ₂ hτ hη
        hη_range)

/-- Positive definiteness (`TauCeti.IsPositiveDefiniteSub`) of `parsimoniousHMKernel` on
`EuclideanSpace ℝ (Fin d)` for `d ≥ 1` and `1 ≤ η ≤ τ ^ (2 / d)`. -/
theorem isPositiveDefiniteSub_parsimoniousHMKernel {d : ℕ} (hd : 1 ≤ d)
    {α ν ω ξ τ η : ℝ} (hα : 0 < α) (hν : 0 < ν) (hω : 0 ≤ ω) (hξ : 0 < ξ)
    (hτ : 0 < τ) (hη : 0 < η) (hη_range : 1 ≤ η ∧ η ≤ τ ^ ((2 : ℝ) / d)) :
    TauCeti.IsPositiveDefiniteSub (fun h : EuclideanSpace ℝ (Fin d) ↦
      (parsimoniousHMKernel α ν ω ξ τ η h : ℂ)) :=
  isPositiveDefiniteSub_hybridHoleMaternKernel hd hα hν hα hν hω hω hξ hξ hτ hη hη_range

/-- Covariance-kernel validity of `parsimoniousHMKernel` on `EuclideanSpace ℝ (Fin d)` for
`d ≥ 1` and `1 ≤ η ≤ τ ^ (2 / d)`. -/
theorem isCovarianceKernel_parsimoniousHMKernel {d : ℕ} (hd : 1 ≤ d)
    {α ν ω ξ τ η : ℝ} (hα : 0 < α) (hν : 0 < ν) (hω : 0 ≤ ω) (hξ : 0 < ξ)
    (hτ : 0 < τ) (hη : 0 < η) (hη_range : 1 ≤ η ∧ η ≤ τ ^ ((2 : ℝ) / d)) :
    IsCovarianceKernel (fun x y : EuclideanSpace ℝ (Fin d) ↦
      parsimoniousHMKernel α ν ω ξ τ η (x - y)) :=
  isCovarianceKernel_hybridHoleMaternKernel hd hα hν hα hν hω hω hξ hξ hτ hη hη_range

private lemma gMatern_pos {α ν u : ℝ} (hα : 0 < α) (hν : 0 < ν) (hu : 0 < u) :
    0 < gMatern α ν u := by rw [gMatern_def]; have := Real.Gamma_pos_of_pos hν; positivity

private lemma measurable_gMatern (α ν : ℝ) : Measurable (gMatern α ν) := by
  simp only [funext (gMatern_def α ν)]
  exact (measurable_const.mul (measurable_id.pow_const _)).mul
    ((measurable_const.div ((measurable_const.mul measurable_id).mul measurable_const)).neg.exp)

private lemma integrable_rexp_neg_mul_sq_norm {d : ℕ} {c : ℝ} (hc : 0 < c) :
    Integrable (fun h : EuclideanSpace ℝ (Fin d) ↦ Real.exp (-c * ‖h‖ ^ 2)) :=
  (TauCeti.integrable_cexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin d)) hc).norm.congr
    (ae_of_all _ fun h ↦ by
      dsimp only; rw [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re, neg_mul])

private lemma pi_div_mul_rpow (d : ℕ) {c u : ℝ} (hc : 0 ≤ c) (hu : 0 ≤ u) :
    (Real.pi / (c * u)) ^ ((d : ℝ) / 2) = c ^ (-(d : ℝ) / 2) * (Real.pi / u) ^ ((d : ℝ) / 2) := by
  rw [show Real.pi / (c * u) = c⁻¹ * (Real.pi / u) by ring, Real.mul_rpow (inv_nonneg.mpr hc)
    (div_nonneg Real.pi_pos.le hu), Real.inv_rpow hc, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
    Real.rpow_neg hc]

private lemma integrableOn_pi_div_gMatern_Ioc (d : ℕ) {α₁ ν₁ ξ₁ : ℝ} (hα₁ : 0 < α₁)
    (hν₁ : 0 < ν₁) (hξ₁ : 0 < ξ₁) :
    IntegrableOn (fun u : ℝ ↦ (Real.pi / u) ^ ((d : ℝ) / 2) * gMatern α₁ ν₁ u) (Ioc 0 ξ₁) := by
  set β : ℝ := 1 / (4 * α₁ ^ 2); set s : ℝ := -((d : ℝ) / 2); have hβ : 0 < β := (by positivity)
  have hs : 0 < ν₁ - s := (by dsimp [s]; rw [sub_neg_eq_add]; positivity)
  refine IntegrableOn.congr_fun ((Real.integrableOn_exp_neg_mul_invGamma_kernel_Ioc (ν₁ - s) 0 hβ
    hξ₁).const_mul (Real.pi ^ ((d : ℝ) / 2) * (β ^ ν₁ / Real.Gamma ν₁ /
    (β ^ (ν₁ - s) / Real.Gamma (ν₁ - s))))) (fun u hu ↦ ?_) measurableSet_Ioc
  rw [gMatern_eq_invGamma hα₁ ν₁ u, show (Real.pi / u) ^ ((d : ℝ) / 2) = Real.pi ^ ((d : ℝ) / 2) *
      u ^ s by rw [Real.div_rpow Real.pi_pos.le hu.1.le, div_eq_mul_inv, ← Real.rpow_neg hu.1.le],
    show u ^ (-(ν₁ - s) - 1) = u ^ s * u ^ (-ν₁ - 1) by rw [← Real.rpow_add hu.1]; congr 1; ring]
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul]
  dsimp [β]; field_simp [(Real.Gamma_pos_of_pos hs).ne', (Real.rpow_pos_of_pos hβ _).ne']

private lemma integrableOn_posa_spec_term (d : ℕ) {α ν ξ c : ℝ} (hα : 0 < α) (hν : 0 < ν)
    (hξ : 0 < ξ) (hc : 0 < c) (r : ℝ) :
    IntegrableOn (fun u : ℝ ↦ (Real.pi / (c * u)) ^ ((d : ℝ) / 2) *
      Real.exp (-Real.pi ^ 2 * r ^ 2 / (c * u)) * gMatern α ν u) (Ioc 0 ξ) := by
  have hm : Measurable (fun u : ℝ ↦ (Real.pi / (c * u)) ^ ((d : ℝ) / 2) *
      Real.exp (-Real.pi ^ 2 * r ^ 2 / (c * u)) * gMatern α ν u) :=
    (((measurable_const.div (measurable_const.mul measurable_id)).pow_const _).mul
      ((measurable_const.div (measurable_const.mul measurable_id)).exp)).mul
      (measurable_gMatern α ν)
  refine ((integrableOn_pi_div_gMatern_Ioc d hα hν hξ).const_mul (c ^ (-(d : ℝ) / 2))).mono'
    hm.aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦ ?_)
  have hu0 := hu.1; have hg_nn := gMatern_nonneg hα.le hν.le hu0.le
  have hexp : Real.exp (-Real.pi ^ 2 * r ^ 2 / (c * u)) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg r]) (mul_pos hc hu0).le)
  exact (Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.exp_pos _).le) hg_nn)).trans_le ((pi_div_mul_rpow d hc.le hu0.le).symm ▸
      ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hexp) hg_nn).trans_eq
        (by ring)))

private lemma setIntegral_Ioc_pos_of_pos {ξ : ℝ} (hξ : 0 < ξ) {f : ℝ → ℝ}
    (hint : IntegrableOn f (Ioc 0 ξ)) (hpos : ∀ u ∈ Ioc 0 ξ, 0 < f u) :
    0 < ∫ u in Ioc 0 ξ, f u :=
  (setIntegral_pos_iff_support_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_Ioc
    fun u hu ↦ (hpos u hu).le) hint).mpr <| by
      rw [inter_eq_right.mpr fun u hu ↦ (hpos u hu).ne', Real.volume_Ioc, sub_zero]
      exact ENNReal.ofReal_pos.mpr hξ

private lemma integral_fourierAtom_real_mixture {d : ℕ} {s : Set ℝ} (hs : MeasurableSet s)
    {F : EuclideanSpace ℝ (Fin d) × ℝ → ℝ} (hFm : Measurable F) (hF_int : Integrable F
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume.restrict s)))
    (x : EuclideanSpace ℝ (Fin d)) {G : ℝ → ℝ}
    (hG : ∀ u ∈ s, ∫ q, TauCeti.fourierAtom x q * (F (q, u) : ℂ) = (G u : ℂ)) :
    Integrable (fun q ↦ ((∫ u in s, F (q, u) : ℝ) : ℂ)) ∧
      ∫ q, TauCeti.fourierAtom x q * ((∫ u in s, F (q, u) : ℝ) : ℂ) =
        ((∫ u in s, G u : ℝ) : ℂ) := by
  have hFc : Integrable (fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      TauCeti.fourierAtom x p.1 * (F p : ℂ))
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume.restrict s)) :=
    hF_int.norm.mono' (((TauCeti.continuous_fourierAtom x).comp
      continuous_fst).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.measurable.comp hFm).aestronglyMeasurable)
      (ae_of_all _ fun p ↦ by rw [norm_mul, TauCeti.norm_fourierAtom, one_mul, Complex.norm_real])
  refine ⟨(hF_int.integral_prod_left).smul_const (1 : ℂ) |>.congr
    (ae_of_all _ fun q ↦ by simp [Complex.real_smul]), ?_⟩
  calc ∫ q, TauCeti.fourierAtom x q * ((∫ u in s, F (q, u) : ℝ) : ℂ)
      = ∫ q, ∫ u in s, TauCeti.fourierAtom x q * (F (q, u) : ℂ) := integral_congr_ae
          (ae_of_all _ fun q ↦ by dsimp only; rw [integral_const_mul, integral_complex_ofReal])
    _ = ∫ u in s, ∫ q, TauCeti.fourierAtom x q * (F (q, u) : ℂ) :=
        integral_integral_swap (f := fun q u ↦ TauCeti.fourierAtom x q * (F (q, u) : ℂ)) hFc
    _ = ((∫ u in s, G u : ℝ) : ℂ) := by
        rw [← integral_complex_ofReal]; exact setIntegral_congr_fun hs hG

private lemma fourier_gaussianMixture_Ioc {d : ℕ} {α₁ ν₁ ξ₁ c : ℝ} (hα₁ : 0 < α₁)
    (hν₁ : 0 < ν₁) (hξ₁ : 0 < ξ₁) (hc : 0 < c) (ζ : EuclideanSpace ℝ (Fin d)) :
    Integrable (fun h : EuclideanSpace ℝ (Fin d) ↦
        ((∫ u in Ioc 0 ξ₁, Real.exp (-(c * u) * ‖h‖ ^ 2) * gMatern α₁ ν₁ u : ℝ) : ℂ)) ∧
      𝓕 (fun h : EuclideanSpace ℝ (Fin d) ↦
        ((∫ u in Ioc 0 ξ₁, Real.exp (-(c * u) * ‖h‖ ^ 2) * gMatern α₁ ν₁ u : ℝ) : ℂ)) ζ =
        ((∫ u in Ioc 0 ξ₁, (Real.pi / (c * u)) ^ ((d : ℝ) / 2) *
          Real.exp (-Real.pi ^ 2 * ‖ζ‖ ^ 2 / (c * u)) * gMatern α₁ ν₁ u : ℝ) : ℂ) := by
  let F : EuclideanSpace ℝ (Fin d) × ℝ → ℝ :=
    fun p ↦ Real.exp (-(c * p.2) * ‖p.1‖ ^ 2) * gMatern α₁ ν₁ p.2
  have hFm : Measurable F :=
    ((by fun_prop : Continuous fun p : EuclideanSpace ℝ (Fin d) × ℝ ↦
      Real.exp (-(c * p.2) * ‖p.1‖ ^ 2)).measurable).mul
      ((measurable_gMatern α₁ ν₁).comp measurable_snd)
  have hF_int : Integrable F
      ((volume : Measure (EuclideanSpace ℝ (Fin d))).prod (volume.restrict (Ioc 0 ξ₁))) := by
    rw [integrable_prod_iff' hFm.aestronglyMeasurable]; refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
      exact (integrable_rexp_neg_mul_sq_norm (d := d) (mul_pos hc hu.1)).mul_const
        (gMatern α₁ ν₁ u)
    · refine IntegrableOn.congr_fun ((integrableOn_pi_div_gMatern_Ioc d hα₁ hν₁ hξ₁).const_mul
        (c ^ (-(d : ℝ) / 2))) (fun u hu ↦ ?_) measurableSet_Ioc
      have hu0 := hu.1; have hg_nn := gMatern_nonneg hα₁.le hν₁.le hu0.le; symm
      rw [integral_congr_ae (ae_of_all _ fun h ↦ Real.norm_of_nonneg (mul_nonneg
          (Real.exp_pos _).le hg_nn)), integral_mul_const,
        GaussianFourier.integral_rexp_neg_mul_sq_norm (mul_pos hc hu0),
        finrank_euclideanSpace_fin, pi_div_mul_rpow d hc.le hu0.le]; ring
  obtain ⟨hi, hft⟩ := integral_fourierAtom_real_mixture measurableSet_Ioc hFm hF_int ζ
    (G := fun u ↦ (Real.pi / (c * u)) ^ ((d : ℝ) / 2) *
      Real.exp (-Real.pi ^ 2 * ‖ζ‖ ^ 2 / (c * u)) * gMatern α₁ ν₁ u) fun u hu ↦ by
    rw [show (fun h ↦ TauCeti.fourierAtom ζ h * (F (h, u) : ℂ)) = fun h ↦ (gMatern α₁ ν₁ u : ℂ) *
        (TauCeti.fourierAtom ζ h * (posaKernel 1 0 (c * u) 1 h : ℂ)) from funext fun h ↦ by
      dsimp [F]; rw [posaKernel_eq_profile, posaProfile_def, one_mul, zero_mul, sub_zero]
      push_cast; ring, integral_const_mul, ← TauCeti.fourier_eq_integral_fourierAtom_mul,
      fourier_posaKernel 1 0 (mul_pos hc hu.1) one_pos ζ]; push_cast; ring
  exact ⟨hi, (TauCeti.fourier_eq_integral_fourierAtom_mul _ ζ).trans hft⟩

private lemma fourier_hybridHolePieceKernel {d : ℕ} {α₁ ν₁ ξ₁ : ℝ} (hα₁ : 0 < α₁)
    (hν₁ : 0 < ν₁) (hξ₁ : 0 < ξ₁) (τ : ℝ) {η : ℝ} (hη : 0 < η)
    (ζ : EuclideanSpace ℝ (Fin d)) :
    (𝓕 (fun h : EuclideanSpace ℝ (Fin d) ↦ (hybridHolePieceKernel α₁ ν₁ ξ₁ τ η h : ℂ)) ζ).re =
      ∫ u in Ioc 0 ξ₁, posaSpectralDensity d τ 1 (u * η) u ‖ζ‖ * gMatern α₁ ν₁ u := by
  obtain ⟨hi1, hft1⟩ := fourier_gaussianMixture_Ioc hα₁ hν₁ hξ₁ hη ζ
  obtain ⟨hi2, hft2⟩ := fourier_gaussianMixture_Ioc hα₁ hν₁ hξ₁ one_pos ζ
  have ha : ∀ {f : EuclideanSpace ℝ (Fin d) → ℂ}, Integrable f →
      Integrable (fun h ↦ TauCeti.fourierAtom ζ h * f h) := fun hf ↦ hf.norm.mono'
    ((TauCeti.continuous_fourierAtom ζ).aestronglyMeasurable.mul hf.aestronglyMeasurable)
    (ae_of_all _ fun h ↦ by rw [norm_mul, TauCeti.norm_fourierAtom, one_mul])
  rw [TauCeti.fourier_eq_integral_fourierAtom_mul, show (fun h : EuclideanSpace ℝ (Fin d) ↦
        TauCeti.fourierAtom ζ h * (hybridHolePieceKernel α₁ ν₁ ξ₁ τ η h : ℂ)) =
      fun h ↦ (τ : ℂ) * (TauCeti.fourierAtom ζ h * ((∫ u in Ioc 0 ξ₁, Real.exp (-(η * u) *
        ‖h‖ ^ 2) * gMatern α₁ ν₁ u : ℝ) : ℂ)) - TauCeti.fourierAtom ζ h * ((∫ u in Ioc 0 ξ₁,
        Real.exp (-(1 * u) * ‖h‖ ^ 2) * gMatern α₁ ν₁ u : ℝ) : ℂ) from funext fun h ↦ by
    rw [hybridHolePieceKernel_eq_profile, ← hybridHolePieceProfile_eq_sub_integrals hα₁ hν₁ hξ₁,
      show (fun u : ℝ ↦ Real.exp (-u * η * ‖h‖ ^ 2) * gMatern α₁ ν₁ u) = fun u ↦ Real.exp (-(η *
        u) * ‖h‖ ^ 2) * gMatern α₁ ν₁ u from funext fun _ ↦ by congr 2; ring, show (fun u : ℝ ↦
        Real.exp (-u * ‖h‖ ^ 2) * gMatern α₁ ν₁ u) = fun u ↦ Real.exp (-(1 * u) * ‖h‖ ^ 2) *
        gMatern α₁ ν₁ u from funext fun _ ↦ by congr 2; ring]; push_cast; ring,
    integral_sub ((ha hi1).const_mul (τ : ℂ)) (ha hi2), integral_const_mul,
    ← TauCeti.fourier_eq_integral_fourierAtom_mul, ← TauCeti.fourier_eq_integral_fourierAtom_mul,
    hft1, hft2, ← Complex.ofReal_mul, ← Complex.ofReal_sub, Complex.ofReal_re,
    ← integral_const_mul, ← MeasureTheory.integral_sub
      ((integrableOn_posa_spec_term d hα₁ hν₁ hξ₁ hη ‖ζ‖).const_mul τ)
      (integrableOn_posa_spec_term d hα₁ hν₁ hξ₁ one_pos ‖ζ‖)]
  exact setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by
    simp only [posaSpectralDensity_def, one_mul, mul_comm u η]; ring

/-- **Sharp positive-definiteness criterion for the first hole-effect piece alone**: for `d ≥ 1`
and `α₁, ν₁, ξ₁, τ, η > 0`, `hybridHolePieceKernel` is positive definite on `ℝ^d` if and only
if `1 ≤ η ∧ η ≤ τ ^ (2 / d)`. -/
theorem isPositiveDefiniteSub_hybridHolePieceKernel_iff {d : ℕ} (hd : 1 ≤ d)
    {α₁ ν₁ ξ₁ τ η : ℝ} (hα₁ : 0 < α₁) (hν₁ : 0 < ν₁) (hξ₁ : 0 < ξ₁)
    (hτ : 0 < τ) (hη : 0 < η) :
    TauCeti.IsPositiveDefiniteSub (fun h : EuclideanSpace ℝ (Fin d) ↦
        (hybridHolePieceKernel α₁ ν₁ ξ₁ τ η h : ℂ)) ↔
      1 ≤ η ∧ η ≤ τ ^ ((2 : ℝ) / d) := by
  refine ⟨fun hpd ↦ ?_, fun hrange ↦ ?_⟩
  · have hspec_nn : ∀ ζ, 0 ≤ ∫ u in Ioc 0 ξ₁, posaSpectralDensity d τ 1 (u * η) u ‖ζ‖ *
        gMatern α₁ ν₁ u := fun ζ ↦ fourier_hybridHolePieceKernel hα₁ hν₁ hξ₁ τ hη ζ ▸
      TauCeti.fourier_re_nonneg_of_posSemidef _ hpd.posSemidef (Complex.continuous_ofReal.comp
        ((continuous_hybridHolePieceProfile hα₁ hξ₁ ν₁ τ η).comp continuous_norm)) ζ
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have h_pi_pos : 0 < ∫ u in Ioc 0 ξ₁, (Real.pi / u) ^ ((d : ℝ) / 2) * gMatern α₁ ν₁ u :=
      setIntegral_Ioc_pos_of_pos hξ₁ (integrableOn_pi_div_gMatern_Ioc d hα₁ hν₁ hξ₁) fun u hu ↦
        mul_pos (Real.rpow_pos_of_pos (div_pos Real.pi_pos hu.1) _) (gMatern_pos hα₁ hν₁ hu.1)
    have heq0 : ∫ u in Ioc 0 ξ₁, posaSpectralDensity d τ 1 (u * η) u
          ‖(0 : EuclideanSpace ℝ (Fin d))‖ * gMatern α₁ ν₁ u = (τ * η ^ (-(d : ℝ) / 2) - 1) *
        ∫ u in Ioc 0 ξ₁, (Real.pi / u) ^ ((d : ℝ) / 2) * gMatern α₁ ν₁ u := by
      rw [← integral_const_mul]; refine setIntegral_congr_fun measurableSet_Ioc fun u hu ↦ ?_
      simp [posaSpectralDensity_def, mul_comm u η, pi_div_mul_rpow d hη.le hu.1.le]; ring
    have hpow_le : η ^ ((d : ℝ) / 2) ≤ τ := by
      have hc := nonneg_of_mul_nonneg_left (heq0 ▸ hspec_nn 0) h_pi_pos
      rw [show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring, Real.rpow_neg hη.le] at hc
      rw [← one_le_div (Real.rpow_pos_of_pos hη _), div_eq_mul_inv]; linarith
    refine ⟨?_, (show η = (η ^ ((d : ℝ) / 2)) ^ ((2 : ℝ) / d) by rw [← Real.rpow_mul hη.le,
      show ((d : ℝ) / 2) * ((2 : ℝ) / d) = 1 by field_simp [hd_pos.ne'], Real.rpow_one]).trans_le
      (Real.rpow_le_rpow (Real.rpow_nonneg hη.le _) hpow_le (by positivity))⟩
    by_contra hlt; push Not at hlt
    set c := Real.pi ^ 2 * ((η⁻¹ - 1) / ξ₁); set M := τ * η ^ (-((d : ℝ) / 2))
    have hc : 0 < c :=
      mul_pos (sq_pos_of_pos Real.pi_pos) (div_pos (sub_pos.mpr ((one_lt_inv₀ hη).mpr hlt)) hξ₁)
    have hM : 0 < M := by positivity
    set r := Real.sqrt ((max 0 (Real.log M) + 1) / c)
    have hexp_lt : M * Real.exp (-c * r ^ 2) < 1 := by
      have hcr : Real.log M < c * r ^ 2 := by
        rw [Real.sq_sqrt (by positivity), mul_div_cancel₀ _ hc.ne']
        linarith [le_max_right 0 (Real.log M)]
      have h1 := (Real.exp_log hM).symm.trans_lt (Real.exp_strictMono hcr)
      rwa [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_lt_one (Real.exp_pos _)]
    let ζ : EuclideanSpace ℝ (Fin d) := r • PiLp.single 2 ⟨0, hd⟩ (1 : ℝ)
    have hζ_norm : ‖ζ‖ = r := by dsimp [ζ]; rw [norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hneg_spec : ∀ u ∈ Ioc 0 ξ₁,
        posaSpectralDensity d τ 1 (u * η) u ‖ζ‖ * gMatern α₁ ν₁ u < 0 := fun u hu ↦ by
      have hu0 := hu.1
      have hcr_le : c * r ^ 2 ≤ Real.pi ^ 2 * r ^ 2 * (η⁻¹ - 1) / u :=
        (show c * r ^ 2 = Real.pi ^ 2 * r ^ 2 * (η⁻¹ - 1) / ξ₁ by dsimp [c]; ring).trans_le
          (div_le_div_of_nonneg_left (mul_nonneg (by positivity)
            (sub_nonneg.mpr ((one_le_inv₀ hη).mpr hlt.le))) hu0 hu.2)
      have hsp_eq : posaSpectralDensity d τ 1 (u * η) u ‖ζ‖ = (Real.pi / u) ^ ((d : ℝ) / 2) *
          Real.exp (-Real.pi ^ 2 * r ^ 2 / u) *
            (M * Real.exp (-(Real.pi ^ 2 * r ^ 2 * (η⁻¹ - 1) / u)) - 1) := by
        rw [hζ_norm, posaSpectralDensity_def, one_mul, mul_comm u η,
          pi_div_mul_rpow d hη.le hu0.le, show -(d : ℝ) / 2 = -((d : ℝ) / 2) by ring,
          mul_comm η u, show -Real.pi ^ 2 * r ^ 2 / (u * η) =
            -(Real.pi ^ 2 * r ^ 2 * (η⁻¹ - 1) / u) + -Real.pi ^ 2 * r ^ 2 / u by
              field_simp [hu0.ne', hη.ne']; ring, Real.exp_add]; dsimp [M]; ring
      have hfac : M * Real.exp (-(Real.pi ^ 2 * r ^ 2 * (η⁻¹ - 1) / u)) < 1 :=
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg hcr_le)) hM.le).trans_lt
          (by rw [← neg_mul]; exact hexp_lt)
      rw [hsp_eq]; exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (mul_pos
        (Real.rpow_pos_of_pos (div_pos Real.pi_pos hu0) _) (Real.exp_pos _)) (sub_neg.mpr hfac))
        (gMatern_pos hα₁ hν₁ hu0)
    have hint_sp : IntegrableOn (fun u : ℝ ↦
        -(posaSpectralDensity d τ 1 (u * η) u ‖ζ‖ * gMatern α₁ ν₁ u)) (Ioc 0 ξ₁) :=
      IntegrableOn.congr_fun (((integrableOn_posa_spec_term d hα₁ hν₁ hξ₁ hη ‖ζ‖).const_mul τ).sub
          (integrableOn_posa_spec_term d hα₁ hν₁ hξ₁ one_pos ‖ζ‖)).neg (fun u _ ↦ by
            simp only [Pi.neg_apply, Pi.sub_apply, posaSpectralDensity_def, one_mul]
            rw [mul_comm u η]; ring) measurableSet_Ioc
    have h_pos_neg := setIntegral_Ioc_pos_of_pos hξ₁ hint_sp fun u hu ↦
      neg_pos.mpr (hneg_spec u hu)
    rw [integral_neg] at h_pos_neg; linarith [hspec_nn ζ]
  · rw [show (fun h : EuclideanSpace ℝ (Fin d) ↦ (hybridHolePieceKernel α₁ ν₁ ξ₁ τ η h : ℂ)) =
        fun h ↦ (hybridHoleMaternKernel α₁ ν₁ 1 1 1 0 ξ₁ 1 τ η h : ℂ) from by
      ext h; simp [hybridHoleMaternProfile_def]]
    exact isPositiveDefiniteSub_hybridHoleMaternKernel hd hα₁ hν₁ one_pos one_pos zero_le_one
      le_rfl hξ₁ one_pos hτ hη hrange

/-- Sharp covariance-kernel criterion for the first hole-effect piece alone on
`EuclideanSpace ℝ (Fin d)` for `d ≥ 1`. -/
theorem isCovarianceKernel_hybridHolePieceKernel_iff {d : ℕ} (hd : 1 ≤ d)
    {α₁ ν₁ ξ₁ τ η : ℝ} (hα₁ : 0 < α₁) (hν₁ : 0 < ν₁) (hξ₁ : 0 < ξ₁)
    (hτ : 0 < τ) (hη : 0 < η) :
    IsCovarianceKernel (fun x y : EuclideanSpace ℝ (Fin d) ↦
        hybridHolePieceKernel α₁ ν₁ ξ₁ τ η (x - y)) ↔
      1 ≤ η ∧ η ≤ τ ^ ((2 : ℝ) / d) := by
  have hbridge := isPositiveDefiniteSub_radial_iff_isCovarianceKernel
    (E := EuclideanSpace ℝ (Fin d)) (hybridHolePieceProfile α₁ ν₁ ξ₁ τ η)
  simp_rw [← hybridHolePieceKernel_eq_profile] at hbridge
  exact hbridge.symm.trans (isPositiveDefiniteSub_hybridHolePieceKernel_iff hd hα₁ hν₁ hξ₁ hτ hη)

/-- Sharp positive-definiteness criterion for `hybridHoleMaternKernel` when `ω₂ = 0` and
`0 < ω₁`: positive definiteness on `EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) holds if and only if
`1 ≤ η ∧ η ≤ τ ^ (2 / d)`. -/
theorem isPositiveDefiniteSub_hybridHoleMaternKernel_of_omega_two_eq_zero_iff {d : ℕ}
    (hd : 1 ≤ d) {α₁ ν₁ α₂ ν₂ ω₁ ξ₁ ξ₂ τ η : ℝ} (hα₁ : 0 < α₁) (hν₁ : 0 < ν₁)
    (hξ₁ : 0 < ξ₁) (hω₁ : 0 < ω₁) (hτ : 0 < τ) (hη : 0 < η) :
    TauCeti.IsPositiveDefiniteSub (fun h : EuclideanSpace ℝ (Fin d) ↦
        (hybridHoleMaternKernel α₁ ν₁ α₂ ν₂ ω₁ 0 ξ₁ ξ₂ τ η h : ℂ)) ↔
      1 ≤ η ∧ η ≤ τ ^ ((2 : ℝ) / d) := by
  have heq : (fun h : EuclideanSpace ℝ (Fin d) ↦
        (hybridHoleMaternKernel α₁ ν₁ α₂ ν₂ ω₁ 0 ξ₁ ξ₂ τ η h : ℂ)) =
      fun h ↦ (ω₁ : ℂ) * (hybridHolePieceKernel α₁ ν₁ ξ₁ τ η h : ℂ) := by
    ext h; simp [hybridHoleMaternKernel_eq_profile, hybridHoleMaternProfile_def,
      hybridHolePieceKernel_eq_profile]
  rw [heq, ← isPositiveDefiniteSub_hybridHolePieceKernel_iff hd hα₁ hν₁ hξ₁ hτ hη]
  refine ⟨fun hpd ↦ ?_,
    fun hpd ↦ hpd.const_mul (Complex.nonneg_iff.mpr ⟨hω₁.le, (Complex.ofReal_im ω₁).symm⟩)⟩
  convert hpd.const_mul (Complex.nonneg_iff.mpr
    ⟨inv_nonneg.mpr hω₁.le, (Complex.ofReal_im ω₁⁻¹).symm⟩) using 2 with h
  rw [← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hω₁.ne', Complex.ofReal_one, one_mul]

/-- **Left-boundary counterexample**: at `d = 1`, `τ = 2`, `η = 1`, and unit positive parameters,
`hybridHoleMaternKernel` is positive definite while `1 < η ∧ η < τ ^ (2 / d)` fails. -/
theorem not_new_thm_left_boundary :
    (1 : ℕ) ≤ 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧
      TauCeti.IsPositiveDefiniteSub (fun h : EuclideanSpace ℝ (Fin 1) ↦
        (hybridHoleMaternKernel 1 1 1 1 1 1 1 1 2 1 h : ℂ)) ∧
      ¬ (1 < (1 : ℝ) ∧ (1 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) / (1 : ℕ))) :=
  ⟨le_rfl, one_pos, by norm_num,
    isPositiveDefiniteSub_hybridHoleMaternKernel le_rfl one_pos one_pos one_pos one_pos
      zero_le_one zero_le_one one_pos one_pos (by norm_num) one_pos (by norm_num), by norm_num⟩

/-- **Right-boundary counterexample**: at `d = 1`, `τ = 2`, `η = 4 = τ ^ (2 / 1)`, and unit
positive parameters, `hybridHoleMaternKernel` is positive definite while `1 < η ∧ η < τ ^ (2 / d)`
fails. -/
theorem not_new_thm_right_boundary :
    (1 : ℕ) ≤ 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < 4 ∧
      TauCeti.IsPositiveDefiniteSub (fun h : EuclideanSpace ℝ (Fin 1) ↦
        (hybridHoleMaternKernel 1 1 1 1 1 1 1 1 2 4 h : ℂ)) ∧
      ¬ (1 < (4 : ℝ) ∧ (4 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) / (1 : ℕ))) :=
  ⟨le_rfl, one_pos, by norm_num, by norm_num,
    isPositiveDefiniteSub_hybridHoleMaternKernel le_rfl one_pos one_pos one_pos one_pos
      zero_le_one zero_le_one one_pos one_pos (by norm_num) (by norm_num) (by norm_num),
    by norm_num⟩

private lemma gMatern_one_one {u : ℝ} (hu : 0 ≤ u) :
    gMatern 1 1 u = (1 / 4 : ℝ) * (u ^ 2)⁻¹ * Real.exp (-(1 / (4 * u))) := by
  rw [gMatern_def, Real.Gamma_one, div_one, show ((1 : ℝ) / (2 * 1)) ^ ((2 : ℝ) * 1) = 1 / 4 by
      norm_num, show u ^ (-(1 : ℝ) - 1) = (u ^ 2)⁻¹ by rw [show (-(1 : ℝ) - 1) = -((2 : ℕ) : ℝ)
        by norm_num, Real.rpow_neg hu, Real.rpow_natCast],
    show -(1 / (4 * u * 1 ^ 2)) = -(1 / (4 * u)) by ring, one_mul]

private lemma measurable_fin1_gaussian_integrand (q : EuclideanSpace ℝ (Fin 1)) :
    Measurable (fun u : ℝ ↦
      Real.sqrt (Real.pi / u) * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / u) * gMatern 1 1 u) :=
  (((measurable_const.div measurable_id).sqrt).mul ((measurable_const.div measurable_id).exp)).mul
    (measurable_gMatern 1 1)

private lemma fourierAtom_fin1_gaussian_term {s : Set ℝ} (hs_meas : MeasurableSet s)
    (hs_pos : s ⊆ Ioi 0) :
    let K := fun (q : EuclideanSpace ℝ (Fin 1)) (u : ℝ) ↦
      Real.sqrt (Real.pi / u) * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / u)
    Measurable (fun q ↦ ∫ u in s, K q u * gMatern 1 1 u) ∧
      Integrable (fun q ↦ ∫ u in s, K q u * gMatern 1 1 u) ∧
      ∀ x : EuclideanSpace ℝ (Fin 1),
        ∫ q, TauCeti.fourierAtom x q * ((∫ u in s, K q u * gMatern 1 1 u : ℝ) : ℂ) =
          ((∫ u in s, Real.exp (-u * ‖x‖ ^ 2) * gMatern 1 1 u : ℝ) : ℂ) := by
  intro K; let F : EuclideanSpace ℝ (Fin 1) × ℝ → ℝ := fun p ↦ K p.1 p.2 * gMatern 1 1 p.2
  have hF_meas : Measurable F := (((measurable_const.div measurable_snd).sqrt).mul
    ((measurable_const.mul ((continuous_norm.measurable.comp measurable_fst).pow_const 2) |>.div
      measurable_snd).exp)).mul ((measurable_gMatern 1 1).comp measurable_snd)
  have hF_int : Integrable F
      ((volume : Measure (EuclideanSpace ℝ (Fin 1))).prod (volume.restrict s)) := by
    rw [integrable_prod_iff' hF_meas.aestronglyMeasurable]; refine ⟨?_, ?_⟩
    · filter_upwards [ae_restrict_mem hs_meas] with u hu
      exact ((integrable_rexp_neg_mul_sq_norm (d := 1) (div_pos (pow_pos Real.pi_pos 2)
        (hs_pos hu))).const_mul (Real.sqrt (Real.pi / u) * gMatern 1 1 u)).congr
        (ae_of_all _ fun q ↦ by dsimp [F, K]; rw [show -(Real.pi ^ 2 / u) * ‖q‖ ^ 2 =
          -Real.pi ^ 2 * ‖q‖ ^ 2 / u by ring]; ring)
    · refine ((integrableOn_gMatern_Ioi one_pos one_pos).mono_set hs_pos).congr_fun
        (fun u hu ↦ ?_) hs_meas
      have hu0 : 0 < u := hs_pos hu
      have hint_q : ∫ q : EuclideanSpace ℝ (Fin 1), Real.exp (-(Real.pi ^ 2 / u) * ‖q‖ ^ 2) =
          Real.sqrt (u / Real.pi) := by
        rw [GaussianFourier.integral_rexp_neg_mul_sq_norm (by positivity),
          finrank_euclideanSpace_fin]
        norm_num; rw [← Real.sqrt_eq_rpow]; congr 1; field_simp [Real.pi_ne_zero, hu0.ne']
      symm; rw [integral_congr_ae (ae_of_all _ fun q ↦ Real.norm_of_nonneg (mul_nonneg
          (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
          (gMatern_nonneg zero_le_one zero_le_one hu0.le))),
        show (fun q : EuclideanSpace ℝ (Fin 1) ↦ F (q, u)) = fun q ↦ (Real.sqrt (Real.pi / u) *
          gMatern 1 1 u) * Real.exp (-(Real.pi ^ 2 / u) * ‖q‖ ^ 2) by
            ext q; dsimp [F, K]
            rw [show -(Real.pi ^ 2 / u) * ‖q‖ ^ 2 = -Real.pi ^ 2 * ‖q‖ ^ 2 / u by ring]; ring,
        integral_const_mul, hint_q, mul_right_comm, ← Real.sqrt_mul (by positivity),
        show (Real.pi / u) * (u / Real.pi) = 1 by field_simp [Real.pi_ne_zero, hu0.ne'],
        Real.sqrt_one, one_mul]
  refine ⟨(hF_meas.stronglyMeasurable.integral_prod_right' (ν := volume.restrict s)).measurable,
    hF_int.integral_prod_left, fun x ↦ (integral_fourierAtom_real_mixture hs_meas hF_meas hF_int x
      (G := fun u ↦ Real.exp (-u * ‖x‖ ^ 2) * gMatern 1 1 u) fun u hu ↦ by
        have hu0 : 0 < u := hs_pos hu
        have hft :=
          fourier_posaKernel (d := 1) 1 0 (by positivity : 0 < Real.pi ^ 2 / u) one_pos x
        rw [TauCeti.fourier_eq_integral_fourierAtom_mul] at hft
        simp only [posaKernel_def, one_mul, zero_mul, sub_zero, Nat.cast_one] at hft
        simp_rw [show ∀ q : EuclideanSpace ℝ (Fin 1), -(Real.pi ^ 2 / u) * ‖q‖ ^ 2 =
            -Real.pi ^ 2 * ‖q‖ ^ 2 / u from fun _ ↦ by ring] at hft
        rw [← Real.sqrt_eq_rpow, show Real.pi / (Real.pi ^ 2 / u) = u / Real.pi by
            field_simp [Real.pi_ne_zero], show -Real.pi ^ 2 * ‖x‖ ^ 2 / (Real.pi ^ 2 / u) =
            -(u * ‖x‖ ^ 2) by field_simp [Real.pi_ne_zero, hu0.ne']] at hft
        rw [show (fun q ↦ TauCeti.fourierAtom x q * (F (q, u) : ℂ)) = fun q ↦
            (gMatern 1 1 u * Real.sqrt (Real.pi / u) : ℂ) * (TauCeti.fourierAtom x q *
              (Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / u) : ℂ)) from funext fun _ ↦ by
            dsimp [F, K]; push_cast; ring, integral_const_mul, hft]
        simp_rw [← Complex.ofReal_mul]; congr 1
        rw [mul_assoc (gMatern 1 1 u), ← mul_assoc (Real.sqrt (Real.pi / u)), ← Real.sqrt_mul
          (by positivity), show (Real.pi / u) * (u / Real.pi) = 1 by
            field_simp [Real.pi_ne_zero, hu0.ne'], Real.sqrt_one, one_mul, mul_comm, neg_mul]).2⟩

private lemma fin1_head_upper (q : EuclideanSpace ℝ (Fin 1)) :
    ∫ u in Ioc 0 1, Real.sqrt (Real.pi / u) * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / u) *
        gMatern 1 1 u ≤ 96 * Real.sqrt Real.pi * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2) := by
  let C := 96 * Real.sqrt Real.pi * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2)
  have hbd : ∀ u ∈ Ioc (0 : ℝ) 1, Real.sqrt (Real.pi / u) *
      Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / u) * gMatern 1 1 u ≤ C := fun u hu ↦ by
    have hu0 := hu.1
    have hterm : (1 / (4 * u)) ^ 3 / 6 ≤ ∑ i ∈ Finset.range 4, (1 / (4 * u)) ^ i / i.factorial :=
      by simpa [Nat.factorial] using Finset.single_le_sum (f := fun i : ℕ ↦
        (1 / (4 * u)) ^ i / i.factorial) (fun _ _ ↦ by positivity) (by simp : 3 ∈ Finset.range 4)
    have hexp_inv : Real.exp (-(1 / (4 * u))) ≤ 6 * (4 * u) ^ 3 := by
      have hinv := inv_anti₀ (by positivity : 0 < (1 / (4 * u)) ^ 3 / 6)
        (hterm.trans (Real.sum_le_exp_of_nonneg (by positivity : 0 ≤ 1 / (4 * u)) 4))
      rw [← Real.exp_neg] at hinv; exact hinv.trans_eq (by field_simp [hu0.ne'])
    have hexp_q : Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / u) ≤ Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2) :=
      Real.exp_le_exp.mpr
        (by rw [neg_mul, neg_div, neg_le_neg_iff]; exact le_div_self (by positivity) hu0 hu.2)
    rw [gMatern_one_one hu0.le, Real.sqrt_div Real.pi_pos.le, div_eq_mul_inv]
    calc (Real.sqrt Real.pi * (Real.sqrt u)⁻¹ * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / u)) *
          ((1 / 4 : ℝ) * (u ^ 2)⁻¹ * Real.exp (-(1 / (4 * u))))
        ≤ (Real.sqrt Real.pi * (Real.sqrt u)⁻¹ * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2)) *
            ((1 / 4 : ℝ) * (u ^ 2)⁻¹ * (6 * (4 * u) ^ 3)) := by gcongr
      _ = C * ((Real.sqrt u)⁻¹ * ((u ^ 2)⁻¹ * u ^ 3)) := by dsimp [C]; ring
      _ = C * Real.sqrt u := by rw [show (u ^ 2)⁻¹ * u ^ 3 = u by field_simp [hu0.ne'],
          inv_mul_eq_div, Real.div_sqrt]
      _ ≤ C := mul_le_of_le_one_right (by positivity) (by simpa using Real.sqrt_le_sqrt hu.2)
  exact (setIntegral_mono_on ((integrableOn_const (C := C) measure_Ioc_lt_top.ne).mono'
    (measurable_fin1_gaussian_integrand q).aestronglyMeasurable (ae_restrict_of_forall_mem
      measurableSet_Ioc fun u hu ↦ (Real.norm_of_nonneg (mul_nonneg (mul_nonneg
        (Real.sqrt_nonneg _) (Real.exp_pos _).le) (gMatern_nonneg zero_le_one zero_le_one
        hu.1.le))).trans_le (hbd u hu))) (integrableOn_const measure_Ioc_lt_top.ne)
    measurableSet_Ioc hbd).trans_eq (by
      rw [setIntegral_const, Real.volume_real_Ioc_of_le zero_le_one, sub_zero, one_smul])

private lemma fin1_tail_lower (q : EuclideanSpace ℝ (Fin 1)) :
    96 * Real.sqrt Real.pi * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2) ≤
      20000 * ∫ u in Ioi 1, Real.sqrt (Real.pi / u) * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / u) *
        gMatern 1 1 u := by
  let f : ℝ → ℝ := fun u ↦
    Real.sqrt (Real.pi / u) * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / u) * gMatern 1 1 u
  have hint : IntegrableOn f (Ioi 1) := (((integrableOn_gMatern_Ioi one_pos one_pos).mono_set
      (Ioi_subset_Ioi zero_le_one)).const_mul (Real.sqrt Real.pi)).mono'
      (measurable_fin1_gaussian_integrand q).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ by
        have hu0 := zero_lt_one.trans hu
        have hsq := Real.sqrt_le_sqrt (div_le_self Real.pi_pos.le hu.le)
        have hexp : Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / u) ≤ 1 := Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (by nlinarith [sq_nonneg ‖q‖]) hu0.le)
        have hg_nn := gMatern_nonneg zero_le_one zero_le_one hu0.le
        exact (Real.norm_of_nonneg (mul_nonneg (mul_nonneg (Real.sqrt_nonneg _)
          (Real.exp_pos _).le) hg_nn)).trans_le ((by dsimp [f]; gcongr :
            f u ≤ Real.sqrt Real.pi * 1 * gMatern 1 1 u).trans_eq (by ring)))
  let c_lo : ℝ := (1 / 96 : ℝ) * Real.sqrt Real.pi * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2)
  have hexp1 : (1 / 3 : ℝ) ≤ Real.exp (-1) := Real.exp_neg 1 ▸ one_div (Real.exp 1) ▸
    (one_div_lt_one_div_of_lt (Real.exp_pos _) (Real.exp_one_lt_d9.trans (by norm_num))).le
  have hmono : c_lo ≤ ∫ u in Ioi 1, f u := ((by rw [setIntegral_const,
      Real.volume_real_Ioc_of_le (by norm_num), smul_eq_mul]; norm_num :
      c_lo ≤ ∫ _ in Ioc (1 : ℝ) 2, c_lo).trans
    (setIntegral_mono_on (integrableOn_const measure_Ioc_lt_top.ne) (hint.mono_set
      fun _ (hu : _ ∈ Ioc (1 : ℝ) 2) ↦ hu.1) measurableSet_Ioc fun u hu ↦ by
        have hu0 := zero_lt_one.trans hu.1
        have h1 : Real.sqrt Real.pi / 2 ≤ Real.sqrt (Real.pi / u) :=
          (by rw [Real.sqrt_div Real.pi_pos.le, show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq zero_le_two] : Real.sqrt Real.pi / 2 = Real.sqrt (Real.pi / 4)).trans_le
            (Real.sqrt_le_sqrt (div_le_div_of_nonneg_left Real.pi_pos.le hu0
              (by linarith [hu.2])))
        have h2 : Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2) ≤ Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / u) :=
          Real.exp_le_exp.mpr
            (by rw [neg_mul, neg_div, neg_le_neg_iff]; exact div_le_self (by positivity) hu.1.le)
        have h3 : (1 / 4 : ℝ) ≤ (u ^ 2)⁻¹ := (by norm_num : (1 / 4 : ℝ) =
          ((2 : ℝ) ^ 2)⁻¹).trans_le (inv_anti₀ (sq_pos_of_pos hu0) (by nlinarith [hu.1, hu.2]))
        have h4 : (1 / 3 : ℝ) ≤ Real.exp (-(1 / (4 * u))) := hexp1.trans <| Real.exp_le_exp.mpr
          (by rw [neg_le_neg_iff, div_le_one (by positivity)]; linarith [hu.1])
        dsimp [c_lo, f]; rw [gMatern_one_one hu0.le]
        calc c_lo = (Real.sqrt Real.pi / 2) * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2) *
                ((1 / 4 : ℝ) * (1 / 4) * (1 / 3)) := by dsimp [c_lo]; ring
          _ ≤ Real.sqrt (Real.pi / u) * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / u) *
                ((1 / 4 : ℝ) * (u ^ 2)⁻¹ * Real.exp (-(1 / (4 * u)))) := by gcongr)).trans
      (setIntegral_mono_set hint (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
        mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
          (gMatern_nonneg zero_le_one zero_le_one (zero_lt_one.trans hu).le))
        (Eventually.of_forall fun _ (hu : _ ∈ Ioc (1 : ℝ) 2) ↦ hu.1))
  have hlo : 96 * Real.sqrt Real.pi * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2) ≤ (20000 : ℝ) * c_lo := by
    have : (0 : ℝ) ≤ Real.sqrt Real.pi * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2) := by positivity
    dsimp [c_lo]; nlinarith
  exact hlo.trans (mul_le_mul_of_nonneg_left hmono (by norm_num))

/-- **Strict-interior exterior counterexample**: at `d = 1`, `τ = 2`, `η = 5 > τ ^ (2 / 1) = 4`,
unit shape/scale/cutoff parameters, `ω₁ = 1`, and `ω₂ = 20000`, all parameters are strictly
positive and `1 < η ∧ η < τ ^ (2 / d)` fails (indeed `1 < η` and `τ ^ (2 / d) < η`), yet
`hybridHoleMaternKernel` is positive definite (`TauCeti.IsPositiveDefiniteSub`) on
`EuclideanSpace ℝ (Fin 1)`. -/
theorem not_new_thm_strict_exterior :
    (1 : ℕ) ≤ 1 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 20000 ∧ (0 : ℝ) < 2 ∧ (0 : ℝ) < 5 ∧
      (1 < (5 : ℝ) ∧ (2 : ℝ) ^ ((2 : ℝ) / (1 : ℕ)) < 5) ∧
      ¬ (1 < (5 : ℝ) ∧ (5 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) / (1 : ℕ))) ∧
      TauCeti.IsPositiveDefiniteSub (fun h : EuclideanSpace ℝ (Fin 1) ↦
        (hybridHoleMaternKernel 1 1 1 1 1 20000 1 1 2 5 h : ℂ)) := by
  refine ⟨le_rfl, one_pos, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  have hpd_head5 : TauCeti.IsPositiveDefiniteSub (fun h : EuclideanSpace ℝ (Fin 1) ↦
      ((2 * ∫ u in Ioc (0 : ℝ) 1, Real.exp (-u * 5 * ‖h‖ ^ 2) * gMatern 1 1 u : ℝ) : ℂ)) := by
    rw [show (fun h : EuclideanSpace ℝ (Fin 1) ↦ ((2 * ∫ u in Ioc (0 : ℝ) 1,
          Real.exp (-u * 5 * ‖h‖ ^ 2) * gMatern 1 1 u : ℝ) : ℂ)) =
        fun h ↦ (hybridGeneralKernel 2 0 1 1 (fun x u ↦ Real.exp (-u * 5 * ‖x‖ ^ 2))
          (fun x u ↦ Real.exp (-u * ‖x‖ ^ 2)) (gMatern 1 1) (gMatern 1 1) h : ℂ) from by
      ext h; simp [hybridGeneralKernel_def]]
    refine isPositiveDefiniteSub_hybridGeneralKernel (by norm_num) le_rfl
      (fun u hu ↦ gMatern_nonneg zero_le_one zero_le_one hu.1.le)
      (fun u hu ↦ gMatern_nonneg zero_le_one zero_le_one (zero_le_one.trans hu.le))
      (fun u hu ↦ by
        rw [show (fun h : EuclideanSpace ℝ (Fin 1) ↦ (Real.exp (-u * 5 * ‖h‖ ^ 2) : ℂ)) =
          fun h ↦ (Real.exp (-(5 * u) * ‖h‖ ^ 2) : ℂ) from by ext h; congr 2; ring]
        exact isPositiveDefiniteSub_exp_neg_mul_sq_norm (mul_nonneg (by norm_num) hu.1.le))
      (fun u hu ↦ isPositiveDefiniteSub_exp_neg_mul_sq_norm (zero_le_one.trans hu.le))
      (fun h ↦ (integrableOn_exp_neg_mul_gMatern_Ioc 1 one_pos one_pos (5 * ‖h‖ ^ 2)).congr_fun
        (fun u _ ↦ congrArg (· * gMatern 1 1 u) (congrArg Real.exp (by ring))) measurableSet_Ioc)
      (fun h ↦ integrableOn_exp_neg_sq_mul_gMatern_Ioi one_pos one_pos zero_le_one ‖h‖)
  have ht2 := fourierAtom_fin1_gaussian_term measurableSet_Ioc (fun _ (hu : _ ∈ Ioc 0 1) ↦ hu.1)
  have ht3 := fourierAtom_fin1_gaussian_term measurableSet_Ioi
    (fun _ (hu : _ ∈ Ioi 1) ↦ zero_lt_one.trans hu)
  let T₂ : EuclideanSpace ℝ (Fin 1) → ℝ := fun q ↦ ∫ u in Ioc (0 : ℝ) 1,
    Real.sqrt (Real.pi / u) * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / u) * gMatern 1 1 u
  let T₃ : EuclideanSpace ℝ (Fin 1) → ℝ := fun q ↦ ∫ u in Ioi (1 : ℝ),
    Real.sqrt (Real.pi / u) * Real.exp (-Real.pi ^ 2 * ‖q‖ ^ 2 / u) * gMatern 1 1 u
  let Φ : EuclideanSpace ℝ (Fin 1) → ℝ := fun q ↦ 20000 * T₃ q - T₂ q
  have hΦ_nn : ∀ q, 0 ≤ Φ q := fun q ↦
    sub_nonneg.mpr ((fin1_head_upper q).trans (fin1_tail_lower q))
  let μ := volume.withDensity (fun q ↦ ENNReal.ofReal (Φ q))
  have hmΦ : Measurable (fun q ↦ ENNReal.ofReal (Φ q)) :=
    ENNReal.measurable_ofReal.comp ((ht3.1.const_mul 20000).sub ht2.1)
  have hμ_fin : IsFiniteMeasure μ :=
    isFiniteMeasure_withDensity_ofReal ((ht3.2.1.const_mul 20000).sub ht2.2.1).hasFiniteIntegral
  have hpd_rem : TauCeti.IsPositiveDefiniteSub (fun h : EuclideanSpace ℝ (Fin 1) ↦
      ((20000 * (∫ u in Ioi (1 : ℝ), Real.exp (-u * ‖h‖ ^ 2) * gMatern 1 1 u) -
        (∫ u in Ioc (0 : ℝ) 1, Real.exp (-u * ‖h‖ ^ 2) * gMatern 1 1 u) : ℝ) : ℂ)) := by
    refine (TauCeti.continuous_and_isPositiveDefiniteSub_of_integral_fourierAtom_eq μ
      fun x ↦ ?_).2
    dsimp [μ]
    rw [integral_withDensity_eq_integral_toReal_smul₀ hmΦ.aemeasurable
        (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top),
      show (fun q : EuclideanSpace ℝ (Fin 1) ↦
          (ENNReal.ofReal (Φ q)).toReal • TauCeti.fourierAtom x q) =
        fun q ↦ (20000 : ℂ) * (TauCeti.fourierAtom x q * (T₃ q : ℂ)) -
          TauCeti.fourierAtom x q * (T₂ q : ℂ) from funext fun q ↦ by
        rw [ENNReal.toReal_ofReal (hΦ_nn q), Complex.real_smul]; dsimp [Φ]; push_cast; ring]
    have hint_c : ∀ {f : EuclideanSpace ℝ (Fin 1) → ℝ}, Measurable f → Integrable f →
        Integrable (fun q ↦ TauCeti.fourierAtom x q * (f q : ℂ)) := fun hm hf ↦
      hf.norm.mono' ((TauCeti.continuous_fourierAtom x).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.measurable.comp hm).aestronglyMeasurable) (ae_of_all _ fun q ↦
          by rw [norm_mul, TauCeti.norm_fourierAtom, one_mul, Complex.norm_real])
    rw [MeasureTheory.integral_sub ((hint_c ht3.1 ht3.2.1).const_mul 20000)
        (hint_c ht2.1 ht2.2.1), integral_const_mul, ht3.2.2 x, ht2.2.2 x]
    simp only [Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat]
  rw [show (fun h : EuclideanSpace ℝ (Fin 1) ↦
        (hybridHoleMaternKernel 1 1 1 1 1 20000 1 1 2 5 h : ℂ)) =
      fun h ↦ ((2 * ∫ u in Ioc (0 : ℝ) 1, Real.exp (-u * 5 * ‖h‖ ^ 2) * gMatern 1 1 u : ℝ) : ℂ) +
        ((20000 * (∫ u in Ioi (1 : ℝ), Real.exp (-u * ‖h‖ ^ 2) * gMatern 1 1 u) -
          (∫ u in Ioc (0 : ℝ) 1, Real.exp (-u * ‖h‖ ^ 2) * gMatern 1 1 u) : ℝ) : ℂ) from by
    ext h; rw [hybridHoleMaternKernel_eq_profile, hybridHoleMaternProfile_def,
      ← hybridHolePieceProfile_eq_sub_integrals one_pos one_pos one_pos,
      ← integral_Ioi_exp_neg_sq_mul_gMatern one_pos one_pos one_pos]
    simp only [one_mul, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
      Complex.ofReal_ofNat]; ring]
  exact hpd_head5.add hpd_rem

/-- Universal negation of the literal `iff` claim: even when `d ≥ 1` and all parameters are
strictly positive, `TauCeti.IsPositiveDefiniteSub` of `hybridHoleMaternKernel` on `ℝ^d` does not
imply `1 < η ∧ η < τ ^ (2 / d)`. -/
theorem not_new_thm_iff :
    ¬ ∀ (d : ℕ) (α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η : ℝ),
      1 ≤ d → 0 < α₁ → 0 < ν₁ → 0 < α₂ → 0 < ν₂ → 0 < ω₁ → 0 < ω₂ →
      0 < ξ₁ → 0 < ξ₂ → 0 < τ → 0 < η →
      (TauCeti.IsPositiveDefiniteSub (fun h : EuclideanSpace ℝ (Fin d) ↦
          (hybridHoleMaternKernel α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η h : ℂ)) ↔
        1 < η ∧ η < τ ^ ((2 : ℝ) / d)) := by
  intro hall
  obtain ⟨hd, h1, h20k, h2, h5, _, hnot, hpd⟩ := not_new_thm_strict_exterior
  exact hnot ((hall 1 1 1 1 1 1 20000 1 1 2 5 hd h1 h1 h1 h1 h1 h20k h1 h1 h2 h5).mp hpd)

end PositiveDefinitenessAndErrata

/-! ### 3. Mean-Square Differentiability Characterization -/

section MeanSquareDifferentiability

private lemma integrableOn_pow_mul_gMatern_Ioi_iff {α ν ξ : ℝ} (hα : 0 < α) (hν : 0 < ν)
    (hξ : 0 < ξ) (κ : ℕ) :
    IntegrableOn (fun u : ℝ ↦ u ^ κ * gMatern α ν u) (Ioi ξ) ↔ (κ : ℝ) < ν := by
  set β := 1 / (4 * α ^ 2); set C₂ := β ^ ν / Real.Gamma ν; set C₁ := C₂ * Real.exp (-β / ξ)
  have hβ : 0 < β := (by positivity); have hγ := Real.Gamma_pos_of_pos hν
  have hC₁ : 0 < C₁ := (by positivity)
  have hbd : ∀ u ∈ Ioi ξ, C₁ * u ^ ((κ : ℝ) - ν - 1) ≤ u ^ κ * gMatern α ν u ∧
      u ^ κ * gMatern α ν u ≤ C₂ * u ^ ((κ : ℝ) - ν - 1) := fun u hu ↦ by
    have hu0 := hξ.trans hu
    have heq : u ^ κ * gMatern α ν u = C₂ * Real.exp (-β / u) * u ^ ((κ : ℝ) - ν - 1) := by
      rw [gMatern_eq_invGamma hα ν u, ← Real.rpow_natCast u κ, ← show u ^ (κ : ℝ) * u ^ (-ν - 1) =
        u ^ ((κ : ℝ) - ν - 1) by rw [← Real.rpow_add hu0]; congr 1; ring]; dsimp [C₂]; ring
    have hlo : Real.exp (-β / ξ) ≤ Real.exp (-β / u) := Real.exp_le_exp.mpr
      (by rw [neg_div, neg_div]; linarith [div_le_div_of_nonneg_left hβ.le hξ hu.out.le])
    have hhi : Real.exp (-β / u) ≤ 1 :=
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hβ.le) hu0.le)
    rw [heq]; exact ⟨by dsimp [C₁, C₂]; gcongr, mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right (by positivity) hhi) (Real.rpow_nonneg hu0.le _)⟩
  refine ⟨fun hint ↦ ?_, fun hκ ↦ (((integrableOn_Ioi_rpow_iff (s := (κ : ℝ) - ν - 1) hξ).mpr
      (by linarith)).const_mul C₂).mono' ((measurable_id.pow_const κ).mul
      (measurable_gMatern α ν)).aestronglyMeasurable (ae_restrict_of_forall_mem measurableSet_Ioi
      fun u hu ↦ (Real.norm_of_nonneg (mul_nonneg (pow_nonneg (hξ.trans hu).le κ)
        (gMatern_nonneg hα.le hν.le (hξ.trans hu).le))).trans_le (hbd u hu).2)⟩
  linarith [(integrableOn_Ioi_rpow_iff (s := (κ : ℝ) - ν - 1) hξ).mp <|
    (hint.const_mul C₁⁻¹).mono' (measurable_id.pow_const _).aestronglyMeasurable
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
        (Real.norm_of_nonneg (Real.rpow_nonneg (hξ.trans hu).le _)).trans_le
          ((inv_mul_cancel_left₀ hC₁.ne' _).symm.trans_le
            (mul_le_mul_of_nonneg_left (hbd u hu).1 (inv_nonneg.mpr hC₁.le))))]

private lemma gaussianMixtureProfile_indicator {s : Set ℝ} (hs : MeasurableSet s)
    (hsub : s ⊆ Ioi 0) (f : ℝ → ℝ) (r : ℝ) :
    gaussianMixtureProfile (s.indicator f) r = ∫ u in s, Real.exp (-u * r ^ 2) * f u := by
  rw [gaussianMixtureProfile_def, show (fun u : ℝ ↦ Real.exp (-u * r ^ 2) * s.indicator f u) =
      s.indicator (fun u ↦ Real.exp (-u * r ^ 2) * f u) from funext fun u ↦ by
    by_cases hu : u ∈ s <;> simp [hu], setIntegral_indicator hs, inter_eq_right.mpr hsub]

/-- Radial derivative regularity at `0`: `hybridHoleMaternProfile` is `2 * κ`-times differentiable
at `0` if and only if `(κ : ℝ) < ν₂`. -/
theorem iteratedDifferentiableAt_hybridHoleMaternProfile_zero_iff
    {α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η : ℝ} (hα₁ : 0 < α₁) (hν₁ : 0 < ν₁) (hα₂ : 0 < α₂)
    (hν₂ : 0 < ν₂) (hω₂ : 0 < ω₂) (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂) (hη : 0 ≤ η) (κ : ℕ) :
    IteratedDifferentiableAt ℝ (2 * κ)
        (hybridHoleMaternProfile α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η) 0 ↔ (κ : ℝ) < ν₂ := by
  let g₁_t := (Ioc 0 ξ₁).indicator (gMatern α₁ ν₁)
  have hg₁_ioc : IntegrableOn (gMatern α₁ ν₁) (Ioc 0 ξ₁) := by
    simpa using integrableOn_exp_neg_mul_gMatern_Ioc ν₁ hα₁ hξ₁ 0
  have hind : ∀ {s : Set ℝ} (hs : MeasurableSet s), s ⊆ Ioi 0 → ∀ {g : ℝ → ℝ},
      IntegrableOn (s.indicator g) (Ioi 0) ↔ IntegrableOn g s := fun hs hs0 ↦
    (integrableOn_indicator_iff hs.nullMeasurableSet).trans (by rw [inter_eq_left.mpr hs0])
  have hmul : ∀ {s : Set ℝ} (g : ℝ → ℝ),
      (fun u : ℝ ↦ u ^ κ * s.indicator g u) = s.indicator (fun u ↦ u ^ κ * g u) :=
    fun {s} g ↦ funext fun u ↦ by by_cases hu : u ∈ s <;> simp [hu]
  have hcd_trunc : ContDiff ℝ (2 * κ) (gaussianMixtureProfile g₁_t) :=
    (contDiff_gaussianMixtureProfile_iff (fun u _ ↦ indicator_nonneg (fun _ (hv : _ ∈ Ioc 0 ξ₁) ↦
      gMatern_nonneg hα₁.le hν₁.le hv.1.le) u) ((hind measurableSet_Ioc
      Ioc_subset_Ioi_self).mpr hg₁_ioc) κ).mpr <| by
      rw [hmul, hind measurableSet_Ioc Ioc_subset_Ioi_self]
      exact integrableOn_pow_mul_Ioc hg₁_ioc κ
  let f₁ : ℝ → ℝ := fun r ↦ ω₁ * hybridHolePieceProfile α₁ ν₁ ξ₁ τ η r
  have hf₁_eq : f₁ = fun r ↦ ω₁ * (τ * gaussianMixtureProfile g₁_t (Real.sqrt η * r) -
      gaussianMixtureProfile g₁_t r) := funext fun r ↦ by
    dsimp [f₁]; rw [← hybridHolePieceProfile_eq_sub_integrals hα₁ hν₁ hξ₁ τ η r,
      gaussianMixtureProfile_indicator measurableSet_Ioc Ioc_subset_Ioi_self,
      gaussianMixtureProfile_indicator measurableSet_Ioc Ioc_subset_Ioi_self]
    simp_rw [mul_pow, Real.sq_sqrt hη, ← mul_assoc]
  have hf₁_diff : IteratedDifferentiableAt ℝ (2 * κ) f₁ 0 := (hf₁_eq ▸ contDiff_const.mul
    ((contDiff_const.mul (ContDiff.comp hcd_trunc (ContDiff.mul contDiff_const contDiff_id))).sub
      hcd_trunc)).contDiffAt.iteratedDifferentiableAt
  let g₂_t := (Ioi ξ₂).indicator (gMatern α₂ ν₂)
  have hsplit : hybridHoleMaternProfile α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η =
      fun r ↦ f₁ r + ω₂ * gaussianMixtureProfile g₂_t r := funext fun r ↦ by
    rw [hybridHoleMaternProfile_def, ← integral_Ioi_exp_neg_sq_mul_gMatern hα₂ hν₂ hξ₂ r,
      gaussianMixtureProfile_indicator measurableSet_Ioi (Ioi_subset_Ioi hξ₂.le)]
  have htail_iff : IteratedDifferentiableAt ℝ (2 * κ) (gaussianMixtureProfile g₂_t) 0 ↔
      (κ : ℝ) < ν₂ := by
    rw [iteratedDifferentiableAt_gaussianMixtureProfile_iff (fun u _ ↦ indicator_nonneg
        (fun _ (hv : _ ∈ Ioi ξ₂) ↦ gMatern_nonneg hα₂.le hν₂.le (hξ₂.le.trans hv.le)) u)
        ((hind measurableSet_Ioi (Ioi_subset_Ioi hξ₂.le)).mpr ((integrableOn_gMatern_Ioi hα₂
          hν₂).mono_set (Ioi_subset_Ioi hξ₂.le))) κ, hmul, hind measurableSet_Ioi
        (Ioi_subset_Ioi hξ₂.le)]
    exact integrableOn_pow_mul_gMatern_Ioi_iff hα₂ hν₂ hξ₂ κ
  rw [hsplit, ← htail_iff]
  refine ⟨fun htot ↦ ?_, fun htail ↦ hf₁_diff.add (htail.const_smul ω₂)⟩
  convert (htot.sub hf₁_diff).const_smul ω₂⁻¹ using 1; ext r; simp [smul_eq_mul, hω₂.ne']

/-- **Mean-square differentiability characterization**: a stationary square-integrable field `Z`
over a nontrivial real inner-product space `E` with constant mean and `hybridHoleMaternKernel`
covariance (`0 < ω₂`, `0 ≤ η`) is `κ`-times mean-square differentiable if and only if
`(κ : ℝ) < ν₂`. -/
theorem isMeanSquareDifferentiable_hybridHoleMatern_iff {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] {Z : E → Ω → ℝ} (hZ : ∀ x, MemLp (Z x) 2 P) {m : ℝ}
    (hm : ∀ x, ∫ ω, Z x ω ∂P = m) {α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η : ℝ}
    (hα₁ : 0 < α₁) (hν₁ : 0 < ν₁) (hα₂ : 0 < α₂) (hν₂ : 0 < ν₂) (hω₂ : 0 < ω₂)
    (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂) (hη : 0 ≤ η)
    (hcov : ∀ x y, cov[Z x, Z y; P] =
      hybridHoleMaternKernel α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η (x - y)) (κ : ℕ) :
    IsMeanSquareDifferentiable P Z κ ↔ (κ : ℝ) < ν₂ := by
  rw [isMeanSquareDifferentiable_iff_radial_covariance hZ hm hcov
    (hybridHoleMaternKernel_eq_profile α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η)
    (hybridHoleMaternProfile_neg α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η)]
  exact iteratedDifferentiableAt_hybridHoleMaternProfile_zero_iff hα₁ hν₁ hα₂ hν₂ hω₂ hξ₁ hξ₂ hη κ

/-- **Mean-square differentiability characterization** for the parsimonious Hybrid
Hole-Effect–Matérn covariance (`0 < ω`, `0 ≤ η`):
`IsMeanSquareDifferentiable P Z κ ↔ (κ : ℝ) < ν`. -/
theorem isMeanSquareDifferentiable_parsimoniousHM_iff {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] {Z : E → Ω → ℝ} (hZ : ∀ x, MemLp (Z x) 2 P) {m : ℝ}
    (hm : ∀ x, ∫ ω, Z x ω ∂P = m) {α ν ω ξ τ η : ℝ} (hα : 0 < α) (hν : 0 < ν)
    (hω : 0 < ω) (hξ : 0 < ξ) (hη : 0 ≤ η)
    (hcov : ∀ x y, cov[Z x, Z y; P] = parsimoniousHMKernel α ν ω ξ τ η (x - y)) (κ : ℕ) :
    IsMeanSquareDifferentiable P Z κ ↔ (κ : ℝ) < ν :=
  isMeanSquareDifferentiable_hybridHoleMatern_iff hZ hm hα hν hα hν hω hξ hξ hη hcov κ

end MeanSquareDifferentiability

/-! ### 4. Repaired Lower Bound, Erratum, Asymptotics, and Hole-Effect Witnesses -/

section LowerBoundAndHoleEffect

private lemma integral_Ioc_gMatern {α ν ξ : ℝ} (hα : 0 < α) (hν : 0 < ν) (hξ : 0 < ξ) :
    ∫ u in Ioc 0 ξ, gMatern α ν u = 1 - TauCeti.regularizedGamma ν (1 / (4 * ξ * α ^ 2)) := by
  have h0 := integral_Ioc_exp_neg_mul_gMatern hα hν hξ 0
  simp only [neg_zero, zero_mul, Real.exp_zero, one_mul, zero_div,
    Real.regularizedGeneralizedGamma_zero_right] at h0
  rw [h0, Real.regularizedUpperGamma_eq_one_sub hν]

/-- **Repaired sharp lower bound**: for positive parameters (`1 < η`, `0 ≤ ω₁, ω₂`),
`ω₁ * (τ * η) ^ (-(1 / (η - 1))) * ((1 - η) / η) *`
`(1 - TauCeti.regularizedGamma ν₁ (1 / (4 * ξ₁ * α₁ ^ 2)))` is a global lower bound for
`hybridHoleMaternProfile` on `ℝ`. -/
theorem hybridHoleMaternProfile_ge {α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η : ℝ}
    (hα₁ : 0 < α₁) (hν₁ : 0 < ν₁) (hα₂ : 0 < α₂) (hν₂ : 0 < ν₂) (hω₁ : 0 ≤ ω₁)
    (hω₂ : 0 ≤ ω₂) (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂) (hτ : 0 < τ) (hη : 1 < η) (r : ℝ) :
    ω₁ * (τ * η) ^ (-(1 / (η - 1))) * ((1 - η) / η) *
        (1 - TauCeti.regularizedGamma ν₁ (1 / (4 * ξ₁ * α₁ ^ 2))) ≤
      hybridHoleMaternProfile α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η r := by
  have hg₁ : IntegrableOn (gMatern α₁ ν₁) (Ioc 0 ξ₁) := by
    simpa using integrableOn_exp_neg_mul_gMatern_Ioc ν₁ hα₁ hξ₁ 0
  have hmono := setIntegral_mono_on (hg₁.const_mul ((τ * η) ^ (-(1 / (η - 1))) * ((1 - η) / η)))
    (integrableOn_holeGaussian_mul_gMatern_Ioc ν₁ hα₁ hξ₁ τ η r) measurableSet_Ioc
    fun u hu ↦ mul_le_mul_of_nonneg_right (holeGaussianProfile_ge_minimum hτ hη hu.1 r)
      (gMatern_nonneg hα₁.le hν₁.le hu.1.le)
  rw [integral_const_mul, integral_Ioc_gMatern hα₁ hν₁ hξ₁,
    hybridHolePieceProfile_eq_integral hα₁ hν₁ hξ₁] at hmono
  have htail : 0 ≤ maternProfile α₂ ν₂ r -
      Real.regularizedGeneralizedGamma ν₂ (1 / (4 * ξ₂ * α₂ ^ 2)) (r ^ 2 / (4 * α₂ ^ 2)) :=
    (integral_Ioi_exp_neg_sq_mul_gMatern hα₂ hν₂ hξ₂ r) ▸ setIntegral_nonneg measurableSet_Ioi
      fun u hu ↦ mul_nonneg (Real.exp_pos _).le
        (gMatern_nonneg hα₂.le hν₂.le (hξ₂.le.trans hu.le))
  rw [hybridHoleMaternProfile_def]
  linarith [mul_le_mul_of_nonneg_left hmono hω₁, mul_nonneg hω₂ htail]

/-- **Repaired sharp lower bound** for the parsimonious Hybrid Hole-Effect–Matérn profile. -/
theorem parsimoniousHMProfile_ge {α ν ω ξ τ η : ℝ} (hα : 0 < α) (hν : 0 < ν) (hω : 0 ≤ ω)
    (hξ : 0 < ξ) (hτ : 0 < τ) (hη : 1 < η) (r : ℝ) :
    ω * (τ * η) ^ (-(1 / (η - 1))) * ((1 - η) / η) *
        (1 - TauCeti.regularizedGamma ν (1 / (4 * ξ * α ^ 2))) ≤
      parsimoniousHMProfile α ν ω ξ τ η r :=
  hybridHoleMaternProfile_ge hα hν hα hν hω hω hξ hξ hτ hη r

/-- Asymptotic limit of the repaired lower bound as `ξ₁ → ∞`: it converges to
`ω₁ * (τ * η) ^ (-(1 / (η - 1))) * ((1 - η) / η)`. -/
theorem tendsto_hybridHoleMatern_lowerBound_xi_atTop (α₁ : ℝ) {ν₁ : ℝ} (hν₁ : 0 < ν₁)
    (ω₁ τ η : ℝ) :
    Tendsto (fun ξ₁ : ℝ ↦ ω₁ * (τ * η) ^ (-(1 / (η - 1))) * ((1 - η) / η) *
        (1 - TauCeti.regularizedGamma ν₁ (1 / (4 * ξ₁ * α₁ ^ 2))))
      atTop (𝓝 (ω₁ * (τ * η) ^ (-(1 / (η - 1))) * ((1 - η) / η))) := by
  simp_rw [← Real.regularizedUpperGamma_eq_one_sub hν₁]
  have harg : Tendsto (fun ξ₁ : ℝ ↦ 1 / (4 * ξ₁ * α₁ ^ 2)) atTop (𝓝 0) :=
    ((tendsto_inv_atTop_zero.const_mul (1 / (4 * α₁ ^ 2))).congr fun _ ↦ by ring).trans_eq
      (congrArg 𝓝 (mul_zero _))
  simpa [Real.regularizedUpperGamma_zero_right hν₁] using
    ((Real.continuous_regularizedUpperGamma ν₁).continuousAt.tendsto.comp harg).const_mul _

/-- Asymptotic limit of the repaired lower bound as `ξ₁ → 0+`: it vanishes. -/
theorem tendsto_hybridHoleMatern_lowerBound_xi_nhdsGT_zero {α₁ ν₁ : ℝ} (hα₁ : 0 < α₁)
    (hν₁ : 0 < ν₁) (ω₁ τ η : ℝ) :
    Tendsto (fun ξ₁ : ℝ ↦ ω₁ * (τ * η) ^ (-(1 / (η - 1))) * ((1 - η) / η) *
        (1 - TauCeti.regularizedGamma ν₁ (1 / (4 * ξ₁ * α₁ ^ 2)))) (𝓝[>] 0) (𝓝 0) := by
  simp_rw [← Real.regularizedUpperGamma_eq_one_sub hν₁]
  have harg : Tendsto (fun ξ₁ : ℝ ↦ 1 / (4 * ξ₁ * α₁ ^ 2)) (𝓝[>] 0) atTop :=
    (tendsto_inv_nhdsGT_zero.const_mul_atTop (by positivity : 0 < 1 / (4 * α₁ ^ 2))).congr
      fun _ ↦ by ring
  simpa using ((Real.tendsto_regularizedUpperGamma_atTop ν₁).comp harg).const_mul _

/-- Asymptotic limit of the repaired lower bound as `η → 1+` (when `1 ≤ τ`): it vanishes. -/
theorem tendsto_hybridHoleMatern_lowerBound_eta_nhdsGT_one {α₁ ν₁ ξ₁ τ : ℝ} (hτ : 1 ≤ τ)
    (ω₁ : ℝ) :
    Tendsto (fun η : ℝ ↦ ω₁ * (τ * η) ^ (-(1 / (η - 1))) * ((1 - η) / η) *
        (1 - TauCeti.regularizedGamma ν₁ (1 / (4 * ξ₁ * α₁ ^ 2)))) (𝓝[>] 1) (𝓝 0) := by
  have hfrac : Tendsto (fun η : ℝ ↦ (1 - η) / η) (𝓝[>] 1) (𝓝 0) := by
    have hc : ContinuousAt (fun η : ℝ ↦ (1 - η) / η) 1 :=
      (continuousAt_const.sub continuousAt_id).div continuousAt_id one_ne_zero
    simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
  set c := ω₁ * (1 - TauCeti.regularizedGamma ν₁ (1 / (4 * ξ₁ * α₁ ^ 2)))
  have hbd : ∀ᶠ η in 𝓝[>] (1 : ℝ), ‖ω₁ * (τ * η) ^ (-(1 / (η - 1))) * ((1 - η) / η) *
      (1 - TauCeti.regularizedGamma ν₁ (1 / (4 * ξ₁ * α₁ ^ 2)))‖ ≤ |c| * |(1 - η) / η| := by
    filter_upwards [self_mem_nhdsWithin] with η (hη : 1 < η)
    have hτη : 1 ≤ τ * η := one_le_mul_of_one_le_of_one_le hτ hη.le
    have hexp : (τ * η) ^ (-(1 / (η - 1))) ≤ 1 := (Real.rpow_neg (zero_le_one.trans hτη)
      _).trans_le (inv_le_one_of_one_le₀ (Real.one_le_rpow hτη (by positivity)))
    rw [Real.norm_eq_abs, show ω₁ * (τ * η) ^ (-(1 / (η - 1))) * ((1 - η) / η) *
        (1 - TauCeti.regularizedGamma ν₁ (1 / (4 * ξ₁ * α₁ ^ 2))) =
      c * ((1 - η) / η) * (τ * η) ^ (-(1 / (η - 1))) by dsimp [c]; ring,
      abs_mul, abs_mul, abs_of_nonneg (Real.rpow_nonneg (zero_le_one.trans hτη) _)]
    exact mul_le_of_le_one_right (by positivity) hexp
  exact squeeze_zero_norm' hbd (by simpa using hfrac.abs.const_mul |c|)

private lemma tail_matern_integral_le {α₂ ν₂ ξ₂ : ℝ} (hα₂ : 0 < α₂) (hν₂ : 0 < ν₂)
    (hξ₂ : 0 < ξ₂) (r : ℝ) :
    ∫ u in Ioi ξ₂, Real.exp (-u * r ^ 2) * gMatern α₂ ν₂ u ≤ Real.exp (-ξ₂ * r ^ 2) := by
  have hmono := setIntegral_mono_on (integrableOn_exp_neg_sq_mul_gMatern_Ioi hα₂ hν₂ hξ₂.le r)
    (((integrableOn_gMatern_Ioi hα₂ hν₂).mono_set (Ioi_subset_Ioi hξ₂.le)).const_mul
      (Real.exp (-ξ₂ * r ^ 2))) measurableSet_Ioi fun u hu ↦ mul_le_mul_of_nonneg_right
      (Real.exp_le_exp.mpr (by nlinarith [hu.out, sq_nonneg r]))
      (gMatern_nonneg hα₂.le hν₂.le (hξ₂.le.trans hu.le))
  have hmass2 : ∫ u in Ioi ξ₂, gMatern α₂ ν₂ u ≤ 1 :=
    (setIntegral_mono_set (integrableOn_gMatern_Ioi hα₂ hν₂) (ae_restrict_of_forall_mem
      measurableSet_Ioi fun u hu ↦ gMatern_nonneg hα₂.le hν₂.le hu.le) (Eventually.of_forall
      fun _ (hu : _ ∈ Ioi ξ₂) ↦ hξ₂.trans hu)).trans (integral_gMatern_Ioi_eq_one hα₂ hν₂).le
  rw [integral_const_mul] at hmono
  exact hmono.trans (mul_le_of_le_one_right (Real.exp_pos _).le hmass2)

private lemma holeGaussian_two_two_eq (u r : ℝ) :
    holeGaussianProfile 2 2 u r = 2 * (Real.exp (-u * r ^ 2)) ^ 2 - Real.exp (-u * r ^ 2) := by
  rw [holeGaussianProfile_eq, show -u * 2 * r ^ 2 = ((2 : ℕ) : ℝ) * (-u * r ^ 2) by
    push_cast; ring, Real.exp_nat_mul]

private lemma setIntegral_Ioc_split {ξ : ℝ} {g : ℝ → ℝ} (hg : IntegrableOn g (Ioc 0 ξ))
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ ξ) :
    ∫ u in Ioc 0 b, g u = (∫ u in Ioc 0 a, g u) + ∫ u in Ioc a b, g u := by
  rw [← Ioc_union_Ioc_eq_Ioc ha hab, setIntegral_union (Ioc_disjoint_Ioc_of_le le_rfl)
    measurableSet_Ioc (hg.mono_set (Ioc_subset_Ioc_right (hab.trans hb)))
    (hg.mono_set ((Ioc_subset_Ioc_right hb).trans' (Ioc_subset_Ioc_left ha)))]

private lemma hybridHoleMaternProfile_lt_neg_threshold {α₁ α₂ ξ₁ ξ₂ r : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂) (hr : 0 < r)
    (hβr : 1 / (4 * α₁ ^ 2) * r ^ 2 = 16) (h4r : 4 / r ^ 2 ≤ ξ₁) (hξ₂r : 16 ≤ ξ₂ * r ^ 2) :
    hybridHoleMaternProfile α₁ 1 α₂ 1 1 1 ξ₁ ξ₂ 2 2 r < -(1 / 30000 : ℝ) := by
  set β₁ := 1 / (4 * α₁ ^ 2); set u₁ := 1 / r ^ 2; set u₂ := 2 / r ^ 2; set u₃ := 4 / r ^ 2
  have hu₁ : 0 < u₁ := (by positivity)
  have hu₁₂ : u₁ ≤ u₂ := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg r)
  have hu₂₃ : u₂ ≤ u₃ := div_le_div_of_nonneg_right (by norm_num) (sq_nonneg r)
  have hu₂ := hu₁.trans_le hu₁₂; have hu₃ := hu₂.trans_le hu₂₃
  have hg₁ : IntegrableOn (gMatern α₁ 1) (Ioc 0 ξ₁) := by
    simpa using integrableOn_exp_neg_mul_gMatern_Ioc 1 hα₁ hξ₁ 0
  let f : ℝ → ℝ := fun u ↦ holeGaussianProfile 2 2 u r * gMatern α₁ 1 u
  have hf := integrableOn_holeGaussian_mul_gMatern_Ioc 1 hα₁ hξ₁ 2 2 r
  have hmass : ∀ {a : ℝ} (ha : 0 < a), ∫ u in Ioc 0 a, gMatern α₁ 1 u = Real.exp (-(β₁ / a)) :=
    fun ha ↦ by rw [integral_Ioc_gMatern hα₁ one_pos ha, ← Real.regularizedUpperGamma_eq_one_sub
      one_pos, Real.regularizedUpperGamma_one_left (by positivity)]; dsimp [β₁]; congr 2; ring
  have hI1 : ∫ u in Ioc 0 u₁, f u ≤ Real.exp (-16) := by
    have hle := setIntegral_mono_on (hf.mono_set (Ioc_subset_Ioc_right (hu₁₂.trans
      (hu₂₃.trans h4r)))) (hg₁.mono_set (Ioc_subset_Ioc_right (hu₁₂.trans (hu₂₃.trans h4r))))
      measurableSet_Ioc fun u hu ↦ by
        have ht0 : 0 ≤ Real.exp (-u * r ^ 2) := (Real.exp_pos _).le
        have ht1 : Real.exp (-u * r ^ 2) ≤ 1 :=
          Real.exp_le_one_iff.mpr (by nlinarith [hu.1, sq_nonneg r])
        rw [holeGaussian_two_two_eq]; exact (mul_le_mul_of_nonneg_right (by nlinarith)
          (gMatern_nonneg hα₁.le zero_le_one hu.1.le)).trans_eq (one_mul _)
    rwa [hmass hu₁, show β₁ / u₁ = 16 by
      dsimp [β₁, u₁]; rw [div_div_eq_mul_div, div_one]; exact hβr] at hle
  have hnonpos : ∀ {a b : ℝ}, 0 ≤ a → 1 ≤ a * r ^ 2 → ∫ u in Ioc a b, f u ≤ 0 :=
    fun ha _ ↦ setIntegral_nonpos measurableSet_Ioc fun u h ↦ by
      have ht0 : 0 ≤ Real.exp (-u * r ^ 2) := (Real.exp_pos _).le
      have ht2 : Real.exp (-u * r ^ 2) ≤ 1 / 2 := (Real.exp_le_exp.mpr
        (by nlinarith [h.1, sq_nonneg r] : -u * r ^ 2 ≤ -1)).trans <| by
          rw [Real.exp_neg, ← one_div]
          exact (one_div_lt_one_div_of_lt zero_lt_two (by linarith [Real.exp_one_gt_d9])).le
      dsimp [f]; rw [holeGaussian_two_two_eq]; exact mul_nonpos_of_nonpos_of_nonneg
        (by nlinarith) (gMatern_nonneg hα₁.le zero_le_one (ha.trans h.1.le))
  have hI2 : ∫ u in Ioc u₁ u₂, f u ≤ 0 :=
    hnonpos hu₁.le (by dsimp [u₁]; rw [one_div_mul_cancel (pow_ne_zero 2 hr.ne')])
  have hI4 : ∫ u in Ioc u₃ ξ₁, f u ≤ 0 :=
    hnonpos hu₃.le (by dsimp [u₃]; rw [div_mul_cancel₀ _ (pow_ne_zero 2 hr.ne')]; norm_num)
  have he2 : (6 : ℝ) < Real.exp 2 := by
    have := Real.exp_one_gt_d9
    rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]; nlinarith
  have hI3 : ∫ u in Ioc u₂ u₃, f u ≤
      -(2 / 3 : ℝ) * Real.exp (-4) * (Real.exp (-4) - Real.exp (-8)) := by
    have hm23 : ∫ u in Ioc u₂ u₃, gMatern α₁ 1 u = Real.exp (-4) - Real.exp (-8) := by
      have h := setIntegral_Ioc_split hg₁ hu₂.le hu₂₃ h4r
      rw [hmass hu₂, hmass hu₃, show β₁ / u₂ = 8 by
          (dsimp [β₁, u₂]; rw [div_div_eq_mul_div, hβr]; norm_num),
        show β₁ / u₃ = 4 by (dsimp [β₁, u₃]; rw [div_div_eq_mul_div, hβr]; norm_num)] at h
      linarith
    have hle := setIntegral_mono_on
      (hf.mono_set ((Ioc_subset_Ioc_right h4r).trans' (Ioc_subset_Ioc_left hu₂.le)))
      ((hg₁.mono_set ((Ioc_subset_Ioc_right h4r).trans' (Ioc_subset_Ioc_left hu₂.le))).const_mul
        (-(2 / 3 : ℝ) * Real.exp (-4))) measurableSet_Ioc fun u hu ↦ by
        have h2r : u₂ * r ^ 2 = 2 := by dsimp [u₂]; field_simp [hr.ne']
        have h4r' : u₃ * r ^ 2 = 4 := by dsimp [u₃]; field_simp [hr.ne']
        have hu2r : 2 ≤ u * r ^ 2 := by nlinarith [hu.1, sq_nonneg r]
        have hu4r : u * r ^ 2 ≤ 4 := by nlinarith [hu.2, sq_nonneg r]
        have ht0 : 0 ≤ Real.exp (-u * r ^ 2) := (Real.exp_pos _).le
        have htlo : Real.exp (-4) ≤ Real.exp (-u * r ^ 2) := Real.exp_le_exp.mpr (by linarith)
        have hthi : Real.exp (-u * r ^ 2) ≤ 1 / 6 :=
          (Real.exp_le_exp.mpr (by linarith : -u * r ^ 2 ≤ -2)).trans <| by
            rw [Real.exp_neg, ← one_div]; exact (one_div_lt_one_div_of_lt (by norm_num) he2).le
        rw [holeGaussian_two_two_eq]; exact mul_le_mul_of_nonneg_right (by nlinarith)
          (gMatern_nonneg hα₁.le zero_le_one (hu₂.trans hu.1).le)
    rwa [integral_const_mul, hm23] at hle
  have htail := (tail_matern_integral_le hα₂ one_pos hξ₂ r).trans
    (Real.exp_le_exp.mpr (by linarith : -ξ₂ * r ^ 2 ≤ -16))
  have he4 : (1 / 55 : ℝ) < Real.exp (-4) := by
    rw [Real.exp_neg, ← one_div, show (4 : ℝ) = ((4 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact one_div_lt_one_div_of_lt (by positivity) ((pow_lt_pow_left₀ (by
      linarith [Real.exp_one_lt_d9] : Real.exp 1 < 2.72) (Real.exp_pos _).le (by decide)).trans
      (by norm_num))
  have he8 : Real.exp (-8) < 1 / 2800 := by
    rw [Real.exp_neg, ← one_div, show (8 : ℝ) = ((8 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact one_div_lt_one_div_of_lt (by norm_num) ((by norm_num : (2800 : ℝ) < (2.7 : ℝ) ^ 8).trans
      (pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide)))
  have he16 : Real.exp (-16) < 1 / 7840000 := by
    rw [show (-16 : ℝ) = ((2 : ℕ) : ℝ) * (-8) by norm_num, Real.exp_nat_mul]
    exact (pow_lt_pow_left₀ he8 (Real.exp_pos _).le (by decide)).trans_le (by norm_num)
  have hmid : (1 / 5000 : ℝ) < (2 / 3 : ℝ) * Real.exp (-4) * (Real.exp (-4) - Real.exp (-8)) :=
    (by norm_num : (1 / 5000 : ℝ) < (2 / 3) * (1 / 55) * ((1 / 55 : ℝ) - 1 / 2800)).trans
      (by gcongr)
  rw [hybridHoleMaternProfile_eq_integrals hα₁ one_pos hα₂ one_pos hξ₁ hξ₂, one_mul, one_mul,
    setIntegral_Ioc_split hf hu₃.le h4r le_rfl, setIntegral_Ioc_split hf hu₂.le hu₂₃ h4r,
    setIntegral_Ioc_split hf hu₁.le hu₁₂ (hu₂₃.trans h4r)]; linarith

/-- **Concrete disproof of the literal lower bound**: at `α₁ = 100, ν₁ = 1, α₂ = 1, ν₂ = 1`,
`ω₁ = ω₂ = ξ₁ = ξ₂ = 1, τ = 2, η = 2`, and `h = 800`, all positivity hypotheses and
`1 < η < τ ^ (2 / 1)` hold, yet `hybridHoleMaternProfile` violates the literal bound containing
`1 - TauCeti.regularizedGamma 1 (100 / 1)`. -/
theorem not_literal_lower_bound :
    (0 : ℝ) < 100 ∧ (0 : ℝ) < 1 ∧ (0 : ℝ) < 2 ∧
      (1 < (2 : ℝ) ∧ (2 : ℝ) < (2 : ℝ) ^ ((2 : ℝ) / 1)) ∧ (0 : ℝ) ≤ 800 ∧
      hybridHoleMaternProfile 100 1 1 1 1 1 1 1 2 2 800 <
        1 * ((2 : ℝ) * 2) ^ (-(1 / ((2 : ℝ) - 1))) * ((1 - 2) / 2) *
          (1 - TauCeti.regularizedGamma 1 (100 / 1)) := by
  refine ⟨by norm_num, one_pos, by norm_num, by norm_num, by norm_num, ?_⟩
  have h_lhs := hybridHoleMaternProfile_lt_neg_threshold (α₁ := 100) (α₂ := 1) (ξ₁ := 1)
    (ξ₂ := 1) (r := 800) (by norm_num) one_pos one_pos one_pos (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  have h_rhs : (1 : ℝ) * (2 * 2) ^ (-(1 / ((2 : ℝ) - 1))) * ((1 - 2) / 2) *
        (1 - TauCeti.regularizedGamma 1 (100 / 1)) = -(1 / 8 : ℝ) * Real.exp (-100) := by
    rw [show (100 / 1 : ℝ) = 100 by norm_num, ← Real.regularizedUpperGamma_eq_one_sub one_pos,
      Real.regularizedUpperGamma_one_left (by norm_num), show (1 : ℝ) / (2 - 1) = 1 by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num
  have he_neg100 : Real.exp (-100) < 1 / 10000 := by
    rw [Real.exp_neg, ← one_div]; refine one_div_lt_one_div_of_lt (by norm_num) ?_
    rw [show (100 : ℝ) = ((100 : ℕ) : ℝ) * 1 by norm_num, Real.exp_nat_mul]
    exact (by norm_num : (10000 : ℝ) < (2 : ℝ) ^ 100).trans
      (pow_lt_pow_left₀ (by linarith [Real.exp_one_gt_d9]) (by norm_num) (by decide))
  rw [h_rhs]; linarith

/-- Universal negation of the literal lower bound containing `α₁ / ξ₁`, even under strict
positivity of all parameters, `1 < η < τ ^ 2`, and `0 ≤ h`. -/
theorem not_forall_literal_lower_bound :
    ¬ ∀ (α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η h : ℝ),
      0 < α₁ → 0 < ν₁ → 0 < α₂ → 0 < ν₂ → 0 < ω₁ → 0 < ω₂ →
      0 < ξ₁ → 0 < ξ₂ → 0 < τ → 1 < η → η < τ ^ ((2 : ℝ) / 1) → 0 ≤ h →
      ω₁ * (τ * η) ^ (-(1 / (η - 1))) * ((1 - η) / η) *
          (1 - TauCeti.regularizedGamma ν₁ (α₁ / ξ₁)) ≤
        hybridHoleMaternProfile α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η h := by
  intro hall; obtain ⟨h100, h1, h2, ⟨hη1, hη2⟩, hh, _⟩ := not_literal_lower_bound
  linarith [hall 100 1 1 1 1 1 1 1 2 2 800 h100 h1 h1 h1 h1 h1 h1 h1 h2 hη1 hη2 hh]

/-- Concrete hole-effect negativity witness for the valid parsimonious model
(`α = ν = ω = ξ = 1, τ = 2, η = 2` at `r = 8`). -/
theorem parsimoniousHMProfile_witness_neg : parsimoniousHMProfile 1 1 1 1 2 2 8 < 0 := by
  rw [parsimoniousHMProfile_def]
  exact (hybridHoleMaternProfile_lt_neg_threshold (α₁ := 1) (α₂ := 1) (ξ₁ := 1) (ξ₂ := 1) (r := 8)
    one_pos one_pos one_pos one_pos (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)).trans (by norm_num)

/-- Existence of negative values for the parsimonious Hybrid Hole-Effect–Matérn covariance
profile at unit parameters and `τ = 2, η = 2`. -/
theorem exists_parsimoniousHMProfile_neg :
    ∃ r : ℝ, parsimoniousHMProfile 1 1 1 1 2 2 r < 0 := ⟨8, parsimoniousHMProfile_witness_neg⟩

/-- **General hole-effect negativity**: for any positive parameters (`0 < ω₁, 0 ≤ ω₂, 0 ≤ τ,
1 < η`), `hybridHoleMaternProfile` attains strictly negative values for sufficiently large `r`. -/
theorem exists_hybridHoleMaternProfile_neg {α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η : ℝ}
    (hα₁ : 0 < α₁) (hν₁ : 0 < ν₁) (hα₂ : 0 < α₂) (hν₂ : 0 < ν₂)
    (hω₁ : 0 < ω₁) (hω₂ : 0 ≤ ω₂) (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂)
    (hτ : 0 ≤ τ) (hη : 1 < η) :
    ∃ r : ℝ, hybridHoleMaternProfile α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ τ η r < 0 := by
  set β₁ := 1 / (4 * α₁ ^ 2); set sβ := Real.sqrt β₁; set k := (η + 1) / 2
  set δ := Real.sqrt k; set ε := (η - 1) / (2 * η)
  have hβ₁ : 0 < β₁ := (by positivity); have hsβ : 0 < sβ := Real.sqrt_pos.mpr hβ₁
  have hk : 1 < k := by dsimp [k]; linarith
  have hδ : 1 < δ := Real.lt_sqrt_of_sq_lt (by simpa using hk)
  have hε0 : 0 < ε := by positivity
  have hε_eq : (1 - ε) * η = k := by dsimp [ε, k]; field_simp [(zero_lt_one.trans hη).ne']; ring
  let geps : ℝ → ℝ := fun u ↦ β₁ ^ ν₁ / Real.Gamma ν₁ * u ^ (-ν₁ - 1) * Real.exp (-ε * β₁ / u)
  set Cg := ∫ u in Ioc 0 ξ₁, geps u; have hγ := Real.Gamma_pos_of_pos hν₁
  have hCg : IntegrableOn geps (Ioc 0 ξ₁) := IntegrableOn.congr_fun
    ((Real.integrableOn_exp_neg_mul_invGamma_kernel_Ioc ν₁ 0 (mul_pos hε0 hβ₁) hξ₁).const_mul
      (β₁ ^ ν₁ / (ε * β₁) ^ ν₁)) (fun u _ ↦ by
      simp only [geps, neg_zero, zero_mul, Real.exp_zero, one_mul,
        show -(ε * β₁) / u = -ε * β₁ / u by ring]
      field_simp [hγ.ne', (Real.rpow_pos_of_pos (mul_pos hε0 hβ₁) _).ne']) measurableSet_Ioc
  have hCg_nn : 0 ≤ Cg := setIntegral_nonneg measurableSet_Ioc fun u hu ↦ by
    have := hu.1; dsimp [geps]; positivity
  set a := (2 * δ - (δ + 1)) * sβ; set c₀ := ω₁ * (β₁ ^ ν₁ / Real.Gamma ν₁ * ((δ - 1) / δ))
  have ha : 0 < a := mul_pos (by linarith) hsβ
  have hc₀ : 0 < c₀ := mul_pos hω₁ (mul_pos (div_pos (Real.rpow_pos_of_pos hβ₁ _) hγ)
    (div_pos (sub_pos.mpr hδ) (by linarith)))
  have hlim1 : Tendsto (fun r : ℝ ↦ (ω₁ * τ * Cg) * Real.exp (-a * r)) atTop (𝓝 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr ha))).const_mul _
  have hlim2 :
      Tendsto (fun r : ℝ ↦ ω₂ * Real.exp (-ξ₂ * r ^ 2 + (δ + 1) * sβ * r)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_
      (by simpa using (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).const_mul ω₂)
    filter_upwards [eventually_ge_atTop (((δ + 1) * sβ + 1) / ξ₂),
      eventually_ge_atTop (0 : ℝ)] with r hr hr0
    rw [Real.norm_of_nonneg (mul_nonneg hω₂ (Real.exp_pos _).le)]
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
      (by have h1 : (δ + 1) * sβ + 1 ≤ r * ξ₂ := (div_le_iff₀ hξ₂).mp hr; nlinarith)) hω₂
  obtain ⟨R₀, hR₀⟩ := (Metric.tendsto_atTop.mp (by simpa using hlim1.add hlim2)) c₀ hc₀
  set R := max (max R₀ 1) (max (δ * sβ) (δ * sβ / ξ₁))
  have hR : 0 < R := zero_lt_one.trans_le ((le_max_right R₀ 1).trans (le_max_left _ _))
  have hRδ : δ * sβ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have hRξ : δ * sβ / R ≤ ξ₁ := (div_le_iff₀ hR).mpr
    (((div_le_iff₀ hξ₁).mp ((le_max_right _ _).trans (le_max_right _ _))).trans_eq (mul_comm _ _))
  have hterm1 : ∫ u in Ioc 0 ξ₁, Real.exp (-u * η * R ^ 2) * gMatern α₁ ν₁ u ≤
      Real.exp (-2 * δ * sβ * R) * Cg := by
    refine (setIntegral_mono_on ((integrableOn_exp_neg_mul_gMatern_Ioc ν₁ hα₁ hξ₁
      (η * R ^ 2)).congr_fun (fun u _ ↦ congrArg (· * gMatern α₁ ν₁ u) (congrArg Real.exp
      (by ring))) measurableSet_Ioc) (hCg.const_mul _) measurableSet_Ioc fun u hu ↦ ?_).trans_eq
      (integral_const_mul _ _)
    have hu0 := hu.1; rw [gMatern_eq_invGamma hα₁ ν₁ u]
    have hε1 : 0 < 1 - ε := by dsimp [ε]; rw [sub_pos, div_lt_one (by linarith)]; linarith
    have hsq := two_mul_le_add_sq (Real.sqrt (u * η * R ^ 2)) (Real.sqrt ((1 - ε) * β₁ / u))
    rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), mul_assoc, ← Real.sqrt_mul
      (by positivity), show (u * η * R ^ 2) * ((1 - ε) * β₁ / u) = (δ * sβ * R) ^ 2 by
        rw [mul_pow, mul_pow, Real.sq_sqrt (zero_le_one.trans hk.le), Real.sq_sqrt hβ₁.le,
          ← hε_eq]; field_simp [hu0.ne'], Real.sqrt_sq (by positivity)] at hsq
    refine (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by linarith :
      -(u * η * R ^ 2 + (1 - ε) * β₁ / u) ≤ -2 * δ * sβ * R)) (by positivity)).trans_eq' ?_
    rw [show -(u * η * R ^ 2 + (1 - ε) * β₁ / u) = -u * η * R ^ 2 + -(1 - ε) * β₁ / u by ring,
      Real.exp_add, show Real.exp (-β₁ / u) = Real.exp (-(1 - ε) * β₁ / u) *
        Real.exp (-ε * β₁ / u) by rw [← Real.exp_add]; congr 1; ring]; ring
  have hterm2 : c₀ * Real.exp (-(δ + 1) * sβ * R) ≤
      ω₁ * ∫ u in Ioc 0 ξ₁, Real.exp (-u * R ^ 2) * gMatern α₁ ν₁ u := by
    set u₁ := sβ / R; set u₂ := δ * sβ / R
    have hhi : IntegrableOn (fun u ↦ Real.exp (-u * R ^ 2) * gMatern α₁ ν₁ u) (Ioc 0 ξ₁) :=
      (integrableOn_exp_neg_mul_gMatern_Ioc ν₁ hα₁ hξ₁ (R ^ 2)).congr_fun
        (fun u _ ↦ congrArg (· * gMatern α₁ ν₁ u) (congrArg Real.exp (by ring))) measurableSet_Ioc
    have hu2_inv : u₂⁻¹ = R / (δ * sβ) := by dsimp [u₂]; rw [inv_div]
    have hpow_ge : R / (δ * sβ) ≤ u₂ ^ (-ν₁ - 1) := by
      have h := Real.rpow_le_rpow_of_exponent_le (x := u₂⁻¹)
        (by rw [hu2_inv, one_le_div (by positivity)]; exact hRδ) (by linarith : 1 ≤ ν₁ + 1)
      rwa [Real.rpow_one, Real.inv_rpow (by positivity), ← Real.rpow_neg (by positivity),
        show -(ν₁ + 1) = -ν₁ - 1 by ring, hu2_inv] at h
    set m₀ := (β₁ ^ ν₁ / Real.Gamma ν₁) * (R / (δ * sβ)) * Real.exp (-(δ + 1) * sβ * R)
    have hsub2 : (u₂ - u₁) * m₀ ≤ ∫ u in Ioc 0 ξ₁, Real.exp (-u * R ^ 2) * gMatern α₁ ν₁ u :=
      ((by rw [setIntegral_const, Real.volume_real_Ioc_of_le (div_le_div_of_nonneg_right
          (le_mul_of_one_le_left hsβ.le hδ.le) hR.le), smul_eq_mul] :
          (u₂ - u₁) * m₀ = ∫ _ in Ioc u₁ u₂, m₀).trans_le (setIntegral_mono_on
        (integrableOn_const measure_Ioc_lt_top.ne) (hhi.mono_set fun _ hu ↦
          ⟨(by positivity : 0 < u₁).trans hu.1, hu.2.trans hRξ⟩) measurableSet_Ioc fun u hu ↦ by
          have hu0 := (by positivity : 0 < u₁).trans hu.1
          have h1 : u * R ^ 2 ≤ δ * sβ * R := (mul_le_mul_of_nonneg_right hu.2
            (sq_nonneg R)).trans_eq (by dsimp [u₂]; field_simp [hR.ne'])
          have h2 : β₁ / u ≤ sβ * R := (div_le_div_of_nonneg_left hβ₁.le (by positivity)
            hu.1.le).trans_eq (by dsimp [u₁]; rw [show β₁ = sβ ^ 2 from
              (Real.sq_sqrt hβ₁.le).symm]; field_simp [hsβ.ne'])
          have hpow := hpow_ge.trans (Real.rpow_le_rpow_of_nonpos hu0 hu.2 (by linarith))
          have hexp := Real.exp_le_exp.mpr (by linarith : -(δ + 1) * sβ * R ≤ -u * R ^ 2 - β₁ / u)
          rw [gMatern_eq_invGamma hα₁ ν₁ u]; exact (show m₀ ≤ (β₁ ^ ν₁ / Real.Gamma ν₁) *
            u ^ (-ν₁ - 1) * Real.exp (-u * R ^ 2 - β₁ / u) by dsimp [m₀]; gcongr).trans_eq (by
              rw [show -u * R ^ 2 - β₁ / u = -u * R ^ 2 + -(1 / (4 * α₁ ^ 2)) / u by
                dsimp [β₁]; ring, Real.exp_add]; dsimp [β₁]; ring))).trans
        (setIntegral_mono_set hhi (ae_restrict_of_forall_mem measurableSet_Ioc fun u hu ↦
          mul_nonneg (Real.exp_pos _).le (gMatern_nonneg hα₁.le hν₁.le hu.1.le))
          (Eventually.of_forall fun _ hu ↦ ⟨(by positivity : 0 < u₁).trans hu.1, hu.2.trans hRξ⟩))
    refine (le_of_eq ?_).trans (mul_le_mul_of_nonneg_left hsub2 hω₁.le)
    dsimp [c₀, m₀, u₂, u₁]; field_simp [hR.ne', hsβ.ne', hδ.ne']
  have htail := tail_matern_integral_le hα₂ hν₂ hξ₂ R
  have hR₀' := hR₀ R ((le_max_left R₀ 1).trans (le_max_left _ _))
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hR₀'
  refine ⟨R, ?_⟩
  rw [hybridHoleMaternProfile_def, ← hybridHolePieceProfile_eq_sub_integrals hα₁ hν₁ hξ₁,
    ← integral_Ioi_exp_neg_sq_mul_gMatern hα₂ hν₂ hξ₂]
  have h1 := mul_le_mul_of_nonneg_left hterm1 (mul_nonneg hω₁.le hτ)
  have h2 := mul_le_mul_of_nonneg_left htail hω₂
  rw [show Real.exp (-2 * δ * sβ * R) = Real.exp (-(a * R)) * Real.exp (-(δ + 1) * sβ * R) by
    rw [← Real.exp_add]; congr 1; dsimp [a]; ring] at h1
  rw [show Real.exp (-ξ₂ * R ^ 2) = Real.exp (-(ξ₂ * R ^ 2) + (δ + 1) * sβ * R) *
    Real.exp (-(δ + 1) * sβ * R) by rw [← Real.exp_add]; congr 1; ring] at h2
  calc ω₁ * (τ * (∫ u in Ioc 0 ξ₁, Real.exp (-u * η * R ^ 2) * gMatern α₁ ν₁ u) -
          ∫ u in Ioc 0 ξ₁, Real.exp (-u * R ^ 2) * gMatern α₁ ν₁ u) +
        ω₂ * ∫ u in Ioi ξ₂, Real.exp (-u * R ^ 2) * gMatern α₂ ν₂ u
      ≤ ω₁ * τ * (Real.exp (-(a * R)) * Real.exp (-(δ + 1) * sβ * R) * Cg) - c₀ *
          Real.exp (-(δ + 1) * sβ * R) + ω₂ * (Real.exp (-(ξ₂ * R ^ 2) + (δ + 1) * sβ * R) *
          Real.exp (-(δ + 1) * sβ * R)) := by linarith
    _ = (ω₁ * τ * Cg * Real.exp (-(a * R)) + ω₂ * Real.exp (-(ξ₂ * R ^ 2) + (δ + 1) * sβ * R) -
          c₀) * Real.exp (-(δ + 1) * sβ * R) := by ring
    _ < 0 := mul_neg_of_neg_of_pos (sub_neg.mpr hR₀') (Real.exp_pos _)

/-- **Canonical Gaussian random-field witness** on `ℝ^1` exhibiting both negative covariance
(hole effect at distance `8`) and exact Matérn-order mean-square differentiability (`0`-times
differentiable, failing `1`-time differentiability for `ν = 1`). -/
theorem exists_gaussianProcessLaw_parsimoniousHM_holeEffect :
    let K : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ :=
      fun x y ↦ parsimoniousHMKernel 1 1 1 1 2 2 (x - y)
    let hK : IsCovarianceKernel K := isCovarianceKernel_parsimoniousHMKernel le_rfl one_pos
      one_pos zero_le_one one_pos (by norm_num) (by norm_num) (by norm_num)
    let P := gaussianProcessLaw (0 : EuclideanSpace ℝ (Fin 1) → ℝ) K hK
    let x₀ : EuclideanSpace ℝ (Fin 1) := (8 : ℝ) • PiLp.single 2 0 (1 : ℝ)
    cov[fun ω ↦ ω 0, fun ω ↦ ω x₀; P] < 0 ∧
      IsMeanSquareDifferentiable P (fun x ω ↦ ω x) 0 ∧
      ¬ IsMeanSquareDifferentiable P (fun x ω ↦ ω x) 1 := by
  intro K hK P x₀
  have hZ : ∀ x, MemLp (fun ω : EuclideanSpace ℝ (Fin 1) → ℝ ↦ ω x) 2 P := fun x ↦
    (isGaussianProcess_eval_gaussianProcessLaw 0 K hK).hasGaussianLaw_eval x |>.memLp_two
  have hm : ∀ x, ∫ ω, ω x ∂P = 0 := fun x ↦ integral_eval_gaussianProcessLaw 0 K hK x
  have hcov : ∀ x y,
      cov[fun ω ↦ ω x, fun ω ↦ ω y; P] = parsimoniousHMKernel 1 1 1 1 2 2 (x - y) :=
    fun x y ↦ covariance_eval_gaussianProcessLaw 0 K hK x y
  refine ⟨?_, (isMeanSquareDifferentiable_parsimoniousHM_iff hZ hm one_pos one_pos one_pos one_pos
    (by norm_num) hcov 0).mpr (by norm_num), fun h1 ↦ by
      have := (isMeanSquareDifferentiable_parsimoniousHM_iff hZ hm one_pos one_pos one_pos one_pos
        (by norm_num) hcov 1).mp h1; norm_num at this⟩
  rw [hcov 0 x₀, parsimoniousHMKernel_eq_profile, show ‖(0 : EuclideanSpace ℝ (Fin 1)) - x₀‖ = 8
    by dsimp [x₀]; rw [zero_sub, norm_neg, norm_smul, PiLp.norm_single, norm_one, mul_one,
      Real.norm_of_nonneg (by norm_num)]]
  exact parsimoniousHMProfile_witness_neg

end LowerBoundAndHoleEffect

end Papers.arxiv_2301_05602

end
