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

import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Probability.Distributions.Gaussian.IsGaussianProcess.Basic

/-!
# Hybrid Cauchy–Matérn Class of Isotropic Covariance Functions

This module formalizes Section 3.2 (lines 314–405) of Alegría, Ramírez, and Porcu
(`arXiv:2301.05602`):

1. **Closed-form hybrid Cauchy–Matérn models** (`\label{closed_cm}`, and the parsimonious
   five-parameter choice on line 400):
   `hybridCauchyPieceProfile`, `hybridMaternTailProfile`, `hybridCauchyMaternProfile`,
   `hybridCauchyMaternKernel`, `parsimoniousCMProfile`, and `parsimoniousCMKernel`.
2. **Scale-mixture identities and all-dimension validity** (Proposition `\label{botellazo}`,
   Equations `(\ref{identity})`, `(\ref{identity2})`, and the full Matérn mixture):
   `hybridCauchyPieceProfile_eq_integral`, `integral_Ioc_gMatern_eq_regularizedGeneralizedGamma`,
   `hybridMaternTailProfile_eq_integral`, `hybridCauchyMaternProfile_eq_hybridGaussianProfile`,
   `continuous_hybridCauchyMaternKernel`, `isPositiveDefiniteSub_hybridCauchyMaternKernel`,
   `isCovarianceKernel_hybridCauchyMaternKernel`, and `isCovarianceKernel_parsimoniousCMKernel`.
3. **Mean-square differentiability and long-range polynomial decay** (Proposition
   `\label{botellazo2}`): `integrableOn_rpow_mul_gMatern_Ioi_iff`,
   `isMeanSquareDifferentiable_hybridCauchyMatern_iff`,
   `isMeanSquareDifferentiable_gaussianProcess_hybridCauchyMatern_iff`, and
   `tendsto_hybridCauchyMaternProfile_div_rpow` (showing `~ h^(-ν₁)` decay).
4. **Canonical Gaussian process non-vacuity witnesses** on `EuclideanSpace ℝ (Fin 2)` matching
   the parameter choices `ω = 1 / 2`, `α = 1 / 8`, `ν₁ = 3 / 4`, `ν₂ ∈ {1 / 2, 3 / 2}`, `ξ = 3`.

## Source correspondence

* `ARP2022-updated.tex`, Section 3.2,
  lines 314–405: Propositions `\label{botellazo}` and `\label{botellazo2}`, Equations
  `(\ref{closed_cm})`, `(\ref{cauchy_p1})`, `(\ref{matern_p2})`, `(\ref{identity})`,
  `(\ref{identity2})`, and the parsimonious variant (line 400).

## Formalization Notes

None for Section 3.2.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped InnerProductSpace RealInnerProductSpace Topology

namespace Papers.arxiv_2301_05602

/-! ### 1. Closed-Form Hybrid Cauchy–Matérn Definitions and Basic Properties -/

section Definitions

/-- Relation between the lower incomplete Gamma function and the difference of generalized
incomplete Gamma values `Γ(a; 0; 0) - Γ(a; b; 0)` for `0 < a`. -/
theorem lowerIncompleteGamma_eq_generalizedIncompleteGamma_sub {a : ℝ} (ha : 0 < a) (b : ℝ) :
    TauCeti.lowerIncompleteGamma a b =
      Real.generalizedIncompleteGamma a 0 0 - Real.generalizedIncompleteGamma a b 0 := by
  rw [Real.generalizedIncompleteGamma_zero_right, Real.generalizedIncompleteGamma_zero_right,
    Real.upperIncompleteGamma_zero_right ha, Real.upperIncompleteGamma_eq_gamma_sub ha b]
  ring

/-- First closed-form hybrid Cauchy piece profile
`P(ν₁ / 2, (r^2 + α₁) * ξ₁) * φ_C(r; α₁, ν₁)`. -/
def hybridCauchyPieceProfile (α₁ ν₁ ξ₁ r : ℝ) : ℝ :=
  TauCeti.regularizedGamma (ν₁ / 2) ((r ^ 2 + α₁) * ξ₁) * cauchyProfile α₁ ν₁ r

/-- Definitional expansion of `hybridCauchyPieceProfile`. -/
theorem hybridCauchyPieceProfile_def (α₁ ν₁ ξ₁ r : ℝ) :
    hybridCauchyPieceProfile α₁ ν₁ ξ₁ r =
      TauCeti.regularizedGamma (ν₁ / 2) ((r ^ 2 + α₁) * ξ₁) * cauchyProfile α₁ ν₁ r := by rfl

/-- Symmetry of `hybridCauchyPieceProfile`. -/
@[simp, grind =]
theorem hybridCauchyPieceProfile_neg (α₁ ν₁ ξ₁ r : ℝ) :
    hybridCauchyPieceProfile α₁ ν₁ ξ₁ (-r) = hybridCauchyPieceProfile α₁ ν₁ ξ₁ r := by
  simp [hybridCauchyPieceProfile_def]

/-- Lower-incomplete-Gamma ratio form of `hybridCauchyPieceProfile`. -/
theorem hybridCauchyPieceProfile_eq_div_Gamma (α₁ ν₁ ξ₁ r : ℝ) :
    hybridCauchyPieceProfile α₁ ν₁ ξ₁ r =
      (TauCeti.lowerIncompleteGamma (ν₁ / 2) ((r ^ 2 + α₁) * ξ₁) / Real.Gamma (ν₁ / 2)) *
        cauchyProfile α₁ ν₁ r := by
  rw [hybridCauchyPieceProfile_def, TauCeti.regularizedGamma_eq_div]

/-- Nonnegativity of `hybridCauchyPieceProfile` when `0 ≤ α₁`. -/
theorem hybridCauchyPieceProfile_nonneg {α₁ : ℝ} (hα₁ : 0 ≤ α₁) (ν₁ ξ₁ r : ℝ) :
    0 ≤ hybridCauchyPieceProfile α₁ ν₁ ξ₁ r := by
  rw [hybridCauchyPieceProfile_def, cauchyProfile_def]
  exact mul_nonneg (TauCeti.regularizedGamma_nonneg _ _) (Real.rpow_nonneg (by positivity) _)

/-- Strict positivity of `hybridCauchyPieceProfile` when `0 < α₁`, `0 < ν₁`, and `0 < ξ₁`. -/
theorem hybridCauchyPieceProfile_pos {α₁ ν₁ ξ₁ : ℝ} (hα₁ : 0 < α₁) (hν₁ : 0 < ν₁) (hξ₁ : 0 < ξ₁)
    (r : ℝ) :
    0 < hybridCauchyPieceProfile α₁ ν₁ ξ₁ r := by
  rw [hybridCauchyPieceProfile_def, cauchyProfile_def]
  exact mul_pos (TauCeti.regularizedGamma_pos (half_pos hν₁) (by positivity))
    (Real.rpow_pos_of_pos (by positivity) _)

/-- Continuity of `hybridCauchyPieceProfile α₁ ν₁ ξ₁` on `ℝ` for `0 < α₁`. -/
theorem continuous_hybridCauchyPieceProfile {α₁ : ℝ} (hα₁ : 0 < α₁) (ν₁ ξ₁ : ℝ) :
    Continuous (hybridCauchyPieceProfile α₁ ν₁ ξ₁) := by
  have hc : Continuous (fun r : ℝ ↦
      TauCeti.regularizedGamma (ν₁ / 2) ((r ^ 2 + α₁) * ξ₁) * (1 + r ^ 2 / α₁) ^ (-ν₁ / 2)) :=
    ((TauCeti.continuous_regularizedGamma (ν₁ / 2)).comp
      (((continuous_id.pow 2).add continuous_const).mul continuous_const)).mul
      ((continuous_const.add ((continuous_id.pow 2).div_const α₁)).rpow_const
        fun r ↦ Or.inl (by positivity : 0 < 1 + r ^ 2 / α₁).ne')
  refine hc.congr fun r ↦ ?_
  rw [hybridCauchyPieceProfile_def, cauchyProfile_def]

/-- Second closed-form hybrid Matérn tail profile
`φ_M(r; α₂, ν₂) - Q(ν₂; 1 / (4 * ξ₂ * α₂^2); r^2 / (4 * α₂^2))`. -/
def hybridMaternTailProfile (α₂ ν₂ ξ₂ r : ℝ) : ℝ :=
  maternProfile α₂ ν₂ r -
    Real.regularizedGeneralizedGamma ν₂ (1 / (4 * ξ₂ * α₂ ^ 2)) (r ^ 2 / (4 * α₂ ^ 2))

/-- Definitional expansion of `hybridMaternTailProfile`. -/
theorem hybridMaternTailProfile_def (α₂ ν₂ ξ₂ r : ℝ) :
    hybridMaternTailProfile α₂ ν₂ ξ₂ r = maternProfile α₂ ν₂ r -
      Real.regularizedGeneralizedGamma ν₂ (1 / (4 * ξ₂ * α₂ ^ 2)) (r ^ 2 / (4 * α₂ ^ 2)) := by
  rfl

/-- Symmetry of `hybridMaternTailProfile`. -/
@[simp, grind =]
theorem hybridMaternTailProfile_neg (α₂ ν₂ ξ₂ r : ℝ) :
    hybridMaternTailProfile α₂ ν₂ ξ₂ (-r) = hybridMaternTailProfile α₂ ν₂ ξ₂ r := by
  simp [hybridMaternTailProfile_def]

/-- Unregularized generalized incomplete Gamma form of `hybridMaternTailProfile` for `0 < ν₂`. -/
theorem hybridMaternTailProfile_eq_sub_div_Gamma (α₂ : ℝ) {ν₂ : ℝ} (hν₂ : 0 < ν₂) (ξ₂ r : ℝ) :
    hybridMaternTailProfile α₂ ν₂ ξ₂ r = maternProfile α₂ ν₂ r -
      Real.generalizedIncompleteGamma ν₂ (1 / (4 * ξ₂ * α₂ ^ 2)) (r ^ 2 / (4 * α₂ ^ 2)) /
        Real.Gamma ν₂ := by
  rw [hybridMaternTailProfile_def, Real.regularizedGeneralizedGamma_of_pos_left hν₂]

/-- Exponential specialization of `hybridMaternTailProfile` at `ν₂ = 1 / 2` for `0 < α₂`. -/
theorem hybridMaternTailProfile_one_half {α₂ : ℝ} (hα₂ : 0 < α₂) (ξ₂ r : ℝ) :
    hybridMaternTailProfile α₂ (1 / 2) ξ₂ r = Real.exp (-|r| / α₂) -
      Real.regularizedGeneralizedGamma (1 / 2) (1 / (4 * ξ₂ * α₂ ^ 2))
        (r ^ 2 / (4 * α₂ ^ 2)) := by
  rw [hybridMaternTailProfile_def, maternProfile_one_half hα₂]

/-- Radial hybrid Cauchy–Matérn covariance profile
`φ_CM(r) = ω₁ * hybridCauchyPieceProfile α₁ ν₁ ξ₁ r + ω₂ * hybridMaternTailProfile α₂ ν₂ ξ₂ r`.
-/
def hybridCauchyMaternProfile (α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ r : ℝ) : ℝ :=
  ω₁ * hybridCauchyPieceProfile α₁ ν₁ ξ₁ r + ω₂ * hybridMaternTailProfile α₂ ν₂ ξ₂ r

/-- Definitional expansion of `hybridCauchyMaternProfile`. -/
theorem hybridCauchyMaternProfile_def (α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ r : ℝ) :
    hybridCauchyMaternProfile α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ r = ω₁ *
      hybridCauchyPieceProfile α₁ ν₁ ξ₁ r + ω₂ * hybridMaternTailProfile α₂ ν₂ ξ₂ r := by rfl

/-- Symmetry of `hybridCauchyMaternProfile`. -/
@[simp, grind =]
theorem hybridCauchyMaternProfile_neg (α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ r : ℝ) :
    hybridCauchyMaternProfile α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ (-r) =
      hybridCauchyMaternProfile α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ r := by
  simp [hybridCauchyMaternProfile_def]

/-- Evaluation of `hybridCauchyMaternProfile` at the origin `r = 0`. -/
@[simp, grind =]
theorem hybridCauchyMaternProfile_zero (α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ : ℝ) :
    hybridCauchyMaternProfile α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ 0 =
      ω₁ * TauCeti.regularizedGamma (ν₁ / 2) (α₁ * ξ₁) +
        ω₂ * (1 - Real.regularizedGeneralizedGamma ν₂ (1 / (4 * ξ₂ * α₂ ^ 2)) 0) := by
  simp [hybridCauchyMaternProfile_def, hybridCauchyPieceProfile_def, hybridMaternTailProfile_def]

/-- Isotropic hybrid Cauchy–Matérn kernel on a real normed commutative group `E`. -/
def hybridCauchyMaternKernel {E : Type*} [NormedAddCommGroup E]
    (α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ : ℝ) (h : E) : ℝ :=
  hybridCauchyMaternProfile α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ ‖h‖

/-- Definitional expansion of `hybridCauchyMaternKernel`. -/
theorem hybridCauchyMaternKernel_def {E : Type*} [NormedAddCommGroup E]
    (α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ : ℝ) (h : E) :
    hybridCauchyMaternKernel α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ h = ω₁ *
      hybridCauchyPieceProfile α₁ ν₁ ξ₁ ‖h‖ + ω₂ * hybridMaternTailProfile α₂ ν₂ ξ₂ ‖h‖ := by
  rfl

/-- Identification of `hybridCauchyMaternKernel` with `hybridCauchyMaternProfile` at `‖h‖`. -/
@[simp, grind =]
theorem hybridCauchyMaternKernel_eq_profile {E : Type*} [NormedAddCommGroup E]
    (α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ : ℝ) (h : E) :
    hybridCauchyMaternKernel α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ h =
      hybridCauchyMaternProfile α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ ‖h‖ := by rfl

/-- Symmetry of `hybridCauchyMaternKernel`. -/
theorem hybridCauchyMaternKernel_neg {E : Type*} [NormedAddCommGroup E]
    (α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ : ℝ) (h : E) :
    hybridCauchyMaternKernel α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ (-h) =
      hybridCauchyMaternKernel α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ h := by
  simp [hybridCauchyMaternKernel_eq_profile]

/-- Parsimonious five-parameter hybrid Cauchy–Matérn covariance profile obtained by setting
`ω₁ = ω₂ = ω`, `α₁ = α₂ = α`, and `ξ₁ = ξ₂ = ξ`. -/
def parsimoniousCMProfile (α ν₁ ν₂ ω ξ r : ℝ) : ℝ :=
  hybridCauchyMaternProfile α ν₁ α ν₂ ω ω ξ ξ r

/-- Reduction lemma for `parsimoniousCMProfile`. -/
theorem parsimoniousCMProfile_def (α ν₁ ν₂ ω ξ r : ℝ) :
    parsimoniousCMProfile α ν₁ ν₂ ω ξ r =
      hybridCauchyMaternProfile α ν₁ α ν₂ ω ω ξ ξ r := by rfl

/-- Symmetry of `parsimoniousCMProfile`. -/
@[simp, grind =]
theorem parsimoniousCMProfile_neg (α ν₁ ν₂ ω ξ r : ℝ) :
    parsimoniousCMProfile α ν₁ ν₂ ω ξ (-r) = parsimoniousCMProfile α ν₁ ν₂ ω ξ r := by
  simp [parsimoniousCMProfile_def]

/-- Evaluation of `parsimoniousCMProfile` at the origin `r = 0`. -/
@[simp, grind =]
theorem parsimoniousCMProfile_zero (α ν₁ ν₂ ω ξ : ℝ) :
    parsimoniousCMProfile α ν₁ ν₂ ω ξ 0 =
      ω * (TauCeti.regularizedGamma (ν₁ / 2) (α * ξ) +
        (1 - Real.regularizedGeneralizedGamma ν₂ (1 / (4 * ξ * α ^ 2)) 0)) := by
  rw [parsimoniousCMProfile_def, hybridCauchyMaternProfile_zero]; ring

/-- Parsimonious five-parameter isotropic hybrid Cauchy–Matérn covariance kernel on a real normed
commutative group `E`. -/
def parsimoniousCMKernel {E : Type*} [NormedAddCommGroup E] (α ν₁ ν₂ ω ξ : ℝ) (h : E) : ℝ :=
  hybridCauchyMaternKernel α ν₁ α ν₂ ω ω ξ ξ h

/-- Reduction lemma for `parsimoniousCMKernel`. -/
theorem parsimoniousCMKernel_def {E : Type*} [NormedAddCommGroup E] (α ν₁ ν₂ ω ξ : ℝ) (h : E) :
    parsimoniousCMKernel α ν₁ ν₂ ω ξ h =
      hybridCauchyMaternKernel α ν₁ α ν₂ ω ω ξ ξ h := by rfl

/-- Identification of `parsimoniousCMKernel` with `parsimoniousCMProfile` at `‖h‖`. -/
@[simp, grind =]
theorem parsimoniousCMKernel_eq_profile {E : Type*} [NormedAddCommGroup E]
    (α ν₁ ν₂ ω ξ : ℝ) (h : E) :
    parsimoniousCMKernel α ν₁ ν₂ ω ξ h = parsimoniousCMProfile α ν₁ ν₂ ω ξ ‖h‖ := by rfl

/-- Symmetry of `parsimoniousCMKernel`. -/
theorem parsimoniousCMKernel_neg {E : Type*} [NormedAddCommGroup E] (α ν₁ ν₂ ω ξ : ℝ) (h : E) :
    parsimoniousCMKernel α ν₁ ν₂ ω ξ (-h) = parsimoniousCMKernel α ν₁ ν₂ ω ξ h := by
  simp [parsimoniousCMKernel_eq_profile]

end Definitions

/-! ### 2. Scale-Mixture Integral Identities and Positive Definiteness -/

section ScaleMixturesAndPD

/-- Truncated Gaussian scale-mixture integral of `gCauchy α₁ ν₁` on `(0, ξ₁]` equals
`hybridCauchyPieceProfile α₁ ν₁ ξ₁ r`. -/
theorem hybridCauchyPieceProfile_eq_integral {α₁ : ℝ} (hα₁ : 0 < α₁) (ν₁ ξ₁ r : ℝ) :
    ∫ u in Ioc 0 ξ₁, Real.exp (-u * r ^ 2) * gCauchy α₁ ν₁ u =
      hybridCauchyPieceProfile α₁ ν₁ ξ₁ r := by
  have hcongr : ∫ u in Ioc 0 ξ₁, Real.exp (-u * r ^ 2) * gCauchy α₁ ν₁ u =
      ∫ u in Ioc 0 ξ₁, Real.exp (-u * r ^ 2) *
        (α₁ ^ (ν₁ / 2) / Real.Gamma (ν₁ / 2) * u ^ (ν₁ / 2 - 1) * Real.exp (-α₁ * u)) :=
    setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by rw [gCauchy_def]
  rw [hcongr, Real.integral_Ioc_exp_neg_mul_sq_gamma_kernel (ν₁ / 2) hα₁ r ξ₁,
    hybridCauchyPieceProfile_def, cauchyProfile_def, mul_comm, show -(ν₁ / 2) = -ν₁ / 2 by ring]

/-- Truncated Gaussian scale-mixture integral of `gMatern α₂ ν₂` on `(0, ξ₂]` equals the
regularized generalized incomplete Gamma term `Q(ν₂; 1 / (4 * ξ₂ * α₂^2); r^2 / (4 * α₂^2))`. -/
theorem integral_Ioc_gMatern_eq_regularizedGeneralizedGamma {α₂ ν₂ ξ₂ : ℝ}
    (hα₂ : 0 < α₂) (hν₂ : 0 < ν₂) (hξ₂ : 0 < ξ₂) (r : ℝ) :
    ∫ u in Ioc 0 ξ₂, Real.exp (-u * r ^ 2) * gMatern α₂ ν₂ u =
      Real.regularizedGeneralizedGamma ν₂ (1 / (4 * ξ₂ * α₂ ^ 2)) (r ^ 2 / (4 * α₂ ^ 2)) := by
  have hcongr : ∫ u in Ioc 0 ξ₂, Real.exp (-u * r ^ 2) * gMatern α₂ ν₂ u =
      ∫ u in Ioc 0 ξ₂, Real.exp (-(r ^ 2) * u) * ((1 / (4 * α₂ ^ 2)) ^ ν₂ / Real.Gamma ν₂ *
        u ^ (-ν₂ - 1) * Real.exp (-(1 / (4 * α₂ ^ 2)) / u)) :=
    setIntegral_congr_fun measurableSet_Ioc fun u _ ↦ by
      rw [gMatern_eq_invGamma hα₂, show -u * r ^ 2 = -(r ^ 2) * u by ring]
  rw [hcongr, Real.integral_Ioc_exp_neg_mul_invGamma_kernel hν₂
      (by positivity : 0 < 1 / (4 * α₂ ^ 2)) hξ₂ (r ^ 2),
    show 1 / (4 * α₂ ^ 2) / ξ₂ = 1 / (4 * ξ₂ * α₂ ^ 2) by ring,
    show 1 / (4 * α₂ ^ 2) * r ^ 2 = r ^ 2 / (4 * α₂ ^ 2) by ring]

/-- Tail Gaussian scale-mixture integral of `gMatern α₂ ν₂` on `(ξ₂, ∞)` equals
`hybridMaternTailProfile α₂ ν₂ ξ₂ r`. -/
theorem hybridMaternTailProfile_eq_integral {α₂ ν₂ ξ₂ : ℝ}
    (hα₂ : 0 < α₂) (hν₂ : 0 < ν₂) (hξ₂ : 0 < ξ₂) (r : ℝ) :
    ∫ u in Ioi ξ₂, Real.exp (-u * r ^ 2) * gMatern α₂ ν₂ u =
      hybridMaternTailProfile α₂ ν₂ ξ₂ r := by
  have hcongr : ∫ u in Ioi ξ₂, Real.exp (-u * r ^ 2) * gMatern α₂ ν₂ u =
      ∫ u in Ioi ξ₂, Real.exp (-u * ‖r‖ ^ 2) * ((1 / (4 * α₂ ^ 2)) ^ ν₂ / Real.Gamma ν₂ *
        u ^ (-ν₂ - 1) * Real.exp (-(1 / (4 * α₂ ^ 2)) / u)) :=
    setIntegral_congr_fun measurableSet_Ioi fun u _ ↦ by
      rw [gMatern_eq_invGamma hα₂, Real.norm_eq_abs, sq_abs]
  rw [hcongr, Real.integral_Ioi_exp_neg_norm_sq_mul_invGamma_kernel_inv_four_sq
      (E := ℝ) hν₂ hα₂ hξ₂ r,
    hybridMaternTailProfile_def, maternProfile_def, Real.maternCorrelation_def,
    Real.norm_eq_abs, sq_abs]

/-- Identification of `hybridCauchyMaternProfile` with `hybridGaussianProfile` driven by
`gCauchy α₁ ν₁` and `gMatern α₂ ν₂`. -/
theorem hybridCauchyMaternProfile_eq_hybridGaussianProfile {α₁ α₂ ν₂ ξ₂ : ℝ}
    (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hν₂ : 0 < ν₂) (hξ₂ : 0 < ξ₂)
    (ν₁ ω₁ ω₂ ξ₁ r : ℝ) :
    hybridCauchyMaternProfile α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ r =
      hybridGaussianProfile ω₁ ω₂ ξ₁ ξ₂ (gCauchy α₁ ν₁) (gMatern α₂ ν₂) r := by
  rw [hybridCauchyMaternProfile_def, hybridGaussianProfile_def,
    hybridCauchyPieceProfile_eq_integral hα₁, hybridMaternTailProfile_eq_integral hα₂ hν₂ hξ₂]

/-- Identification of `hybridCauchyMaternKernel` with `hybridGaussianKernel` driven by
`gCauchy α₁ ν₁` and `gMatern α₂ ν₂`. -/
theorem hybridCauchyMaternKernel_eq_hybridGaussianKernel {E : Type*} [NormedAddCommGroup E]
    {α₁ α₂ ν₂ ξ₂ : ℝ} (hα₁ : 0 < α₁) (hα₂ : 0 < α₂) (hν₂ : 0 < ν₂) (hξ₂ : 0 < ξ₂)
    (ν₁ ω₁ ω₂ ξ₁ : ℝ) (h : E) :
    hybridCauchyMaternKernel α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ h =
      hybridGaussianKernel ω₁ ω₂ ξ₁ ξ₂ (gCauchy α₁ ν₁) (gMatern α₂ ν₂) h := by
  rw [hybridCauchyMaternKernel_eq_profile, hybridGaussianKernel_eq_profile,
    hybridCauchyMaternProfile_eq_hybridGaussianProfile hα₁ hα₂ hν₂ hξ₂]

/-- Nonnegativity of `hybridMaternTailProfile` for positive parameters. -/
theorem hybridMaternTailProfile_nonneg {α₂ ν₂ ξ₂ : ℝ}
    (hα₂ : 0 < α₂) (hν₂ : 0 < ν₂) (hξ₂ : 0 < ξ₂) (r : ℝ) :
    0 ≤ hybridMaternTailProfile α₂ ν₂ ξ₂ r := by
  rw [← hybridMaternTailProfile_eq_integral hα₂ hν₂ hξ₂]
  exact setIntegral_nonneg measurableSet_Ioi fun u hu ↦
    mul_nonneg (Real.exp_pos _).le (gMatern_nonneg hα₂.le hν₂.le (hξ₂.le.trans hu.le))

/-- Domination of `hybridMaternTailProfile` by the standard Matérn profile:
`hybridMaternTailProfile α₂ ν₂ ξ₂ r ≤ maternProfile α₂ ν₂ r`. -/
theorem hybridMaternTailProfile_le_matern (α₂ ν₂ ξ₂ r : ℝ) :
    hybridMaternTailProfile α₂ ν₂ ξ₂ r ≤ maternProfile α₂ ν₂ r := by
  rw [hybridMaternTailProfile_def]
  exact sub_le_self _ (Real.regularizedGeneralizedGamma_nonneg _ _ _)

/-- Exponential upper bound `hybridMaternTailProfile α₂ ν₂ ξ₂ r ≤ exp (-ξ₂ * r^2)`. -/
theorem hybridMaternTailProfile_le_exp {α₂ ν₂ ξ₂ : ℝ}
    (hα₂ : 0 < α₂) (hν₂ : 0 < ν₂) (hξ₂ : 0 < ξ₂) (r : ℝ) :
    hybridMaternTailProfile α₂ ν₂ ξ₂ r ≤ Real.exp (-ξ₂ * r ^ 2) := by
  rw [← hybridMaternTailProfile_eq_integral hα₂ hν₂ hξ₂]
  have hg := (integrableOn_gMatern_Ioi hα₂ hν₂).mono_set (Ioi_subset_Ioi hξ₂.le)
  have hexp : IntegrableOn (fun u ↦ Real.exp (-u * r ^ 2) * gMatern α₂ ν₂ u) (Ioi ξ₂) :=
    hg.norm.mono' ((Continuous.aestronglyMeasurable (by fun_prop)).mul hg.aestronglyMeasurable)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦ by
        rw [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le]
        exact mul_le_of_le_one_left (norm_nonneg _)
          (Real.exp_le_one_iff.mpr (by nlinarith [hξ₂.le.trans hu.le, sq_nonneg r])))
  have h1 : ∫ u in Ioi ξ₂, Real.exp (-u * r ^ 2) * gMatern α₂ ν₂ u ≤
      Real.exp (-ξ₂ * r ^ 2) * ∫ u in Ioi ξ₂, gMatern α₂ ν₂ u := by
    rw [← integral_const_mul]
    exact setIntegral_mono_on hexp (hg.const_mul _) measurableSet_Ioi fun u hu ↦
      mul_le_mul_of_nonneg_right
        (Real.exp_le_exp.mpr (by nlinarith [show ξ₂ < u from hu, sq_nonneg r]))
        (gMatern_nonneg hα₂.le hν₂.le (hξ₂.le.trans hu.le))
  have h2 : ∫ u in Ioi ξ₂, gMatern α₂ ν₂ u ≤ 1 := by
    rw [← integral_gMatern_Ioi_eq_one hα₂ hν₂]
    exact setIntegral_mono_set (integrableOn_gMatern_Ioi hα₂ hν₂)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun u hu ↦
        gMatern_nonneg hα₂.le hν₂.le (le_of_lt hu))
      (Eventually.of_forall fun u hu ↦ hξ₂.trans hu)
  exact h1.trans (mul_le_of_le_one_right (Real.exp_pos _).le h2)

/-- Strict positivity of `hybridCauchyMaternProfile` and `parsimoniousCMProfile` at the origin
`r = 0` for positive parameters. -/
theorem hybridCauchyMaternProfile_zero_pos {α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ : ℝ}
    (hα₁ : 0 < α₁) (hν₁ : 0 < ν₁) (hα₂ : 0 < α₂) (hν₂ : 0 < ν₂)
    (hω₁ : 0 < ω₁) (hω₂ : 0 ≤ ω₂) (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂) :
    0 < hybridCauchyMaternProfile α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ 0 := by
  rw [hybridCauchyMaternProfile_def]
  exact add_pos_of_pos_of_nonneg
    (mul_pos hω₁ (hybridCauchyPieceProfile_pos hα₁ hν₁ hξ₁ 0))
    (mul_nonneg hω₂ (hybridMaternTailProfile_nonneg hα₂ hν₂ hξ₂ 0))

/-- Continuity of `hybridCauchyMaternProfile` on `ℝ`. -/
theorem continuous_hybridCauchyMaternProfile {α₁ ν₁ α₂ ν₂ ξ₂ : ℝ}
    (hα₁ : 0 < α₁) (hν₁ : 0 < ν₁) (hα₂ : 0 < α₂) (hν₂ : 0 < ν₂) (hξ₂ : 0 < ξ₂)
    (ω₁ ω₂ ξ₁ : ℝ) :
    Continuous (hybridCauchyMaternProfile α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂) := by
  rw [show hybridCauchyMaternProfile α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ =
      hybridGaussianProfile ω₁ ω₂ ξ₁ ξ₂ (gCauchy α₁ ν₁) (gMatern α₂ ν₂) from
    funext (hybridCauchyMaternProfile_eq_hybridGaussianProfile hα₁ hα₂ hν₂ hξ₂ ν₁ ω₁ ω₂ ξ₁)]
  exact continuous_hybridGaussianProfile hξ₂.le
    ((integrableOn_gCauchy_Ioi hα₁ hν₁).mono_set Ioc_subset_Ioi_self)
    ((integrableOn_gMatern_Ioi hα₂ hν₂).mono_set (Ioi_subset_Ioi hξ₂.le))

/-- Continuity of `hybridCauchyMaternKernel` on any real normed commutative group `E`. -/
theorem continuous_hybridCauchyMaternKernel {E : Type*} [NormedAddCommGroup E]
    {α₁ ν₁ α₂ ν₂ ξ₂ : ℝ} (hα₁ : 0 < α₁) (hν₁ : 0 < ν₁) (hα₂ : 0 < α₂) (hν₂ : 0 < ν₂)
    (hξ₂ : 0 < ξ₂) (ω₁ ω₂ ξ₁ : ℝ) :
    Continuous (hybridCauchyMaternKernel α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ : E → ℝ) :=
  (continuous_hybridCauchyMaternProfile hα₁ hν₁ hα₂ hν₂ hξ₂ ω₁ ω₂ ξ₁).comp continuous_norm

/-- Positive definiteness (`TauCeti.IsPositiveDefiniteSub`) of `hybridCauchyMaternKernel` on any
real inner-product space `E`. -/
theorem isPositiveDefiniteSub_hybridCauchyMaternKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ : ℝ}
    (hα₁ : 0 < α₁) (hν₁ : 0 < ν₁) (hα₂ : 0 < α₂) (hν₂ : 0 < ν₂)
    (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂) (hξ₂ : 0 < ξ₂) :
    TauCeti.IsPositiveDefiniteSub
      (fun h : E ↦ (hybridCauchyMaternKernel α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ h : ℂ)) := by
  simp_rw [hybridCauchyMaternKernel_eq_hybridGaussianKernel hα₁ hα₂ hν₂ hξ₂]
  exact isPositiveDefiniteSub_hybridGaussianKernel hω₁ hω₂ hξ₂.le
    (fun u hu ↦ gCauchy_nonneg hα₁.le hν₁.le hu.1.le)
    (fun u hu ↦ gMatern_nonneg hα₂.le hν₂.le (hξ₂.le.trans hu.le))
    ((integrableOn_gCauchy_Ioi hα₁ hν₁).mono_set Ioc_subset_Ioi_self)
    ((integrableOn_gMatern_Ioi hα₂ hν₂).mono_set (Ioi_subset_Ioi hξ₂.le))

/-- Covariance-kernel validity (`ProbabilityTheory.IsCovarianceKernel`) of
`hybridCauchyMaternKernel` on any real inner-product space `E`. -/
theorem isCovarianceKernel_hybridCauchyMaternKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ : ℝ}
    (hα₁ : 0 < α₁) (hν₁ : 0 < ν₁) (hα₂ : 0 < α₂) (hν₂ : 0 < ν₂)
    (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂) (hξ₂ : 0 < ξ₂) :
    IsCovarianceKernel
      (fun x y : E ↦ hybridCauchyMaternKernel α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ (x - y)) :=
  isCovarianceKernel_radial_of_isPositiveDefiniteSub (by
    simpa [hybridCauchyMaternKernel_eq_profile] using
      isPositiveDefiniteSub_hybridCauchyMaternKernel (E := E) hα₁ hν₁ hα₂ hν₂ hω₁ hω₂ hξ₂)

/-- Positive definiteness of `hybridCauchyMaternKernel` on `EuclideanSpace ℝ (Fin d)` for every
dimension `d : ℕ`. -/
theorem isPositiveDefiniteSub_hybridCauchyMaternKernel_euclidean (d : ℕ)
    {α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ : ℝ} (hα₁ : 0 < α₁) (hν₁ : 0 < ν₁) (hα₂ : 0 < α₂) (hν₂ : 0 < ν₂)
    (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂) (hξ₂ : 0 < ξ₂) :
    TauCeti.IsPositiveDefiniteSub (fun h : EuclideanSpace ℝ (Fin d) ↦
      (hybridCauchyMaternKernel α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ h : ℂ)) :=
  isPositiveDefiniteSub_hybridCauchyMaternKernel hα₁ hν₁ hα₂ hν₂ hω₁ hω₂ hξ₂

/-- Covariance-kernel validity of `hybridCauchyMaternKernel` on `EuclideanSpace ℝ (Fin d)` for
every dimension `d : ℕ`. -/
theorem isCovarianceKernel_hybridCauchyMaternKernel_euclidean (d : ℕ)
    {α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ : ℝ} (hα₁ : 0 < α₁) (hν₁ : 0 < ν₁) (hα₂ : 0 < α₂) (hν₂ : 0 < ν₂)
    (hω₁ : 0 ≤ ω₁) (hω₂ : 0 ≤ ω₂) (hξ₂ : 0 < ξ₂) :
    IsCovarianceKernel (fun x y : EuclideanSpace ℝ (Fin d) ↦
      hybridCauchyMaternKernel α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ (x - y)) :=
  isCovarianceKernel_hybridCauchyMaternKernel hα₁ hν₁ hα₂ hν₂ hω₁ hω₂ hξ₂

/-- Continuity of the parsimonious hybrid Cauchy–Matérn kernel on any real normed group `E`. -/
theorem continuous_parsimoniousCMKernel {E : Type*} [NormedAddCommGroup E]
    {α ν₁ ν₂ ξ : ℝ} (hα : 0 < α) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hξ : 0 < ξ) (ω : ℝ) :
    Continuous (parsimoniousCMKernel α ν₁ ν₂ ω ξ : E → ℝ) :=
  continuous_hybridCauchyMaternKernel hα hν₁ hα hν₂ hξ ω ω ξ

/-- Positive definiteness of the parsimonious hybrid Cauchy–Matérn kernel on any real
inner-product space `E`. -/
theorem isPositiveDefiniteSub_parsimoniousCMKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {α ν₁ ν₂ ω ξ : ℝ}
    (hα : 0 < α) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hω : 0 ≤ ω) (hξ : 0 < ξ) :
    TauCeti.IsPositiveDefiniteSub (fun h : E ↦ (parsimoniousCMKernel α ν₁ ν₂ ω ξ h : ℂ)) :=
  isPositiveDefiniteSub_hybridCauchyMaternKernel hα hν₁ hα hν₂ hω hω hξ

/-- Covariance-kernel validity of the parsimonious hybrid Cauchy–Matérn kernel on any real
inner-product space `E`. -/
theorem isCovarianceKernel_parsimoniousCMKernel {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {α ν₁ ν₂ ω ξ : ℝ}
    (hα : 0 < α) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hω : 0 ≤ ω) (hξ : 0 < ξ) :
    IsCovarianceKernel (fun x y : E ↦ parsimoniousCMKernel α ν₁ ν₂ ω ξ (x - y)) :=
  isCovarianceKernel_hybridCauchyMaternKernel hα hν₁ hα hν₂ hω hω hξ

end ScaleMixturesAndPD

/-! ### 3. Mean-Square Differentiability and Long-Range Polynomial Decay -/

section MeanSquareDifferentiabilityAndDecay

/-- Sharp moment integrability threshold for the inverse-Gamma Matérn density on `(ξ₂, ∞)`:
`u ^ κ * gMatern α₂ ν₂ u` is integrable on `Ioi ξ₂` iff `(κ : ℝ) < ν₂`. -/
theorem integrableOn_rpow_mul_gMatern_Ioi_iff {α₂ ν₂ ξ₂ : ℝ}
    (hα₂ : 0 < α₂) (hν₂ : 0 < ν₂) (hξ₂ : 0 < ξ₂) (κ : ℕ) :
    IntegrableOn (fun u : ℝ ↦ u ^ κ * gMatern α₂ ν₂ u) (Ioi ξ₂) ↔ (κ : ℝ) < ν₂ := by
  let C : ℝ := 1 / Real.Gamma ν₂ * (1 / (2 * α₂)) ^ (2 * ν₂)
  let c₀ : ℝ := Real.exp (-(1 / (4 * ξ₂ * α₂ ^ 2)))
  have hC : 0 < C := mul_pos (one_div_pos.mpr (Real.Gamma_pos_of_pos hν₂))
    (Real.rpow_pos_of_pos (by positivity) _)
  have hc₀ : 0 < c₀ := Real.exp_pos _
  have hEq : ∀ u ∈ Ioi ξ₂, u ^ κ * gMatern α₂ ν₂ u =
      (C * Real.exp (-(1 / (4 * u * α₂ ^ 2)))) * u ^ ((κ : ℝ) - ν₂ - 1) := fun u hu ↦ by
    have hu0 : 0 < u := hξ₂.trans hu
    have hpow : u ^ κ * u ^ (-ν₂ - 1) = u ^ ((κ : ℝ) - ν₂ - 1) := by
      rw [← Real.rpow_natCast u κ, ← Real.rpow_add hu0]; congr 1; ring
    rw [gMatern_def]
    linear_combination (C * Real.exp (-(1 / (4 * u * α₂ ^ 2)))) * hpow
  have hmg : AEStronglyMeasurable (fun u : ℝ ↦ u ^ κ * gMatern α₂ ν₂ u)
      (volume.restrict (Ioi ξ₂)) :=
    (Continuous.aestronglyMeasurable (by fun_prop)).mul
      ((integrableOn_gMatern_Ioi hα₂ hν₂).mono_set (Ioi_subset_Ioi hξ₂.le)).aestronglyMeasurable
  have hmr : AEStronglyMeasurable (fun u : ℝ ↦ u ^ ((κ : ℝ) - ν₂ - 1))
      (volume.restrict (Ioi ξ₂)) :=
    ContinuousOn.aestronglyMeasurable (fun u (hu : u ∈ Ioi ξ₂) ↦
      (Real.continuousAt_rpow_const u ((κ : ℝ) - ν₂ - 1)
        (Or.inl (hξ₂.trans hu).ne')).continuousWithinAt) measurableSet_Ioi
  have hiff : IntegrableOn (fun u : ℝ ↦ u ^ κ * gMatern α₂ ν₂ u) (Ioi ξ₂) ↔
      IntegrableOn (fun u : ℝ ↦ u ^ ((κ : ℝ) - ν₂ - 1)) (Ioi ξ₂) := by
    refine ⟨fun hg ↦ (hg.const_mul (C * c₀)⁻¹).mono' hmr ?_, fun hr ↦ (hr.const_mul C).mono' hmg ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : ξ₂ < u)
      have hu0 : 0 < u := hξ₂.trans hu
      have hexp : c₀ ≤ Real.exp (-(1 / (4 * u * α₂ ^ 2))) := Real.exp_le_exp.mpr
        (neg_le_neg (one_div_le_one_div_of_le (by positivity) (by nlinarith [sq_pos_of_pos hα₂])))
      rw [Real.norm_of_nonneg (Real.rpow_nonneg hu0.le _), hEq u hu]
      calc u ^ ((κ : ℝ) - ν₂ - 1)
          = (C * c₀)⁻¹ * ((C * c₀) * u ^ ((κ : ℝ) - ν₂ - 1)) := by field_simp [hC.ne', hc₀.ne']
        _ ≤ (C * c₀)⁻¹ * ((C * Real.exp (-(1 / (4 * u * α₂ ^ 2)))) * u ^ ((κ : ℝ) - ν₂ - 1)) := by
            gcongr
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : ξ₂ < u)
      have hu0 : 0 < u := hξ₂.trans hu
      have hexp : Real.exp (-(1 / (4 * u * α₂ ^ 2))) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      rw [Real.norm_of_nonneg (mul_nonneg (pow_nonneg hu0.le κ)
        (gMatern_nonneg hα₂.le hν₂.le hu0.le)), hEq u hu]
      calc (C * Real.exp (-(1 / (4 * u * α₂ ^ 2)))) * u ^ ((κ : ℝ) - ν₂ - 1)
          ≤ (C * 1) * u ^ ((κ : ℝ) - ν₂ - 1) := by gcongr
        _ = C * u ^ ((κ : ℝ) - ν₂ - 1) := by ring
  rw [hiff, integrableOn_Ioi_rpow_iff hξ₂]
  constructor <;> intro h <;> linarith

/-- **Mean-square differentiability characterization**: a square-integrable stationary field `Z`
over a nontrivial real inner-product space `E` with constant mean and hybrid Cauchy–Matérn
covariance (`0 ≤ ω₁`, `0 < ω₂`, positive shape/scale/tail cutoff parameters) is `κ`-times
mean-square differentiable if and only if `(κ : ℝ) < ν₂`. -/
theorem isMeanSquareDifferentiable_hybridCauchyMatern_iff {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] {Z : E → Ω → ℝ} {κ : ℕ} (hZ : ∀ x, MemLp (Z x) 2 P) {m : ℝ}
    (hm : ∀ x, ∫ ω, Z x ω ∂P = m) {α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ : ℝ}
    (hα₁ : 0 < α₁) (hν₁ : 0 < ν₁) (hα₂ : 0 < α₂) (hν₂ : 0 < ν₂)
    (hω₁ : 0 ≤ ω₁) (hω₂ : 0 < ω₂) (hξ₂ : 0 < ξ₂)
    (hcov : ∀ x y, cov[Z x, Z y; P] =
      hybridCauchyMaternKernel α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ (x - y)) :
    IsMeanSquareDifferentiable P Z κ ↔ (κ : ℝ) < ν₂ := by
  have hcov' : ∀ x y, cov[Z x, Z y; P] =
      hybridGaussianKernel ω₁ ω₂ ξ₁ ξ₂ (gCauchy α₁ ν₁) (gMatern α₂ ν₂) (x - y) := fun x y ↦ by
    rw [hcov x y, hybridCauchyMaternKernel_eq_hybridGaussianKernel hα₁ hα₂ hν₂ hξ₂]
  rw [isMeanSquareDifferentiable_hybridGaussian_iff hZ hm hω₁ hω₂ hξ₂.le
    (fun u hu ↦ gCauchy_nonneg hα₁.le hν₁.le hu.1.le)
    (fun u hu ↦ gMatern_nonneg hα₂.le hν₂.le (hξ₂.le.trans hu.le))
    ((integrableOn_gCauchy_Ioi hα₁ hν₁).mono_set Ioc_subset_Ioi_self)
    ((integrableOn_gMatern_Ioi hα₂ hν₂).mono_set (Ioi_subset_Ioi hξ₂.le)) hcov',
    integrableOn_rpow_mul_gMatern_Ioi_iff hα₂ hν₂ hξ₂]

/-- Canonical Gaussian process specialization of mean-square differentiability for
`hybridCauchyMaternKernel` via `ProbabilityTheory.gaussianProcessLaw`. -/
theorem isMeanSquareDifferentiable_gaussianProcess_hybridCauchyMatern_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    {α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ : ℝ}
    (hα₁ : 0 < α₁) (hν₁ : 0 < ν₁) (hα₂ : 0 < α₂) (hν₂ : 0 < ν₂)
    (hω₁ : 0 ≤ ω₁) (hω₂ : 0 < ω₂) (hξ₂ : 0 < ξ₂) (κ : ℕ) :
    IsMeanSquareDifferentiable
      (gaussianProcessLaw (0 : E → ℝ)
        (fun x y : E ↦ hybridCauchyMaternKernel α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ (x - y))
        (isCovarianceKernel_hybridCauchyMaternKernel hα₁ hν₁ hα₂ hν₂ hω₁ hω₂.le hξ₂))
      (fun x ω ↦ ω x) κ ↔ (κ : ℝ) < ν₂ :=
  isMeanSquareDifferentiable_hybridCauchyMatern_iff
    (fun x ↦ (isGaussianProcess_eval_gaussianProcessLaw 0 _ _).hasGaussianLaw_eval x |>.memLp_two)
    (fun x ↦ integral_eval_gaussianProcessLaw 0 _ _ x)
    hα₁ hν₁ hα₂ hν₂ hω₁ hω₂ hξ₂
    (fun x y ↦ covariance_eval_gaussianProcessLaw 0 _ _ x y)

/-- Mean-square differentiability characterization for the parsimonious hybrid Cauchy–Matérn
model on any nontrivial real inner-product space `E`. -/
theorem isMeanSquareDifferentiable_parsimoniousCM_iff {Ω E : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] {Z : E → Ω → ℝ} {κ : ℕ} (hZ : ∀ x, MemLp (Z x) 2 P) {m : ℝ}
    (hm : ∀ x, ∫ ω, Z x ω ∂P = m) {α ν₁ ν₂ ω ξ : ℝ}
    (hα : 0 < α) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hω : 0 < ω) (hξ : 0 < ξ)
    (hcov : ∀ x y, cov[Z x, Z y; P] = parsimoniousCMKernel α ν₁ ν₂ ω ξ (x - y)) :
    IsMeanSquareDifferentiable P Z κ ↔ (κ : ℝ) < ν₂ :=
  isMeanSquareDifferentiable_hybridCauchyMatern_iff hZ hm hα hν₁ hα hν₂ hω.le hω hξ
    (fun x y ↦ by rw [hcov x y, parsimoniousCMKernel_def])

/-- Canonical Gaussian process specialization of mean-square differentiability for
`parsimoniousCMKernel` via `ProbabilityTheory.gaussianProcessLaw`. -/
theorem isMeanSquareDifferentiable_gaussianProcess_parsimoniousCM_iff {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Nontrivial E]
    {α ν₁ ν₂ ω ξ : ℝ} (hα : 0 < α) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hω : 0 < ω) (hξ : 0 < ξ)
    (κ : ℕ) :
    IsMeanSquareDifferentiable
      (gaussianProcessLaw (0 : E → ℝ)
        (fun x y : E ↦ parsimoniousCMKernel α ν₁ ν₂ ω ξ (x - y))
        (isCovarianceKernel_parsimoniousCMKernel hα hν₁ hν₂ hω.le hξ))
      (fun x ω ↦ ω x) κ ↔ (κ : ℝ) < ν₂ :=
  isMeanSquareDifferentiable_parsimoniousCM_iff
    (fun x ↦ (isGaussianProcess_eval_gaussianProcessLaw 0 _ _).hasGaussianLaw_eval x |>.memLp_two)
    (fun x ↦ integral_eval_gaussianProcessLaw 0 _ _ x)
    hα hν₁ hν₂ hω hξ
    (fun x y ↦ covariance_eval_gaussianProcessLaw 0 _ _ x y)

/-- **Polynomial long-range decay**: for positive parameters,
`hybridCauchyMaternProfile α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ h / h ^ (-ν₁) → ω₁ * α₁ ^ (ν₁ / 2)` as
`h → ∞`, independent of the Matérn parameters `(α₂, ν₂, ω₂, ξ₂)`. -/
theorem tendsto_hybridCauchyMaternProfile_div_rpow {α₁ ν₁ α₂ ν₂ ξ₁ ξ₂ : ℝ}
    (hα₁ : 0 < α₁) (hν₁ : 0 < ν₁) (hα₂ : 0 < α₂) (hν₂ : 0 < ν₂)
    (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂) (ω₁ ω₂ : ℝ) :
    Tendsto (fun h : ℝ ↦ hybridCauchyMaternProfile α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ h / h ^ (-ν₁))
      atTop (𝓝 (ω₁ * α₁ ^ (ν₁ / 2))) := by
  have hgam : Tendsto (fun h : ℝ ↦ TauCeti.regularizedGamma (ν₁ / 2) ((h ^ 2 + α₁) * ξ₁))
      atTop (𝓝 1) :=
    (TauCeti.tendsto_regularizedGamma_atTop (half_pos hν₁)).comp
      (((tendsto_pow_atTop two_ne_zero).atTop_add tendsto_const_nhds).atTop_mul_const hξ₁)
  have hpiece : Tendsto (fun h : ℝ ↦ ω₁ * hybridCauchyPieceProfile α₁ ν₁ ξ₁ h / h ^ (-ν₁))
      atTop (𝓝 (ω₁ * α₁ ^ (ν₁ / 2))) := by
    have hlim := ((hgam.mul (tendsto_cauchyProfile_div_rpow (ν := ν₁) hα₁)).const_mul ω₁)
    rw [one_mul] at hlim
    exact hlim.congr fun h ↦ by rw [hybridCauchyPieceProfile_def]; ring
  set p : ℕ := Nat.ceil ν₁
  have htail_p : Tendsto (fun h : ℝ ↦ h ^ p * (hybridMaternTailProfile α₂ ν₂ ξ₂ h * ω₂))
      atTop (𝓝 0) :=
    (tendsto_pow_mul_hybridGaussianProfile_sub_head ω₁ ω₂ ξ₁ hξ₂ (gCauchy α₁ ν₁)
      ((integrableOn_gMatern_Ioi hα₂ hν₂).mono_set (Ioi_subset_Ioi hξ₂.le)) p).congr fun h ↦ by
      rw [← hybridCauchyMaternProfile_eq_hybridGaussianProfile hα₁ hα₂ hν₂ hξ₂,
        hybridCauchyMaternProfile_def, hybridCauchyPieceProfile_eq_integral hα₁,
        add_sub_cancel_left, mul_comm ω₂]
  have htail : Tendsto (fun h : ℝ ↦ ω₂ * hybridMaternTailProfile α₂ ν₂ ξ₂ h / h ^ (-ν₁))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa using htail_p.norm)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with h hh
    have hh0 : 0 < h := zero_lt_one.trans_le hh
    rw [Real.norm_eq_abs, Real.rpow_neg hh0.le, div_inv_eq_mul, abs_mul, abs_mul,
      abs_of_nonneg (Real.rpow_nonneg hh0.le ν₁), abs_of_nonneg hh0.le]
    have hrpow : h ^ ν₁ ≤ h ^ p := by
      rw [← Real.rpow_natCast h p]; exact Real.rpow_le_rpow_of_exponent_le hh (Nat.le_ceil ν₁)
    calc |ω₂| * |hybridMaternTailProfile α₂ ν₂ ξ₂ h| * h ^ ν₁
        = h ^ ν₁ * (|hybridMaternTailProfile α₂ ν₂ ξ₂ h| * |ω₂|) := by ring
      _ ≤ h ^ p * (|hybridMaternTailProfile α₂ ν₂ ξ₂ h| * |ω₂|) := by gcongr
  have hsum := hpiece.add htail
  rw [add_zero] at hsum
  exact hsum.congr fun h ↦ by rw [hybridCauchyMaternProfile_def, add_div]

/-- Positive-constant asymptotic equivalence form `φ_CM(h) ~ h ^ (-ν₁)` as `h → ∞` for
positive parameters. -/
theorem exists_pos_tendsto_hybridCauchyMaternProfile_div_rpow {α₁ ν₁ α₂ ν₂ ω₁ ξ₁ ξ₂ : ℝ}
    (hα₁ : 0 < α₁) (hν₁ : 0 < ν₁) (hα₂ : 0 < α₂) (hν₂ : 0 < ν₂)
    (hω₁ : 0 < ω₁) (hξ₁ : 0 < ξ₁) (hξ₂ : 0 < ξ₂) (ω₂ : ℝ) :
    ∃ c₀ : ℝ, 0 < c₀ ∧
      Tendsto (fun h : ℝ ↦ hybridCauchyMaternProfile α₁ ν₁ α₂ ν₂ ω₁ ω₂ ξ₁ ξ₂ h / h ^ (-ν₁))
        atTop (𝓝 c₀) :=
  ⟨ω₁ * α₁ ^ (ν₁ / 2), mul_pos hω₁ (Real.rpow_pos_of_pos hα₁ _),
    tendsto_hybridCauchyMaternProfile_div_rpow hα₁ hν₁ hα₂ hν₂ hξ₁ hξ₂ ω₁ ω₂⟩

/-- Polynomial long-range decay for the parsimonious hybrid Cauchy–Matérn profile. -/
theorem tendsto_parsimoniousCMProfile_div_rpow {α ν₁ ν₂ ξ : ℝ}
    (hα : 0 < α) (hν₁ : 0 < ν₁) (hν₂ : 0 < ν₂) (hξ : 0 < ξ) (ω : ℝ) :
    Tendsto (fun h : ℝ ↦ parsimoniousCMProfile α ν₁ ν₂ ω ξ h / h ^ (-ν₁))
      atTop (𝓝 (ω * α ^ (ν₁ / 2))) :=
  tendsto_hybridCauchyMaternProfile_div_rpow hα hν₁ hα hν₂ hξ hξ ω ω

end MeanSquareDifferentiabilityAndDecay

/-! ### 4. Canonical Gaussian Process Non-Vacuity Witnesses -/

section NonVacuityWitnesses

/-- Canonical centered parsimonious hybrid Cauchy–Matérn Gaussian process law on `ℝ²` for
`α = 1 / 8`, `ν₁ = 3 / 4`, `ν₂ = 3 / 2`, `ω = 1 / 2`, `ξ = 3`. -/
def parsimoniousCMWitnessLaw : Measure (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  gaussianProcessLaw (0 : EuclideanSpace ℝ (Fin 2) → ℝ)
    (fun x y : EuclideanSpace ℝ (Fin 2) ↦
      parsimoniousCMKernel (1 / 8) (3 / 4) (3 / 2) (1 / 2) 3 (x - y))
    (isCovarianceKernel_parsimoniousCMKernel (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num))

/-- Definitional expansion of `parsimoniousCMWitnessLaw`. -/
theorem parsimoniousCMWitnessLaw_def :
    parsimoniousCMWitnessLaw = gaussianProcessLaw (0 : EuclideanSpace ℝ (Fin 2) → ℝ)
      (fun x y : EuclideanSpace ℝ (Fin 2) ↦
        parsimoniousCMKernel (1 / 8) (3 / 4) (3 / 2) (1 / 2) 3 (x - y))
      (isCovarianceKernel_parsimoniousCMKernel (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)) := by rfl

/-- On `EuclideanSpace ℝ (Fin 2)`, the canonical centered parsimonious hybrid Cauchy–Matérn
Gaussian process with `ν₁ = 3 / 4` and `ν₂ = 3 / 2` is `1`-times mean-square differentiable. -/
theorem isMeanSquareDifferentiable_parsimoniousCMWitness_one :
    IsMeanSquareDifferentiable parsimoniousCMWitnessLaw (fun x ω ↦ ω x) 1 := by
  rw [parsimoniousCMWitnessLaw_def, isMeanSquareDifferentiable_gaussianProcess_parsimoniousCM_iff
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 1]
  norm_num

/-- On `EuclideanSpace ℝ (Fin 2)`, the canonical centered parsimonious hybrid Cauchy–Matérn
Gaussian process with `ν₁ = 3 / 4` and `ν₂ = 3 / 2` fails `2`-times mean-square
differentiability. -/
theorem not_isMeanSquareDifferentiable_parsimoniousCMWitness_two :
    ¬ IsMeanSquareDifferentiable parsimoniousCMWitnessLaw (fun x ω ↦ ω x) 2 := by
  rw [parsimoniousCMWitnessLaw_def, isMeanSquareDifferentiable_gaussianProcess_parsimoniousCM_iff
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) 2]
  norm_num

/-- On `EuclideanSpace ℝ (Fin 2)`, the canonical centered parsimonious hybrid Cauchy–Matérn
Gaussian process with `ν₁ = 3 / 4` and `ν₂ = 1 / 2` is `0`-times mean-square differentiable but
fails `1`-times mean-square differentiability. -/
theorem isMeanSquareDifferentiable_parsimoniousCM_half_zero_and_not_one :
    let P := gaussianProcessLaw (0 : EuclideanSpace ℝ (Fin 2) → ℝ)
      (fun x y : EuclideanSpace ℝ (Fin 2) ↦
        parsimoniousCMKernel (1 / 8) (3 / 4) (1 / 2) (1 / 2) 3 (x - y))
      (isCovarianceKernel_parsimoniousCMKernel (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num))
    IsMeanSquareDifferentiable P (fun x ω ↦ ω x) 0 ∧
      ¬ IsMeanSquareDifferentiable P (fun x ω ↦ ω x) 1 := by
  refine ⟨?_, ?_⟩ <;>
    rw [isMeanSquareDifferentiable_gaussianProcess_parsimoniousCM_iff
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)] <;> norm_num

/-- Complete non-vacuity witness on `EuclideanSpace ℝ (Fin 2)` uniting positive variance at the
origin, exact mean-square differentiability separation (`1`-MSD and not `2`-MSD), and explicit
`h ^ (-3 / 4)` polynomial long-range decay. -/
theorem exists_parsimoniousCM_gaussianProcess_witness :
    0 < parsimoniousCMProfile (1 / 8) (3 / 4) (3 / 2) (1 / 2) 3 0 ∧
      IsMeanSquareDifferentiable parsimoniousCMWitnessLaw (fun x ω ↦ ω x) 1 ∧
      ¬ IsMeanSquareDifferentiable parsimoniousCMWitnessLaw (fun x ω ↦ ω x) 2 ∧
      ∃ c₀ : ℝ, 0 < c₀ ∧ Tendsto (fun h : ℝ ↦
          parsimoniousCMProfile (1 / 8) (3 / 4) (3 / 2) (1 / 2) 3 h / h ^ (-(3 / 4 : ℝ)))
        atTop (𝓝 c₀) :=
  ⟨by rw [parsimoniousCMProfile_def]
      exact hybridCauchyMaternProfile_zero_pos (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num),
    isMeanSquareDifferentiable_parsimoniousCMWitness_one,
    not_isMeanSquareDifferentiable_parsimoniousCMWitness_two,
    exists_pos_tendsto_hybridCauchyMaternProfile_div_rpow (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (1 / 2)⟩

end NonVacuityWitnesses

end Papers.arxiv_2301_05602

end
