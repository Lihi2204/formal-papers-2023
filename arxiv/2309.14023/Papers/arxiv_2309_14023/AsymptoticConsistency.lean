module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jerzy Cioslowski, Oliver M. Brown, Tomasz
   Maciazek, "Natural orbitals and their occupation numbers for free anyons in the magnetic
   gauge", arXiv:2309.14023 (v1), https://arxiv.org/abs/2309.14023v1, DOI:
   https://doi.org/10.1103/PhysRevA.109.023316. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.Bessel
public import Papers.arxiv_2309_14023.OscillatoryAsymptotics
public import TauCeti.Analysis.SpecialFunctions.Erf.Basic

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Asymptotic Consistency Equation and Error-Function Phase Solution

Formalization of the Bessel natural-orbital ansatz, change of variables to the phase coordinate,
phase-shift invariance, Taylor expansion around coalescence, reduced consistency equation (with
erratum counterexample for the spurious `q(u₁)` factor), and the error-function phase solution
from Section 3 of Cioslowski, Brown, and Maciążek, *Natural orbitals and their occupation numbers
for free anyons in the magnetic gauge* (`arXiv:2309.14023v1`).

## Main declarations

* `besselAnsatz`, `inverseTransformedKernel`: Bessel natural-orbital ansatz and transformed
  radial kernel `F(u)`.
* `cuspCosIntegral_shifted_eq_oscillatory`, `cuspCosIntegral_eq_oscillatory`: change of variables
  `u = g(r)`, `q = g⁻¹` transforming the cosine-approximated cusp integral into the oscillatory
  integral.
* `reducedConsistencyEq`, `phaseShiftedReducedConsistencyEq`,
  `phaseShiftedReducedConsistencyEq_iff`: corrected reduced consistency equation and proof of
  invariance under constant phase shifts.
* `printedSpuriousReducedConsistencyEq`, `erratum_reducedConsistency_spurious_q`: literal printed
  form of Eq. (26) and counterexample establishing the spurious `q(u₁)` factor.
* `rpow_abs_sub_comp_taylor_isBigO`: local Taylor bound
  `|q(u₁) - q(u₂)|^{α+1} - |u₁ - u₂|^{α+1} (q'(u₁))^{α+1} = O(|u₁ - u₂|^{α+2})`.
* `gaussianTailIntegral`, `cuspPhaseCoupling`, `erfPhaseFun`, `erfPhaseInverse`: consistency
  constants and the error-function phase `g(r) = erf(r / √(α + 2))` with its inverse `q`.
* `erfPhaseFun_eq_integral`, `tendsto_erfPhaseFun_div_nhdsGT_zero`,
  `reducedConsistencyEq_of_erfPhase`: integral representation, origin slope limit, and
  verification that `q = erfPhaseInverse α` solves `reducedConsistencyEq` identically on `(0, 1)`.

## Source correspondence

*  (Eq. (22)): `besselAnsatz`.
*  (Eq. (24)) and prose L273: `cuspCosIntegral_eq_oscillatory`,
  `cuspCosIntegral_shifted_eq_oscillatory`, `phaseShiftedReducedConsistencyEq`,
  `phaseShiftedReducedConsistencyEq_iff`.
*  (L281): `inverseTransformedKernel`.
* L285–288 (`gather*`): `rpow_abs_sub_comp_taylor_isBigO`.
*  (Eq. (25)): real-part oscillatory integral in
  `cuspCosIntegral_eq_oscillatory`.
*  (Eq. (26)): `reducedConsistencyEq`.
*  (Eq. (27)) and Eqs. (28)–(29), (33)–(34), L266: `gaussianTailIntegral`,
  `gaussianTailIntegral_eq`, `cuspPhaseCoupling`, `erfPhaseFun`, `erfPhaseInverse`,
  `erfPhaseFun_eq_integral`, `tendsto_erfPhaseFun_div_nhdsGT_zero`,
  `reducedConsistencyEq_of_erfPhase`.

## Formalization Notes

*  (Eq. (26)): prints a spurious extra factor `q(u₁)` on the
  right-hand side (`printedSpuriousReducedConsistencyEq`), disproved by
  `erratum_reducedConsistency_spurious_q`.
-/

namespace Papers.arxiv_2309_14023

open scoped Real Asymptotics Topology
open MeasureTheory Set Filter

public section

/-! ### Bessel natural-orbital ansatz, change of variables, and reduced consistency equation -/

/-- Bessel ansatz `\psi_{nl}(r) = f_{nl}(r) J_l(\kappa_{nl} g_{nl}(r))`. -/
noncomputable def besselAnsatz (l : ℕ) (f g : ℝ → ℝ) (κ r : ℝ) : ℝ :=
  f r * Real.besselJ (l : ℝ) (κ * g r)

@[simp]
theorem besselAnsatz_apply (l : ℕ) (f g : ℝ → ℝ) (κ r : ℝ) :
    besselAnsatz l f g κ r = f r * Real.besselJ (l : ℝ) (κ * g r) := by
  unfold besselAnsatz; rfl

/-- Transformed radial kernel
`F(u) = (1 / \sqrt{u}) q(u) q'(u) e^{-q(u)^2} f_{nl}(q(u))`. -/
noncomputable def inverseTransformedKernel (f q : ℝ → ℝ) (u : ℝ) : ℝ :=
  (1 / Real.sqrt u) * q u * deriv q u * Real.exp (-(q u) ^ 2) * f (q u)

@[simp]
theorem inverseTransformedKernel_apply (f q : ℝ → ℝ) (u : ℝ) :
    inverseTransformedKernel f q u =
      (1 / Real.sqrt u) * q u * deriv q u * Real.exp (-(q u) ^ 2) * f (q u) := by
  unfold inverseTransformedKernel; rfl

/-- Phase-shifted change of variables `u_i = g(r_i)`, `q = g⁻¹` transforming the cosine cusp
integral with arbitrary constant phase offset `φ` into the real part of the complex oscillatory
integral (Section 3, `\eqref{eq:fredholminteqcos}`, prose L273). -/
theorem cuspCosIntegral_shifted_eq_oscillatory {α κ u₁ u_inf : ℝ} {f g q : ℝ → ℝ} (φ : ℝ)
    (hu_inf : 0 < u_inf)
    (hq_img : q '' Set.Ioo (0 : ℝ) u_inf = Set.Ioi (0 : ℝ))
    (hq_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) u_inf, HasDerivAt q (deriv q u) u)
    (hq_pos : ∀ u ∈ Set.Ioo (0 : ℝ) u_inf, 0 < deriv q u)
    (hgq : ∀ u ∈ Set.Ioo (0 : ℝ) u_inf, g (q u) = u)
    (hint : IntegrableOn (fun u₂ : ℝ ↦
      inverseTransformedKernel f q u₂ * |q u₁ - q u₂| ^ (α + 1))
      (Set.Ioo (0 : ℝ) u_inf)) :
    (∫ r₂ in Set.Ioi (0 : ℝ),
        |q u₁ - r₂| ^ (α + 1) * (r₂ * Real.exp (-r₂ ^ 2) * f r₂ / Real.sqrt (g r₂)) *
          Real.cos (κ * g r₂ + φ)) =
      Complex.re (∫ u₂ in (0 : ℝ)..u_inf,
        (inverseTransformedKernel f q u₂ : ℂ) *
          (|q u₁ - q u₂| ^ (α + 1) : ℝ) * Complex.exp (Complex.I * (κ * u₂ + φ))) := by
  have hq_inj : Set.InjOn q (Set.Ioo (0 : ℝ) u_inf) :=
    (strictMonoOn_of_deriv_pos (convex_Ioo 0 u_inf)
      (fun u hu ↦ (hq_deriv u hu).continuousAt.continuousWithinAt)
      (fun u hu ↦ hq_pos u (interior_subset hu))).injOn
  have hcov :
      (∫ r₂ in Set.Ioi (0 : ℝ),
        |q u₁ - r₂| ^ (α + 1) * (r₂ * Real.exp (-r₂ ^ 2) * f r₂ / Real.sqrt (g r₂)) *
          Real.cos (κ * g r₂ + φ)) =
      ∫ u₂ in Set.Ioo (0 : ℝ) u_inf,
        inverseTransformedKernel f q u₂ * |q u₁ - q u₂| ^ (α + 1) * Real.cos (κ * u₂ + φ) := by
    rw [← hq_img, MeasureTheory.integral_image_eq_integral_abs_deriv_smul measurableSet_Ioo
      (fun u hu ↦ (hq_deriv u hu).hasDerivWithinAt) hq_inj]
    refine setIntegral_congr_fun measurableSet_Ioo (fun u₂ hu₂ ↦ ?_)
    rw [smul_eq_mul, abs_of_pos (hq_pos u₂ hu₂), hgq u₂ hu₂, inverseTransformedKernel_apply]; ring
  have hre_pt : ∀ u₂ : ℝ,
      Complex.re ((inverseTransformedKernel f q u₂ : ℂ) *
        (|q u₁ - q u₂| ^ (α + 1) : ℝ) * Complex.exp (Complex.I * (κ * u₂ + φ))) =
      inverseTransformedKernel f q u₂ * |q u₁ - q u₂| ^ (α + 1) * Real.cos (κ * u₂ + φ) := by
    intro u₂
    have hexp : Complex.exp (Complex.I * ((κ : ℂ) * (u₂ : ℂ) + (φ : ℂ))) =
        Complex.exp (((κ * u₂ + φ : ℝ) : ℂ) * Complex.I) := by
      congr 1; push_cast; ring
    rw [← Complex.ofReal_mul, hexp, Complex.exp_ofReal_mul_I, Complex.re_ofReal_mul]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, sub_self, add_zero]
  have hint_c : IntegrableOn (fun u₂ : ℝ ↦
      (inverseTransformedKernel f q u₂ : ℂ) *
        (|q u₁ - q u₂| ^ (α + 1) : ℝ) * Complex.exp (Complex.I * (κ * u₂ + φ)))
      (Set.Ioo (0 : ℝ) u_inf) := by
    refine hint.norm.mono' ?_ (Filter.Eventually.of_forall fun u₂ ↦ ?_)
    · simp_rw [← Complex.ofReal_mul]
      exact (Complex.continuous_ofReal.comp_aestronglyMeasurable hint.aestronglyMeasurable).mul
        ((Complex.continuous_exp.comp (continuous_const.mul
          ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).add
            continuous_const))).aestronglyMeasurable)
    · have hexp : Complex.exp (Complex.I * ((κ : ℂ) * (u₂ : ℂ) + (φ : ℂ))) =
          Complex.exp (((κ * u₂ + φ : ℝ) : ℂ) * Complex.I) := by
        congr 1; push_cast; ring
      rw [← Complex.ofReal_mul, norm_mul, hexp, Complex.norm_exp_ofReal_mul_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
  rw [hcov, intervalIntegral.integral_of_le hu_inf.le, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  have hre_int : ∫ x in Set.Ioo (0 : ℝ) u_inf,
      Complex.re ((inverseTransformedKernel f q x : ℂ) *
        (|q u₁ - q x| ^ (α + 1) : ℝ) * Complex.exp (Complex.I * (κ * x + φ))) =
      Complex.re (∫ x in Set.Ioo (0 : ℝ) u_inf,
        (inverseTransformedKernel f q x : ℂ) *
          (|q u₁ - q x| ^ (α + 1) : ℝ) * Complex.exp (Complex.I * (κ * x + φ))) := by
    simpa [RCLike.re_to_complex] using integral_re hint_c
  rw [← hre_int]
  refine setIntegral_congr_fun measurableSet_Ioo (fun u₂ _ ↦ (hre_pt u₂).symm)

/-- Change of variables `u_i = g(r_i)`, `q = g^{-1}` transforming the cosine-approximated
cusp Fredholm integral `\eqref{eq:fredholminteqcos}` into the real part of the complex oscillatory
integral in `\eqref{eq:integral_real_F}`. -/
theorem cuspCosIntegral_eq_oscillatory {α κ u₁ u_inf : ℝ} {f g q : ℝ → ℝ}
    (hu_inf : 0 < u_inf)
    (hq_img : q '' Set.Ioo (0 : ℝ) u_inf = Set.Ioi (0 : ℝ))
    (hq_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) u_inf, HasDerivAt q (deriv q u) u)
    (hq_pos : ∀ u ∈ Set.Ioo (0 : ℝ) u_inf, 0 < deriv q u)
    (hgq : ∀ u ∈ Set.Ioo (0 : ℝ) u_inf, g (q u) = u)
    (hint : IntegrableOn (fun u₂ : ℝ ↦
      inverseTransformedKernel f q u₂ * |q u₁ - q u₂| ^ (α + 1))
      (Set.Ioo (0 : ℝ) u_inf)) :
    (∫ r₂ in Set.Ioi (0 : ℝ),
        |q u₁ - r₂| ^ (α + 1) * (r₂ * Real.exp (-r₂ ^ 2) * f r₂ / Real.sqrt (g r₂)) *
          Real.cos (κ * g r₂)) =
      Complex.re (∫ u₂ in (0 : ℝ)..u_inf,
        (inverseTransformedKernel f q u₂ : ℂ) *
          (|q u₁ - q u₂| ^ (α + 1) : ℝ) * Complex.exp (Complex.I * κ * u₂)) := by
  simpa [add_zero, mul_assoc] using
    cuspCosIntegral_shifted_eq_oscillatory 0 hu_inf hq_img hq_deriv hq_pos hgq hint

/-- Corrected reduced consistency equation (, Eq. (26)):
`-(2 / \kappa^{\alpha+2}) \cos(\pi \alpha / 2) \cos(\kappa u_1) F(u_1) \Gamma(\alpha + 2)
  = \sigma \frac{q(u_1) f(q(u_1))}{\mathcal{B}(\alpha) \sqrt{u_1} (q'(u_1))^{\alpha+1}}
    \cos(\kappa u_1)`. -/
def reducedConsistencyEq (α κ σ B : ℝ) (f q : ℝ → ℝ) (u₁ : ℝ) : Prop :=
  -(2 / κ ^ (α + 2)) * Real.cos (Real.pi * α / 2) * Real.cos (κ * u₁) *
      inverseTransformedKernel f q u₁ * Real.Gamma (α + 2) =
    σ * (q u₁ * f (q u₁) / (B * Real.sqrt u₁ * (deriv q u₁) ^ (α + 1))) *
      Real.cos (κ * u₁)

theorem reducedConsistencyEq_def (α κ σ B : ℝ) (f q : ℝ → ℝ) (u₁ : ℝ) :
    reducedConsistencyEq α κ σ B f q u₁ ↔
      -(2 / κ ^ (α + 2)) * Real.cos (Real.pi * α / 2) * Real.cos (κ * u₁) *
          inverseTransformedKernel f q u₁ * Real.Gamma (α + 2) =
        σ * (q u₁ * f (q u₁) / (B * Real.sqrt u₁ * (deriv q u₁) ^ (α + 1))) *
          Real.cos (κ * u₁) :=
  Iff.rfl

/-- Phase-shifted reduced consistency equation with constant phase offset `φ` (modeling the
omitted `-(2l+1)\pi/4` Bessel phase in Section 3, L273). -/
def phaseShiftedReducedConsistencyEq (α κ σ B φ : ℝ) (f q : ℝ → ℝ) (u₁ : ℝ) : Prop :=
  -(2 / κ ^ (α + 2)) * Real.cos (Real.pi * α / 2) * Real.cos (κ * u₁ + φ) *
      inverseTransformedKernel f q u₁ * Real.Gamma (α + 2) =
    σ * (q u₁ * f (q u₁) / (B * Real.sqrt u₁ * (deriv q u₁) ^ (α + 1))) *
      Real.cos (κ * u₁ + φ)

theorem phaseShiftedReducedConsistencyEq_def (α κ σ B φ : ℝ) (f q : ℝ → ℝ) (u₁ : ℝ) :
    phaseShiftedReducedConsistencyEq α κ σ B φ f q u₁ ↔
      -(2 / κ ^ (α + 2)) * Real.cos (Real.pi * α / 2) * Real.cos (κ * u₁ + φ) *
          inverseTransformedKernel f q u₁ * Real.Gamma (α + 2) =
        σ * (q u₁ * f (q u₁) / (B * Real.sqrt u₁ * (deriv q u₁) ^ (α + 1))) *
          Real.cos (κ * u₁ + φ) :=
  Iff.rfl

/-- Ignoring a constant phase offset `φ` (such as `-(2l+1)\pi/4`) leaves the reduced consistency
equation invariant away from zeros of the cosine factors (Section 3, prose L273). -/
theorem phaseShiftedReducedConsistencyEq_iff {α κ σ B φ : ℝ} {f q : ℝ → ℝ} {u₁ : ℝ}
    (hcos : Real.cos (κ * u₁) ≠ 0) (hcosφ : Real.cos (κ * u₁ + φ) ≠ 0) :
    phaseShiftedReducedConsistencyEq α κ σ B φ f q u₁ ↔
      reducedConsistencyEq α κ σ B f q u₁ := by
  let lhs0 : ℝ := -(2 / κ ^ (α + 2)) * Real.cos (Real.pi * α / 2) *
    inverseTransformedKernel f q u₁ * Real.Gamma (α + 2)
  let rhs0 : ℝ := σ * (q u₁ * f (q u₁) / (B * Real.sqrt u₁ * (deriv q u₁) ^ (α + 1)))
  have hL : ∀ θ : ℝ, Real.cos θ ≠ 0 →
      ((-(2 / κ ^ (α + 2)) * Real.cos (Real.pi * α / 2) * Real.cos θ *
          inverseTransformedKernel f q u₁ * Real.Gamma (α + 2) = rhs0 * Real.cos θ) ↔
        lhs0 = rhs0) := fun θ hθ ↦ by
    have heq : -(2 / κ ^ (α + 2)) * Real.cos (Real.pi * α / 2) * Real.cos θ *
        inverseTransformedKernel f q u₁ * Real.Gamma (α + 2) = lhs0 * Real.cos θ := by
      dsimp [lhs0]; ring
    rw [heq]
    exact ⟨mul_right_cancel₀ hθ, fun h ↦ congrArg (· * Real.cos θ) h⟩
  rw [phaseShiftedReducedConsistencyEq_def, reducedConsistencyEq_def]
  exact (hL (κ * u₁ + φ) hcosφ).trans (hL (κ * u₁) hcos).symm

/-- Literal printed form of  (Eq. (26)) carrying a spurious
extra factor `q(u_1)` on the right-hand side. -/
def printedSpuriousReducedConsistencyEq (α κ σ B : ℝ) (f q : ℝ → ℝ) (u₁ : ℝ) : Prop :=
  -(2 / κ ^ (α + 2)) * Real.cos (Real.pi * α / 2) * Real.cos (κ * u₁) *
      inverseTransformedKernel f q u₁ * Real.Gamma (α + 2) =
    σ * q u₁ * (q u₁ * f (q u₁) / (B * Real.sqrt u₁ * (deriv q u₁) ^ (α + 1))) *
      Real.cos (κ * u₁)

theorem printedSpuriousReducedConsistencyEq_def (α κ σ B : ℝ) (f q : ℝ → ℝ) (u₁ : ℝ) :
    printedSpuriousReducedConsistencyEq α κ σ B f q u₁ ↔
      -(2 / κ ^ (α + 2)) * Real.cos (Real.pi * α / 2) * Real.cos (κ * u₁) *
          inverseTransformedKernel f q u₁ * Real.Gamma (α + 2) =
        σ * q u₁ * (q u₁ * f (q u₁) / (B * Real.sqrt u₁ * (deriv q u₁) ^ (α + 1))) *
          Real.cos (κ * u₁) :=
  Iff.rfl

/-- Erratum counterexample for  (Eq. (26)): with the asymptotic
error-function phase `g(r) = \mathrm{erf}(r / \sqrt{\alpha + 2})` and inverse
`q(u) = \sqrt{\alpha + 2} \mathrm{erf}^{-1}(u)`, the corrected equation `reducedConsistencyEq`
holds identically, whereas the literal printed equation `printedSpuriousReducedConsistencyEq`
fails because `q(u₁) = 1/2 ≠ 1`. -/
theorem erratum_reducedConsistency_spurious_q {α B : ℝ} (hα₀ : 0 < α) (hα₁ : α < 1)
    (hB : B ≠ 0) {f : ℝ → ℝ} (hf : f (1 / 2) ≠ 0) :
    let g : ℝ → ℝ := fun r ↦ TauCeti.Real.erf (r / Real.sqrt (α + 2))
    let q : ℝ → ℝ := fun u ↦ Real.sqrt (α + 2) * Real.erfInv u
    let u₁ : ℝ := TauCeti.Real.erf (1 / (2 * Real.sqrt (α + 2)))
    let κ : ℝ := Real.pi / u₁
    let σ : ℝ := -(2 * B * Real.Gamma (α + 2) * Real.cos (Real.pi * α / 2) / κ ^ (α + 2)) *
      (Real.sqrt (Real.pi * (α + 2)) / 2) ^ (α + 2)
    0 < u₁ ∧ u₁ < 1 ∧ g (q u₁) = u₁ ∧ q u₁ = 1 / 2 ∧
      reducedConsistencyEq α κ σ B f q u₁ ∧
      ¬ printedSpuriousReducedConsistencyEq α κ σ B f q u₁ := by
  intro g q u₁ κ σ
  have hα2 : 0 < α + 2 := by linarith
  have hsq : 0 < Real.sqrt (α + 2) := Real.sqrt_pos.mpr hα2
  have hu₁_pos : 0 < u₁ := TauCeti.Real.erf_pos (by positivity)
  have hu₁_lt : u₁ < 1 := TauCeti.Real.erf_lt_one _
  have herfInv_u₁ : Real.erfInv u₁ = 1 / (2 * Real.sqrt (α + 2)) := Real.erfInv_erf _
  have hq_u₁ : q u₁ = 1 / 2 := by simp only [q, herfInv_u₁]; field_simp [hsq.ne']
  have hg_q : g (q u₁) = u₁ := by simp only [g, hq_u₁, u₁]; congr 1; ring
  have hderiv_q : deriv q u₁ =
      Real.sqrt (Real.pi * (α + 2)) / 2 * Real.exp (Real.erfInv u₁ ^ 2) := by
    have hd : HasDerivAt q
        (Real.sqrt (α + 2) * (Real.sqrt Real.pi / 2 * Real.exp (Real.erfInv u₁ ^ 2))) u₁ :=
      (Real.hasDerivAt_erfInv ⟨by linarith, hu₁_lt⟩).const_mul (Real.sqrt (α + 2))
    rw [hd.deriv, Real.sqrt_mul Real.pi_pos.le]; ring
  have hderiv_pos : 0 < deriv q u₁ := by rw [hderiv_q]; positivity
  have hκ_pos : 0 < κ := div_pos Real.pi_pos hu₁_pos
  have hcos_κ : Real.cos (κ * u₁) = -1 := by
    simp only [κ, div_mul_cancel₀ _ hu₁_pos.ne', Real.cos_pi]
  have hcos_α : 0 < Real.cos (Real.pi * α / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
  have hexp_cancel :
      (deriv q u₁) ^ (α + 2) * Real.exp (-(q u₁) ^ 2) =
        (Real.sqrt (Real.pi * (α + 2)) / 2) ^ (α + 2) := by
    rw [hderiv_q, Real.mul_rpow (by positivity) (Real.exp_pos _).le, mul_assoc,
      ← Real.exp_mul, ← Real.exp_add]
    have hpow : Real.erfInv u₁ ^ 2 * (α + 2) + -(q u₁) ^ 2 = 0 := by
      rw [hq_u₁, herfInv_u₁]
      calc (1 / (2 * Real.sqrt (α + 2))) ^ 2 * (α + 2) + -(1 / 2 : ℝ) ^ 2
          = (α + 2) / (4 * Real.sqrt (α + 2) ^ 2) - 1 / 4 := by ring
        _ = (α + 2) / (4 * (α + 2)) - 1 / 4 := by rw [Real.sq_sqrt hα2.le]
        _ = 0 := by field_simp [hα2.ne']; ring
    rw [hpow, Real.exp_zero, mul_one]
  have hcorr : reducedConsistencyEq α κ σ B f q u₁ := by
    rw [reducedConsistencyEq_def, inverseTransformedKernel_apply]
    have hpow_split : (deriv q u₁) ^ (α + 2) = deriv q u₁ * (deriv q u₁) ^ (α + 1) := by
      rw [show α + 2 = 1 + (α + 1) by ring, Real.rpow_add hderiv_pos, Real.rpow_one]
    have hkey : -(2 / κ ^ (α + 2)) * Real.cos (Real.pi * α / 2) * Real.Gamma (α + 2) *
        deriv q u₁ * Real.exp (-(q u₁) ^ 2) = σ / (B * (deriv q u₁) ^ (α + 1)) := by
      rw [eq_div_iff (mul_ne_zero hB (Real.rpow_pos_of_pos hderiv_pos _).ne')]
      calc -(2 / κ ^ (α + 2)) * Real.cos (Real.pi * α / 2) * Real.Gamma (α + 2) *
            deriv q u₁ * Real.exp (-(q u₁) ^ 2) * (B * (deriv q u₁) ^ (α + 1))
          = -(2 * B * Real.Gamma (α + 2) * Real.cos (Real.pi * α / 2) / κ ^ (α + 2)) *
              ((deriv q u₁ * (deriv q u₁) ^ (α + 1)) * Real.exp (-(q u₁) ^ 2)) := by ring
        _ = σ := by rw [← hpow_split, hexp_cancel]
    calc -(2 / κ ^ (α + 2)) * Real.cos (Real.pi * α / 2) * Real.cos (κ * u₁) *
          (1 / Real.sqrt u₁ * q u₁ * deriv q u₁ * Real.exp (-(q u₁) ^ 2) * f (q u₁)) *
          Real.Gamma (α + 2)
        = (-(2 / κ ^ (α + 2)) * Real.cos (Real.pi * α / 2) * Real.Gamma (α + 2) *
            deriv q u₁ * Real.exp (-(q u₁) ^ 2)) *
          (q u₁ * f (q u₁) / Real.sqrt u₁) * Real.cos (κ * u₁) := by ring
      _ = (σ / (B * (deriv q u₁) ^ (α + 1))) *
          (q u₁ * f (q u₁) / Real.sqrt u₁) * Real.cos (κ * u₁) := by rw [hkey]
      _ = σ * (q u₁ * f (q u₁) / (B * Real.sqrt u₁ * (deriv q u₁) ^ (α + 1))) *
          Real.cos (κ * u₁) := by ring
  refine ⟨hu₁_pos, hu₁_lt, hg_q, hq_u₁, hcorr, fun hprint ↦ ?_⟩
  rw [printedSpuriousReducedConsistencyEq_def] at hprint
  rw [reducedConsistencyEq_def] at hcorr
  have hlhs_ne : -(2 / κ ^ (α + 2)) * Real.cos (Real.pi * α / 2) * Real.cos (κ * u₁) *
      inverseTransformedKernel f q u₁ * Real.Gamma (α + 2) ≠ 0 := by
    rw [inverseTransformedKernel_apply, hq_u₁, hcos_κ]
    have hpos : 0 < (2 / κ ^ (α + 2)) * Real.cos (Real.pi * α / 2) *
        (1 / Real.sqrt u₁ * (1 / 2) * deriv q u₁ * Real.exp (-(1 / 2 : ℝ) ^ 2)) *
        Real.Gamma (α + 2) := by
      have := Real.Gamma_pos_of_pos hα2; positivity
    have heq : -(2 / κ ^ (α + 2)) * Real.cos (Real.pi * α / 2) * (-1) *
        (1 / Real.sqrt u₁ * (1 / 2) * deriv q u₁ * Real.exp (-(1 / 2 : ℝ) ^ 2) * f (1 / 2)) *
        Real.Gamma (α + 2) =
        ((2 / κ ^ (α + 2)) * Real.cos (Real.pi * α / 2) *
          (1 / Real.sqrt u₁ * (1 / 2) * deriv q u₁ * Real.exp (-(1 / 2 : ℝ) ^ 2)) *
          Real.Gamma (α + 2)) * f (1 / 2) := by ring
    rw [heq]; exact mul_ne_zero hpos.ne' hf
  have hcontra :
      -(2 / κ ^ (α + 2)) * Real.cos (Real.pi * α / 2) * Real.cos (κ * u₁) *
        inverseTransformedKernel f q u₁ * Real.Gamma (α + 2) =
      (1 / 2 : ℝ) * (-(2 / κ ^ (α + 2)) * Real.cos (Real.pi * α / 2) * Real.cos (κ * u₁) *
        inverseTransformedKernel f q u₁ * Real.Gamma (α + 2)) := by
    calc -(2 / κ ^ (α + 2)) * Real.cos (Real.pi * α / 2) * Real.cos (κ * u₁) *
          inverseTransformedKernel f q u₁ * Real.Gamma (α + 2)
        = σ * q u₁ * (q u₁ * f (q u₁) / (B * Real.sqrt u₁ * (deriv q u₁) ^ (α + 1))) *
            Real.cos (κ * u₁) := hprint
      _ = q u₁ * (σ * (q u₁ * f (q u₁) / (B * Real.sqrt u₁ * (deriv q u₁) ^ (α + 1))) *
            Real.cos (κ * u₁)) := by ring
      _ = (1 / 2 : ℝ) * (-(2 / κ ^ (α + 2)) * Real.cos (Real.pi * α / 2) * Real.cos (κ * u₁) *
            inverseTransformedKernel f q u₁ * Real.Gamma (α + 2)) := by rw [← hcorr, hq_u₁]
  exact hlhs_ne (by linarith)

/-! ### Taylor expansion around coalescence -/

/-- Local Taylor bound around coalescence `u₂ = u₁` (Section 3, L285–288):
`|q(u₁) - q(u₂)|^{\alpha+1} - |u₁ - u₂|^{\alpha+1} (q'(u₁))^{\alpha+1} =
O(|u₁ - u₂|^{\alpha+2})` as `u₂ → u₁`. -/
theorem rpow_abs_sub_comp_taylor_isBigO {α u₁ : ℝ} (hα : -1 < α) {q : ℝ → ℝ}
    (hq : ContDiffAt ℝ 2 q u₁) (hq' : 0 < deriv q u₁) :
    (fun u₂ : ℝ ↦
        |q u₁ - q u₂| ^ (α + 1) - |u₁ - u₂| ^ (α + 1) * (deriv q u₁) ^ (α + 1)) =O[nhds u₁]
      fun u₂ : ℝ ↦ |u₁ - u₂| ^ (α + 2) := by
  have hα1 : 0 < α + 1 := by linarith
  obtain ⟨u, hu_nhds, _, hu_cd⟩ :=
    hq.contDiffWithinAt.contDiffOn (m := 2) (n := 2) le_rfl (by simp)
  rw [insert_eq_of_mem (mem_univ u₁), nhdsWithin_univ] at hu_nhds
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
  have hcd : ContDiffOn ℝ 2 q (Metric.ball u₁ r) := hu_cd.mono hr_sub
  have hcd_pair := (contDiffOn_succ_iff_deriv_of_isOpen Metric.isOpen_ball).mp
    (show ContDiffOn ℝ (1 + 1) q (Metric.ball u₁ r) from hcd)
  have hdiff_q : DifferentiableOn ℝ q (Metric.ball u₁ r) := hcd_pair.1
  have hcd_dq : ContDiffOn ℝ 1 (deriv q) (Metric.ball u₁ r) := hcd_pair.2.2
  have hdiff_dq : DifferentiableAt ℝ (deriv q) u₁ :=
    ((contDiffOn_one_iff_derivWithin Metric.isOpen_ball.uniqueDiffOn).mp
      hcd_dq).1.differentiableAt (Metric.ball_mem_nhds u₁ hr_pos)
  have hlin := (hdiff_dq.hasDerivAt.isLittleO.def zero_lt_one)
  rw [Metric.eventually_nhds_iff] at hlin
  obtain ⟨r₁, hr₁_pos, hr₁_bd⟩ := hlin
  let M : ℝ := |deriv (deriv q) u₁| + 1
  have hM_pos : 0 < M := by positivity
  let δ : ℝ := min r (min r₁ (deriv q u₁ / (2 * M)))
  have hδ_pos : 0 < δ := lt_min hr_pos (lt_min hr₁_pos (by positivity))
  have hMδ : M * δ ≤ deriv q u₁ / 2 := by
    have h1 : δ ≤ deriv q u₁ / (2 * M) := le_trans (min_le_right _ _) (min_le_right _ _)
    calc M * δ ≤ M * (deriv q u₁ / (2 * M)) := by gcongr
      _ = deriv q u₁ / 2 := by field_simp [hM_pos.ne']
  have hderiv_bd : ∀ t ∈ Metric.ball u₁ δ, |deriv q t - deriv q u₁| ≤ M * |t - u₁| := by
    intro t ht
    have ht1 : dist t u₁ < r₁ := lt_of_lt_of_le (Metric.mem_ball.mp ht)
      (le_trans (min_le_right _ _) (min_le_left _ _))
    have hb := hr₁_bd ht1
    rw [Real.norm_eq_abs, Real.norm_eq_abs, one_mul, smul_eq_mul] at hb
    calc |deriv q t - deriv q u₁|
        = |(deriv q t - deriv q u₁ - (t - u₁) * deriv (deriv q) u₁) +
            (t - u₁) * deriv (deriv q) u₁| := by ring_nf
      _ ≤ |deriv q t - deriv q u₁ - (t - u₁) * deriv (deriv q) u₁| +
            |(t - u₁) * deriv (deriv q) u₁| := abs_add_le _ _
      _ ≤ |t - u₁| + |t - u₁| * |deriv (deriv q) u₁| := by rw [abs_mul]; gcongr
      _ = M * |t - u₁| := by dsimp [M]; ring
  let a : ℝ := deriv q u₁ / 2
  let b : ℝ := 3 * deriv q u₁ / 2
  let L : ℝ := (α + 1) * max (a ^ α) (b ^ α)
  have hL_nn : 0 ≤ L := by positivity
  refine Asymptotics.IsBigO.of_bound (L * M) ?_
  filter_upwards [Metric.ball_mem_nhds u₁ hδ_pos] with u₂ hu₂
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
  rcases eq_or_ne u₂ u₁ with rfl | hne
  · simp [Real.zero_rpow hα1.ne', Real.zero_rpow (by linarith : α + 2 ≠ 0)]
  · have hdist : |u₁ - u₂| < δ := by
      simpa [Real.dist_eq, abs_sub_comm] using Metric.mem_ball.mp hu₂
    have hdist' : |u₂ - u₁| < δ := by rwa [abs_sub_comm]
    have hdiff_sub : ∀ t ∈ Metric.closedBall u₁ |u₂ - u₁|,
        HasDerivWithinAt (fun x ↦ q x - deriv q u₁ * x) (deriv q t - deriv q u₁)
          (Metric.closedBall u₁ |u₂ - u₁|) t := by
      intro t ht
      have htr : t ∈ Metric.ball u₁ r := lt_of_le_of_lt (Metric.mem_closedBall.mp ht)
        (lt_of_lt_of_le hdist' (min_le_left _ _))
      have hdq : HasDerivAt q (deriv q t) t :=
        ((hdiff_q t htr).differentiableAt (Metric.isOpen_ball.mem_nhds htr)).hasDerivAt
      convert (hdq.sub ((hasDerivAt_id t).const_mul (deriv q u₁))).hasDerivWithinAt using 1
      · rfl
      · ring
    have hbd_sub : ∀ t ∈ Metric.closedBall u₁ |u₂ - u₁|,
        ‖deriv q t - deriv q u₁‖ ≤ M * |u₂ - u₁| := by
      intro t ht
      have htδ : t ∈ Metric.ball u₁ δ := lt_of_le_of_lt (Metric.mem_closedBall.mp ht) hdist'
      have hdt : |t - u₁| ≤ |u₂ - u₁| := by simpa [Real.dist_eq] using Metric.mem_closedBall.mp ht
      rw [Real.norm_eq_abs]
      exact le_trans (hderiv_bd t htδ) (by gcongr)
    have hmvt := (convex_closedBall u₁ |u₂ - u₁|).norm_image_sub_le_of_norm_hasDerivWithin_le
      hdiff_sub hbd_sub (Metric.mem_closedBall_self (abs_nonneg _))
      (Metric.mem_closedBall.mpr (by rw [Real.dist_eq]))
    have hq_approx : |(q u₁ - q u₂) - deriv q u₁ * (u₁ - u₂)| ≤ M * |u₁ - u₂| ^ 2 := by
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm u₂ u₁] at hmvt
      calc |(q u₁ - q u₂) - deriv q u₁ * (u₁ - u₂)|
          = |(q u₂ - deriv q u₁ * u₂) - (q u₁ - deriv q u₁ * u₁)| := by
            rw [abs_sub_comm]; congr 1; ring
        _ ≤ (M * |u₁ - u₂|) * |u₁ - u₂| := hmvt
        _ = M * |u₁ - u₂| ^ 2 := by ring
    let S : ℝ := (q u₁ - q u₂) / (u₁ - u₂)
    have hsub_ne : u₁ - u₂ ≠ 0 := sub_ne_zero.mpr hne.symm
    have habs_pos : 0 < |u₁ - u₂| := abs_pos.mpr hsub_ne
    have hS_close : |S - deriv q u₁| ≤ M * |u₁ - u₂| := by
      rw [show S - deriv q u₁ = ((q u₁ - q u₂) - deriv q u₁ * (u₁ - u₂)) / (u₁ - u₂) by
        dsimp [S]; field_simp [hsub_ne]]
      rw [abs_div, div_le_iff₀ habs_pos]
      calc |(q u₁ - q u₂) - deriv q u₁ * (u₁ - u₂)|
          ≤ M * |u₁ - u₂| ^ 2 := hq_approx
        _ = M * |u₁ - u₂| * |u₁ - u₂| := by ring
    have hS_half : |S - deriv q u₁| ≤ deriv q u₁ / 2 :=
      le_trans hS_close (le_trans (by gcongr) hMδ)
    have hS_mem : S ∈ Set.Icc a b := by
      have h := abs_le.mp hS_half
      exact ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    have hd_mem : deriv q u₁ ∈ Set.Icc a b :=
      ⟨by dsimp [a]; linarith, by dsimp [b]; linarith⟩
    have hS_pos : 0 < S := lt_of_lt_of_le (by dsimp [a]; linarith) hS_mem.1
    have hpow_diff : ∀ t ∈ Set.Icc a b,
        HasDerivWithinAt (fun x : ℝ ↦ x ^ (α + 1)) ((α + 1) * t ^ α) (Set.Icc a b) t := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le (by dsimp [a]; linarith) ht.1
      convert (Real.hasDerivAt_rpow_const (Or.inl ht_pos.ne')).hasDerivWithinAt using 1
      rw [add_sub_cancel_right]
    have hpow_bd : ∀ t ∈ Set.Icc a b, ‖(α + 1) * t ^ α‖ ≤ L := by
      intro t ht
      have ht_pos : 0 < t := lt_of_lt_of_le (by dsimp [a]; linarith) ht.1
      rw [Real.norm_eq_abs, abs_of_pos (mul_pos hα1 (Real.rpow_pos_of_pos ht_pos _))]
      refine mul_le_mul_of_nonneg_left ?_ hα1.le
      rcases le_total 0 α with hα0 | hα0
      · exact le_trans (Real.rpow_le_rpow ht_pos.le ht.2 hα0) (le_max_right _ _)
      · exact le_trans (Real.rpow_le_rpow_of_nonpos (by dsimp [a]; positivity) ht.1 hα0)
          (le_max_left _ _)
    have hmvt2 := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      hpow_diff hpow_bd hd_mem hS_mem
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt2
    have hq_eq : |q u₁ - q u₂| ^ (α + 1) = S ^ (α + 1) * |u₁ - u₂| ^ (α + 1) := by
      rw [show q u₁ - q u₂ = S * (u₁ - u₂) by dsimp [S]; field_simp [hsub_ne],
        abs_mul, abs_of_pos hS_pos, Real.mul_rpow hS_pos.le (abs_nonneg _)]
    calc |(|q u₁ - q u₂| ^ (α + 1) - |u₁ - u₂| ^ (α + 1) * (deriv q u₁) ^ (α + 1))|
        = |S ^ (α + 1) - (deriv q u₁) ^ (α + 1)| * |u₁ - u₂| ^ (α + 1) := by
          rw [hq_eq, mul_comm (|u₁ - u₂| ^ (α + 1)), ← sub_mul, abs_mul,
            abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) _)]
      _ ≤ (L * |S - deriv q u₁|) * |u₁ - u₂| ^ (α + 1) := by gcongr
      _ ≤ (L * (M * |u₁ - u₂|)) * |u₁ - u₂| ^ (α + 1) := by gcongr
      _ = L * M * (|u₁ - u₂| * |u₁ - u₂| ^ (α + 1)) := by ring
      _ = L * M * |u₁ - u₂| ^ (α + 2) := by
          rw [show (|u₁ - u₂| : ℝ) * |u₁ - u₂| ^ (α + 1) =
              |u₁ - u₂| ^ (1 : ℝ) * |u₁ - u₂| ^ (α + 1) by rw [Real.rpow_one],
            ← Real.rpow_add habs_pos, show (1 : ℝ) + (α + 1) = α + 2 by ring]

/-! ### Error-function phase solution and consistency constants -/

/-- Gaussian tail integral `\mathcal{I}_\infty(\alpha) = \int_0^\infty e^{-r^2 / (\alpha + 2)} dr`
(Eq. (28)). -/
noncomputable def gaussianTailIntegral (α : ℝ) : ℝ :=
  ∫ r in Set.Ioi (0 : ℝ), Real.exp (-r ^ 2 / (α + 2))

@[simp]
theorem gaussianTailIntegral_apply (α : ℝ) :
    gaussianTailIntegral α = ∫ r in Set.Ioi (0 : ℝ), Real.exp (-r ^ 2 / (α + 2)) := by
  unfold gaussianTailIntegral; rfl

/-- Closed-form Gaussian tail integral `\mathcal{I}_\infty(\alpha) = \sqrt{\pi(\alpha + 2)} / 2`
for `\alpha > -2` (Eq. (28)). -/
theorem gaussianTailIntegral_eq {α : ℝ} (hα : -2 < α) :
    gaussianTailIntegral α = Real.sqrt (Real.pi * (α + 2)) / 2 := by
  have hα2 : 0 < α + 2 := by linarith
  have heq : (fun r : ℝ ↦ Real.exp (-r ^ 2 / (α + 2))) =
      fun r : ℝ ↦ Real.exp (-(1 / (α + 2)) * r ^ 2) := by
    ext r; congr 1; ring
  rw [gaussianTailIntegral_apply, heq, integral_gaussian_Ioi]
  congr 2; field_simp [hα2.ne']

/-- Phase coupling constant
`\mathcal{C}(\alpha) = 2 B \Gamma(\alpha + 2) \cos(\pi \alpha / 2)` (Eq. (29)). -/
noncomputable def cuspPhaseCoupling (B α : ℝ) : ℝ :=
  2 * B * Real.Gamma (α + 2) * Real.cos (Real.pi * α / 2)

@[simp]
theorem cuspPhaseCoupling_apply (B α : ℝ) :
    cuspPhaseCoupling B α = 2 * B * Real.Gamma (α + 2) * Real.cos (Real.pi * α / 2) := by
  unfold cuspPhaseCoupling; rfl

/-- Error-function asymptotic phase `g(r) = \mathrm{erf}(r / \sqrt{\alpha + 2})` (Eq. (33)). -/
noncomputable def erfPhaseFun (α r : ℝ) : ℝ :=
  TauCeti.Real.erf (r / Real.sqrt (α + 2))

@[simp]
theorem erfPhaseFun_apply (α r : ℝ) :
    erfPhaseFun α r = TauCeti.Real.erf (r / Real.sqrt (α + 2)) := by
  unfold erfPhaseFun; rfl

/-- Inverse error-function phase `q(u) = \sqrt{\alpha + 2} \, \mathrm{erf}^{-1}(u)`. -/
noncomputable def erfPhaseInverse (α u : ℝ) : ℝ :=
  Real.sqrt (α + 2) * Real.erfInv u

@[simp]
theorem erfPhaseInverse_apply (α u : ℝ) :
    erfPhaseInverse α u = Real.sqrt (α + 2) * Real.erfInv u := by
  unfold erfPhaseInverse; rfl

theorem erfPhaseFun_zero (α : ℝ) : erfPhaseFun α 0 = 0 := by
  simp [erfPhaseFun_apply, TauCeti.Real.erf_zero]

theorem erfPhaseFun_pos {α r : ℝ} (hα : -2 < α) (hr : 0 < r) : 0 < erfPhaseFun α r := by
  have hsq : 0 < Real.sqrt (α + 2) := Real.sqrt_pos.mpr (by linarith)
  exact TauCeti.Real.erf_pos (div_pos hr hsq)

theorem erfPhaseFun_lt_one (α r : ℝ) : erfPhaseFun α r < 1 :=
  TauCeti.Real.erf_lt_one _

theorem tendsto_erfPhaseFun_atTop {α : ℝ} (hα : -2 < α) :
    Tendsto (erfPhaseFun α) atTop (𝓝 1) := by
  have hsq : 0 < Real.sqrt (α + 2) := Real.sqrt_pos.mpr (by linarith)
  exact TauCeti.Real.tendsto_erf_atTop.comp (tendsto_id.atTop_div_const hsq)

theorem erfPhaseFun_strictMono {α : ℝ} (hα : -2 < α) : StrictMono (erfPhaseFun α) := by
  have hsq : 0 < Real.sqrt (α + 2) := Real.sqrt_pos.mpr (by linarith)
  exact TauCeti.Real.strictMono_erf.comp (strictMono_id.div_const hsq)

theorem erfPhaseInverse_comp_erfPhaseFun {α : ℝ} (hα : -2 < α) (r : ℝ) :
    erfPhaseInverse α (erfPhaseFun α r) = r := by
  have hsq : 0 < Real.sqrt (α + 2) := Real.sqrt_pos.mpr (by linarith)
  rw [erfPhaseInverse_apply, erfPhaseFun_apply, Real.erfInv_erf]
  field_simp [hsq.ne']

theorem erfPhaseFun_comp_erfPhaseInverse {α u : ℝ} (hα : -2 < α)
    (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    erfPhaseFun α (erfPhaseInverse α u) = u := by
  have hsq : 0 < Real.sqrt (α + 2) := Real.sqrt_pos.mpr (by linarith)
  rw [erfPhaseFun_apply, erfPhaseInverse_apply, mul_div_cancel_left₀ _ hsq.ne',
    Real.erf_erfInv hu]

theorem hasDerivAt_erfPhaseFun {α : ℝ} (hα : -2 < α) (r : ℝ) :
    HasDerivAt (erfPhaseFun α)
      (2 / Real.sqrt (Real.pi * (α + 2)) * Real.exp (-r ^ 2 / (α + 2))) r := by
  have hα2 : 0 < α + 2 := by linarith
  have hsq : 0 < Real.sqrt (α + 2) := Real.sqrt_pos.mpr hα2
  have hc := (TauCeti.Real.hasDerivAt_erf (r / Real.sqrt (α + 2))).comp r
    ((hasDerivAt_id r).div_const (Real.sqrt (α + 2)))
  convert hc using 1
  · ext x; simp [erfPhaseFun_apply]
  · have hsq_mul : Real.sqrt (Real.pi * (α + 2)) = Real.sqrt Real.pi * Real.sqrt (α + 2) :=
      Real.sqrt_mul Real.pi_pos.le (α + 2)
    rw [hsq_mul, div_pow, Real.sq_sqrt hα2.le, ← neg_div]
    ring

theorem hasDerivAt_erfPhaseInverse {α u : ℝ} (hα : -2 < α) (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    HasDerivAt (erfPhaseInverse α)
      (Real.sqrt (Real.pi * (α + 2)) / 2 * Real.exp (Real.erfInv u ^ 2)) u := by
  have hα2 : 0 ≤ α + 2 := by linarith
  have hc := (Real.hasDerivAt_erfInv hu).const_mul (Real.sqrt (α + 2))
  convert hc using 1
  · ext x; simp [erfPhaseInverse_apply]
  have hsq_mul : Real.sqrt (Real.pi * (α + 2)) = Real.sqrt (α + 2) * Real.sqrt Real.pi := by
    rw [mul_comm, Real.sqrt_mul hα2 Real.pi]
  rw [hsq_mul]; ring

/-- Integral identity `\mathcal{I}_\infty(\alpha) g(r) = \int_0^r e^{-r_1^2/(\alpha+2)}\,dr_1`
for `\alpha > -2` (Eq. (27)). -/
theorem erfPhaseFun_eq_integral {α : ℝ} (hα : -2 < α) (r : ℝ) :
    gaussianTailIntegral α * erfPhaseFun α r =
      ∫ r₁ in (0 : ℝ)..r, Real.exp (-r₁ ^ 2 / (α + 2)) := by
  have hα2 : 0 < α + 2 := by linarith
  have hpi : 0 < Real.sqrt (Real.pi * (α + 2)) := Real.sqrt_pos.mpr (mul_pos Real.pi_pos hα2)
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt (fun t : ℝ ↦ gaussianTailIntegral α * erfPhaseFun α t)
        (Real.exp (-x ^ 2 / (α + 2))) x := by
    intro x _
    have hd := (hasDerivAt_erfPhaseFun hα x).const_mul (gaussianTailIntegral α)
    convert hd using 1
    rw [gaussianTailIntegral_eq hα]
    field_simp [hpi.ne']
  have hint : IntervalIntegrable (fun t : ℝ ↦ Real.exp (-t ^ 2 / (α + 2))) volume 0 r :=
    (Real.continuous_exp.comp ((continuous_id.pow 2).neg.div_const (α + 2))).intervalIntegrable
      0 r
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint, erfPhaseFun_zero, mul_zero,
    sub_zero]

/-- Positive finite slope of `erfPhaseFun α` at the origin (Section 3, L266):
`\lim_{r \to 0^+} g(r) / r = 2 / \sqrt{\pi(\alpha + 2)}`. -/
theorem tendsto_erfPhaseFun_div_nhdsGT_zero {α : ℝ} (hα : -2 < α) :
    Tendsto (fun r : ℝ ↦ erfPhaseFun α r / r) (𝓝[>] 0)
      (𝓝 (2 / Real.sqrt (Real.pi * (α + 2)))) := by
  have hd0 := hasDerivAt_erfPhaseFun hα 0
  have hval : 2 / Real.sqrt (Real.pi * (α + 2)) * Real.exp (-(0 : ℝ) ^ 2 / (α + 2)) =
      2 / Real.sqrt (Real.pi * (α + 2)) := by
    simp
  rw [hval, hasDerivAt_iff_tendsto_slope] at hd0
  have hslope : Tendsto (slope (erfPhaseFun α) 0) (𝓝[>] 0)
      (𝓝 (2 / Real.sqrt (Real.pi * (α + 2)))) :=
    hd0.mono_left (nhdsWithin_mono 0 fun x hx ↦ ne_of_gt hx)
  refine hslope.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hr0 : r ≠ 0 := ne_of_gt hr
  rw [slope_def_field, erfPhaseFun_zero, sub_zero, sub_zero]

/-- Exact solution of `reducedConsistencyEq` by the inverse error-function phase
`q(u) = \sqrt{\alpha + 2}\,\mathrm{erf}^{-1}(u)` for all `u₁ ∈ (0, 1)` when `\kappa` satisfies the
consistency quantization condition `\kappa = (-\mathcal{C}(\alpha)/\sigma)^{1/(\alpha+2)}
\mathcal{I}_\infty(\alpha)` (Eqs. (27), (34)). -/
theorem reducedConsistencyEq_of_erfPhase {α κ σ B : ℝ} (hα : -1 < α) (hB : B ≠ 0) (hκ : 0 < κ)
    (hpos : 0 < -cuspPhaseCoupling B α / σ)
    (hκ_eq : κ = (-cuspPhaseCoupling B α / σ) ^ (1 / (α + 2)) * gaussianTailIntegral α)
    (f : ℝ → ℝ) :
    ∀ u₁ ∈ Set.Ioo (0 : ℝ) 1,
      reducedConsistencyEq α κ σ B f (erfPhaseInverse α) u₁ := by
  intro u₁ hu₁
  have hα2_gt : -2 < α := by linarith
  have hα2 : 0 < α + 2 := by linarith
  have hσ_ne : σ ≠ 0 := by
    intro h0
    rw [h0, div_zero] at hpos
    exact lt_irrefl 0 hpos
  have hu₁_mem : u₁ ∈ Set.Ioo (-1 : ℝ) 1 := ⟨by linarith [hu₁.1], hu₁.2⟩
  have hderiv_q : deriv (erfPhaseInverse α) u₁ =
      gaussianTailIntegral α * Real.exp (Real.erfInv u₁ ^ 2) := by
    rw [(hasDerivAt_erfPhaseInverse hα2_gt hu₁_mem).deriv, gaussianTailIntegral_eq hα2_gt]
  have htail_pos : 0 < gaussianTailIntegral α := by
    rw [gaussianTailIntegral_eq hα2_gt]
    positivity
  have hderiv_pos : 0 < deriv (erfPhaseInverse α) u₁ := by
    rw [hderiv_q]; positivity
  have hexp_cancel :
      (deriv (erfPhaseInverse α) u₁) ^ (α + 2) * Real.exp (-(erfPhaseInverse α u₁) ^ 2) =
        gaussianTailIntegral α ^ (α + 2) := by
    rw [hderiv_q, Real.mul_rpow htail_pos.le (Real.exp_pos _).le, mul_assoc, ← Real.exp_mul,
      ← Real.exp_add]
    have hpow : Real.erfInv u₁ ^ 2 * (α + 2) + -(erfPhaseInverse α u₁) ^ 2 = 0 := by
      rw [erfPhaseInverse_apply, mul_pow, Real.sq_sqrt hα2.le]
      ring
    rw [hpow, Real.exp_zero, mul_one]
  have hκ_pow :
      κ ^ (α + 2) = (-cuspPhaseCoupling B α / σ) * gaussianTailIntegral α ^ (α + 2) := by
    rw [hκ_eq, Real.mul_rpow (Real.rpow_nonneg hpos.le _) htail_pos.le,
      ← Real.rpow_mul hpos.le, one_div_mul_cancel hα2.ne', Real.rpow_one]
  have hpow_split : (deriv (erfPhaseInverse α) u₁) ^ (α + 2) =
      deriv (erfPhaseInverse α) u₁ * (deriv (erfPhaseInverse α) u₁) ^ (α + 1) := by
    rw [show α + 2 = 1 + (α + 1) by ring, Real.rpow_add hderiv_pos, Real.rpow_one]
  have hκ_ne : κ ^ (α + 2) ≠ 0 := (Real.rpow_pos_of_pos hκ _).ne'
  have hkey : -(2 / κ ^ (α + 2)) * Real.cos (Real.pi * α / 2) * Real.Gamma (α + 2) *
      deriv (erfPhaseInverse α) u₁ * Real.exp (-(erfPhaseInverse α u₁) ^ 2) =
      σ / (B * (deriv (erfPhaseInverse α) u₁) ^ (α + 1)) := by
    rw [eq_div_iff (mul_ne_zero hB (Real.rpow_pos_of_pos hderiv_pos _).ne')]
    have hprod : -(2 / κ ^ (α + 2)) * Real.cos (Real.pi * α / 2) * Real.Gamma (α + 2) *
        deriv (erfPhaseInverse α) u₁ * Real.exp (-(erfPhaseInverse α u₁) ^ 2) *
        (B * (deriv (erfPhaseInverse α) u₁) ^ (α + 1)) =
        -(cuspPhaseCoupling B α *
          ((deriv (erfPhaseInverse α) u₁) ^ (α + 2) * Real.exp (-(erfPhaseInverse α u₁) ^ 2))) /
          κ ^ (α + 2) := by
      rw [cuspPhaseCoupling_apply, hpow_split]; ring
    rw [hprod, div_eq_iff hκ_ne, hexp_cancel, hκ_pow]
    field_simp [hσ_ne]
  rw [reducedConsistencyEq_def, inverseTransformedKernel_apply]
  calc -(2 / κ ^ (α + 2)) * Real.cos (Real.pi * α / 2) * Real.cos (κ * u₁) *
        (1 / Real.sqrt u₁ * erfPhaseInverse α u₁ * deriv (erfPhaseInverse α) u₁ *
          Real.exp (-(erfPhaseInverse α u₁) ^ 2) * f (erfPhaseInverse α u₁)) *
        Real.Gamma (α + 2)
      = (-(2 / κ ^ (α + 2)) * Real.cos (Real.pi * α / 2) * Real.Gamma (α + 2) *
          deriv (erfPhaseInverse α) u₁ * Real.exp (-(erfPhaseInverse α u₁) ^ 2)) *
        (erfPhaseInverse α u₁ * f (erfPhaseInverse α u₁) / Real.sqrt u₁) *
        Real.cos (κ * u₁) := by ring
    _ = (σ / (B * (deriv (erfPhaseInverse α) u₁) ^ (α + 1))) *
        (erfPhaseInverse α u₁ * f (erfPhaseInverse α u₁) / Real.sqrt u₁) *
        Real.cos (κ * u₁) := by rw [hkey]
    _ = σ * (erfPhaseInverse α u₁ * f (erfPhaseInverse α u₁) /
          (B * Real.sqrt u₁ * (deriv (erfPhaseInverse α) u₁) ^ (α + 1))) *
        Real.cos (κ * u₁) := by ring

end

end Papers.arxiv_2309_14023
