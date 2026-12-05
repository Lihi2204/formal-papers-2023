module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Carter, "A stabilizing effect of
   advection on planar interfaces in singularly perturbed reaction-diffusion equations",
   arXiv:2310.13846, https://arxiv.org/abs/2310.13846v1, DOI: https://doi.org/10.1137/23m1610872.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.SpecialFunctions.Exp
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2310_13846.Setup

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Linearized/Adjoint Operators, Fredholm Solvability for `λ_{c,2}`, and Fast-Layer Theory

Formalization of Sections 2.2 and 2.3 (plus fast-layer saddle hyperbolicity in §3.1.1 and
fast-adjoint solvability in §3.2.1 and §4.2) of Paul Carter, *A stabilizing effect of advection on
planar interfaces in singularly perturbed reaction-diffusion equations* (`arXiv:2310.13846`,
`main.tex`), proved under standard Lean axioms.

## Main declarations

* Linearized operator & 1D front stability: `linearizedOpU`, `linearizedOpV`,
  `linearizedEigenvalue_iff`, `linearizedOp_deriv_travelingWave`, `linearizedOpUC`,
  `linearizedOpVC`, `linearizedOpUC_ofReal`, `linearizedOpVC_ofReal`,
  `linearizedOpUC_re`, `linearizedOpUC_im`, `linearizedOpVC_re`, `linearizedOpVC_im`,
  `IsOneDimSpectrallyStableFront`, `isOneDimSpectrallyStableFront_real_generalized_kernel`.
* Formal `L²(ℝ)` adjoint, Lagrange–Green identity, and Jordan-block obstruction:
  `adjointOpU`, `adjointOpV`, `lagrangeCurrent`, `hasDerivAt_lagrangeCurrent`,
  `deriv_lagrangeCurrent`, `integral_linearizedOp_mul_adjoint_eq_zero`,
  `no_generalized_zero_mode_of_pairing_ne_zero`.
* Long-wavelength expansion & `λ_{c,2}` solvability formula:
  `linearizedOp_secondOrder_of_expansion`, `IsLambdaC2Solvability`,
  `isLambdaC2Solvability_of_secondOrder_eq`, `lambdaC2`, `lambdaC2_eq_of_isLambdaC2Solvability`,
  `lambdaC2_smul_adjoint`, `lambdaC2_eq_neg_one_sub`.
* Fast layer saddle hyperbolicity, heteroclinic jump, `F_*`, `G_*`, and fast adjoint:
  `fastLayerRootMinus`, `fastLayerRootPlus`, `fastLayerRoots_saddle`, `IsFastHeteroclinicOrbit`,
  `fastAdjointKernel`, `fastAdjointKernel_solves`, `fastIntegralFStar`, `fastJumpGStar`,
  `IsNondegenerateJump`, `fastNormIntegral`, `fastNormIntegral_pos`, `fast_adjoint_vBar_eq_zero`.

## Source correspondence

* `main.tex`:
  * §2.1 & §3.1.1 (`\label{eq:reduced_fast}`,
    lines 185–188, 302–311): `fastLayerRootMinus`, `fastLayerRootPlus`, `fastLayerRoots_saddle`,
    `IsFastHeteroclinicOrbit`.
  * §2.2 (`\label{eq:mKstability}`, Assumption 2 at lines 212–214, lines 194–241):
    `linearizedOpU`, `linearizedOpV`, `linearizedEigenvalue_iff`,
    `linearizedOp_deriv_travelingWave`, `linearizedOpUC`, `linearizedOpVC`,
    `linearizedOpUC_ofReal`, `linearizedOpVC_ofReal`, `linearizedOpUC_re`, `linearizedOpUC_im`,
    `linearizedOpVC_re`, `linearizedOpVC_im`, `IsOneDimSpectrallyStableFront`,
    `isOneDimSpectrallyStableFront_real_generalized_kernel`, `adjointOpU`, `adjointOpV`,
    `lagrangeCurrent`, `hasDerivAt_lagrangeCurrent`, `deriv_lagrangeCurrent`,
    `integral_linearizedOp_mul_adjoint_eq_zero`, `no_generalized_zero_mode_of_pairing_ne_zero`,
    `linearizedOp_secondOrder_of_expansion`, `IsLambdaC2Solvability`,
    `isLambdaC2Solvability_of_secondOrder_eq`, `lambdaC2`, `lambdaC2_eq_of_isLambdaC2Solvability`,
    `lambdaC2_smul_adjoint`, `lambdaC2_eq_neg_one_sub`.
  * §2.3 (`\label{sec:summary}`,
    lines 245–259), §3.2.1 (lines 431–451), §4.2 (lines 700–709): `fastAdjointKernel`,
    `fastAdjointKernel_solves`, `fastIntegralFStar`, `fastJumpGStar`, `IsNondegenerateJump`,
    `fastNormIntegral`, `fastNormIntegral_pos`, `fast_adjoint_vBar_eq_zero`.

## Formalization Notes

None in the equations proved in this module (note the minor typographical slip `\lambda_c(\ell) = 0`
for `\lambda_c(0) = 0` in `main.tex:217`).
-/

@[expose] public section

namespace Papers.arxiv_2310_13846

open Filter MeasureTheory Set Topology
open scoped ContDiff

/-! ### 1. Linearized operator, translational zero mode, and 1D spectral stability -/

/-- First component of the linearized operator `ℒ(u, v)` around a front `(u_h, v_h)`. -/
noncomputable def linearizedOpU (F : ℝ × ℝ → ℝ) (c : ℝ) (u_h v_h u v : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  iteratedDeriv 2 u ξ + c * deriv u ξ +
    partialU F (u_h ξ) (v_h ξ) * u ξ + partialV F (u_h ξ) (v_h ξ) * v ξ

/-- Defining equation for `linearizedOpU`. -/
theorem linearizedOpU_def (F : ℝ × ℝ → ℝ) (c : ℝ) (u_h v_h u v : ℝ → ℝ) (ξ : ℝ) :
    linearizedOpU F c u_h v_h u v ξ =
      iteratedDeriv 2 u ξ + c * deriv u ξ +
        partialU F (u_h ξ) (v_h ξ) * u ξ + partialV F (u_h ξ) (v_h ξ) * v ξ := rfl

/-- Second component of the linearized operator `ℒ(u, v)` around a front `(u_h, v_h)`. -/
noncomputable def linearizedOpV (G : ℝ × ℝ → ℝ) (δ ν c : ℝ)
    (u_h v_h u v : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (1 / δ ^ 2) * iteratedDeriv 2 v ξ + (ν + c) * deriv v ξ +
    partialU G (u_h ξ) (v_h ξ) * u ξ + partialV G (u_h ξ) (v_h ξ) * v ξ

/-- Defining equation for `linearizedOpV`. -/
theorem linearizedOpV_def (G : ℝ × ℝ → ℝ) (δ ν c : ℝ) (u_h v_h u v : ℝ → ℝ) (ξ : ℝ) :
    linearizedOpV G δ ν c u_h v_h u v ξ =
      (1 / δ ^ 2) * iteratedDeriv 2 v ξ + (ν + c) * deriv v ξ +
        partialU G (u_h ξ) (v_h ξ) * u ξ + partialV G (u_h ξ) (v_h ξ) * v ξ := rfl

/-- Equivalence between the expanded transverse-wavenumber stability system and the operator
eigenvalue form `ℒ(u, v) = λ (u, v) + ℓ² (u, (1 / δ²) v)`. -/
theorem linearizedEigenvalue_iff (F G : ℝ × ℝ → ℝ) (δ ν c lam l : ℝ)
    (u_h v_h u v : ℝ → ℝ) (ξ : ℝ) :
    (lam * u ξ =
        iteratedDeriv 2 u ξ + c * deriv u ξ - l ^ 2 * u ξ +
          partialU F (u_h ξ) (v_h ξ) * u ξ + partialV F (u_h ξ) (v_h ξ) * v ξ ∧
      lam * v ξ =
        (1 / δ ^ 2) * iteratedDeriv 2 v ξ + (ν + c) * deriv v ξ - (l ^ 2 / δ ^ 2) * v ξ +
          partialU G (u_h ξ) (v_h ξ) * u ξ + partialV G (u_h ξ) (v_h ξ) * v ξ) ↔
      (linearizedOpU F c u_h v_h u v ξ = lam * u ξ + l ^ 2 * u ξ ∧
        linearizedOpV G δ ν c u_h v_h u v ξ = lam * v ξ + l ^ 2 * ((1 / δ ^ 2) * v ξ)) := by
  simp only [linearizedOpU_def, linearizedOpV_def, div_eq_mul_inv]
  constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith

/-- Translational zero-eigenmode: differentiating the traveling-wave ODE for a `C³` front
`(u_h, v_h)` yields `ℒ(u_h', v_h') = (0, 0)`. -/
theorem linearizedOp_deriv_travelingWave {F G : ℝ × ℝ → ℝ} {δ ν c : ℝ}
    {u_h v_h : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G) (hδ : 0 < δ)
    (hu : ContDiff ℝ 3 u_h) (hv : ContDiff ℝ 3 v_h)
    (hode : IsTravelingWaveODESol F G δ ν c u_h v_h) (ξ : ℝ) :
    linearizedOpU F c u_h v_h (deriv u_h) (deriv v_h) ξ = 0 ∧
      linearizedOpV G δ ν c u_h v_h (deriv u_h) (deriv v_h) ξ = 0 := by
  have hδ0 : δ ≠ 0 := hδ.ne'
  have hu_d1 : DifferentiableAt ℝ u_h ξ := (hu.differentiable (by norm_num)).differentiableAt
  have hv_d1 : DifferentiableAt ℝ v_h ξ := (hv.differentiable (by norm_num)).differentiableAt
  have hu_d2 := ((hu.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).differentiable_deriv_two) ξ
  have hv_d2 := ((hv.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).differentiable_deriv_two) ξ
  have hu_2 : HasDerivAt (iteratedDeriv 2 u_h) (iteratedDeriv 2 (deriv u_h) ξ) ξ := by
    have h := (hu.differentiable_iteratedDeriv' 2 ξ).hasDerivAt
    rwa [show deriv (iteratedDeriv 2 u_h) ξ = iteratedDeriv 2 (deriv u_h) ξ by
      rw [← iteratedDeriv_succ, iteratedDeriv_succ']] at h
  have hv_2 : HasDerivAt (iteratedDeriv 2 v_h) (iteratedDeriv 2 (deriv v_h) ξ) ξ := by
    have h := (hv.differentiable_iteratedDeriv' 2 ξ).hasDerivAt
    rwa [show deriv (iteratedDeriv 2 v_h) ξ = iteratedDeriv 2 (deriv v_h) ξ by
      rw [← iteratedDeriv_succ, iteratedDeriv_succ']] at h
  have hd1 := ((hu_2.add (hu_d2.hasDerivAt.const_mul c)).add
    (hasDerivAt_comp_pair hF hu_d1.hasDerivAt hv_d1.hasDerivAt)).unique
    ((hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ ((isTravelingWaveODESol_iff ..).mp hode).2.2 s |>.1))
  have hd2 := ((hv_2.add (hv_d2.hasDerivAt.const_mul (δ ^ 2 * (ν + c)))).add
    ((hasDerivAt_comp_pair hG hu_d1.hasDerivAt hv_d1.hasDerivAt).const_mul (δ ^ 2))).unique
    ((hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦ ((isTravelingWaveODESol_iff ..).mp hode).2.2 s |>.2))
  simp only [linearizedOpU_def, linearizedOpV_def]
  refine ⟨by linarith, ?_⟩
  calc 1 / δ ^ 2 * iteratedDeriv 2 (deriv v_h) ξ + (ν + c) * deriv (deriv v_h) ξ +
        partialU G (u_h ξ) (v_h ξ) * deriv u_h ξ + partialV G (u_h ξ) (v_h ξ) * deriv v_h ξ
      = (1 / δ ^ 2) * (iteratedDeriv 2 (deriv v_h) ξ + δ ^ 2 * (ν + c) * deriv (deriv v_h) ξ +
        δ ^ 2 * (partialU G (u_h ξ) (v_h ξ) * deriv u_h ξ +
          partialV G (u_h ξ) (v_h ξ) * deriv v_h ξ)) := by field_simp; ring
    _ = 0 := by rw [hd2, mul_zero]

/-- Complexified first component of `ℒ` acting on `ℂ`-valued perturbations `(u, v) : ℝ → ℂ`. -/
noncomputable def linearizedOpUC (F : ℝ × ℝ → ℝ) (c : ℝ) (u_h v_h : ℝ → ℝ)
    (u v : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  iteratedDeriv 2 u ξ + (c : ℂ) * deriv u ξ +
    (partialU F (u_h ξ) (v_h ξ) : ℂ) * u ξ + (partialV F (u_h ξ) (v_h ξ) : ℂ) * v ξ

/-- Defining equation for `linearizedOpUC`. -/
theorem linearizedOpUC_def (F : ℝ × ℝ → ℝ) (c : ℝ) (u_h v_h : ℝ → ℝ)
    (u v : ℝ → ℂ) (ξ : ℝ) :
    linearizedOpUC F c u_h v_h u v ξ =
      iteratedDeriv 2 u ξ + (c : ℂ) * deriv u ξ +
        (partialU F (u_h ξ) (v_h ξ) : ℂ) * u ξ +
        (partialV F (u_h ξ) (v_h ξ) : ℂ) * v ξ := rfl

/-- Complexified second component of `ℒ` acting on `ℂ`-valued perturbations `(u, v) : ℝ → ℂ`. -/
noncomputable def linearizedOpVC (G : ℝ × ℝ → ℝ) (δ ν c : ℝ) (u_h v_h : ℝ → ℝ)
    (u v : ℝ → ℂ) (ξ : ℝ) : ℂ :=
  ((1 / δ ^ 2 : ℝ) : ℂ) * iteratedDeriv 2 v ξ + ((ν + c : ℝ) : ℂ) * deriv v ξ +
    (partialU G (u_h ξ) (v_h ξ) : ℂ) * u ξ + (partialV G (u_h ξ) (v_h ξ) : ℂ) * v ξ

/-- Defining equation for `linearizedOpVC`. -/
theorem linearizedOpVC_def (G : ℝ × ℝ → ℝ) (δ ν c : ℝ) (u_h v_h : ℝ → ℝ)
    (u v : ℝ → ℂ) (ξ : ℝ) :
    linearizedOpVC G δ ν c u_h v_h u v ξ =
      ((1 / δ ^ 2 : ℝ) : ℂ) * iteratedDeriv 2 v ξ + ((ν + c : ℝ) : ℂ) * deriv v ξ +
        (partialU G (u_h ξ) (v_h ξ) : ℂ) * u ξ +
        (partialV G (u_h ξ) (v_h ξ) : ℂ) * v ξ := rfl

/-- One-dimensional spectral stability of a traveling front `(u_h, v_h)`: every nonzero `C²`
square-integrable eigenmode `(u, v)` of `ℒ(u, v) = λ (u, v)` has `Re λ < 0` or `λ = 0` with an
isolated spectral gap `γ > 0`, and the `L²` generalized kernel at `λ = 0` is one-dimensional and
spanned by `(u_h', v_h')`. -/
def IsOneDimSpectrallyStableFront (F G : ℝ × ℝ → ℝ) (δ ν c : ℝ) (u_h v_h : ℝ → ℝ) : Prop :=
  (∃ ξ, deriv u_h ξ ≠ 0 ∨ deriv v_h ξ ≠ 0) ∧
    (∃ γ > 0, ∀ (lam : ℂ) (u v : ℝ → ℂ),
      ContDiff ℝ 2 u → ContDiff ℝ 2 v →
      Integrable (fun ξ ↦ ‖u ξ‖ ^ 2 + ‖v ξ‖ ^ 2) →
      (∃ ξ, u ξ ≠ 0 ∨ v ξ ≠ 0) →
      (∀ ξ, linearizedOpUC F c u_h v_h u v ξ = lam * u ξ ∧
        linearizedOpVC G δ ν c u_h v_h u v ξ = lam * v ξ) →
      lam = 0 ∨ lam.re ≤ -γ) ∧
    (∀ u v : ℝ → ℂ,
      ContDiff ℝ 2 u → ContDiff ℝ 2 v →
      Integrable (fun ξ ↦ ‖u ξ‖ ^ 2 + ‖v ξ‖ ^ 2) →
      (∀ ξ, linearizedOpUC F c u_h v_h u v ξ = 0 ∧
        linearizedOpVC G δ ν c u_h v_h u v ξ = 0) →
      ∃ α : ℂ, ∀ ξ, u ξ = α * ((deriv u_h ξ : ℝ) : ℂ) ∧
        v ξ = α * ((deriv v_h ξ : ℝ) : ℂ)) ∧
    (∀ (u v : ℝ → ℂ) (α : ℂ),
      ContDiff ℝ 2 u → ContDiff ℝ 2 v →
      Integrable (fun ξ ↦ ‖u ξ‖ ^ 2 + ‖v ξ‖ ^ 2) →
      (∀ ξ, linearizedOpUC F c u_h v_h u v ξ = α * ((deriv u_h ξ : ℝ) : ℂ) ∧
        linearizedOpVC G δ ν c u_h v_h u v ξ = α * ((deriv v_h ξ : ℝ) : ℂ)) →
      α = 0)

/-- Defining equation for `IsOneDimSpectrallyStableFront`. -/
theorem isOneDimSpectrallyStableFront_def (F G : ℝ × ℝ → ℝ) (δ ν c : ℝ) (u_h v_h : ℝ → ℝ) :
    IsOneDimSpectrallyStableFront F G δ ν c u_h v_h =
      ((∃ ξ, deriv u_h ξ ≠ 0 ∨ deriv v_h ξ ≠ 0) ∧
        (∃ γ > 0, ∀ (lam : ℂ) (u v : ℝ → ℂ),
          ContDiff ℝ 2 u → ContDiff ℝ 2 v →
          Integrable (fun ξ ↦ ‖u ξ‖ ^ 2 + ‖v ξ‖ ^ 2) →
          (∃ ξ, u ξ ≠ 0 ∨ v ξ ≠ 0) →
          (∀ ξ, linearizedOpUC F c u_h v_h u v ξ = lam * u ξ ∧
            linearizedOpVC G δ ν c u_h v_h u v ξ = lam * v ξ) →
          lam = 0 ∨ lam.re ≤ -γ) ∧
        (∀ u v : ℝ → ℂ,
          ContDiff ℝ 2 u → ContDiff ℝ 2 v →
          Integrable (fun ξ ↦ ‖u ξ‖ ^ 2 + ‖v ξ‖ ^ 2) →
          (∀ ξ, linearizedOpUC F c u_h v_h u v ξ = 0 ∧
            linearizedOpVC G δ ν c u_h v_h u v ξ = 0) →
          ∃ α : ℂ, ∀ ξ, u ξ = α * ((deriv u_h ξ : ℝ) : ℂ) ∧
            v ξ = α * ((deriv v_h ξ : ℝ) : ℂ)) ∧
        (∀ (u v : ℝ → ℂ) (α : ℂ),
          ContDiff ℝ 2 u → ContDiff ℝ 2 v →
          Integrable (fun ξ ↦ ‖u ξ‖ ^ 2 + ‖v ξ‖ ^ 2) →
          (∀ ξ, linearizedOpUC F c u_h v_h u v ξ = α * ((deriv u_h ξ : ℝ) : ℂ) ∧
            linearizedOpVC G δ ν c u_h v_h u v ξ = α * ((deriv v_h ξ : ℝ) : ℂ)) →
          α = 0)) := rfl

private lemma clm_comp_deriv {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (L : E →L[ℝ] H) {f : ℝ → E}
    (hf : ContDiff ℝ 1 f) (ξ : ℝ) : deriv (fun s ↦ L (f s)) ξ = L (deriv f ξ) :=
  (L.hasFDerivAt.comp_hasDerivAt ξ ((hf.differentiable one_ne_zero ξ).hasDerivAt)).deriv

private lemma clm_comp_iteratedDeriv_two {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup H] [NormedSpace ℝ H] (L : E →L[ℝ] H) {f : ℝ → E}
    (hf : ContDiff ℝ 2 f) (ξ : ℝ) :
    iteratedDeriv 2 (fun s ↦ L (f s)) ξ = L (iteratedDeriv 2 f ξ) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one,
    show deriv (fun s ↦ L (f s)) = fun s ↦ L (deriv f s) from
      funext fun s ↦ clm_comp_deriv L (hf.of_le one_le_two) s,
    clm_comp_deriv L (hf.deriv' (n := 1)) ξ, ← iteratedDeriv_one (f := f), ← iteratedDeriv_succ]

/-- Real embedding compatibility for `linearizedOpUC`: on real `C²` perturbations `(u, v)`,
`linearizedOpUC` equals the real operator `linearizedOpU` coerced to `ℂ`. -/
theorem linearizedOpUC_ofReal (F : ℝ × ℝ → ℝ) (c : ℝ) (u_h v_h : ℝ → ℝ) {u : ℝ → ℝ}
    (hu : ContDiff ℝ 2 u) (v : ℝ → ℝ) (ξ : ℝ) :
    linearizedOpUC F c u_h v_h (fun s ↦ (u s : ℂ)) (fun s ↦ (v s : ℂ)) ξ =
      ((linearizedOpU F c u_h v_h u v ξ : ℝ) : ℂ) := by
  have hd1 := clm_comp_deriv Complex.ofRealCLM (hu.of_le one_le_two) ξ
  have hd2 := clm_comp_iteratedDeriv_two Complex.ofRealCLM hu ξ
  simp only [Complex.ofRealCLM_apply] at hd1 hd2
  simp only [linearizedOpUC_def, linearizedOpU_def, hd1, hd2, Complex.ofReal_add,
    Complex.ofReal_mul]

/-- Real embedding compatibility for `linearizedOpVC`: on real `C²` perturbations `(u, v)`,
`linearizedOpVC` equals the real operator `linearizedOpV` coerced to `ℂ`. -/
theorem linearizedOpVC_ofReal (G : ℝ × ℝ → ℝ) (δ ν c : ℝ) (u_h v_h u : ℝ → ℝ) {v : ℝ → ℝ}
    (hv : ContDiff ℝ 2 v) (ξ : ℝ) :
    linearizedOpVC G δ ν c u_h v_h (fun s ↦ (u s : ℂ)) (fun s ↦ (v s : ℂ)) ξ =
      ((linearizedOpV G δ ν c u_h v_h u v ξ : ℝ) : ℂ) := by
  have hd1 := clm_comp_deriv Complex.ofRealCLM (hv.of_le one_le_two) ξ
  have hd2 := clm_comp_iteratedDeriv_two Complex.ofRealCLM hv ξ
  simp only [Complex.ofRealCLM_apply] at hd1 hd2
  simp only [linearizedOpVC_def, linearizedOpV_def, hd1, hd2, Complex.ofReal_add,
    Complex.ofReal_mul]

/-- Real-part splitting of `linearizedOpUC` for `C²` complex perturbations `(u, v)`. -/
theorem linearizedOpUC_re (F : ℝ × ℝ → ℝ) (c : ℝ) (u_h v_h : ℝ → ℝ) {u : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u) (v : ℝ → ℂ) (ξ : ℝ) :
    (linearizedOpUC F c u_h v_h u v ξ).re =
      linearizedOpU F c u_h v_h (fun s ↦ (u s).re) (fun s ↦ (v s).re) ξ := by
  have hd1 := clm_comp_deriv Complex.reCLM (hu.of_le one_le_two) ξ
  have hd2 := clm_comp_iteratedDeriv_two Complex.reCLM hu ξ
  simp only [Complex.reCLM_apply] at hd1 hd2
  simp only [linearizedOpUC_def, linearizedOpU_def, Complex.add_re, Complex.re_ofReal_mul, hd1, hd2]

/-- Imaginary-part splitting of `linearizedOpUC` for `C²` complex perturbations `(u, v)`. -/
theorem linearizedOpUC_im (F : ℝ × ℝ → ℝ) (c : ℝ) (u_h v_h : ℝ → ℝ) {u : ℝ → ℂ}
    (hu : ContDiff ℝ 2 u) (v : ℝ → ℂ) (ξ : ℝ) :
    (linearizedOpUC F c u_h v_h u v ξ).im =
      linearizedOpU F c u_h v_h (fun s ↦ (u s).im) (fun s ↦ (v s).im) ξ := by
  have hd1 := clm_comp_deriv Complex.imCLM (hu.of_le one_le_two) ξ
  have hd2 := clm_comp_iteratedDeriv_two Complex.imCLM hu ξ
  simp only [Complex.imCLM_apply] at hd1 hd2
  simp only [linearizedOpUC_def, linearizedOpU_def, Complex.add_im, Complex.im_ofReal_mul, hd1, hd2]

/-- Real-part splitting of `linearizedOpVC` for `C²` complex perturbations `(u, v)`. -/
theorem linearizedOpVC_re (G : ℝ × ℝ → ℝ) (δ ν c : ℝ) (u_h v_h : ℝ → ℝ) (u : ℝ → ℂ)
    {v : ℝ → ℂ} (hv : ContDiff ℝ 2 v) (ξ : ℝ) :
    (linearizedOpVC G δ ν c u_h v_h u v ξ).re =
      linearizedOpV G δ ν c u_h v_h (fun s ↦ (u s).re) (fun s ↦ (v s).re) ξ := by
  have hd1 := clm_comp_deriv Complex.reCLM (hv.of_le one_le_two) ξ
  have hd2 := clm_comp_iteratedDeriv_two Complex.reCLM hv ξ
  simp only [Complex.reCLM_apply] at hd1 hd2
  simp only [linearizedOpVC_def, linearizedOpV_def, Complex.add_re, Complex.re_ofReal_mul, hd1, hd2]

/-- Imaginary-part splitting of `linearizedOpVC` for `C²` complex perturbations `(u, v)`. -/
theorem linearizedOpVC_im (G : ℝ × ℝ → ℝ) (δ ν c : ℝ) (u_h v_h : ℝ → ℝ) (u : ℝ → ℂ)
    {v : ℝ → ℂ} (hv : ContDiff ℝ 2 v) (ξ : ℝ) :
    (linearizedOpVC G δ ν c u_h v_h u v ξ).im =
      linearizedOpV G δ ν c u_h v_h (fun s ↦ (u s).im) (fun s ↦ (v s).im) ξ := by
  have hd1 := clm_comp_deriv Complex.imCLM (hv.of_le one_le_two) ξ
  have hd2 := clm_comp_iteratedDeriv_two Complex.imCLM hv ξ
  simp only [Complex.imCLM_apply] at hd1 hd2
  simp only [linearizedOpVC_def, linearizedOpV_def, Complex.add_im, Complex.im_ofReal_mul, hd1, hd2]

/-- Under `IsOneDimSpectrallyStableFront`, any real `C² ∩ L²` kernel mode `(u, v)` is a real
scalar multiple of `(u_h', v_h')`, and no nontrivial real generalized zero mode
`ℒ(u, v) = α (u_h', v_h')` exists (`α = 0`). -/
theorem isOneDimSpectrallyStableFront_real_generalized_kernel {F G : ℝ × ℝ → ℝ} {δ ν c : ℝ}
    {u_h v_h : ℝ → ℝ} (hstab : IsOneDimSpectrallyStableFront F G δ ν c u_h v_h) :
    (∀ u v : ℝ → ℝ, ContDiff ℝ 2 u → ContDiff ℝ 2 v →
      Integrable (fun ξ ↦ u ξ ^ 2 + v ξ ^ 2) →
      (∀ ξ, linearizedOpU F c u_h v_h u v ξ = 0 ∧ linearizedOpV G δ ν c u_h v_h u v ξ = 0) →
      ∃ α : ℝ, ∀ ξ, u ξ = α * deriv u_h ξ ∧ v ξ = α * deriv v_h ξ) ∧
    (∀ (u v : ℝ → ℝ) (α : ℝ), ContDiff ℝ 2 u → ContDiff ℝ 2 v →
      Integrable (fun ξ ↦ u ξ ^ 2 + v ξ ^ 2) →
      (∀ ξ, linearizedOpU F c u_h v_h u v ξ = α * deriv u_h ξ ∧
        linearizedOpV G δ ν c u_h v_h u v ξ = α * deriv v_h ξ) →
      α = 0) := by
  obtain ⟨_, _, hker, hgen⟩ := hstab
  have hc2 : ∀ w : ℝ → ℝ, ContDiff ℝ 2 w → ContDiff ℝ 2 (fun s ↦ (w s : ℂ)) := fun w hw ↦
    Complex.ofRealCLM.contDiff.comp hw
  have hint_c : ∀ u v : ℝ → ℝ, Integrable (fun ξ ↦ u ξ ^ 2 + v ξ ^ 2) →
      Integrable (fun ξ ↦ ‖(u ξ : ℂ)‖ ^ 2 + ‖(v ξ : ℂ)‖ ^ 2) := fun u v hint ↦ by
    simpa only [Complex.norm_real, Real.norm_eq_abs, sq_abs] using hint
  refine ⟨fun u v hu hv hint hzero ↦ ?_, fun u v α hu hv hint hJ ↦ ?_⟩
  · obtain ⟨αc, hαc⟩ := hker (fun s ↦ (u s : ℂ)) (fun s ↦ (v s : ℂ)) (hc2 u hu) (hc2 v hv)
      (hint_c u v hint) fun ξ ↦ ⟨by rw [linearizedOpUC_ofReal F c u_h v_h hu v ξ, (hzero ξ).1,
        Complex.ofReal_zero], by rw [linearizedOpVC_ofReal G δ ν c u_h v_h u hv ξ, (hzero ξ).2,
        Complex.ofReal_zero]⟩
    refine ⟨αc.re, fun ξ ↦ ⟨?_, ?_⟩⟩
    · have h := congrArg Complex.re (hαc ξ).1
      simpa only [Complex.ofReal_re, Complex.re_mul_ofReal] using h
    · have h := congrArg Complex.re (hαc ξ).2
      simpa only [Complex.ofReal_re, Complex.re_mul_ofReal] using h
  · have hαc : (α : ℂ) = 0 := hgen (fun s ↦ (u s : ℂ)) (fun s ↦ (v s : ℂ)) (α : ℂ)
      (hc2 u hu) (hc2 v hv) (hint_c u v hint) fun ξ ↦ ⟨by
        rw [linearizedOpUC_ofReal F c u_h v_h hu v ξ, (hJ ξ).1, Complex.ofReal_mul], by
        rw [linearizedOpVC_ofReal G δ ν c u_h v_h u hv ξ, (hJ ξ).2, Complex.ofReal_mul]⟩
    exact Complex.ofReal_eq_zero.mp hαc

/-! ### 2. Formal `L²(ℝ)` adjoint, Lagrange–Green identity, and `λ_{c,2}` solvability -/

/-- First component of the formal `L²(ℝ)` adjoint operator `ℒ^A(u, v)` around `(u_h, v_h)`. -/
noncomputable def adjointOpU (F G : ℝ × ℝ → ℝ) (c : ℝ) (u_h v_h u v : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  iteratedDeriv 2 u ξ - c * deriv u ξ +
    partialU F (u_h ξ) (v_h ξ) * u ξ + partialU G (u_h ξ) (v_h ξ) * v ξ

/-- Defining equation for `adjointOpU`. -/
theorem adjointOpU_def (F G : ℝ × ℝ → ℝ) (c : ℝ) (u_h v_h u v : ℝ → ℝ) (ξ : ℝ) :
    adjointOpU F G c u_h v_h u v ξ =
      iteratedDeriv 2 u ξ - c * deriv u ξ +
        partialU F (u_h ξ) (v_h ξ) * u ξ + partialU G (u_h ξ) (v_h ξ) * v ξ := rfl

/-- Second component of the formal `L²(ℝ)` adjoint operator `ℒ^A(u, v)` around `(u_h, v_h)`. -/
noncomputable def adjointOpV (F G : ℝ × ℝ → ℝ) (δ ν c : ℝ)
    (u_h v_h u v : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (1 / δ ^ 2) * iteratedDeriv 2 v ξ - (ν + c) * deriv v ξ +
    partialV F (u_h ξ) (v_h ξ) * u ξ + partialV G (u_h ξ) (v_h ξ) * v ξ

/-- Defining equation for `adjointOpV`. -/
theorem adjointOpV_def (F G : ℝ × ℝ → ℝ) (δ ν c : ℝ) (u_h v_h u v : ℝ → ℝ) (ξ : ℝ) :
    adjointOpV F G δ ν c u_h v_h u v ξ =
      (1 / δ ^ 2) * iteratedDeriv 2 v ξ - (ν + c) * deriv v ξ +
        partialV F (u_h ξ) (v_h ξ) * u ξ + partialV G (u_h ξ) (v_h ξ) * v ξ := rfl

/-- Lagrange bilinear concomitant `J[(u, v), (ũ, ṽ)](ξ)` for the operator pair `(ℒ, ℒ^A)`. -/
noncomputable def lagrangeCurrent (δ ν c : ℝ) (u v uT vT : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  (deriv u ξ * uT ξ - u ξ * deriv uT ξ + c * u ξ * uT ξ) +
    (1 / δ ^ 2) * (deriv v ξ * vT ξ - v ξ * deriv vT ξ) + (ν + c) * v ξ * vT ξ

/-- Defining equation for `lagrangeCurrent`. -/
theorem lagrangeCurrent_def (δ ν c : ℝ) (u v uT vT : ℝ → ℝ) (ξ : ℝ) :
    lagrangeCurrent δ ν c u v uT vT ξ =
      (deriv u ξ * uT ξ - u ξ * deriv uT ξ + c * u ξ * uT ξ) +
        (1 / δ ^ 2) * (deriv v ξ * vT ξ - v ξ * deriv vT ξ) + (ν + c) * v ξ * vT ξ := rfl

/-- Pointwise Lagrange–Green identity for `C²` pairs `(u, v)` and `(ũ, ṽ)`. -/
theorem hasDerivAt_lagrangeCurrent (F G : ℝ × ℝ → ℝ) (δ ν c : ℝ) (u_h v_h : ℝ → ℝ)
    {u v uT vT : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (huT : ContDiff ℝ 2 uT) (hvT : ContDiff ℝ 2 vT) (ξ : ℝ) :
    HasDerivAt (lagrangeCurrent δ ν c u v uT vT)
      ((linearizedOpU F c u_h v_h u v ξ * uT ξ + linearizedOpV G δ ν c u_h v_h u v ξ * vT ξ) -
        (u ξ * adjointOpU F G c u_h v_h uT vT ξ + v ξ * adjointOpV F G δ ν c u_h v_h uT vT ξ))
      ξ := by
  have hu1 := (hu.differentiable (by norm_num)).differentiableAt (x := ξ) |>.hasDerivAt
  have hv1 := (hv.differentiable (by norm_num)).differentiableAt (x := ξ) |>.hasDerivAt
  have huT1 := (huT.differentiable (by norm_num)).differentiableAt (x := ξ) |>.hasDerivAt
  have hvT1 := (hvT.differentiable (by norm_num)).differentiableAt (x := ξ) |>.hasDerivAt
  have hu2 : HasDerivAt (deriv u) (iteratedDeriv 2 u ξ) ξ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hu.differentiable_deriv_two ξ).hasDerivAt
  have hv2 : HasDerivAt (deriv v) (iteratedDeriv 2 v ξ) ξ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hv.differentiable_deriv_two ξ).hasDerivAt
  have huT2 : HasDerivAt (deriv uT) (iteratedDeriv 2 uT ξ) ξ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (huT.differentiable_deriv_two ξ).hasDerivAt
  have hvT2 : HasDerivAt (deriv vT) (iteratedDeriv 2 vT ξ) ξ := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hvT.differentiable_deriv_two ξ).hasDerivAt
  have hJ1 := (((hu2.fun_mul huT1).fun_sub (hu1.fun_mul huT2)).fun_add
    ((hu1.const_mul c).fun_mul huT1))
  have hJ2 := ((((hv2.fun_mul hvT1).fun_sub (hv1.fun_mul hvT2)).const_mul (1 / δ ^ 2)).fun_add
    ((hv1.const_mul (ν + c)).fun_mul hvT1))
  have hsum : HasDerivAt (lagrangeCurrent δ ν c u v uT vT)
      ((iteratedDeriv 2 u ξ * uT ξ + deriv u ξ * deriv uT ξ -
          (deriv u ξ * deriv uT ξ + u ξ * iteratedDeriv 2 uT ξ) +
          (c * deriv u ξ * uT ξ + c * u ξ * deriv uT ξ)) +
        (1 / δ ^ 2 * (iteratedDeriv 2 v ξ * vT ξ + deriv v ξ * deriv vT ξ -
          (deriv v ξ * deriv vT ξ + v ξ * iteratedDeriv 2 vT ξ)) +
          ((ν + c) * deriv v ξ * vT ξ + (ν + c) * v ξ * deriv vT ξ))) ξ := by
    convert hJ1.fun_add hJ2 using 1; funext s; simp only [lagrangeCurrent_def]; ring
  refine hsum.congr_deriv ?_
  simp only [linearizedOpU_def, linearizedOpV_def, adjointOpU_def, adjointOpV_def]; ring

/-- Derivative identity for `lagrangeCurrent`. -/
theorem deriv_lagrangeCurrent (F G : ℝ × ℝ → ℝ) (δ ν c : ℝ) (u_h v_h : ℝ → ℝ)
    {u v uT vT : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (huT : ContDiff ℝ 2 uT) (hvT : ContDiff ℝ 2 vT) (ξ : ℝ) :
    deriv (lagrangeCurrent δ ν c u v uT vT) ξ =
      (linearizedOpU F c u_h v_h u v ξ * uT ξ + linearizedOpV G δ ν c u_h v_h u v ξ * vT ξ) -
        (u ξ * adjointOpU F G c u_h v_h uT vT ξ + v ξ * adjointOpV F G δ ν c u_h v_h uT vT ξ) :=
  (hasDerivAt_lagrangeCurrent F G δ ν c u_h v_h hu hv huT hvT ξ).deriv

/-- Global `L²(ℝ)` orthogonality of `ℒ(u, v)` against any `C²` adjoint kernel solution `(uA, vA)`
when `lagrangeCurrent` vanishes at `±∞`. -/
theorem integral_linearizedOp_mul_adjoint_eq_zero {F G : ℝ × ℝ → ℝ} {δ ν c : ℝ}
    {u_h v_h u v uA vA : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (huA : ContDiff ℝ 2 uA) (hvA : ContDiff ℝ 2 vA)
    (hAdj : ∀ ξ, adjointOpU F G c u_h v_h uA vA ξ = 0 ∧ adjointOpV F G δ ν c u_h v_h uA vA ξ = 0)
    (hbot : Tendsto (lagrangeCurrent δ ν c u v uA vA) atBot (𝓝 0))
    (htop : Tendsto (lagrangeCurrent δ ν c u v uA vA) atTop (𝓝 0))
    (hint1 : Integrable (fun ξ ↦ linearizedOpU F c u_h v_h u v ξ * uA ξ))
    (hint2 : Integrable (fun ξ ↦ linearizedOpV G δ ν c u_h v_h u v ξ * vA ξ)) :
    ∫ ξ, (linearizedOpU F c u_h v_h u v ξ * uA ξ +
        linearizedOpV G δ ν c u_h v_h u v ξ * vA ξ) = 0 := by
  have hderiv : ∀ ξ, HasDerivAt (lagrangeCurrent δ ν c u v uA vA)
      (linearizedOpU F c u_h v_h u v ξ * uA ξ +
        linearizedOpV G δ ν c u_h v_h u v ξ * vA ξ) ξ := fun ξ ↦ by
    have h := hasDerivAt_lagrangeCurrent F G δ ν c u_h v_h hu hv huA hvA ξ
    obtain ⟨ha1, ha2⟩ := hAdj ξ; simpa [ha1, ha2] using h
  simpa using integral_of_hasDerivAt_of_tendsto hderiv (hint1.add hint2) hbot htop

/-- Non-vanishing of the `L²` pairing `∫ (u_h' u^A + v_h' v^A) ≠ 0` obstructs any Jordan-chain
equation `ℒ(u, v) = α (u_h', v_h')` for `α ≠ 0`, linking algebraic simplicity of `λ = 0` to the
denominator of `lambdaC2`. -/
theorem no_generalized_zero_mode_of_pairing_ne_zero {F G : ℝ × ℝ → ℝ} {δ ν c α : ℝ}
    {u_h v_h u v uA vA : ℝ → ℝ} (hu : ContDiff ℝ 2 u) (hv : ContDiff ℝ 2 v)
    (huA : ContDiff ℝ 2 uA) (hvA : ContDiff ℝ 2 vA)
    (hAdj : ∀ ξ, adjointOpU F G c u_h v_h uA vA ξ = 0 ∧ adjointOpV F G δ ν c u_h v_h uA vA ξ = 0)
    (hbot : Tendsto (lagrangeCurrent δ ν c u v uA vA) atBot (𝓝 0))
    (htop : Tendsto (lagrangeCurrent δ ν c u v uA vA) atTop (𝓝 0))
    (hintU : Integrable (fun ξ ↦ deriv u_h ξ * uA ξ))
    (hintV : Integrable (fun ξ ↦ deriv v_h ξ * vA ξ))
    (hpair : ∫ ξ, (deriv u_h ξ * uA ξ + deriv v_h ξ * vA ξ) ≠ 0)
    (hJordan : ∀ ξ, linearizedOpU F c u_h v_h u v ξ = α * deriv u_h ξ ∧
      linearizedOpV G δ ν c u_h v_h u v ξ = α * deriv v_h ξ) :
    α = 0 := by
  have hint1 : Integrable (fun ξ ↦ linearizedOpU F c u_h v_h u v ξ * uA ξ) :=
    (hintU.const_mul α).congr
      (Filter.Eventually.of_forall fun ξ ↦ by dsimp only; rw [(hJordan ξ).1]; ring)
  have hint2 : Integrable (fun ξ ↦ linearizedOpV G δ ν c u_h v_h u v ξ * vA ξ) :=
    (hintV.const_mul α).congr
      (Filter.Eventually.of_forall fun ξ ↦ by dsimp only; rw [(hJordan ξ).2]; ring)
  have horth := integral_linearizedOp_mul_adjoint_eq_zero hu hv huA hvA hAdj hbot htop hint1 hint2
  have heq : (fun ξ ↦ linearizedOpU F c u_h v_h u v ξ * uA ξ +
        linearizedOpV G δ ν c u_h v_h u v ξ * vA ξ) =
      fun ξ ↦ α * (deriv u_h ξ * uA ξ + deriv v_h ξ * vA ξ) := by
    funext ξ; rw [(hJordan ξ).1, (hJordan ξ).2]; ring
  rw [heq, integral_const_mul] at horth
  exact (mul_eq_zero.mp horth).resolve_right hpair

/-- Differentiating the transverse-wavenumber eigenvalue equation with respect to `s = ℓ²` at
`s = 0` yields the inhomogeneous equation `ℒ(u_{c,2}, v_{c,2}) = λ_{c,2}(u_h', v_h') +
(u_h', (1 / δ²) v_h')`. -/
theorem linearizedOp_secondOrder_of_expansion {F G : ℝ × ℝ → ℝ} {δ ν c : ℝ}
    {u_h v_h : ℝ → ℝ} {lamC : ℝ → ℝ} {uc vc : ℝ → ℝ → ℝ}
    {lamC2 : ℝ} {uc2 vc2 : ℝ → ℝ}
    (hlam0 : lamC 0 = 0) (hlamd : HasDerivAt lamC lamC2 0)
    (huc0 : ∀ ξ, uc 0 ξ = deriv u_h ξ) (hvc0 : ∀ ξ, vc 0 ξ = deriv v_h ξ)
    (huc_d0 : ∀ ξ, HasDerivAt (fun s ↦ uc s ξ) (uc2 ξ) 0)
    (hvc_d0 : ∀ ξ, HasDerivAt (fun s ↦ vc s ξ) (vc2 ξ) 0)
    (huc_d1 : ∀ ξ, HasDerivAt (fun s ↦ deriv (uc s) ξ) (deriv uc2 ξ) 0)
    (hvc_d1 : ∀ ξ, HasDerivAt (fun s ↦ deriv (vc s) ξ) (deriv vc2 ξ) 0)
    (huc_d2 : ∀ ξ, HasDerivAt (fun s ↦ iteratedDeriv 2 (uc s) ξ) (iteratedDeriv 2 uc2 ξ) 0)
    (hvc_d2 : ∀ ξ, HasDerivAt (fun s ↦ iteratedDeriv 2 (vc s) ξ) (iteratedDeriv 2 vc2 ξ) 0)
    (heig : ∀ s ξ,
      linearizedOpU F c u_h v_h (uc s) (vc s) ξ = lamC s * uc s ξ + s * uc s ξ ∧
      linearizedOpV G δ ν c u_h v_h (uc s) (vc s) ξ =
        lamC s * vc s ξ + s * ((1 / δ ^ 2) * vc s ξ))
    (ξ : ℝ) :
    linearizedOpU F c u_h v_h uc2 vc2 ξ = lamC2 * deriv u_h ξ + deriv u_h ξ ∧
      linearizedOpV G δ ν c u_h v_h uc2 vc2 ξ =
        lamC2 * deriv v_h ξ + (1 / δ ^ 2) * deriv v_h ξ := by
  have hLu : HasDerivAt (fun s ↦ linearizedOpU F c u_h v_h (uc s) (vc s) ξ)
      (linearizedOpU F c u_h v_h uc2 vc2 ξ) 0 := by
    simp only [linearizedOpU_def]
    exact (((huc_d2 ξ).fun_add ((huc_d1 ξ).const_mul c)).fun_add
      ((huc_d0 ξ).const_mul (partialU F (u_h ξ) (v_h ξ)))).fun_add
      ((hvc_d0 ξ).const_mul (partialV F (u_h ξ) (v_h ξ)))
  have hLv : HasDerivAt (fun s ↦ linearizedOpV G δ ν c u_h v_h (uc s) (vc s) ξ)
      (linearizedOpV G δ ν c u_h v_h uc2 vc2 ξ) 0 := by
    simp only [linearizedOpV_def]
    exact ((((hvc_d2 ξ).const_mul (1 / δ ^ 2)).fun_add ((hvc_d1 ξ).const_mul (ν + c))).fun_add
      ((huc_d0 ξ).const_mul (partialU G (u_h ξ) (v_h ξ)))).fun_add
      ((hvc_d0 ξ).const_mul (partialV G (u_h ξ) (v_h ξ)))
  have hRu : HasDerivAt (fun s ↦ lamC s * uc s ξ + s * uc s ξ)
      (lamC2 * deriv u_h ξ + deriv u_h ξ) 0 := by
    simpa [hlam0, huc0 ξ] using (hlamd.fun_mul (huc_d0 ξ)).fun_add
      ((hasDerivAt_id' (0 : ℝ)).fun_mul (huc_d0 ξ))
  have hRv : HasDerivAt (fun s ↦ lamC s * vc s ξ + s * ((1 / δ ^ 2) * vc s ξ))
      (lamC2 * deriv v_h ξ + (1 / δ ^ 2) * deriv v_h ξ) 0 := by
    convert (hlamd.fun_mul (hvc_d0 ξ)).fun_add
      ((hasDerivAt_id' (0 : ℝ)).fun_mul ((hvc_d0 ξ).const_mul (1 / δ ^ 2))) using 1
    simp [hlam0, hvc0 ξ]
  exact ⟨hLu.unique ((funext fun s ↦ (heig s ξ).1) ▸ hRu),
    hLv.unique ((funext fun s ↦ (heig s ξ).2) ▸ hRv)⟩

/-- Fredholm `L²(ℝ)` solvability condition for the quadratic dispersion coefficient `λ_{c,2}`. -/
def IsLambdaC2Solvability (δ lamC2 : ℝ) (u_h v_h uA vA : ℝ → ℝ) : Prop :=
  ∫ ξ, ((lamC2 * deriv u_h ξ + deriv u_h ξ) * uA ξ +
      (lamC2 * deriv v_h ξ + (1 / δ ^ 2) * deriv v_h ξ) * vA ξ) = 0

/-- Defining equation for `IsLambdaC2Solvability`. -/
theorem isLambdaC2Solvability_def (δ lamC2 : ℝ) (u_h v_h uA vA : ℝ → ℝ) :
    IsLambdaC2Solvability δ lamC2 u_h v_h uA vA =
      (∫ ξ, ((lamC2 * deriv u_h ξ + deriv u_h ξ) * uA ξ +
          (lamC2 * deriv v_h ξ + (1 / δ ^ 2) * deriv v_h ξ) * vA ξ) = 0) := rfl

@[simp, grind =]
theorem isLambdaC2Solvability_iff (δ lamC2 : ℝ) (u_h v_h uA vA : ℝ → ℝ) :
    IsLambdaC2Solvability δ lamC2 u_h v_h uA vA ↔
      ∫ ξ, ((lamC2 * deriv u_h ξ + deriv u_h ξ) * uA ξ +
          (lamC2 * deriv v_h ξ + (1 / δ ^ 2) * deriv v_h ξ) * vA ξ) = 0 := Iff.rfl

/-- Any `C²` solution `(uc2, vc2)` of the order-`ℓ²` perturbation equation paired with an adjoint
kernel mode `(uA, vA)` with vanishing `lagrangeCurrent` at `±∞` satisfies
`IsLambdaC2Solvability`. -/
theorem isLambdaC2Solvability_of_secondOrder_eq {F G : ℝ × ℝ → ℝ} {δ ν c lamC2 : ℝ}
    {u_h v_h uc2 vc2 uA vA : ℝ → ℝ} (huc2 : ContDiff ℝ 2 uc2) (hvc2 : ContDiff ℝ 2 vc2)
    (huA : ContDiff ℝ 2 uA) (hvA : ContDiff ℝ 2 vA)
    (hAdj : ∀ ξ, adjointOpU F G c u_h v_h uA vA ξ = 0 ∧ adjointOpV F G δ ν c u_h v_h uA vA ξ = 0)
    (heq : ∀ ξ,
      linearizedOpU F c u_h v_h uc2 vc2 ξ = lamC2 * deriv u_h ξ + deriv u_h ξ ∧
      linearizedOpV G δ ν c u_h v_h uc2 vc2 ξ =
        lamC2 * deriv v_h ξ + (1 / δ ^ 2) * deriv v_h ξ)
    (hbot : Tendsto (lagrangeCurrent δ ν c uc2 vc2 uA vA) atBot (𝓝 0))
    (htop : Tendsto (lagrangeCurrent δ ν c uc2 vc2 uA vA) atTop (𝓝 0))
    (hintU : Integrable (fun ξ ↦ deriv u_h ξ * uA ξ))
    (hintV : Integrable (fun ξ ↦ deriv v_h ξ * vA ξ)) :
    IsLambdaC2Solvability δ lamC2 u_h v_h uA vA := by
  have hint1 : Integrable (fun ξ ↦ linearizedOpU F c u_h v_h uc2 vc2 ξ * uA ξ) :=
    (hintU.const_mul (lamC2 + 1)).congr
      (Filter.Eventually.of_forall fun ξ ↦ by dsimp only; rw [(heq ξ).1]; ring)
  have hint2 : Integrable (fun ξ ↦ linearizedOpV G δ ν c u_h v_h uc2 vc2 ξ * vA ξ) :=
    (hintV.const_mul (lamC2 + 1 / δ ^ 2)).congr
      (Filter.Eventually.of_forall fun ξ ↦ by dsimp only; rw [(heq ξ).2]; ring)
  have horth := integral_linearizedOp_mul_adjoint_eq_zero huc2 hvc2 huA hvA hAdj hbot htop
    hint1 hint2
  rw [isLambdaC2Solvability_def]
  convert horth using 2
  funext ξ
  rw [(heq ξ).1, (heq ξ).2]

/-- Explicit integral quotient formula for the quadratic transverse-dispersion coefficient
`λ_{c,2}`. -/
noncomputable def lambdaC2 (δ : ℝ) (u_h v_h uA vA : ℝ → ℝ) : ℝ :=
  -(∫ ξ, (deriv u_h ξ * uA ξ + (1 / δ ^ 2) * deriv v_h ξ * vA ξ)) /
    (∫ ξ, (deriv u_h ξ * uA ξ + deriv v_h ξ * vA ξ))

/-- Defining equation for `lambdaC2`. -/
theorem lambdaC2_def (δ : ℝ) (u_h v_h uA vA : ℝ → ℝ) :
    lambdaC2 δ u_h v_h uA vA =
      -(∫ ξ, (deriv u_h ξ * uA ξ + (1 / δ ^ 2) * deriv v_h ξ * vA ξ)) /
        (∫ ξ, (deriv u_h ξ * uA ξ + deriv v_h ξ * vA ξ)) := rfl

/-- Unique solution of `IsLambdaC2Solvability` when `∫ (u_h' u^A + v_h' v^A) ≠ 0`. -/
theorem lambdaC2_eq_of_isLambdaC2Solvability {δ lamC2 : ℝ} {u_h v_h uA vA : ℝ → ℝ}
    (hsolv : IsLambdaC2Solvability δ lamC2 u_h v_h uA vA)
    (hintU : Integrable (fun ξ ↦ deriv u_h ξ * uA ξ))
    (hintV : Integrable (fun ξ ↦ deriv v_h ξ * vA ξ))
    (hden : ∫ ξ, (deriv u_h ξ * uA ξ + deriv v_h ξ * vA ξ) ≠ 0) :
    lamC2 = lambdaC2 δ u_h v_h uA vA := by
  have h1 : Integrable (fun ξ ↦ lamC2 * (deriv u_h ξ * uA ξ + deriv v_h ξ * vA ξ)) :=
    (hintU.add hintV).const_mul lamC2
  have h2 : Integrable (fun ξ ↦ deriv u_h ξ * uA ξ + (1 / δ ^ 2) * deriv v_h ξ * vA ξ) :=
    hintU.add ((hintV.const_mul (1 / δ ^ 2)).congr (Filter.Eventually.of_forall fun ξ ↦ by ring))
  have hsplit : (fun ξ ↦ (lamC2 * deriv u_h ξ + deriv u_h ξ) * uA ξ +
        (lamC2 * deriv v_h ξ + (1 / δ ^ 2) * deriv v_h ξ) * vA ξ) =
      fun ξ ↦ lamC2 * (deriv u_h ξ * uA ξ + deriv v_h ξ * vA ξ) +
        (deriv u_h ξ * uA ξ + (1 / δ ^ 2) * deriv v_h ξ * vA ξ) := by funext ξ; ring
  rw [isLambdaC2Solvability_def, hsplit, integral_add h1 h2, integral_const_mul] at hsolv
  rw [lambdaC2_def, eq_div_iff hden]; linarith

/-- Nonzero scalar invariance of `lambdaC2` under rescaling `(u^A, v^A) ↦ (α u^A, α v^A)`. -/
theorem lambdaC2_smul_adjoint (δ : ℝ) {α : ℝ} (hα : α ≠ 0) (u_h v_h uA vA : ℝ → ℝ) :
    lambdaC2 δ u_h v_h (fun ξ ↦ α * uA ξ) (fun ξ ↦ α * vA ξ) =
      lambdaC2 δ u_h v_h uA vA := by
  simp only [lambdaC2_def]
  have hnum : (fun ξ ↦ deriv u_h ξ * (α * uA ξ) + (1 / δ ^ 2) * deriv v_h ξ * (α * vA ξ)) =
      fun ξ ↦ α * (deriv u_h ξ * uA ξ + (1 / δ ^ 2) * deriv v_h ξ * vA ξ) := by funext ξ; ring
  have hden : (fun ξ ↦ deriv u_h ξ * (α * uA ξ) + deriv v_h ξ * (α * vA ξ)) =
      fun ξ ↦ α * (deriv u_h ξ * uA ξ + deriv v_h ξ * vA ξ) := by funext ξ; ring
  rw [hnum, hden, integral_const_mul, integral_const_mul, neg_mul_eq_mul_neg]
  exact mul_div_mul_left _ _ hα

/-- Algebraic decomposition of `lambdaC2` isolating the `-1` strong-advection baseline from the
diffusion-ratio integral correction. -/
theorem lambdaC2_eq_neg_one_sub {δ : ℝ} (hδ : δ ≠ 0) {u_h v_h uA vA : ℝ → ℝ}
    (hintU : Integrable (fun ξ ↦ deriv u_h ξ * uA ξ))
    (hintV : Integrable (fun ξ ↦ deriv v_h ξ * vA ξ))
    (hden : ∫ ξ, (deriv u_h ξ * uA ξ + deriv v_h ξ * vA ξ) ≠ 0) :
    lambdaC2 δ u_h v_h uA vA =
      -1 - (1 / δ ^ 2 - 1) * (∫ ξ, deriv v_h ξ * vA ξ) /
        (∫ ξ, (deriv u_h ξ * uA ξ + deriv v_h ξ * vA ξ)) := by
  have hintV' : Integrable (fun ξ ↦ (1 / δ ^ 2) * deriv v_h ξ * vA ξ) :=
    (hintV.const_mul (1 / δ ^ 2)).congr (Filter.Eventually.of_forall fun ξ ↦ by ring)
  have hnum : ∫ ξ, (deriv u_h ξ * uA ξ + (1 / δ ^ 2) * deriv v_h ξ * vA ξ) =
      (∫ ξ, deriv u_h ξ * uA ξ) + (1 / δ ^ 2) * ∫ ξ, deriv v_h ξ * vA ξ := by
    rw [integral_add hintU hintV', ← integral_const_mul]
    congr 1; exact integral_congr_ae (Filter.Eventually.of_forall fun ξ ↦ by ring)
  have hden_eq : ∫ ξ, (deriv u_h ξ * uA ξ + deriv v_h ξ * vA ξ) =
      (∫ ξ, deriv u_h ξ * uA ξ) + ∫ ξ, deriv v_h ξ * vA ξ := integral_add hintU hintV
  rw [lambdaC2_def, hnum, hden_eq]
  rw [hden_eq] at hden
  field_simp; ring

/-! ### 3. Fast layer saddle hyperbolicity, heteroclinic jump, `F_*`, `G_*`, and fast adjoint -/

/-- Stable characteristic root `(-c - √(c² - 4 a)) / 2` of the linearized planar layer system
`u' = p, p' = -c p - a u` (`μ² + c μ + a = 0`). -/
noncomputable def fastLayerRootMinus (c a : ℝ) : ℝ := (-c - Real.sqrt (c ^ 2 - 4 * a)) / 2

/-- Defining equation for `fastLayerRootMinus`. -/
theorem fastLayerRootMinus_def (c a : ℝ) :
    fastLayerRootMinus c a = (-c - Real.sqrt (c ^ 2 - 4 * a)) / 2 := rfl

/-- Unstable characteristic root `(-c + √(c² - 4 a)) / 2` of the linearized planar layer system
`u' = p, p' = -c p - a u` (`μ² + c μ + a = 0`). -/
noncomputable def fastLayerRootPlus (c a : ℝ) : ℝ := (-c + Real.sqrt (c ^ 2 - 4 * a)) / 2

/-- Defining equation for `fastLayerRootPlus`. -/
theorem fastLayerRootPlus_def (c a : ℝ) :
    fastLayerRootPlus c a = (-c + Real.sqrt (c ^ 2 - 4 * a)) / 2 := rfl

/-- Saddle hyperbolicity on a nullcline branch: whenever `a = F_u(f(v), v) < 0`, the characteristic
quadratic `μ² + c μ + a = 0` of the fast layer problem has one strictly negative root and one
strictly positive root for every wave speed `c : ℝ`. -/
theorem fastLayerRoots_saddle (c : ℝ) {a : ℝ} (ha : a < 0) :
    fastLayerRootMinus c a < 0 ∧ 0 < fastLayerRootPlus c a ∧
      (fastLayerRootMinus c a) ^ 2 + c * fastLayerRootMinus c a + a = 0 ∧
      (fastLayerRootPlus c a) ^ 2 + c * fastLayerRootPlus c a + a = 0 := by
  have hdisc : c ^ 2 < c ^ 2 - 4 * a := by linarith
  have hnonneg : 0 ≤ c ^ 2 - 4 * a := by linarith [sq_nonneg c]
  have habs : |c| < Real.sqrt (c ^ 2 - 4 * a) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_lt_sqrt (sq_nonneg c) hdisc
  have hlt := abs_lt.mp habs
  have hsq : (Real.sqrt (c ^ 2 - 4 * a)) ^ 2 = c ^ 2 - 4 * a := Real.sq_sqrt hnonneg
  rw [fastLayerRootMinus_def, fastLayerRootPlus_def]
  refine ⟨by linarith, by linarith, ?_, ?_⟩ <;> nlinarith

/-- Scalar fast-layer heteroclinic orbit `u_*` solving `u_*'' + c_* u_*' + F(u_*, v_*) = 0` and
connecting `uMin` at `-∞` to `uPlus` at `+∞` with vanishing asymptotic derivatives. -/
def IsFastHeteroclinicOrbit (F : ℝ × ℝ → ℝ) (vStar cStar uMin uPlus : ℝ) (uStar : ℝ → ℝ) : Prop :=
  ContDiff ℝ 2 uStar ∧
    (∀ ξ, iteratedDeriv 2 uStar ξ + cStar * deriv uStar ξ + F (uStar ξ, vStar) = 0) ∧
    Tendsto uStar atBot (𝓝 uMin) ∧ Tendsto uStar atTop (𝓝 uPlus) ∧
    Tendsto (deriv uStar) atBot (𝓝 0) ∧ Tendsto (deriv uStar) atTop (𝓝 0)

/-- Defining equation for `IsFastHeteroclinicOrbit`. -/
theorem isFastHeteroclinicOrbit_def (F : ℝ × ℝ → ℝ) (vStar cStar uMin uPlus : ℝ)
    (uStar : ℝ → ℝ) :
    IsFastHeteroclinicOrbit F vStar cStar uMin uPlus uStar =
      (ContDiff ℝ 2 uStar ∧
        (∀ ξ, iteratedDeriv 2 uStar ξ + cStar * deriv uStar ξ + F (uStar ξ, vStar) = 0) ∧
        Tendsto uStar atBot (𝓝 uMin) ∧ Tendsto uStar atTop (𝓝 uPlus) ∧
        Tendsto (deriv uStar) atBot (𝓝 0) ∧ Tendsto (deriv uStar) atTop (𝓝 0)) := rfl

@[simp, grind =]
theorem isFastHeteroclinicOrbit_iff (F : ℝ × ℝ → ℝ) (vStar cStar uMin uPlus : ℝ)
    (uStar : ℝ → ℝ) :
    IsFastHeteroclinicOrbit F vStar cStar uMin uPlus uStar ↔
      ContDiff ℝ 2 uStar ∧
        (∀ ξ, iteratedDeriv 2 uStar ξ + cStar * deriv uStar ξ + F (uStar ξ, vStar) = 0) ∧
        Tendsto uStar atBot (𝓝 uMin) ∧ Tendsto uStar atTop (𝓝 uPlus) ∧
        Tendsto (deriv uStar) atBot (𝓝 0) ∧ Tendsto (deriv uStar) atTop (𝓝 0) := Iff.rfl

/-- Fast adjoint kernel `ξ ↦ exp(c_* ξ) u_*'(ξ)` of the reduced fast adjoint ODE. -/
noncomputable def fastAdjointKernel (cStar : ℝ) (uStar : ℝ → ℝ) (ξ : ℝ) : ℝ :=
  Real.exp (cStar * ξ) * deriv uStar ξ

/-- Defining equation for `fastAdjointKernel`. -/
theorem fastAdjointKernel_def (cStar : ℝ) (uStar : ℝ → ℝ) (ξ : ℝ) :
    fastAdjointKernel cStar uStar ξ = Real.exp (cStar * ξ) * deriv uStar ξ := rfl

private lemma fast_ode_deriv_identity {F : ℝ × ℝ → ℝ} {vStar cStar : ℝ} {uStar : ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (hu : ContDiff ℝ 3 uStar)
    (hode : ∀ ξ, iteratedDeriv 2 uStar ξ + cStar * deriv uStar ξ + F (uStar ξ, vStar) = 0)
    (ξ : ℝ) :
    iteratedDeriv 3 uStar ξ + cStar * iteratedDeriv 2 uStar ξ +
      partialU F (uStar ξ) vStar * deriv uStar ξ = 0 := by
  have hu_d1 : DifferentiableAt ℝ uStar ξ := (hu.differentiable (by norm_num)).differentiableAt
  have hu_d2 := ((hu.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).differentiable_deriv_two) ξ
  have hu_d3 := (hu.differentiable_iteratedDeriv' 2) ξ
  have hcomp : HasDerivAt (fun s ↦ F (uStar s, vStar))
      (partialU F (uStar ξ) vStar * deriv uStar ξ) ξ := by
    simpa [mul_zero, add_zero] using
      hasDerivAt_comp_pair hF hu_d1.hasDerivAt (hasDerivAt_const ξ vStar)
  have h2 : HasDerivAt (iteratedDeriv 2 uStar) (iteratedDeriv 3 uStar ξ) ξ := by
    have h := hu_d3.hasDerivAt; rwa [← iteratedDeriv_succ] at h
  have h1 : HasDerivAt (fun s ↦ cStar * deriv uStar s) (cStar * iteratedDeriv 2 uStar ξ) ξ := by
    have h := hu_d2.hasDerivAt.const_mul cStar
    rwa [show deriv (deriv uStar) ξ = iteratedDeriv 2 uStar ξ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]] at h
  exact ((h2.fun_add h1).fun_add hcomp).unique ((hasDerivAt_const ξ (0 : ℝ)).congr_of_eventuallyEq
    (Filter.Eventually.of_forall hode))

/-- `ψ := fastAdjointKernel cStar uStar` is `C²` and solves the homogeneous reduced fast adjoint
equation `ψ'' - c_* ψ' + F_u(u_*, v_*) ψ = 0`. -/
theorem fastAdjointKernel_solves {F : ℝ × ℝ → ℝ} {vStar cStar : ℝ} {uStar : ℝ → ℝ}
    (hF : ContDiff ℝ 1 F) (hu : ContDiff ℝ 3 uStar)
    (hode : ∀ ξ, iteratedDeriv 2 uStar ξ + cStar * deriv uStar ξ + F (uStar ξ, vStar) = 0) :
    ContDiff ℝ 2 (fastAdjointKernel cStar uStar) ∧
      ∀ ξ, iteratedDeriv 2 (fastAdjointKernel cStar uStar) ξ -
          cStar * deriv (fastAdjointKernel cStar uStar) ξ +
          partialU F (uStar ξ) vStar * fastAdjointKernel cStar uStar ξ = 0 := by
  have hexp : ContDiff ℝ 2 (fun ξ ↦ Real.exp (cStar * ξ)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have hdu : ContDiff ℝ 2 (deriv uStar) := hu.deriv' (n := 2)
  refine ⟨hexp.mul hdu, fun ξ ↦ ?_⟩
  have hdu_diff : ∀ s, DifferentiableAt ℝ (deriv uStar) s := fun s ↦
    (hdu.differentiable (by norm_num)).differentiableAt
  have he_at : ∀ s, HasDerivAt (fun t ↦ Real.exp (cStar * t))
      (cStar * Real.exp (cStar * s)) s := fun s ↦ by
    simpa [Function.comp_def, mul_comm] using
      (Real.hasDerivAt_exp (cStar * s)).comp s (hasDerivAt_const_mul cStar (x := s))
  have hderiv1 : deriv (fastAdjointKernel cStar uStar) =
      fun s ↦ Real.exp (cStar * s) * (cStar * deriv uStar s + iteratedDeriv 2 uStar s) := by
    funext s
    have hprod := (he_at s).fun_mul (hdu_diff s).hasDerivAt
    have h2 : deriv (deriv uStar) s = iteratedDeriv 2 uStar s := by
      rw [iteratedDeriv_succ, iteratedDeriv_one]
    have hd : deriv (fastAdjointKernel cStar uStar) s =
        (cStar * Real.exp (cStar * s)) * deriv uStar s +
          Real.exp (cStar * s) * deriv (deriv uStar) s := hprod.deriv
    rw [hd, h2]; ring
  have hderiv2 : iteratedDeriv 2 (fastAdjointKernel cStar uStar) ξ =
      Real.exp (cStar * ξ) * (cStar ^ 2 * deriv uStar ξ + 2 * cStar * iteratedDeriv 2 uStar ξ +
        iteratedDeriv 3 uStar ξ) := by
    rw [iteratedDeriv_succ, iteratedDeriv_one, hderiv1]
    have hA := (hdu_diff ξ).hasDerivAt.const_mul cStar
    have hB : HasDerivAt (iteratedDeriv 2 uStar) (iteratedDeriv 3 uStar ξ) ξ := by
      have h := (hu.differentiable_iteratedDeriv' 2 ξ).hasDerivAt; rwa [← iteratedDeriv_succ] at h
    rw [show deriv (deriv uStar) ξ = iteratedDeriv 2 uStar ξ by
      rw [iteratedDeriv_succ, iteratedDeriv_one]] at hA
    rw [((he_at ξ).fun_mul (hA.fun_add hB)).deriv]; ring
  have hode_diff := fast_ode_deriv_identity hF hu hode ξ
  rw [hderiv2, hderiv1, fastAdjointKernel_def]
  calc Real.exp (cStar * ξ) * (cStar ^ 2 * deriv uStar ξ + 2 * cStar * iteratedDeriv 2 uStar ξ +
          iteratedDeriv 3 uStar ξ) -
        cStar * (Real.exp (cStar * ξ) * (cStar * deriv uStar ξ + iteratedDeriv 2 uStar ξ)) +
        partialU F (uStar ξ) vStar * (Real.exp (cStar * ξ) * deriv uStar ξ)
      = Real.exp (cStar * ξ) * (iteratedDeriv 3 uStar ξ + cStar * iteratedDeriv 2 uStar ξ +
        partialU F (uStar ξ) vStar * deriv uStar ξ) := by ring
    _ = 0 := by rw [hode_diff, mul_zero]

/-- Fast-jump integral `F_* := ∫ F_v(u_*(ξ), v_*) exp(c_* ξ) u_*'(ξ) dξ`. -/
noncomputable def fastIntegralFStar (F : ℝ × ℝ → ℝ) (vStar cStar : ℝ) (uStar : ℝ → ℝ) : ℝ :=
  ∫ ξ, partialV F (uStar ξ) vStar * Real.exp (cStar * ξ) * deriv uStar ξ

/-- Defining equation for `fastIntegralFStar`. -/
theorem fastIntegralFStar_def (F : ℝ × ℝ → ℝ) (vStar cStar : ℝ) (uStar : ℝ → ℝ) :
    fastIntegralFStar F vStar cStar uStar =
      ∫ ξ, partialV F (uStar ξ) vStar * Real.exp (cStar * ξ) * deriv uStar ξ := rfl

/-- Jump quantity `G_* := G(uPlus, vStar) - G(uMin, vStar)` across the fast layer. -/
def fastJumpGStar (G : ℝ × ℝ → ℝ) (vStar uMin uPlus : ℝ) : ℝ := G (uPlus, vStar) - G (uMin, vStar)

/-- Defining equation for `fastJumpGStar`. -/
theorem fastJumpGStar_def (G : ℝ × ℝ → ℝ) (vStar uMin uPlus : ℝ) :
    fastJumpGStar G vStar uMin uPlus = G (uPlus, vStar) - G (uMin, vStar) := rfl

/-- Nondegeneracy condition `G(uPlus, vStar) - G(uMin, vStar) ≠ 0` across the fast jump. -/
def IsNondegenerateJump (G : ℝ × ℝ → ℝ) (vStar uMin uPlus : ℝ) : Prop :=
  fastJumpGStar G vStar uMin uPlus ≠ 0

/-- Defining equation for `IsNondegenerateJump`. -/
theorem isNondegenerateJump_def (G : ℝ × ℝ → ℝ) (vStar uMin uPlus : ℝ) :
    IsNondegenerateJump G vStar uMin uPlus = (fastJumpGStar G vStar uMin uPlus ≠ 0) := rfl

@[simp, grind =]
theorem isNondegenerateJump_iff (G : ℝ × ℝ → ℝ) (vStar uMin uPlus : ℝ) :
    IsNondegenerateJump G vStar uMin uPlus ↔ fastJumpGStar G vStar uMin uPlus ≠ 0 := Iff.rfl

/-- Fast-mode normalization integral `∫ exp(c_* ξ) (u_*'(ξ))² dξ`. -/
noncomputable def fastNormIntegral (cStar : ℝ) (uStar : ℝ → ℝ) : ℝ :=
  ∫ ξ, Real.exp (cStar * ξ) * (deriv uStar ξ) ^ 2

/-- Defining equation for `fastNormIntegral`. -/
theorem fastNormIntegral_def (cStar : ℝ) (uStar : ℝ → ℝ) :
    fastNormIntegral cStar uStar = ∫ ξ, Real.exp (cStar * ξ) * (deriv uStar ξ) ^ 2 := rfl

/-- Strict positivity of `fastNormIntegral` for any `uStar` with continuous non-identically-zero
derivative and integrable weighted square derivative. -/
theorem fastNormIntegral_pos {cStar : ℝ} {uStar : ℝ → ℝ}
    (hcont : Continuous (deriv uStar)) (hne : ∃ ξ₀, deriv uStar ξ₀ ≠ 0)
    (hint : Integrable (fun ξ ↦ Real.exp (cStar * ξ) * (deriv uStar ξ) ^ 2)) :
    0 < fastNormIntegral cStar uStar := by
  obtain ⟨ξ₀, hξ₀⟩ := hne
  exact integral_pos_of_integrable_nonneg_ne_zero
    ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).mul (hcont.pow 2))
    hint (fun ξ ↦ mul_nonneg (Real.exp_pos _).le (sq_nonneg _))
    (mul_ne_zero (Real.exp_pos _).ne' (pow_ne_zero 2 hξ₀))

/-- Fast-adjoint solvability: if `u` solves `u'' - c_* u' + F_u(u_*, v_*) u = -G_u(u_*, v_*) vBar`
with vanishing fast Lagrange concomitant at `±∞`, then `vBar * G_* = 0`, and under
`IsNondegenerateJump G vStar uMin uPlus` one has `vBar = 0`. -/
theorem fast_adjoint_vBar_eq_zero {F G : ℝ × ℝ → ℝ} {vStar cStar uMin uPlus vBar : ℝ}
    {uStar u : ℝ → ℝ} (hF : ContDiff ℝ 1 F) (hG : ContDiff ℝ 1 G)
    (huStar : ContDiff ℝ 3 uStar) (hhet : IsFastHeteroclinicOrbit F vStar cStar uMin uPlus uStar)
    (hu : ContDiff ℝ 2 u)
    (hode : ∀ ξ, iteratedDeriv 2 u ξ - cStar * deriv u ξ +
        partialU F (uStar ξ) vStar * u ξ = -partialU G (uStar ξ) vStar * vBar)
    (hbot : Tendsto (fun ξ ↦ deriv u ξ * deriv uStar ξ -
        u ξ * iteratedDeriv 2 uStar ξ - cStar * u ξ * deriv uStar ξ) atBot (𝓝 0))
    (htop : Tendsto (fun ξ ↦ deriv u ξ * deriv uStar ξ -
        u ξ * iteratedDeriv 2 uStar ξ - cStar * u ξ * deriv uStar ξ) atTop (𝓝 0))
    (hint : Integrable (fun ξ ↦ partialU G (uStar ξ) vStar * deriv uStar ξ)) :
    vBar * fastJumpGStar G vStar uMin uPlus = 0 ∧
      (IsNondegenerateJump G vStar uMin uPlus → vBar = 0) := by
  let J : ℝ → ℝ := fun ξ ↦
    deriv u ξ * deriv uStar ξ - u ξ * iteratedDeriv 2 uStar ξ - cStar * u ξ * deriv uStar ξ
  have hu1 := fun ξ ↦ (hu.differentiable (by norm_num)).differentiableAt (x := ξ) |>.hasDerivAt
  have hu2 := fun ξ ↦ (hu.differentiable_deriv_two ξ).hasDerivAt
  have huStar1 := fun ξ ↦
    (huStar.differentiable (by norm_num)).differentiableAt (x := ξ) |>.hasDerivAt
  have huStar2 := fun ξ ↦
    ((huStar.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).differentiable_deriv_two ξ).hasDerivAt
  have huStar3 := fun ξ ↦ (huStar.differentiable_iteratedDeriv' 2 ξ).hasDerivAt
  have hhet' := (isFastHeteroclinicOrbit_iff ..).mp hhet
  have hJ_deriv : ∀ ξ, HasDerivAt J
      (-vBar * (partialU G (uStar ξ) vStar * deriv uStar ξ)) ξ := fun ξ ↦ by
    have h1 := ((hu2 ξ).fun_mul (huStar2 ξ)).fun_sub ((hu1 ξ).fun_mul (huStar3 ξ))
    have h2 := ((hu1 ξ).const_mul cStar).fun_mul (huStar2 ξ)
    have hraw : HasDerivAt J
        ((deriv (deriv u) ξ * deriv uStar ξ + deriv u ξ * deriv (deriv uStar) ξ -
            (deriv u ξ * iteratedDeriv 2 uStar ξ + u ξ * deriv (iteratedDeriv 2 uStar) ξ)) -
          (cStar * deriv u ξ * deriv uStar ξ + cStar * u ξ * deriv (deriv uStar) ξ)) ξ := by
      simpa only [J, mul_assoc] using h1.fun_sub h2
    have hud := fast_ode_deriv_identity hF huStar hhet'.2.1 ξ
    refine hraw.congr_deriv ?_
    rw [show deriv (deriv u) ξ = iteratedDeriv 2 u ξ by rw [iteratedDeriv_succ, iteratedDeriv_one],
      show deriv (deriv uStar) ξ = iteratedDeriv 2 uStar ξ by
        rw [iteratedDeriv_succ, iteratedDeriv_one],
      show deriv (iteratedDeriv 2 uStar) ξ = iteratedDeriv 3 uStar ξ by rw [← iteratedDeriv_succ]]
    have hodeξ := hode ξ
    calc (iteratedDeriv 2 u ξ * deriv uStar ξ + deriv u ξ * iteratedDeriv 2 uStar ξ) -
          (deriv u ξ * iteratedDeriv 2 uStar ξ + u ξ * iteratedDeriv 3 uStar ξ) -
          (cStar * deriv u ξ * deriv uStar ξ + cStar * u ξ * iteratedDeriv 2 uStar ξ)
        = (iteratedDeriv 2 u ξ - cStar * deriv u ξ +
            partialU F (uStar ξ) vStar * u ξ) * deriv uStar ξ -
          u ξ * (iteratedDeriv 3 uStar ξ + cStar * iteratedDeriv 2 uStar ξ +
            partialU F (uStar ξ) vStar * deriv uStar ξ) := by ring
      _ = -vBar * (partialU G (uStar ξ) vStar * deriv uStar ξ) := by rw [hodeξ, hud]; ring
  have hInt1 : ∫ ξ, -vBar * (partialU G (uStar ξ) vStar * deriv uStar ξ) = 0 := by
    simpa using integral_of_hasDerivAt_of_tendsto hJ_deriv (hint.const_mul (-vBar)) hbot htop
  have hG_deriv : ∀ ξ, HasDerivAt (fun s ↦ G (uStar s, vStar))
      (partialU G (uStar ξ) vStar * deriv uStar ξ) ξ := fun ξ ↦ by
    simpa [mul_zero, add_zero] using
      hasDerivAt_comp_pair hG (huStar1 ξ) (hasDerivAt_const ξ vStar)
  have hG_cont : ContinuousAt (fun u ↦ G (u, vStar)) uMin :=
    (hG.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hG_cont' : ContinuousAt (fun u ↦ G (u, vStar)) uPlus :=
    (hG.continuous.comp (continuous_id.prodMk continuous_const)).continuousAt
  have hIntG : ∫ ξ, partialU G (uStar ξ) vStar * deriv uStar ξ =
      fastJumpGStar G vStar uMin uPlus :=
    integral_of_hasDerivAt_of_tendsto hG_deriv hint (hG_cont.tendsto.comp hhet'.2.2.1)
      (hG_cont'.tendsto.comp hhet'.2.2.2.1)
  rw [integral_const_mul, hIntG] at hInt1
  have hmul0 : vBar * fastJumpGStar G vStar uMin uPlus = 0 := by linarith
  exact ⟨hmul0, fun hne ↦ (mul_eq_zero.mp hmul0).resolve_right hne⟩

end Papers.arxiv_2310_13846
