module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Valeria Giunta, Thomas Hillen, Mark A. Lewis, and Jonathan R. Potts,
"Weakly nonlinear analysis of a two-species non-local advection-diffusion system",
arXiv:2305.14954 (2023-05-24), https://arxiv.org/abs/2305.14954.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Complex.Basic
public import Papers.arxiv_2305_14954.Defs
public import Papers.arxiv_2305_14954.WeaklyNonlinearOps

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases

/-!
# Weakly Nonlinear Analysis: Order `ε²` Fredholm Condition and Second Harmonic

Formalizes the order `ε²` solvability and second-harmonic hierarchy from Section 3
(`\label{sec:wnl_analysis}`) of `arXiv:2305.14954`:

1. **Order `ε²` forcing** (`\eqref{eq:eps2}`--`\eqref{eq:F}`): `orderTwoRhs` and
   `orderTwoRhs_from_pde_derivs` deriving `F` directly from the PDE derivatives.
2. **Adjoint kernel modes and Fredholm orthogonality** (`\eqref{eq:a}`, `\eqref{eq:aest}`):
   `orderTwoAdjoint`, `orderTwoAdjointSin`, `orderTwoAdjointMode`, `orderTwoAdjoint_in_ker`,
   `orderTwoRhs_const_in_ker`, `orderTwoRhs_fredholm_forces_const_zero`,
   `orderTwoRhs_fredholm_forces_dT₁A_zero`, `orderTwoRhs_inner_adjointMode_eq`,
   `orderTwoRhs_fredholm_adjointMode_iff`, and `orderTwoRhs_fredholm_adjoint_pair_iff`.
3. **Second-harmonic vector `ψ`** (`\eqref{eq:eps2_2}`--`\eqref{eq:psi}`):
   `harmonicVectorPsi`, `linearSymbolAt_two_mulVec_harmonicVectorPsi`,
   `order_two_harmonic_sol`, and `order_two_harmonic_stabilityMatrix_sol`.

All results are proved under standard Lean axioms.

## Source correspondence

* `main.tex` (`\label{sec:wnl_analysis}`, lines 680--742).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Complex Matrix
open scoped Interval

namespace Papers.arxiv_2305_14954

private theorem continuous_cexp_mode (c : ℂ) :
    Continuous (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private lemma continuous_conjPair_smul (z₁ z₂ c₁ c₂ : ℂ) (v : Fin 2 → ℂ) :
    Continuous (fun x : ℝ ↦
      (z₁ * Complex.exp (c₁ * (x : ℂ)) + z₂ * Complex.exp (c₂ * (x : ℂ))) • v) :=
  ((continuous_const.mul (continuous_cexp_mode c₁)).add
    (continuous_const.mul (continuous_cexp_mode c₂))).smul continuous_const

private lemma sum_modeVectorRho_mul_star_adjointVectorA_eq_two {γc u₁bar u₂bar qc : ℝ}
    {K : ℝ → ℝ} (hc : γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K qc ^ 2 = 1) :
    ∑ i : Fin 2, (modeVectorRho γc u₁bar K qc i : ℂ) *
      star (adjointVectorA γc u₂bar K qc i : ℂ) = 2 := by
  have hd := dotProduct_modeVectorRho_adjointVectorA hc
  simp only [dotProduct, Fin.sum_univ_two] at hd
  simp only [Fin.sum_univ_two, Complex.star_def, Complex.conj_ofReal]
  exact_mod_cast hd

/-- Order-`ε²` RHS `F` from Equation `\eqref{eq:F}`. -/
def orderTwoRhs (γc u₁bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) (ρ₀ : Fin 2 → ℂ)
    (A A₀ dT₁A dT₁A₀ : ℂ) (x : ℝ) : Fin 2 → ℂ :=
  let e1 := Complex.exp (Complex.I * (qc : ℂ) * (x : ℂ))
  let em1 := Complex.exp (-Complex.I * (qc : ℂ) * (x : ℂ))
  let e2 := Complex.exp (Complex.I * (2 * qc : ℂ) * (x : ℂ))
  let em2 := Complex.exp (-Complex.I * (2 * qc : ℂ) * (x : ℂ))
  let ρ : Fin 2 → ℂ := fun i ↦ (modeVectorRho γc u₁bar K qc i : ℂ)
  (-(2 / u₁bar) * qc ^ 2 : ℂ) • ((A ^ 2 * e2 + star A ^ 2 * em2) • ![(1 : ℂ), 1]) +
    ((qc ^ 2 * γc * kernelFourierCos K qc : ℂ) * A₀ * (A * e1 + star A * em1)) •
      ![ρ₀ 0 * (modeVectorRho₂ γc u₁bar K qc : ℂ), ρ₀ 1] +
    dT₁A₀ • ρ₀ + (dT₁A * e1 + star dT₁A * em1) • ρ

/-- Definitional unfolding of `orderTwoRhs`. -/
theorem orderTwoRhs_def (γc u₁bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) (ρ₀ : Fin 2 → ℂ)
    (A A₀ dT₁A dT₁A₀ : ℂ) (x : ℝ) :
    orderTwoRhs γc u₁bar K qc ρ₀ A A₀ dT₁A dT₁A₀ x =
      (-(2 / u₁bar) * qc ^ 2 : ℂ) •
          ((A ^ 2 * Complex.exp (Complex.I * (2 * qc : ℂ) * (x : ℂ)) +
            star A ^ 2 * Complex.exp (-Complex.I * (2 * qc : ℂ) * (x : ℂ))) • ![(1 : ℂ), 1]) +
        ((qc ^ 2 * γc * kernelFourierCos K qc : ℂ) * A₀ *
            (A * Complex.exp (Complex.I * (qc : ℂ) * (x : ℂ)) +
              star A * Complex.exp (-Complex.I * (qc : ℂ) * (x : ℂ)))) •
          ![ρ₀ 0 * (modeVectorRho₂ γc u₁bar K qc : ℂ), ρ₀ 1] +
        dT₁A₀ • ρ₀ +
        (dT₁A * Complex.exp (Complex.I * (qc : ℂ) * (x : ℂ)) +
          star dT₁A * Complex.exp (-Complex.I * (qc : ℂ) * (x : ℂ))) •
          (fun i ↦ (modeVectorRho γc u₁bar K qc i : ℂ)) := rfl

/-- Derivation of `orderTwoRhs` (`\eqref{eq:F}`) from `-2 ∂_{xX} ℒ^{γc}[w₁] - ∂ₓ 𝒬^{γc}[w₁,
∂ₓ(K * w₁)] + ∂_{T₁} w₁`. -/
theorem orderTwoRhs_from_pde_derivs {γc u₁bar u₂bar : ℝ} {K : ℝ → ℝ} {qc : ℝ}
    (hK : IsSymmetricCompactKernel 1 K)
    (hc : γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K qc ^ 2 = 1)
    (ρ₀ : Fin 2 → ℂ) (A A_X A₀ dT₁A dT₁A₀ : ℂ) (x : ℝ) :
    let e1 : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * (qc : ℂ) * (y : ℂ))
    let em1 : ℝ → ℂ := fun y ↦ Complex.exp (-Complex.I * (qc : ℂ) * (y : ℂ))
    let ρ : Fin 2 → ℂ := fun i ↦ (modeVectorRho γc u₁bar K qc i : ℂ)
    let w₁ : Fin 2 → ℝ → ℂ := fun i y ↦ ρ₀ i * A₀ + ρ i * (A * e1 y + star A * em1 y)
    let w₁X : Fin 2 → ℝ → ℂ := fun i y ↦ ρ i * (A_X * e1 y + star A_X * em1 y)
    let lw₁X : Fin 2 → ℝ → ℂ := fun i y ↦ match i with
      | 0 => w₁X 0 y + (γc * u₁bar : ℂ) * periodicKernelConvC 1 K (w₁X 1) y
      | 1 => w₁X 1 y + (γc * u₂bar : ℂ) * periodicKernelConvC 1 K (w₁X 0) y
    let kw₁x : Fin 2 → ℝ → ℂ := fun i y ↦ deriv (periodicKernelConvC 1 K (w₁ i)) y
    let qterm : Fin 2 → ℝ → ℂ := fun i y ↦
      match i with | 0 => (γc : ℂ) * w₁ 0 y * kw₁x 1 y | 1 => (γc : ℂ) * w₁ 1 y * kw₁x 0 y
    (fun i ↦ -2 * deriv (lw₁X i) x - deriv (qterm i) x +
        (ρ₀ i * dT₁A₀ + ρ i * (dT₁A * e1 x + star dT₁A * em1 x))) =
      orderTwoRhs γc u₁bar K qc ρ₀ A A₀ dT₁A dT₁A₀ x := by
  intro e1 em1 ρ w₁ w₁X lw₁X kw₁x qterm
  obtain ⟨hγc, hu₁, _, hKqc⟩ := critical_ne_zero hc
  have hker := linearSymbolAt_mulVec_modeVectorRho hc
  have hker0 : (1 : ℂ) + (γc * u₁bar * kernelFourierCos K qc : ℂ) *
      (modeVectorRho₂ γc u₁bar K qc : ℂ) = 0 := by
    have hr := congr_fun hker 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, linearSymbolAt_00, linearSymbolAt_01,
      modeVectorRho_0, modeVectorRho_1, Pi.zero_apply, one_mul] at hr
    exact_mod_cast hr
  have hker1 : (γc * u₂bar * kernelFourierCos K qc : ℂ) +
      (modeVectorRho₂ γc u₁bar K qc : ℂ) = 0 := by
    have hr := congr_fun hker 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, linearSymbolAt_10, linearSymbolAt_11,
      modeVectorRho_0, modeVectorRho_1, Pi.zero_apply, mul_one, one_mul] at hr
    exact_mod_cast hr
  have hconv_w₁X : ∀ i y, periodicKernelConvC 1 K (w₁X i) y =
      (kernelFourierCos K qc : ℂ) * ρ i * (A_X * e1 y + star A_X * em1 y) := fun i y ↦ by
    rw [show w₁X i = fun z ↦ (ρ i * A_X) * e1 z + (ρ i * star A_X) * em1 z from
      funext fun z ↦ by simp only [w₁X]; ring, periodicKernelConvC_conj_pair hK]; ring
  have hlw0 : lw₁X 0 = 0 := funext fun y ↦ by
    change w₁X 0 y + (γc * u₁bar : ℂ) * periodicKernelConvC 1 K (w₁X 1) y = 0
    rw [hconv_w₁X 1 y]; simp only [w₁X, ρ, modeVectorRho_0, modeVectorRho_1, Complex.ofReal_one,
      one_mul]
    linear_combination (A_X * e1 y + star A_X * em1 y) * hker0
  have hlw1 : lw₁X 1 = 0 := funext fun y ↦ by
    change w₁X 1 y + (γc * u₂bar : ℂ) * periodicKernelConvC 1 K (w₁X 0) y = 0
    rw [hconv_w₁X 0 y]; simp only [w₁X, ρ, modeVectorRho_0, modeVectorRho_1, Complex.ofReal_one]
    linear_combination (A_X * e1 y + star A_X * em1 y) * hker1
  have hconv_w₁ : ∀ i y, periodicKernelConvC 1 K (w₁ i) y =
      ρ₀ i * A₀ + (kernelFourierCos K qc : ℂ) * ρ i *
        (A * e1 y + star A * em1 y) := fun i y ↦ by
    rw [show w₁ i = (fun _ ↦ ρ₀ i * A₀) + fun z ↦ (ρ i * A) * e1 z + (ρ i * star A) * em1 z from
        funext fun z ↦ by simp only [w₁, Pi.add_apply]; ring,
      periodicKernelConvC_add_right hK.integrable continuous_const (continuous_conjPair _ _ qc),
      Pi.add_apply, periodicKernelConvC_const hK, periodicKernelConvC_conj_pair hK]; ring
  have hkw : ∀ i y, kw₁x i y =
      Complex.I * (qc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ i * (A * e1 y - star A * em1 y) :=
    fun i y ↦ by
      simp only [kw₁x]
      rw [show periodicKernelConvC 1 K (w₁ i) = fun z ↦ ρ₀ i * A₀ +
          (((kernelFourierCos K qc : ℂ) * ρ i * A) * e1 z +
            ((kernelFourierCos K qc : ℂ) * ρ i * star A) * em1 z) from
          funext fun z ↦ by rw [hconv_w₁ i z]; ring, deriv_const_add', deriv_conj_pair]; ring
  have hrho_id : (γc * kernelFourierCos K qc * modeVectorRho₂ γc u₁bar K qc : ℂ) =
      -((1 / u₁bar : ℝ) : ℂ) := by
    rw [modeVectorRho₂_def]; push_cast; field_simp [hγc, hKqc, hu₁]
  have hd_pair : ∀ (a₁ b₁ a₂ b₂ : ℂ),
      deriv (fun y : ℝ ↦ (a₁ * e1 y + (-b₁) * em1 y) +
          (a₂ * Complex.exp (Complex.I * (2 * qc : ℂ) * (y : ℂ)) +
            (-b₂) * Complex.exp (-Complex.I * (2 * qc : ℂ) * (y : ℂ)))) x =
        Complex.I * (qc : ℂ) * (a₁ * e1 x + b₁ * em1 x) +
          Complex.I * (2 * qc : ℂ) * (a₂ * Complex.exp (Complex.I * (2 * qc : ℂ) * (x : ℂ)) +
            b₂ * Complex.exp (-Complex.I * (2 * qc : ℂ) * (x : ℂ))) := fun a₁ b₁ a₂ b₂ ↦ by
    have h1 := hasDerivAt_conj_pair a₁ (-b₁) qc x
    have h2 := hasDerivAt_conj_pair a₂ (-b₂) (2 * qc) x
    have hf : (fun y : ℝ ↦ (a₁ * e1 y + (-b₁) * em1 y) +
        (a₂ * Complex.exp (Complex.I * (2 * qc : ℂ) * (y : ℂ)) +
          (-b₂) * Complex.exp (-Complex.I * (2 * qc : ℂ) * (y : ℂ)))) =
        (fun y : ℝ ↦ a₁ * Complex.exp (Complex.I * (qc : ℂ) * (y : ℂ)) +
          (-b₁) * Complex.exp (-Complex.I * (qc : ℂ) * (y : ℂ))) +
        (fun y : ℝ ↦ a₂ * Complex.exp (Complex.I * ((2 * qc : ℝ) : ℂ) * (y : ℂ)) +
          (-b₂) * Complex.exp (-Complex.I * ((2 * qc : ℝ) : ℂ) * (y : ℂ))) := by
      ext y; simp only [Pi.add_apply, e1, em1]; push_cast; ring_nf
    rw [hf, (h1.add h2).deriv]
    simp only [e1, em1]; push_cast; ring
  have he : ∀ y : ℝ, e1 y * em1 y = 1 ∧
      e1 y * e1 y = Complex.exp (Complex.I * (2 * qc : ℂ) * (y : ℂ)) ∧
      em1 y * em1 y = Complex.exp (-Complex.I * (2 * qc : ℂ) * (y : ℂ)) := fun y ↦
    ⟨by simp only [e1, em1, ← Complex.exp_add]; ring_nf; exact Complex.exp_zero,
     by simp only [e1, ← Complex.exp_add]; congr 1; ring,
     by simp only [em1, ← Complex.exp_add]; congr 1; ring⟩
  have hq0 : deriv (qterm 0) x =
      -((qc : ℂ) ^ 2) * (γc * kernelFourierCos K qc * modeVectorRho₂ γc u₁bar K qc : ℂ) *
          (ρ₀ 0 * A₀ * (A * e1 x + star A * em1 x)) +
        (2 * (qc : ℂ) ^ 2 / (u₁bar : ℂ)) *
          (A ^ 2 * Complex.exp (Complex.I * (2 * qc : ℂ) * (x : ℂ)) +
            star A ^ 2 * Complex.exp (-Complex.I * (2 * qc : ℂ) * (x : ℂ))) := by
    have hfun : qterm 0 = fun y ↦
        ((γc * kernelFourierCos K qc * modeVectorRho₂ γc u₁bar K qc : ℂ) *
          Complex.I * (qc : ℂ)) *
          (((ρ₀ 0 * A₀ * A) * e1 y + (-(ρ₀ 0 * A₀ * star A)) * em1 y) +
            (A ^ 2 * Complex.exp (Complex.I * (2 * qc : ℂ) * (y : ℂ)) +
              (-(star A ^ 2)) * Complex.exp (-Complex.I * (2 * qc : ℂ) * (y : ℂ)))) := by
      ext y; change (γc : ℂ) * w₁ 0 y * kw₁x 1 y = _; rw [hkw 1 y]
      simp only [w₁, ρ, modeVectorRho_0, modeVectorRho_1, Complex.ofReal_one, one_mul]
      calc (γc : ℂ) * (ρ₀ 0 * A₀ + (A * e1 y + star A * em1 y)) *
            (Complex.I * (qc : ℂ) * (kernelFourierCos K qc : ℂ) *
              (modeVectorRho₂ γc u₁bar K qc : ℂ) * (A * e1 y - star A * em1 y))
          = ((γc * kernelFourierCos K qc * modeVectorRho₂ γc u₁bar K qc : ℂ) *
              Complex.I * (qc : ℂ)) *
              (((ρ₀ 0 * A₀ * A) * e1 y + (-(ρ₀ 0 * A₀ * star A)) * em1 y) +
                (A ^ 2 * (e1 y * e1 y) - star A ^ 2 * (em1 y * em1 y) +
                  A * star A * (em1 y * e1 y - e1 y * em1 y))) := by ring
        _ = _ := by
              rw [(he y).2.1, (he y).2.2, mul_comm (em1 y) (e1 y), (he y).1, sub_self, mul_zero,
                add_zero]; ring
    rw [hfun, deriv_const_mul_field, hd_pair]
    have hI2 : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
    calc ((γc * kernelFourierCos K qc * modeVectorRho₂ γc u₁bar K qc : ℂ) *
            Complex.I * (qc : ℂ)) *
          (Complex.I * (qc : ℂ) * (ρ₀ 0 * A₀ * A * e1 x + ρ₀ 0 * A₀ * star A * em1 x) +
            Complex.I * (2 * qc : ℂ) *
              (A ^ 2 * Complex.exp (Complex.I * (2 * qc : ℂ) * (x : ℂ)) +
                star A ^ 2 * Complex.exp (-Complex.I * (2 * qc : ℂ) * (x : ℂ))))
        = (Complex.I * Complex.I) * (qc : ℂ) ^ 2 *
            (γc * kernelFourierCos K qc * modeVectorRho₂ γc u₁bar K qc : ℂ) *
            (ρ₀ 0 * A₀ * (A * e1 x + star A * em1 x)) +
          2 * (Complex.I * Complex.I) * (qc : ℂ) ^ 2 *
            (γc * kernelFourierCos K qc * modeVectorRho₂ γc u₁bar K qc : ℂ) *
            (A ^ 2 * Complex.exp (Complex.I * (2 * qc : ℂ) * (x : ℂ)) +
              star A ^ 2 * Complex.exp (-Complex.I * (2 * qc : ℂ) * (x : ℂ))) := by ring
      _ = _ := by rw [hI2, hrho_id]; push_cast; ring
  have hq1 : deriv (qterm 1) x =
      -((qc : ℂ) ^ 2) * (γc * kernelFourierCos K qc : ℂ) *
          (ρ₀ 1 * A₀ * (A * e1 x + star A * em1 x)) +
        (2 * (qc : ℂ) ^ 2 / (u₁bar : ℂ)) *
          (A ^ 2 * Complex.exp (Complex.I * (2 * qc : ℂ) * (x : ℂ)) +
            star A ^ 2 * Complex.exp (-Complex.I * (2 * qc : ℂ) * (x : ℂ))) := by
    have hfun : qterm 1 = fun y ↦ ((γc * kernelFourierCos K qc : ℂ) * Complex.I * (qc : ℂ)) *
        (((ρ₀ 1 * A₀ * A) * e1 y + (-(ρ₀ 1 * A₀ * star A)) * em1 y) +
          (((modeVectorRho₂ γc u₁bar K qc : ℂ) * A ^ 2) *
              Complex.exp (Complex.I * (2 * qc : ℂ) * (y : ℂ)) +
            (-((modeVectorRho₂ γc u₁bar K qc : ℂ) * star A ^ 2)) *
              Complex.exp (-Complex.I * (2 * qc : ℂ) * (y : ℂ)))) := by
      ext y; change (γc : ℂ) * w₁ 1 y * kw₁x 0 y = _; rw [hkw 0 y]
      simp only [w₁, ρ, modeVectorRho_0, modeVectorRho_1, Complex.ofReal_one, mul_one]
      calc (γc : ℂ) * (ρ₀ 1 * A₀ + (modeVectorRho₂ γc u₁bar K qc : ℂ) *
              (A * e1 y + star A * em1 y)) *
            (Complex.I * (qc : ℂ) * (kernelFourierCos K qc : ℂ) * (A * e1 y - star A * em1 y))
          = ((γc * kernelFourierCos K qc : ℂ) * Complex.I * (qc : ℂ)) *
              (((ρ₀ 1 * A₀ * A) * e1 y + (-(ρ₀ 1 * A₀ * star A)) * em1 y) +
                ((modeVectorRho₂ γc u₁bar K qc : ℂ) * A ^ 2 * (e1 y * e1 y) -
                  (modeVectorRho₂ γc u₁bar K qc : ℂ) * star A ^ 2 * (em1 y * em1 y) +
                  (modeVectorRho₂ γc u₁bar K qc : ℂ) * A * star A *
                    (em1 y * e1 y - e1 y * em1 y))) := by ring
        _ = _ := by
              rw [(he y).2.1, (he y).2.2, mul_comm (em1 y) (e1 y), (he y).1, sub_self, mul_zero,
                add_zero]; ring
    rw [hfun, deriv_const_mul_field, hd_pair]
    have hI2 : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
    calc ((γc * kernelFourierCos K qc : ℂ) * Complex.I * (qc : ℂ)) *
          (Complex.I * (qc : ℂ) * (ρ₀ 1 * A₀ * A * e1 x + ρ₀ 1 * A₀ * star A * em1 x) +
            Complex.I * (2 * qc : ℂ) *
              ((modeVectorRho₂ γc u₁bar K qc : ℂ) * A ^ 2 *
                  Complex.exp (Complex.I * (2 * qc : ℂ) * (x : ℂ)) +
                (modeVectorRho₂ γc u₁bar K qc : ℂ) * star A ^ 2 *
                  Complex.exp (-Complex.I * (2 * qc : ℂ) * (x : ℂ))))
        = (Complex.I * Complex.I) * (qc : ℂ) ^ 2 * (γc * kernelFourierCos K qc : ℂ) *
            (ρ₀ 1 * A₀ * (A * e1 x + star A * em1 x)) +
          2 * (Complex.I * Complex.I) * (qc : ℂ) ^ 2 *
            (γc * kernelFourierCos K qc * modeVectorRho₂ γc u₁bar K qc : ℂ) *
            (A ^ 2 * Complex.exp (Complex.I * (2 * qc : ℂ) * (x : ℂ)) +
              star A ^ 2 * Complex.exp (-Complex.I * (2 * qc : ℂ) * (x : ℂ))) := by ring
      _ = _ := by rw [hI2, hrho_id]; push_cast; ring
  have hdzero : deriv (0 : ℝ → ℂ) x = 0 := by simp
  ext i; fin_cases i
  · rw [hlw0, hdzero, hq0, orderTwoRhs_def]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ρ]
    push_cast; ring
  · rw [hlw1, hdzero, hq1, orderTwoRhs_def]
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, ρ]
    push_cast; ring

/-- Real-valued adjoint kernel mode `a(x) = adjointVectorA * (e^{i q_c x} + e^{-i q_c x})`
(Equation `\eqref{eq:aest}`). -/
def orderTwoAdjoint (γc u₂bar qc x : ℝ) (K : ℝ → ℝ) : Fin 2 → ℂ :=
  (Complex.exp (Complex.I * (qc : ℂ) * (x : ℂ)) +
    Complex.exp (-Complex.I * (qc : ℂ) * (x : ℂ))) •
    fun i ↦ (adjointVectorA γc u₂bar K qc i : ℂ)

/-- Definitional unfolding of `orderTwoAdjoint`. -/
theorem orderTwoAdjoint_def (γc u₂bar qc x : ℝ) (K : ℝ → ℝ) :
    orderTwoAdjoint γc u₂bar qc x K =
      (Complex.exp (Complex.I * (qc : ℂ) * (x : ℂ)) +
        Complex.exp (-Complex.I * (qc : ℂ) * (x : ℂ))) •
        fun i ↦ (adjointVectorA γc u₂bar K qc i : ℂ) := rfl

/-- Sine partner `a_sin(x) = -i (e^{i q_c x} - e^{-i q_c x}) adjointVectorA`. -/
def orderTwoAdjointSin (γc u₂bar qc x : ℝ) (K : ℝ → ℝ) : Fin 2 → ℂ :=
  (-Complex.I * (Complex.exp (Complex.I * (qc : ℂ) * (x : ℂ)) -
    Complex.exp (-Complex.I * (qc : ℂ) * (x : ℂ)))) •
    fun i ↦ (adjointVectorA γc u₂bar K qc i : ℂ)

/-- Definitional unfolding of `orderTwoAdjointSin`. -/
theorem orderTwoAdjointSin_def (γc u₂bar qc x : ℝ) (K : ℝ → ℝ) :
    orderTwoAdjointSin γc u₂bar qc x K =
      (-Complex.I * (Complex.exp (Complex.I * (qc : ℂ) * (x : ℂ)) -
        Complex.exp (-Complex.I * (qc : ℂ) * (x : ℂ)))) •
        fun i ↦ (adjointVectorA γc u₂bar K qc i : ℂ) := rfl

/-- Single complex harmonic `a_+(x) = e^{i q_c x} adjointVectorA`. -/
def orderTwoAdjointMode (γc u₂bar qc x : ℝ) (K : ℝ → ℝ) : Fin 2 → ℂ :=
  Complex.exp (Complex.I * (qc : ℂ) * (x : ℂ)) •
    fun i ↦ (adjointVectorA γc u₂bar K qc i : ℂ)

/-- Definitional unfolding of `orderTwoAdjointMode`. -/
theorem orderTwoAdjointMode_def (γc u₂bar qc x : ℝ) (K : ℝ → ℝ) :
    orderTwoAdjointMode γc u₂bar qc x K =
      Complex.exp (Complex.I * (qc : ℂ) * (x : ℂ)) •
        fun i ↦ (adjointVectorA γc u₂bar K qc i : ℂ) := rfl

/-- Both `orderTwoAdjoint` (`a(x)`) and `orderTwoAdjointSin` belong to `Ker((∂ₓₓ ℒ^{γc})^T)`
(Equation `\eqref{eq:a}`). -/
theorem orderTwoAdjoint_in_ker {γc u₁bar u₂bar qc : ℝ} {K : ℝ → ℝ}
    (hK : IsSymmetricCompactKernel 1 K)
    (hc : γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K qc ^ 2 = 1) (x : ℝ) :
    let a : Fin 2 → ℝ → ℂ := fun i y ↦ orderTwoAdjoint γc u₂bar qc y K i
    let asin : Fin 2 → ℝ → ℂ := fun i y ↦ orderTwoAdjointSin γc u₂bar qc y K i
    (iteratedDeriv 2 (fun y ↦ a 0 y + (γc * u₂bar : ℂ) * periodicKernelConvC 1 K (a 1) y) x = 0 ∧
     iteratedDeriv 2 (fun y ↦ a 1 y + (γc * u₁bar : ℂ) * periodicKernelConvC 1 K (a 0) y) x = 0) ∧
    (iteratedDeriv 2
      (fun y ↦ asin 0 y + (γc * u₂bar : ℂ) * periodicKernelConvC 1 K (asin 1) y) x = 0 ∧
     iteratedDeriv 2
      (fun y ↦ asin 1 y + (γc * u₁bar : ℂ) * periodicKernelConvC 1 K (asin 0) y) x = 0) := by
  have hkerT := linearSymbolAt_transpose_mulVec_adjointVectorA hc
  have hk0 : (1 : ℂ) + (γc * u₂bar * kernelFourierCos K qc : ℂ) *
      (adjointVectorA₂ γc u₂bar K qc : ℂ) = 0 := by
    have hr := congr_fun hkerT 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      linearSymbolAt_00, linearSymbolAt_10, adjointVectorA_0, adjointVectorA_1, Pi.zero_apply,
      one_mul] at hr
    exact_mod_cast hr
  have hk1 : (γc * u₁bar * kernelFourierCos K qc : ℂ) +
      (adjointVectorA₂ γc u₂bar K qc : ℂ) = 0 := by
    have hr := congr_fun hkerT 1
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.transpose_apply,
      linearSymbolAt_01, linearSymbolAt_11, adjointVectorA_0, adjointVectorA_1, Pi.zero_apply,
      mul_one, one_mul] at hr
    exact_mod_cast hr
  have hkill : ∀ (z₁ z₂ : ℂ),
      let f : Fin 2 → ℝ → ℂ := fun i y ↦
        (z₁ * Complex.exp (Complex.I * (qc : ℂ) * (y : ℂ)) +
          z₂ * Complex.exp (-Complex.I * (qc : ℂ) * (y : ℂ))) *
          (adjointVectorA γc u₂bar K qc i : ℂ)
      iteratedDeriv 2 (fun y ↦ f 0 y + (γc * u₂bar : ℂ) * periodicKernelConvC 1 K (f 1) y) x = 0 ∧
      iteratedDeriv 2 (fun y ↦ f 1 y + (γc * u₁bar : ℂ) * periodicKernelConvC 1 K (f 0) y) x =
        0 := by
    intro z₁ z₂ f
    have hconv : ∀ i y, periodicKernelConvC 1 K (f i) y = (kernelFourierCos K qc : ℂ) * f i y :=
      fun i y ↦ by
        rw [show f i = fun z : ℝ ↦ (z₁ * (adjointVectorA γc u₂bar K qc i : ℂ)) *
            Complex.exp (Complex.I * (qc : ℂ) * (z : ℂ)) +
            (z₂ * (adjointVectorA γc u₂bar K qc i : ℂ)) *
            Complex.exp (-Complex.I * (qc : ℂ) * (z : ℂ)) from
            funext fun z ↦ by simp only [f]; ring,
          periodicKernelConvC_conj_pair hK]
    have hf0 : (fun y ↦ f 0 y + (γc * u₂bar : ℂ) * periodicKernelConvC 1 K (f 1) y) = 0 :=
      funext fun y ↦ by
        rw [hconv 1 y]; simp only [f, adjointVectorA_0, adjointVectorA_1, Complex.ofReal_one,
          mul_one, Pi.zero_apply]
        linear_combination (z₁ * Complex.exp (Complex.I * (qc : ℂ) * (y : ℂ)) +
          z₂ * Complex.exp (-Complex.I * (qc : ℂ) * (y : ℂ))) * hk0
    have hf1 : (fun y ↦ f 1 y + (γc * u₁bar : ℂ) * periodicKernelConvC 1 K (f 0) y) = 0 :=
      funext fun y ↦ by
        rw [hconv 0 y]; simp only [f, adjointVectorA_0, adjointVectorA_1, Complex.ofReal_one,
          mul_one, Pi.zero_apply]
        linear_combination (z₁ * Complex.exp (Complex.I * (qc : ℂ) * (y : ℂ)) +
          z₂ * Complex.exp (-Complex.I * (qc : ℂ) * (y : ℂ))) * hk1
    rw [hf0, hf1, iteratedDeriv_const_zero]; exact ⟨rfl, rfl⟩
  exact ⟨by simpa [orderTwoAdjoint_def] using hkill 1 1,
    by simpa [orderTwoAdjointSin_def, sub_eq_add_neg, mul_add, neg_mul] using
      hkill (-Complex.I) Complex.I⟩

/-- Every spatially constant vector `c : Fin 2 → ℂ` lies in `Ker((∂ₓₓ ℒ^{γc})^T)`. -/
theorem orderTwoRhs_const_in_ker (γc u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (c : Fin 2 → ℂ) (x : ℝ) :
    iteratedDeriv 2 (fun y ↦ c 0 + (γc * u₂bar : ℂ) *
        periodicKernelConvC 1 K (fun _ ↦ c 1) y) x = 0 ∧
    iteratedDeriv 2 (fun y ↦ c 1 + (γc * u₁bar : ℂ) *
        periodicKernelConvC 1 K (fun _ ↦ c 0) y) x = 0 := by
  simp [iteratedDeriv_const]

/-- Fredholm inner product of `orderTwoRhs` with a constant vector `c`. -/
theorem orderTwoRhs_inner_const_eq {L : ℝ} (hL : L ≠ 0) {k : ℤ} (hk : k ≠ 0)
    (γc u₁bar : ℝ) (K : ℝ → ℝ) (ρ₀ c : Fin 2 → ℂ) (A A₀ dT₁A dT₁A₀ : ℂ) :
    let qc : ℝ := 2 * Real.pi * (k : ℝ) / L
    l2InnerProdC L (orderTwoRhs γc u₁bar K qc ρ₀ A A₀ dT₁A dT₁A₀) (fun _ ↦ c) =
      (L : ℂ) * dT₁A₀ * (∑ i : Fin 2, ρ₀ i * star (c i)) := by
  intro qc
  let t2 : ℝ → Fin 2 → ℂ := fun x : ℝ ↦
    (A ^ 2 * Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ)) +
      star A ^ 2 * Complex.exp (-Complex.I * ((2 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ))) •
      ((-(2 / u₁bar) * qc ^ 2 : ℂ) • ![(1 : ℂ), 1])
  let t1a : ℝ → Fin 2 → ℂ := fun x : ℝ ↦
    (A * Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ)) +
      star A * Complex.exp (-Complex.I * ((1 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ))) •
      (((qc ^ 2 * γc * kernelFourierCos K qc : ℂ) * A₀) •
        ![ρ₀ 0 * (modeVectorRho₂ γc u₁bar K qc : ℂ), ρ₀ 1])
  let t0 : ℝ → Fin 2 → ℂ := fun _ ↦ dT₁A₀ • ρ₀
  let t1b : ℝ → Fin 2 → ℂ := fun x : ℝ ↦
    (dT₁A * Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ)) +
      star dT₁A * Complex.exp (-Complex.I * ((1 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ))) •
      (fun i ↦ (modeVectorRho γc u₁bar K qc i : ℂ))
  have hsplit : orderTwoRhs γc u₁bar K qc ρ₀ A A₀ dT₁A dT₁A₀ = ((t2 + t1a) + t0) + t1b := by
    ext x i; simp only [orderTwoRhs_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, t2, t1a, t0,
      t1b, Int.cast_ofNat, Int.cast_one, mul_one, mul_assoc]; ring
  rw [hsplit,
    l2InnerProdC_add_left L
      (((continuous_conjPair_smul _ _ _ _ _).add (continuous_conjPair_smul _ _ _ _ _)).add
        continuous_const)
      (continuous_conjPair_smul _ _ _ _ _) continuous_const,
    l2InnerProdC_add_left L
      ((continuous_conjPair_smul _ _ _ _ _).add (continuous_conjPair_smul _ _ _ _ _))
      continuous_const continuous_const,
    l2InnerProdC_add_left L (continuous_conjPair_smul _ _ _ _ _)
      (continuous_conjPair_smul _ _ _ _ _) continuous_const]
  have hint_zero : ∀ (m : ℤ) (_ : 0 < m) (z₁ z₂ : ℂ) (v : Fin 2 → ℂ),
      l2InnerProdC L (fun x : ℝ ↦ (z₁ * Complex.exp (Complex.I * (m : ℂ) * (qc : ℂ) * (x : ℂ)) +
        z₂ * Complex.exp (-Complex.I * (m : ℂ) * (qc : ℂ) * (x : ℂ))) • v)
        (fun _ ↦ c) = 0 := by
    intro m hm z₁ z₂ v
    rw [l2InnerProdC_mode_mul_const]
    have h0 := integral_conj_pair_exp hL hk m 0 z₁ z₂
    have hm0 : (m ≠ 0) ∧ (-m ≠ 0) := ⟨by omega, by omega⟩
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      hm0.1, hm0.2, ↓reduceIte, add_zero] at h0
    rw [h0, zero_mul]
  have hi2 : l2InnerProdC L t2 (fun _ ↦ c) = 0 := hint_zero 2 (by norm_num) _ _ _
  have hi1a : l2InnerProdC L t1a (fun _ ↦ c) = 0 := hint_zero 1 one_pos _ _ _
  have hi1b : l2InnerProdC L t1b (fun _ ↦ c) = 0 := hint_zero 1 one_pos _ _ _
  have hi0 :
      l2InnerProdC L t0 (fun _ ↦ c) = (L : ℂ) * dT₁A₀ * (∑ i : Fin 2, ρ₀ i * star (c i)) := by
    rw [show t0 = fun _ ↦ (1 : ℂ) • (dT₁A₀ • ρ₀) from funext fun _ ↦ by simp [t0],
      l2InnerProdC_mode_mul_const _ _ c, intervalIntegral.integral_const, Complex.real_smul,
      mul_one,
      show ((L / 2 - -L / 2 : ℝ) : ℂ) = (L : ℂ) from
        by exact_mod_cast (by ring : L / 2 - -L / 2 = L),
      Finset.mul_sum]
    simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ ↦ by ring
  rw [hi2, hi1a, hi1b, hi0]; ring

/-- Fredholm orthogonality of `orderTwoRhs` (`F`) against every constant kernel vector
`c ∈ Ker((∂ₓₓ ℒ^{γc})^T)` forces `dT₁A₀ • ρ₀ = 0` (`\eqref{eq:aest}`). -/
theorem orderTwoRhs_fredholm_forces_const_zero {L : ℝ} (hL : L ≠ 0) {k : ℤ} (hk : k ≠ 0)
    (γc u₁bar : ℝ) (K : ℝ → ℝ) (ρ₀ : Fin 2 → ℂ) (A A₀ dT₁A dT₁A₀ : ℂ) :
    let qc : ℝ := 2 * Real.pi * (k : ℝ) / L
    (∀ c : Fin 2 → ℂ,
      l2InnerProdC L (orderTwoRhs γc u₁bar K qc ρ₀ A A₀ dT₁A dT₁A₀) (fun _ ↦ c) = 0) ↔
      dT₁A₀ • ρ₀ = 0 := by
  intro qc
  refine ⟨fun h ↦ ?_, fun h c ↦ ?_⟩
  · have hc := h (dT₁A₀ • ρ₀)
    rw [orderTwoRhs_inner_const_eq hL hk, mul_assoc] at hc
    have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
    have hsum : dT₁A₀ * (∑ i : Fin 2, ρ₀ i * star ((dT₁A₀ • ρ₀) i)) = 0 :=
      (mul_eq_zero.mp hc).resolve_left hLc
    have hnorm : ((Complex.normSq (dT₁A₀ * ρ₀ 0) +
        Complex.normSq (dT₁A₀ * ρ₀ 1) : ℝ) : ℂ) = 0 := by
      calc ((Complex.normSq (dT₁A₀ * ρ₀ 0) + Complex.normSq (dT₁A₀ * ρ₀ 1) : ℝ) : ℂ)
          = (dT₁A₀ * ρ₀ 0) * star (dT₁A₀ * ρ₀ 0) +
              (dT₁A₀ * ρ₀ 1) * star (dT₁A₀ * ρ₀ 1) := by
            push_cast; simp only [Complex.star_def, Complex.mul_conj]
        _ = dT₁A₀ * (∑ i : Fin 2, ρ₀ i * star ((dT₁A₀ • ρ₀) i)) := by
            simp only [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, star_mul']; ring
        _ = 0 := hsum
    have hR : Complex.normSq (dT₁A₀ * ρ₀ 0) + Complex.normSq (dT₁A₀ * ρ₀ 1) = 0 :=
      Complex.ofReal_eq_zero.mp hnorm
    have h0 : dT₁A₀ * ρ₀ 0 = 0 := Complex.normSq_eq_zero.mp (by
      linarith [Complex.normSq_nonneg (dT₁A₀ * ρ₀ 0), Complex.normSq_nonneg (dT₁A₀ * ρ₀ 1)])
    have h1 : dT₁A₀ * ρ₀ 1 = 0 := Complex.normSq_eq_zero.mp (by
      linarith [Complex.normSq_nonneg (dT₁A₀ * ρ₀ 0), Complex.normSq_nonneg (dT₁A₀ * ρ₀ 1)])
    ext i; fin_cases i
    · exact h0
    · exact h1
  · rw [orderTwoRhs_inner_const_eq hL hk]
    have h0 : dT₁A₀ * ρ₀ 0 = 0 := congr_fun h 0
    have h1 : dT₁A₀ * ρ₀ 1 = 0 := congr_fun h 1
    simp only [Fin.sum_univ_two]
    calc (L : ℂ) * dT₁A₀ * (ρ₀ 0 * star (c 0) + ρ₀ 1 * star (c 1))
        = (L : ℂ) * ((dT₁A₀ * ρ₀ 0) * star (c 0) + (dT₁A₀ * ρ₀ 1) * star (c 1)) := by ring
      _ = 0 := by rw [h0, h1]; ring

/-- Fredholm orthogonality of `orderTwoRhs` (`F`) against `a(x)` (`orderTwoAdjoint`) and
`a_sin(x)` (`orderTwoAdjointSin`) when `ρ₀ = 0` forces `∂_{T₁} A = 0` (`\eqref{eq:aest}`). -/
theorem orderTwoRhs_fredholm_forces_dT₁A_zero {L : ℝ} (hL : L ≠ 0) {k : ℤ} (hk : k ≠ 0)
    {γc u₁bar u₂bar : ℝ} {K : ℝ → ℝ}
    (hc : γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K (2 * Real.pi * (k : ℝ) / L) ^ 2 = 1)
    (A A₀ dT₁A dT₁A₀ : ℂ) :
    let qc : ℝ := 2 * Real.pi * (k : ℝ) / L
    (l2InnerProdC L (orderTwoRhs γc u₁bar K qc 0 A A₀ dT₁A dT₁A₀)
        (fun x ↦ orderTwoAdjoint γc u₂bar qc x K) = 0 ↔ dT₁A.re = 0) ∧
    ((l2InnerProdC L (orderTwoRhs γc u₁bar K qc 0 A A₀ dT₁A dT₁A₀)
        (fun x ↦ orderTwoAdjoint γc u₂bar qc x K) = 0 ∧
      l2InnerProdC L (orderTwoRhs γc u₁bar K qc 0 A A₀ dT₁A dT₁A₀)
        (fun x ↦ orderTwoAdjointSin γc u₂bar qc x K) = 0) ↔ dT₁A = 0) := by
  intro qc
  let aC : Fin 2 → ℂ := fun i ↦ (adjointVectorA γc u₂bar K qc i : ℂ)
  let ρC : Fin 2 → ℂ := fun i ↦ (modeVectorRho γc u₁bar K qc i : ℂ)
  have hdot : ∑ i : Fin 2, ρC i * star (aC i) = 2 :=
    sum_modeVectorRho_mul_star_adjointVectorA_eq_two hc
  have hsplit : orderTwoRhs γc u₁bar K qc 0 A A₀ dT₁A dT₁A₀ =
      (fun x : ℝ ↦ (A ^ 2 * Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ)) +
          star A ^ 2 * Complex.exp (-Complex.I * ((2 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ))) •
          ((-(2 / u₁bar) * qc ^ 2 : ℂ) • ![(1 : ℂ), 1])) +
      (fun x : ℝ ↦ (dT₁A * Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ)) +
          star dT₁A * Complex.exp (-Complex.I * ((1 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ))) • ρC) := by
    have h0 : ∀ x : ℝ, (orderTwoRhs γc u₁bar K qc 0 A A₀ dT₁A dT₁A₀ x) 0 =
        ((A ^ 2 * Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ)) +
          star A ^ 2 * Complex.exp (-Complex.I * ((2 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ))) •
          ((-(2 / u₁bar) * qc ^ 2 : ℂ) • ![(1 : ℂ), 1])) 0 +
        ((dT₁A * Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ)) +
          star dT₁A * Complex.exp (-Complex.I * ((1 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ))) • ρC) 0 := by
      intro x
      simp only [orderTwoRhs_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        zero_mul, Matrix.cons_val_zero, ρC, Int.cast_ofNat, Int.cast_one, mul_one, mul_assoc]
      ring
    have h1 : ∀ x : ℝ, (orderTwoRhs γc u₁bar K qc 0 A A₀ dT₁A dT₁A₀ x) 1 =
        ((A ^ 2 * Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ)) +
          star A ^ 2 * Complex.exp (-Complex.I * ((2 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ))) •
          ((-(2 / u₁bar) * qc ^ 2 : ℂ) • ![(1 : ℂ), 1])) 1 +
        ((dT₁A * Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ)) +
          star dT₁A * Complex.exp (-Complex.I * ((1 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ))) • ρC) 1 := by
      intro x
      simp only [orderTwoRhs_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        zero_mul, Matrix.cons_val_one, Matrix.cons_val_zero, ρC, Int.cast_ofNat, Int.cast_one,
        mul_one, mul_assoc]
      ring
    ext x i; fin_cases i
    · exact h0 x
    · exact h1 x
  have hca : Continuous (fun x ↦ orderTwoAdjoint γc u₂bar qc x K) :=
    ((continuous_cexp_mode _).add (continuous_cexp_mode _)).smul continuous_const
  have hcsin : Continuous (fun x ↦ orderTwoAdjointSin γc u₂bar qc x K) :=
    (continuous_const.mul ((continuous_cexp_mode _).sub (continuous_cexp_mode _))).smul
      continuous_const
  have hcos_eq : l2InnerProdC L (orderTwoRhs γc u₁bar K qc 0 A A₀ dT₁A dT₁A₀)
      (fun x ↦ orderTwoAdjoint γc u₂bar qc x K) = 4 * (L : ℂ) * (dT₁A.re : ℂ) := by
    have hct2 : Continuous (fun x : ℝ ↦
        (A ^ 2 * Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ)) +
          star A ^ 2 * Complex.exp (-Complex.I * ((2 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ))) •
          ((-(2 / u₁bar) * qc ^ 2 : ℂ) • ![(1 : ℂ), 1])) :=
      ((continuous_const.mul (continuous_cexp_mode _)).add
        (continuous_const.mul (continuous_cexp_mode _))).smul continuous_const
    have hct1 : Continuous (fun x : ℝ ↦
        (dT₁A * Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ)) +
          star dT₁A * Complex.exp (-Complex.I * ((1 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ))) • ρC) :=
      ((continuous_const.mul (continuous_cexp_mode _)).add
        (continuous_const.mul (continuous_cexp_mode _))).smul continuous_const
    have hcos_a : (fun x : ℝ ↦ orderTwoAdjoint γc u₂bar qc x K) = fun x : ℝ ↦
        ((1 : ℂ) * Complex.exp (Complex.I * (qc : ℂ) * (x : ℂ)) +
          (1 : ℂ) * Complex.exp (-Complex.I * (qc : ℂ) * (x : ℂ))) • aC :=
      funext fun x ↦ by simp [orderTwoAdjoint_def, aC]
    rw [hsplit, l2InnerProdC_add_left L hct2 hct1 hca, hcos_a,
      l2InnerProdC_conj_pair_adjoint_pair hL hk 2 (by norm_num),
      l2InnerProdC_conj_pair_adjoint_pair hL hk 1 zero_le_one, hdot]
    simp only [show (2 : ℤ) ≠ 1 by decide, ↓reduceIte, zero_add, star_one, mul_one]
    have hre : dT₁A + star dT₁A = 2 * (dT₁A.re : ℂ) := by
      apply Complex.ext
      · simp; ring
      · simp
    rw [hre]; ring
  have hsin_eq : l2InnerProdC L (orderTwoRhs γc u₁bar K qc 0 A A₀ dT₁A dT₁A₀)
      (fun x ↦ orderTwoAdjointSin γc u₂bar qc x K) = -4 * (L : ℂ) * (dT₁A.im : ℂ) := by
    have hct2 : Continuous (fun x : ℝ ↦
        (A ^ 2 * Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ)) +
          star A ^ 2 * Complex.exp (-Complex.I * ((2 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ))) •
          ((-(2 / u₁bar) * qc ^ 2 : ℂ) • ![(1 : ℂ), 1])) :=
      ((continuous_const.mul (continuous_cexp_mode _)).add
        (continuous_const.mul (continuous_cexp_mode _))).smul continuous_const
    have hct1 : Continuous (fun x : ℝ ↦
        (dT₁A * Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ)) +
          star dT₁A * Complex.exp (-Complex.I * ((1 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ))) • ρC) :=
      ((continuous_const.mul (continuous_cexp_mode _)).add
        (continuous_const.mul (continuous_cexp_mode _))).smul continuous_const
    have hsin_a : (fun x : ℝ ↦ orderTwoAdjointSin γc u₂bar qc x K) = fun x : ℝ ↦
        ((-Complex.I) * Complex.exp (Complex.I * (qc : ℂ) * (x : ℂ)) +
          Complex.I * Complex.exp (-Complex.I * (qc : ℂ) * (x : ℂ))) • aC :=
      funext fun x ↦ by simp [orderTwoAdjointSin_def, aC, sub_eq_add_neg, mul_add]
    rw [hsplit, l2InnerProdC_add_left L hct2 hct1 hcsin, hsin_a,
      l2InnerProdC_conj_pair_adjoint_pair hL hk 2 (by norm_num),
      l2InnerProdC_conj_pair_adjoint_pair hL hk 1 zero_le_one, hdot]
    simp only [show (2 : ℤ) ≠ 1 by decide, ↓reduceIte, zero_add]
    have hstI : star (-Complex.I) = Complex.I ∧ star (Complex.I) = -Complex.I := by
      change -(starRingEnd ℂ Complex.I) = _ ∧ starRingEnd ℂ Complex.I = _
      simp [Complex.conj_I]
    have him : dT₁A * Complex.I + star dT₁A * -Complex.I = -2 * (dT₁A.im : ℂ) := by
      apply Complex.ext
      · simp; ring
      · simp
    rw [hstI.1, hstI.2, him]; ring
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  have h1 : l2InnerProdC L (orderTwoRhs γc u₁bar K qc 0 A A₀ dT₁A dT₁A₀)
      (fun x ↦ orderTwoAdjoint γc u₂bar qc x K) = 0 ↔ dT₁A.re = 0 := by rw [hcos_eq]; simp [hLc]
  have h2 : l2InnerProdC L (orderTwoRhs γc u₁bar K qc 0 A A₀ dT₁A dT₁A₀)
      (fun x ↦ orderTwoAdjointSin γc u₂bar qc x K) = 0 ↔ dT₁A.im = 0 := by rw [hsin_eq]; simp [hLc]
  exact ⟨h1, by rw [h1, h2, Complex.ext_iff]; rfl⟩

/-- Combined order-`ε²` Fredholm conclusion when `dT₁A₀ ≠ 0`: orthogonality against constants,
`orderTwoAdjoint`, and `orderTwoAdjointSin` forces `ρ₀ = 0` and `∂_{T₁} A = 0`. -/
theorem orderTwoRhs_fredholm_forces_zero {L : ℝ} (hL : L ≠ 0) {k : ℤ} (hk : k ≠ 0)
    {γc u₁bar u₂bar : ℝ} {K : ℝ → ℝ}
    (hc : γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K (2 * Real.pi * (k : ℝ) / L) ^ 2 = 1)
    {ρ₀ : Fin 2 → ℂ} {A A₀ dT₁A dT₁A₀ : ℂ} (hdT₁A₀ : dT₁A₀ ≠ 0)
    (hconst : ∀ c : Fin 2 → ℂ,
      l2InnerProdC L (orderTwoRhs γc u₁bar K (2 * Real.pi * (k : ℝ) / L) ρ₀ A A₀ dT₁A dT₁A₀)
        (fun _ ↦ c) = 0)
    (hcos : l2InnerProdC L
      (orderTwoRhs γc u₁bar K (2 * Real.pi * (k : ℝ) / L) ρ₀ A A₀ dT₁A dT₁A₀)
      (fun x ↦ orderTwoAdjoint γc u₂bar (2 * Real.pi * (k : ℝ) / L) x K) = 0)
    (hsin : l2InnerProdC L
      (orderTwoRhs γc u₁bar K (2 * Real.pi * (k : ℝ) / L) ρ₀ A A₀ dT₁A dT₁A₀)
      (fun x ↦ orderTwoAdjointSin γc u₂bar (2 * Real.pi * (k : ℝ) / L) x K) = 0) :
    ρ₀ = 0 ∧ dT₁A = 0 := by
  have hsmul := (orderTwoRhs_fredholm_forces_const_zero hL hk γc u₁bar K ρ₀ A A₀ dT₁A dT₁A₀).mp
    hconst
  have hρ₀ : ρ₀ = 0 := (smul_eq_zero.mp hsmul).resolve_left hdT₁A₀
  subst hρ₀
  exact ⟨rfl, (orderTwoRhs_fredholm_forces_dT₁A_zero hL hk hc A A₀ dT₁A dT₁A₀).2.mp ⟨hcos, hsin⟩⟩

private theorem orderTwoRhs_v1_dot_adjointVectorA {γc u₁bar u₂bar qc : ℝ} {K : ℝ → ℝ}
    (hc : γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K qc ^ 2 = 1)
    (ρ₀ : Fin 2 → ℂ) (A₀ : ℂ) :
    let aC : Fin 2 → ℂ := fun i ↦ (adjointVectorA γc u₂bar K qc i : ℂ)
    let v₁ : Fin 2 → ℂ := ((qc ^ 2 * γc * kernelFourierCos K qc : ℂ) * A₀) •
      ![ρ₀ 0 * (modeVectorRho₂ γc u₁bar K qc : ℂ), ρ₀ 1]
    (∑ i : Fin 2, v₁ i * star (aC i)) =
      -((qc ^ 2 : ℂ) * A₀ * (ρ₀ 0 / (u₁bar : ℂ) + ρ₀ 1 / (u₂bar : ℂ))) := by
  intro aC v₁
  obtain ⟨hγc, hu₁, hu₂, hKqc⟩ := critical_ne_zero hc
  have hu₁C : (u₁bar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu₁
  have hu₂C : (u₂bar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu₂
  have hγC : (γc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hγc
  have hKC : (kernelFourierCos K qc : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hKqc
  have h1 : (γc * kernelFourierCos K qc : ℂ) * (modeVectorRho₂ γc u₁bar K qc : ℂ) =
      -(1 / (u₁bar : ℂ)) := by
    rw [modeVectorRho₂_def]
    push_cast
    field_simp [hu₁C, hγC, hKC]
  have h2 : (γc * kernelFourierCos K qc : ℂ) * (adjointVectorA₂ γc u₂bar K qc : ℂ) =
      -(1 / (u₂bar : ℂ)) := by
    rw [adjointVectorA₂_def]
    push_cast
    field_simp [hu₂C, hγC, hKC]
  simp only [Fin.sum_univ_two, v₁, aC, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, adjointVectorA_0, adjointVectorA_1, Complex.ofReal_one,
    Complex.star_def, Complex.conj_ofReal, mul_one]
  calc ((qc ^ 2 * γc * kernelFourierCos K qc : ℂ) * A₀ *
          (ρ₀ 0 * (modeVectorRho₂ γc u₁bar K qc : ℂ))) +
        ((qc ^ 2 * γc * kernelFourierCos K qc : ℂ) * A₀ * ρ₀ 1) *
          (adjointVectorA₂ γc u₂bar K qc : ℂ)
      = (qc ^ 2 : ℂ) * A₀ *
          (ρ₀ 0 * ((γc * kernelFourierCos K qc : ℂ) *
              (modeVectorRho₂ γc u₁bar K qc : ℂ)) +
            ρ₀ 1 * ((γc * kernelFourierCos K qc : ℂ) *
              (adjointVectorA₂ γc u₂bar K qc : ℂ))) := by
        ring
    _ = (qc ^ 2 : ℂ) * A₀ * (ρ₀ 0 * -(1 / (u₁bar : ℂ)) + ρ₀ 1 * -(1 / (u₂bar : ℂ))) := by
        rw [h1, h2]
    _ = -((qc ^ 2 : ℂ) * A₀ * (ρ₀ 0 / (u₁bar : ℂ) + ρ₀ 1 / (u₂bar : ℂ))) := by ring

/-- Exact `L²` inner product of `orderTwoRhs` (`F`) against `orderTwoAdjointMode` (`a_+(x)`)
for an arbitrary zero-mode vector `ρ₀ : Fin 2 → ℂ` (`\eqref{eq:F}`, `\eqref{eq:aest}`). -/
theorem orderTwoRhs_inner_adjointMode_eq {L : ℝ} (hL : L ≠ 0) {k : ℤ} (hk : k ≠ 0)
    {γc u₁bar u₂bar : ℝ} {K : ℝ → ℝ}
    (hc : γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K (2 * Real.pi * (k : ℝ) / L) ^ 2 = 1)
    (ρ₀ : Fin 2 → ℂ) (A A₀ dT₁A dT₁A₀ : ℂ) :
    let qc : ℝ := 2 * Real.pi * (k : ℝ) / L
    l2InnerProdC L (orderTwoRhs γc u₁bar K qc ρ₀ A A₀ dT₁A dT₁A₀)
        (fun x ↦ orderTwoAdjointMode γc u₂bar qc x K) =
      (L : ℂ) * (2 * dT₁A - (qc ^ 2 : ℂ) * A₀ * A * (ρ₀ 0 / (u₁bar : ℂ) + ρ₀ 1 / (u₂bar : ℂ))) := by
  intro qc
  let aC : Fin 2 → ℂ := fun i ↦ (adjointVectorA γc u₂bar K qc i : ℂ)
  let ρC : Fin 2 → ℂ := fun i ↦ (modeVectorRho γc u₁bar K qc i : ℂ)
  let v₁ : Fin 2 → ℂ := ((qc ^ 2 * γc * kernelFourierCos K qc : ℂ) * A₀) •
    ![ρ₀ 0 * (modeVectorRho₂ γc u₁bar K qc : ℂ), ρ₀ 1]
  have hdot : ∑ i : Fin 2, ρC i * star (aC i) = 2 :=
    sum_modeVectorRho_mul_star_adjointVectorA_eq_two hc
  have hv1 : (∑ i : Fin 2, v₁ i * star (aC i)) =
      -((qc ^ 2 : ℂ) * A₀ * (ρ₀ 0 / (u₁bar : ℂ) + ρ₀ 1 / (u₂bar : ℂ))) :=
    orderTwoRhs_v1_dot_adjointVectorA hc ρ₀ A₀
  let t2 : ℝ → Fin 2 → ℂ := fun x ↦
    (A ^ 2 * Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ)) +
      star A ^ 2 * Complex.exp (-Complex.I * ((2 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ))) •
      ((-(2 / u₁bar) * qc ^ 2 : ℂ) • ![(1 : ℂ), 1])
  let t1a : ℝ → Fin 2 → ℂ := fun x ↦
    (A * Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ)) +
      star A * Complex.exp (-Complex.I * ((1 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ))) • v₁
  let t0 : ℝ → Fin 2 → ℂ := fun x ↦
    ((1 : ℂ) * Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ)) +
      (0 : ℂ) * Complex.exp (-Complex.I * ((0 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ))) •
      (dT₁A₀ • ρ₀)
  let t1b : ℝ → Fin 2 → ℂ := fun x ↦
    (dT₁A * Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ)) +
      star dT₁A * Complex.exp (-Complex.I * ((1 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ))) • ρC
  have hsplit : orderTwoRhs γc u₁bar K qc ρ₀ A A₀ dT₁A dT₁A₀ = ((t2 + t1a) + t0) + t1b := by
    ext x i
    simp only [orderTwoRhs_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, t2, t1a, t0, t1b,
      v₁, ρC, Int.cast_ofNat, Int.cast_one, Int.cast_zero, zero_mul, mul_zero,
      Complex.exp_zero, mul_one, add_zero, one_mul, mul_assoc]
    ring
  have hcmode : Continuous (fun x ↦ orderTwoAdjointMode γc u₂bar qc x K) :=
    (continuous_cexp_mode _).smul continuous_const
  have hadj : (fun x : ℝ ↦ orderTwoAdjointMode γc u₂bar qc x K) =
      fun x : ℝ ↦ Complex.exp (Complex.I * (qc : ℂ) * (x : ℂ)) • aC :=
    funext fun _ ↦ rfl
  rw [hsplit,
    l2InnerProdC_add_left L
      (((continuous_conjPair_smul _ _ _ _ _).add (continuous_conjPair_smul _ _ _ _ _)).add
        (continuous_conjPair_smul _ _ _ _ _))
      (continuous_conjPair_smul _ _ _ _ _) hcmode,
    l2InnerProdC_add_left L
      ((continuous_conjPair_smul _ _ _ _ _).add (continuous_conjPair_smul _ _ _ _ _))
      (continuous_conjPair_smul _ _ _ _ _) hcmode,
    l2InnerProdC_add_left L (continuous_conjPair_smul _ _ _ _ _)
      (continuous_conjPair_smul _ _ _ _ _) hcmode, hadj,
    l2InnerProdC_conj_pair_adjointMode hL hk 2 (by norm_num),
    l2InnerProdC_conj_pair_adjointMode hL hk 1 zero_le_one,
    l2InnerProdC_conj_pair_adjointMode hL hk 0 le_rfl,
    l2InnerProdC_conj_pair_adjointMode hL hk 1 zero_le_one]
  simp only [show (2 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 1 by decide, ↓reduceIte,
    zero_add, add_zero, hdot, hv1]
  ring

/-- General order-`ε²` Fredholm solvability against `orderTwoAdjointMode` (`a_+(x)`) for an
arbitrary zero-mode vector `ρ₀ : Fin 2 → ℂ` (`\eqref{eq:aest}`). -/
theorem orderTwoRhs_fredholm_adjointMode_iff {L : ℝ} (hL : L ≠ 0) {k : ℤ} (hk : k ≠ 0)
    {γc u₁bar u₂bar : ℝ} {K : ℝ → ℝ}
    (hc : γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K (2 * Real.pi * (k : ℝ) / L) ^ 2 = 1)
    (ρ₀ : Fin 2 → ℂ) (A A₀ dT₁A dT₁A₀ : ℂ) :
    let qc : ℝ := 2 * Real.pi * (k : ℝ) / L
    l2InnerProdC L (orderTwoRhs γc u₁bar K qc ρ₀ A A₀ dT₁A dT₁A₀)
        (fun x ↦ orderTwoAdjointMode γc u₂bar qc x K) = 0 ↔
      dT₁A = (1 / 2 : ℂ) * (qc ^ 2 : ℂ) * A₀ * A * (ρ₀ 0 / (u₁bar : ℂ) + ρ₀ 1 / (u₂bar : ℂ)) := by
  intro qc
  rw [orderTwoRhs_inner_adjointMode_eq hL hk hc ρ₀ A A₀ dT₁A dT₁A₀]
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  rw [mul_eq_zero_iff_left hLc, sub_eq_zero]
  constructor
  · intro h
    linear_combination (1 / 2 : ℂ) * h
  · intro h
    linear_combination 2 * h

/-- General order-`ε²` Fredholm solvability against `orderTwoAdjoint` (`a(x)`) and
`orderTwoAdjointSin` (`a_sin(x)`) for arbitrary real zero-mode vector `ρ₀ : Fin 2 → ℝ` and
real amplitude `A₀ : ℝ` (`\eqref{eq:aest}`). -/
theorem orderTwoRhs_fredholm_adjoint_pair_iff {L : ℝ} (hL : L ≠ 0) {k : ℤ} (hk : k ≠ 0)
    {γc u₁bar u₂bar : ℝ} {K : ℝ → ℝ}
    (hc : γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K (2 * Real.pi * (k : ℝ) / L) ^ 2 = 1)
    (ρ₀ : Fin 2 → ℝ) (A₀ : ℝ) (A dT₁A dT₁A₀ : ℂ) :
    let qc : ℝ := 2 * Real.pi * (k : ℝ) / L
    let ρ₀C : Fin 2 → ℂ := fun i ↦ (ρ₀ i : ℂ)
    (l2InnerProdC L (orderTwoRhs γc u₁bar K qc ρ₀C A (A₀ : ℂ) dT₁A dT₁A₀)
        (fun x ↦ orderTwoAdjoint γc u₂bar qc x K) = 0 ∧
      l2InnerProdC L (orderTwoRhs γc u₁bar K qc ρ₀C A (A₀ : ℂ) dT₁A dT₁A₀)
        (fun x ↦ orderTwoAdjointSin γc u₂bar qc x K) = 0) ↔
      dT₁A = (1 / 2 : ℂ) * (qc ^ 2 : ℂ) * (A₀ : ℂ) * A *
        ((ρ₀ 0 : ℂ) / (u₁bar : ℂ) + (ρ₀ 1 : ℂ) / (u₂bar : ℂ)) := by
  intro qc ρ₀C
  let aC : Fin 2 → ℂ := fun i ↦ (adjointVectorA γc u₂bar K qc i : ℂ)
  let ρC : Fin 2 → ℂ := fun i ↦ (modeVectorRho γc u₁bar K qc i : ℂ)
  let v₁ : Fin 2 → ℂ := ((qc ^ 2 * γc * kernelFourierCos K qc : ℂ) * (A₀ : ℂ)) •
    ![ρ₀C 0 * (modeVectorRho₂ γc u₁bar K qc : ℂ), ρ₀C 1]
  have hdot : ∑ i : Fin 2, ρC i * star (aC i) = 2 :=
    sum_modeVectorRho_mul_star_adjointVectorA_eq_two hc
  have hv1 : (∑ i : Fin 2, v₁ i * star (aC i)) =
      -((qc ^ 2 : ℂ) * (A₀ : ℂ) * ((ρ₀ 0 : ℂ) / (u₁bar : ℂ) + (ρ₀ 1 : ℂ) / (u₂bar : ℂ))) :=
    orderTwoRhs_v1_dot_adjointVectorA hc ρ₀C (A₀ : ℂ)
  let t2 : ℝ → Fin 2 → ℂ := fun x ↦
    (A ^ 2 * Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ)) +
      star A ^ 2 * Complex.exp (-Complex.I * ((2 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ))) •
      ((-(2 / u₁bar) * qc ^ 2 : ℂ) • ![(1 : ℂ), 1])
  let t1a : ℝ → Fin 2 → ℂ := fun x ↦
    (A * Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ)) +
      star A * Complex.exp (-Complex.I * ((1 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ))) • v₁
  let t0 : ℝ → Fin 2 → ℂ := fun x ↦
    ((1 : ℂ) * Complex.exp (Complex.I * ((0 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ)) +
      (0 : ℂ) * Complex.exp (-Complex.I * ((0 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ))) •
      (dT₁A₀ • ρ₀C)
  let t1b : ℝ → Fin 2 → ℂ := fun x ↦
    (dT₁A * Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ)) +
      star dT₁A * Complex.exp (-Complex.I * ((1 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ))) • ρC
  have hsplit : orderTwoRhs γc u₁bar K qc ρ₀C A (A₀ : ℂ) dT₁A dT₁A₀ =
      ((t2 + t1a) + t0) + t1b := by
    ext x i
    simp only [orderTwoRhs_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul, t2, t1a, t0, t1b,
      v₁, ρC, Int.cast_ofNat, Int.cast_one, Int.cast_zero, zero_mul, mul_zero,
      Complex.exp_zero, mul_one, add_zero, one_mul, mul_assoc]
    ring
  have hca : Continuous (fun x ↦ orderTwoAdjoint γc u₂bar qc x K) :=
    ((continuous_cexp_mode _).add (continuous_cexp_mode _)).smul continuous_const
  have hcsin : Continuous (fun x ↦ orderTwoAdjointSin γc u₂bar qc x K) :=
    (continuous_const.mul ((continuous_cexp_mode _).sub (continuous_cexp_mode _))).smul
      continuous_const
  let Z : ℂ := 2 * dT₁A - (qc ^ 2 : ℂ) * (A₀ : ℂ) * A *
    ((ρ₀ 0 : ℂ) / (u₁bar : ℂ) + (ρ₀ 1 : ℂ) / (u₂bar : ℂ))
  have hZst : star Z = 2 * star dT₁A - (qc ^ 2 : ℂ) * (A₀ : ℂ) * star A *
      ((ρ₀ 0 : ℂ) / (u₁bar : ℂ) + (ρ₀ 1 : ℂ) / (u₂bar : ℂ)) := by
    simp only [Z, star_sub, star_mul', star_pow, Complex.star_def, Complex.conj_ofReal,
      map_add, map_div₀, map_ofNat]
  have hcos_eq : l2InnerProdC L (orderTwoRhs γc u₁bar K qc ρ₀C A (A₀ : ℂ) dT₁A dT₁A₀)
      (fun x ↦ orderTwoAdjoint γc u₂bar qc x K) = 2 * (L : ℂ) * (Z.re : ℂ) := by
    have hcos_a : (fun x : ℝ ↦ orderTwoAdjoint γc u₂bar qc x K) = fun x : ℝ ↦
        ((1 : ℂ) * Complex.exp (Complex.I * (qc : ℂ) * (x : ℂ)) +
          (1 : ℂ) * Complex.exp (-Complex.I * (qc : ℂ) * (x : ℂ))) • aC :=
      funext fun x ↦ by simp [orderTwoAdjoint_def, aC]
    rw [hsplit,
      l2InnerProdC_add_left L
        (((continuous_conjPair_smul _ _ _ _ _).add (continuous_conjPair_smul _ _ _ _ _)).add
          (continuous_conjPair_smul _ _ _ _ _))
        (continuous_conjPair_smul _ _ _ _ _) hca,
      l2InnerProdC_add_left L
        ((continuous_conjPair_smul _ _ _ _ _).add (continuous_conjPair_smul _ _ _ _ _))
        (continuous_conjPair_smul _ _ _ _ _) hca,
      l2InnerProdC_add_left L (continuous_conjPair_smul _ _ _ _ _)
        (continuous_conjPair_smul _ _ _ _ _) hca, hcos_a,
      l2InnerProdC_conj_pair_adjoint_pair hL hk 2 (by norm_num),
      l2InnerProdC_conj_pair_adjoint_pair hL hk 1 zero_le_one,
      l2InnerProdC_conj_pair_adjoint_pair hL hk 0 le_rfl,
      l2InnerProdC_conj_pair_adjoint_pair hL hk 1 zero_le_one]
    simp only [show (2 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 1 by decide, ↓reduceIte,
      zero_add, add_zero, star_one, mul_one, hdot, hv1]
    have hre : Z + star Z = 2 * (Z.re : ℂ) := by
      apply Complex.ext
      · simp; ring
      · simp
    calc (L : ℂ) * (A + star A) *
            -((qc ^ 2 : ℂ) * (A₀ : ℂ) * ((ρ₀ 0 : ℂ) / (u₁bar : ℂ) + (ρ₀ 1 : ℂ) / (u₂bar : ℂ))) +
          (L : ℂ) * (dT₁A + star dT₁A) * 2
        = (L : ℂ) * (Z + star Z) := by simp only [Z, hZst]; ring
      _ = 2 * (L : ℂ) * (Z.re : ℂ) := by rw [hre]; ring
  have hsin_eq : l2InnerProdC L (orderTwoRhs γc u₁bar K qc ρ₀C A (A₀ : ℂ) dT₁A dT₁A₀)
      (fun x ↦ orderTwoAdjointSin γc u₂bar qc x K) = -2 * (L : ℂ) * (Z.im : ℂ) := by
    have hsin_a : (fun x : ℝ ↦ orderTwoAdjointSin γc u₂bar qc x K) = fun x : ℝ ↦
        ((-Complex.I) * Complex.exp (Complex.I * (qc : ℂ) * (x : ℂ)) +
          Complex.I * Complex.exp (-Complex.I * (qc : ℂ) * (x : ℂ))) • aC :=
      funext fun x ↦ by simp [orderTwoAdjointSin_def, aC, sub_eq_add_neg, mul_add]
    rw [hsplit,
      l2InnerProdC_add_left L
        (((continuous_conjPair_smul _ _ _ _ _).add (continuous_conjPair_smul _ _ _ _ _)).add
          (continuous_conjPair_smul _ _ _ _ _))
        (continuous_conjPair_smul _ _ _ _ _) hcsin,
      l2InnerProdC_add_left L
        ((continuous_conjPair_smul _ _ _ _ _).add (continuous_conjPair_smul _ _ _ _ _))
        (continuous_conjPair_smul _ _ _ _ _) hcsin,
      l2InnerProdC_add_left L (continuous_conjPair_smul _ _ _ _ _)
        (continuous_conjPair_smul _ _ _ _ _) hcsin, hsin_a,
      l2InnerProdC_conj_pair_adjoint_pair hL hk 2 (by norm_num),
      l2InnerProdC_conj_pair_adjoint_pair hL hk 1 zero_le_one,
      l2InnerProdC_conj_pair_adjoint_pair hL hk 0 le_rfl,
      l2InnerProdC_conj_pair_adjoint_pair hL hk 1 zero_le_one]
    simp only [show (2 : ℤ) ≠ 1 by decide, show (0 : ℤ) ≠ 1 by decide, ↓reduceIte,
      zero_add, add_zero, hdot, hv1]
    have hstI : star (-Complex.I) = Complex.I ∧ star (Complex.I) = -Complex.I := by
      change -(starRingEnd ℂ Complex.I) = _ ∧ starRingEnd ℂ Complex.I = _
      simp [Complex.conj_I]
    have him : Z * Complex.I + star Z * -Complex.I = -2 * (Z.im : ℂ) := by
      apply Complex.ext
      · simp; ring
      · simp
    rw [hstI.1, hstI.2]
    calc (L : ℂ) * (A * Complex.I + star A * -Complex.I) *
            -((qc ^ 2 : ℂ) * (A₀ : ℂ) * ((ρ₀ 0 : ℂ) / (u₁bar : ℂ) + (ρ₀ 1 : ℂ) / (u₂bar : ℂ))) +
          (L : ℂ) * (dT₁A * Complex.I + star dT₁A * -Complex.I) * 2
        = (L : ℂ) * (Z * Complex.I + star Z * -Complex.I) := by simp only [Z, hZst]; ring
      _ = -2 * (L : ℂ) * (Z.im : ℂ) := by rw [him]; ring
  have hLc : (L : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hL
  have h1 : l2InnerProdC L (orderTwoRhs γc u₁bar K qc ρ₀C A (A₀ : ℂ) dT₁A dT₁A₀)
      (fun x ↦ orderTwoAdjoint γc u₂bar qc x K) = 0 ↔ Z.re = 0 := by rw [hcos_eq]; simp [hLc]
  have h2 : l2InnerProdC L (orderTwoRhs γc u₁bar K qc ρ₀C A (A₀ : ℂ) dT₁A dT₁A₀)
      (fun x ↦ orderTwoAdjointSin γc u₂bar qc x K) = 0 ↔ Z.im = 0 := by rw [hsin_eq]; simp [hLc]
  have hZ0 : (Z.re = 0 ∧ Z.im = 0) ↔ Z = 0 := by rw [Complex.ext_iff]; rfl
  rw [h1, h2, hZ0]
  simp only [Z, sub_eq_zero]
  constructor
  · intro h
    linear_combination (1 / 2 : ℂ) * h
  · intro h
    linear_combination 2 * h

/-- Second-harmonic coefficient vector `ψ = ![ψ₁, ψ₂]` (Equation `\eqref{rhos}`). -/
def harmonicVectorPsi (γc u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) : Fin 2 → ℝ :=
  ![harmonicCoeffPsi₁ γc u₁bar u₂bar K qc, harmonicCoeffPsi₂ γc u₁bar u₂bar K qc]

/-- Definitional unfolding of `harmonicVectorPsi`. -/
theorem harmonicVectorPsi_def (γc u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) :
    harmonicVectorPsi γc u₁bar u₂bar K qc =
      ![harmonicCoeffPsi₁ γc u₁bar u₂bar K qc, harmonicCoeffPsi₂ γc u₁bar u₂bar K qc] := rfl

@[simp] theorem harmonicVectorPsi_0 (γc u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) :
    harmonicVectorPsi γc u₁bar u₂bar K qc 0 = harmonicCoeffPsi₁ γc u₁bar u₂bar K qc := rfl

@[simp] theorem harmonicVectorPsi_1 (γc u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) :
    harmonicVectorPsi γc u₁bar u₂bar K qc 1 = harmonicCoeffPsi₂ γc u₁bar u₂bar K qc := rfl

/-- Symbol-matrix action on `harmonicVectorPsi` at `2 q_c` (`\eqref{eq:eps2_2}`--`\eqref{eq:psi}`):
`L_sym(2 q_c) *ᵥ ψ = (1 / (2 ū₁)) • ![1, 1]`. -/
theorem linearSymbolAt_two_mulVec_harmonicVectorPsi {γc u₁bar u₂bar : ℝ} {K : ℝ → ℝ}
    {qc : ℝ} (h2qc : 1 - γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K (2 * qc) ^ 2 ≠ 0) :
    linearSymbolAt γc u₁bar u₂bar K (2 * qc) *ᵥ harmonicVectorPsi γc u₁bar u₂bar K qc =
      (1 / (2 * u₁bar)) • ![1, 1] := by
  set K2 := kernelFourierCos K (2 * qc)
  set D := 1 - γc ^ 2 * u₁bar * u₂bar * K2 ^ 2
  have hD : D ≠ 0 := h2qc
  have hr0 : (linearSymbolAt γc u₁bar u₂bar K (2 * qc) *ᵥ
      harmonicVectorPsi γc u₁bar u₂bar K qc) 0 = ((1 / (2 * u₁bar)) • ![1, 1]) 0 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, linearSymbolAt_00, linearSymbolAt_01,
      harmonicVectorPsi_0, harmonicVectorPsi_1, harmonicCoeffPsi₁_def, harmonicCoeffPsi₂_def,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
    calc 1 * ((1 / (2 * u₁bar)) * ((1 - γc * u₁bar * K2) / D)) +
          (γc * u₁bar * K2) * ((1 / (2 * u₁bar)) * ((1 - γc * u₂bar * K2) / D))
        = (1 / (2 * u₁bar)) *
            (((1 - γc * u₁bar * K2) + γc * u₁bar * K2 * (1 - γc * u₂bar * K2)) / D) := by ring
      _ = (1 / (2 * u₁bar)) * (D / D) := by congr 2; simp only [D]; ring
      _ = (1 / (2 * u₁bar)) * 1 := by rw [div_self hD]
  have hr1 : (linearSymbolAt γc u₁bar u₂bar K (2 * qc) *ᵥ
      harmonicVectorPsi γc u₁bar u₂bar K qc) 1 = ((1 / (2 * u₁bar)) • ![1, 1]) 1 := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, linearSymbolAt_10, linearSymbolAt_11,
      harmonicVectorPsi_0, harmonicVectorPsi_1, harmonicCoeffPsi₁_def, harmonicCoeffPsi₂_def,
      Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
    calc (γc * u₂bar * K2) * ((1 / (2 * u₁bar)) * ((1 - γc * u₁bar * K2) / D)) +
          1 * ((1 / (2 * u₁bar)) * ((1 - γc * u₂bar * K2) / D))
        = (1 / (2 * u₁bar)) *
            ((γc * u₂bar * K2 * (1 - γc * u₁bar * K2) + (1 - γc * u₂bar * K2)) / D) := by ring
      _ = (1 / (2 * u₁bar)) * (D / D) := by congr 2; simp only [D]; ring
      _ = (1 / (2 * u₁bar)) * 1 := by rw [div_self hD]
  ext i; fin_cases i
  · exact hr0
  · exact hr1

/-- Order-`ε²` second-harmonic solution (`\eqref{eq:eps2_2}`--`\eqref{eq:psi}`):
`-4 q_c² • (L_sym(2 q_c) *ᵥ ψ) = -(2 / ū₁) q_c² • ![1, 1]`. -/
theorem order_two_harmonic_sol {γc u₁bar u₂bar : ℝ} {K : ℝ → ℝ} {qc : ℝ} (hu₁ : u₁bar ≠ 0)
    (h2qc : 1 - γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K (2 * qc) ^ 2 ≠ 0) :
    -(4 * qc ^ 2) •
        (linearSymbolAt γc u₁bar u₂bar K (2 * qc) *ᵥ harmonicVectorPsi γc u₁bar u₂bar K qc) =
      (-(2 / u₁bar) * qc ^ 2) • ![1, 1] := by
  rw [linearSymbolAt_two_mulVec_harmonicVectorPsi h2qc, smul_smul]
  congr 1; field_simp [hu₁]; ring

/-- Equivalent formulation of `order_two_harmonic_sol` for `linearStabilityMatrix`. -/
theorem order_two_harmonic_stabilityMatrix_sol {γc u₁bar u₂bar : ℝ} {K : ℝ → ℝ} {qc : ℝ}
    (hu₁ : u₁bar ≠ 0)
    (h2qc : 1 - γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K (2 * qc) ^ 2 ≠ 0) :
    linearStabilityMatrix γc u₁bar u₂bar K (2 * qc) *ᵥ harmonicVectorPsi γc u₁bar u₂bar K qc =
      (-(2 / u₁bar) * qc ^ 2) • ![1, 1] := by
  rw [linearStabilityMatrix_eq_neg_sq_smul_linearSymbolAt, Matrix.smul_mulVec,
    show -((2 * qc) ^ 2) = -(4 * qc ^ 2) by ring]
  exact order_two_harmonic_sol hu₁ h2qc

end Papers.arxiv_2305_14954
