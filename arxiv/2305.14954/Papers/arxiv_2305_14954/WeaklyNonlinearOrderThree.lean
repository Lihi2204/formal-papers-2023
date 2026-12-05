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
public import Papers.arxiv_2305_14954.WeaklyNonlinearOrderTwo

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FinCases

/-!
# Weakly Nonlinear Analysis: Order `ε³` Fredholm Condition and Stuart–Landau Equation

Formalizes the order `ε³` solvability calculation from Section 3 (`\label{sec:wnl_analysis}`) of
`arXiv:2305.14954`:

1. **Order `ε³` forcing coefficients** (`\eqref{eq:G}`--`\eqref{eq:GG}`):
   `forcingCoeffG₁`, `forcingCoeffG₁₂`, `forcingCoeffG₁₃`, `forcingCoeffG₂`, `forcingCoeffG₃`,
   and exact cancellation `forcingCoeffG₂_eq_zero`.
2. **Derivation of `G` from multiple-scale PDE derivatives** (`orderThreeRhs_from_pde_derivs`),
   orthogonality of harmonics `m ∈ {2, 3}` (`l2InnerProdC_higher_harmonic_adjoint_eq_zero`),
   and inner-product formulas (`neg_dotProduct_forcingCoeffG₁_adjointVectorA_div_two`,
   `dotProduct_forcingCoeffG₁₃_adjointVectorA_div_two`,
   `neg_dotProduct_forcingCoeffG₁₂_adjointVectorA_div_two`).
3. **Order `ε³` Fredholm solvability** (`\eqref{eq:A}`, `\eqref{eq:Acoeff}`):
   `orderThree_fredholm_iff` and sign-regime evaluations `stuartLandauSigma_stable`,
   `stuartLandauSigma_unstable`, and `gamma_eps_expansion_stable_unstable`.

All results are proved under standard Lean axioms.

## Source correspondence

* `main.tex` (`\label{sec:wnl_analysis}`, lines 518, 550--554,
  743--790).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Complex Matrix
open scoped Interval

namespace Papers.arxiv_2305_14954

private theorem continuous_cexp_mode (c : ℂ) :
    Continuous (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private theorem deriv_three_conj_pairs (qc x : ℝ) (a₁ b₁ a₂ b₂ a₃ b₃ : ℂ) :
    deriv (fun y : ℝ ↦
      (a₁ * Complex.exp (Complex.I * (qc : ℂ) * (y : ℂ)) +
        b₁ * Complex.exp (-Complex.I * (qc : ℂ) * (y : ℂ))) +
      (a₂ * Complex.exp (Complex.I * (2 * qc : ℂ) * (y : ℂ)) +
        b₂ * Complex.exp (-Complex.I * (2 * qc : ℂ) * (y : ℂ))) +
      (a₃ * Complex.exp (Complex.I * (3 * qc : ℂ) * (y : ℂ)) +
        b₃ * Complex.exp (-Complex.I * (3 * qc : ℂ) * (y : ℂ)))) x =
      Complex.I * (qc : ℂ) * (a₁ * Complex.exp (Complex.I * (qc : ℂ) * (x : ℂ)) -
        b₁ * Complex.exp (-Complex.I * (qc : ℂ) * (x : ℂ))) +
      Complex.I * (2 * qc : ℂ) * (a₂ * Complex.exp (Complex.I * (2 * qc : ℂ) * (x : ℂ)) -
        b₂ * Complex.exp (-Complex.I * (2 * qc : ℂ) * (x : ℂ))) +
      Complex.I * (3 * qc : ℂ) * (a₃ * Complex.exp (Complex.I * (3 * qc : ℂ) * (x : ℂ)) -
        b₃ * Complex.exp (-Complex.I * (3 * qc : ℂ) * (x : ℂ))) := by
  have h1 := hasDerivAt_conj_pair a₁ b₁ qc x
  have h2 := hasDerivAt_conj_pair a₂ b₂ (2 * qc) x
  have h3 := hasDerivAt_conj_pair a₃ b₃ (3 * qc) x
  rw [show (fun y : ℝ ↦
      (a₁ * Complex.exp (Complex.I * (qc : ℂ) * (y : ℂ)) +
        b₁ * Complex.exp (-Complex.I * (qc : ℂ) * (y : ℂ))) +
      (a₂ * Complex.exp (Complex.I * (2 * qc : ℂ) * (y : ℂ)) +
        b₂ * Complex.exp (-Complex.I * (2 * qc : ℂ) * (y : ℂ))) +
      (a₃ * Complex.exp (Complex.I * (3 * qc : ℂ) * (y : ℂ)) +
        b₃ * Complex.exp (-Complex.I * (3 * qc : ℂ) * (y : ℂ)))) =
      ((fun y : ℝ ↦ a₁ * Complex.exp (Complex.I * (qc : ℂ) * (y : ℂ)) +
          b₁ * Complex.exp (-Complex.I * (qc : ℂ) * (y : ℂ))) +
       (fun y : ℝ ↦ a₂ * Complex.exp (Complex.I * ((2 * qc : ℝ) : ℂ) * (y : ℂ)) +
          b₂ * Complex.exp (-Complex.I * ((2 * qc : ℝ) : ℂ) * (y : ℂ)))) +
       (fun y : ℝ ↦ a₃ * Complex.exp (Complex.I * ((3 * qc : ℝ) : ℂ) * (y : ℂ)) +
          b₃ * Complex.exp (-Complex.I * ((3 * qc : ℝ) : ℂ) * (y : ℂ))) from
      funext fun y ↦ by simp only [Pi.add_apply]; push_cast; rfl,
    ((h1.add h2).add h3).deriv]
  push_cast; ring

/-! ### 1. Order `ε³` Forcing Coefficients (`\eqref{eq:G}`--`\eqref{eq:GG}`) -/

/-- Order-`ε³` linear-perturbation coefficient `G₁` (Equations `\eqref{eq:G}`--`\eqref{eq:GG}`). -/
def forcingCoeffG₁ (γc γ₂ u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) : Fin 2 → ℝ :=
  (qc ^ 2 * γ₂ * kernelFourierCos K qc) • ![u₁bar * modeVectorRho₂ γc u₁bar K qc, u₂bar]

/-- Definitional unfolding of `forcingCoeffG₁`. -/
theorem forcingCoeffG₁_def (γc γ₂ u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) :
    forcingCoeffG₁ γc γ₂ u₁bar u₂bar K qc =
      (qc ^ 2 * γ₂ * kernelFourierCos K qc) •
        ![u₁bar * modeVectorRho₂ γc u₁bar K qc, u₂bar] := rfl

/-- Order-`ε³` zero-mode coupling coefficient `G₁⁽²⁾` (`\eqref{eq:G}`--`\eqref{eq:GG}`). -/
def forcingCoeffG₁₂ (γc u₁bar : ℝ) (K : ℝ → ℝ) (qc ψ₀₁ ψ₀₂ : ℝ) : Fin 2 → ℝ :=
  (qc ^ 2 * γc * kernelFourierCos K qc) • ![ψ₀₁ * modeVectorRho₂ γc u₁bar K qc, ψ₀₂]

/-- Definitional unfolding of `forcingCoeffG₁₂`. -/
theorem forcingCoeffG₁₂_def (γc u₁bar : ℝ) (K : ℝ → ℝ) (qc ψ₀₁ ψ₀₂ : ℝ) :
    forcingCoeffG₁₂ γc u₁bar K qc ψ₀₁ ψ₀₂ =
      (qc ^ 2 * γc * kernelFourierCos K qc) • ![ψ₀₁ * modeVectorRho₂ γc u₁bar K qc, ψ₀₂] :=
  rfl

/-- Order-`ε³` cubic coefficient `G₁⁽³⁾` (`\eqref{eq:G}`--`\eqref{eq:GG}`). -/
def forcingCoeffG₁₃ (γc u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) : Fin 2 → ℝ :=
  (qc ^ 2 * γc) •
    (2 * kernelFourierCos K (2 * qc) •
        ![harmonicCoeffPsi₂ γc u₁bar u₂bar K qc,
          harmonicCoeffPsi₁ γc u₁bar u₂bar K qc * modeVectorRho₂ γc u₁bar K qc] -
      kernelFourierCos K qc •
        ![harmonicCoeffPsi₁ γc u₁bar u₂bar K qc * modeVectorRho₂ γc u₁bar K qc,
          harmonicCoeffPsi₂ γc u₁bar u₂bar K qc])

/-- Definitional unfolding of `forcingCoeffG₁₃`. -/
theorem forcingCoeffG₁₃_def (γc u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) :
    forcingCoeffG₁₃ γc u₁bar u₂bar K qc =
      (qc ^ 2 * γc) •
        (2 * kernelFourierCos K (2 * qc) •
            ![harmonicCoeffPsi₂ γc u₁bar u₂bar K qc,
              harmonicCoeffPsi₁ γc u₁bar u₂bar K qc * modeVectorRho₂ γc u₁bar K qc] -
          kernelFourierCos K qc •
            ![harmonicCoeffPsi₁ γc u₁bar u₂bar K qc * modeVectorRho₂ γc u₁bar K qc,
              harmonicCoeffPsi₂ γc u₁bar u₂bar K qc]) := rfl

/-- Order-`ε³` second-harmonic `(A²)_X` coefficient `G₂`, derived directly from
`-2 ∂_{xX} ℒ^{γ_c}[w₂] - ∂_x 𝒬^{γ_c}[w₁, ∂_X(K * w₁)] - ∂_X 𝒬^{γ_c}[w₁, ∂_x(K * w₁)]`
with the `-8 i q_c` sign and `γ_c` factor so `G₂ = 0`. -/
def forcingCoeffG₂ (γc u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) : Fin 2 → ℂ :=
  (-4 * Complex.I * (qc : ℂ)) • fun i ↦
    (((linearSymbolAt γc u₁bar u₂bar K (2 * qc) *ᵥ harmonicVectorPsi γc u₁bar u₂bar K qc) i +
      (1 / 2 : ℝ) * γc * kernelFourierCos K qc * modeVectorRho₂ γc u₁bar K qc : ℝ) : ℂ)

/-- Definitional unfolding of `forcingCoeffG₂`. -/
theorem forcingCoeffG₂_def (γc u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) :
    forcingCoeffG₂ γc u₁bar u₂bar K qc =
      (-4 * Complex.I * (qc : ℂ)) • fun i ↦
        (((linearSymbolAt γc u₁bar u₂bar K (2 * qc) *ᵥ harmonicVectorPsi γc u₁bar u₂bar K qc) i +
          (1 / 2 : ℝ) * γc * kernelFourierCos K qc * modeVectorRho₂ γc u₁bar K qc : ℝ) : ℂ) :=
  rfl

/-- Order-`ε³` third-harmonic coefficient `G₃` (`\eqref{eq:G}`--`\eqref{eq:GG}`). -/
def forcingCoeffG₃ (γc u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) : Fin 2 → ℝ :=
  (3 * qc ^ 2 * γc) •
    (2 * kernelFourierCos K (2 * qc) •
        ![harmonicCoeffPsi₂ γc u₁bar u₂bar K qc,
          harmonicCoeffPsi₁ γc u₁bar u₂bar K qc * modeVectorRho₂ γc u₁bar K qc] +
      kernelFourierCos K qc •
        ![harmonicCoeffPsi₁ γc u₁bar u₂bar K qc * modeVectorRho₂ γc u₁bar K qc,
          harmonicCoeffPsi₂ γc u₁bar u₂bar K qc])

/-- Definitional unfolding of `forcingCoeffG₃`. -/
theorem forcingCoeffG₃_def (γc u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (qc : ℝ) :
    forcingCoeffG₃ γc u₁bar u₂bar K qc =
      (3 * qc ^ 2 * γc) •
        (2 * kernelFourierCos K (2 * qc) •
            ![harmonicCoeffPsi₂ γc u₁bar u₂bar K qc,
              harmonicCoeffPsi₁ γc u₁bar u₂bar K qc * modeVectorRho₂ γc u₁bar K qc] +
          kernelFourierCos K qc •
            ![harmonicCoeffPsi₁ γc u₁bar u₂bar K qc * modeVectorRho₂ γc u₁bar K qc,
              harmonicCoeffPsi₂ γc u₁bar u₂bar K qc]) := rfl

/-- Exact cancellation of `forcingCoeffG₂` from `\eqref{eq:psi}` and `\eqref{eq:rho}`. -/
theorem forcingCoeffG₂_eq_zero {γc u₁bar u₂bar : ℝ} {K : ℝ → ℝ} {qc : ℝ}
    (hu₁ : u₁bar ≠ 0) (hγc : γc ≠ 0) (hKqc : kernelFourierCos K qc ≠ 0)
    (h2qc : 1 - γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K (2 * qc) ^ 2 ≠ 0) :
    forcingCoeffG₂ γc u₁bar u₂bar K qc = 0 := by
  have hpsi := linearSymbolAt_two_mulVec_harmonicVectorPsi h2qc
  have h0 : forcingCoeffG₂ γc u₁bar u₂bar K qc 0 = 0 := by
    rw [forcingCoeffG₂_def]
    simp only [Pi.smul_apply, smul_eq_mul, hpsi, Matrix.cons_val_zero, mul_one]
    rw [modeVectorRho₂_def]
    have hreal : 1 / (2 * u₁bar) + (1 / 2 : ℝ) * γc * kernelFourierCos K qc *
        -(1 / (γc * u₁bar * kernelFourierCos K qc)) = 0 := by
      field_simp [hu₁, hγc, hKqc]; ring
    rw [hreal, Complex.ofReal_zero, mul_zero]
  have h1 : forcingCoeffG₂ γc u₁bar u₂bar K qc 1 = 0 := by
    rw [forcingCoeffG₂_def]
    simp only [Pi.smul_apply, smul_eq_mul, hpsi, Matrix.cons_val_one, Matrix.cons_val_zero,
      mul_one]
    rw [modeVectorRho₂_def]
    have hreal : 1 / (2 * u₁bar) + (1 / 2 : ℝ) * γc * kernelFourierCos K qc *
        -(1 / (γc * u₁bar * kernelFourierCos K qc)) = 0 := by
      field_simp [hu₁, hγc, hKqc]; ring
    rw [hreal, Complex.ofReal_zero, mul_zero]
  ext i; fin_cases i
  · exact h0
  · exact h1

/-! ### 2. Order `ε³` RHS from PDE Derivatives (`\eqref{eq:G}`--`\eqref{eq:GG}`) -/

/-- Order-`ε³` RHS `G` in Fourier-harmonic decomposition `\eqref{eq:GG}`. -/
def orderThreeRhs (γc γ₂ u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (qc ψ₀₁ ψ₀₂ : ℝ)
    (A AT dXAsq : ℂ) (B₀ : ℝ) (x : ℝ) : Fin 2 → ℂ :=
  let e1 := Complex.exp (Complex.I * (qc : ℂ) * (x : ℂ))
  let em1 := Complex.exp (-Complex.I * (qc : ℂ) * (x : ℂ))
  let e2 := Complex.exp (Complex.I * (2 * qc : ℂ) * (x : ℂ))
  let em2 := Complex.exp (-Complex.I * (2 * qc : ℂ) * (x : ℂ))
  let e3 := Complex.exp (Complex.I * (3 * qc : ℂ) * (x : ℂ))
  let em3 := Complex.exp (-Complex.I * (3 * qc : ℂ) * (x : ℂ))
  let c1 : Fin 2 → ℂ :=
    AT • (fun i ↦ (modeVectorRho γc u₁bar K qc i : ℂ)) +
      A • (fun i ↦ (forcingCoeffG₁ γc γ₂ u₁bar u₂bar K qc i : ℂ)) +
      (A * (B₀ : ℂ)) • (fun i ↦ (forcingCoeffG₁₂ γc u₁bar K qc ψ₀₁ ψ₀₂ i : ℂ)) +
      ((Complex.normSq A : ℂ) * A) • (fun i ↦ (forcingCoeffG₁₃ γc u₁bar u₂bar K qc i : ℂ))
  let g2 := forcingCoeffG₂ γc u₁bar u₂bar K qc
  let g3 : Fin 2 → ℂ := fun i ↦ (forcingCoeffG₃ γc u₁bar u₂bar K qc i : ℂ)
  fun i ↦ c1 i * e1 + star (c1 i) * em1 + g2 i * dXAsq * e2 + star (g2 i * dXAsq) * em2 +
    g3 i * A ^ 3 * e3 + g3 i * star A ^ 3 * em3

/-- Definitional unfolding of `orderThreeRhs`. -/
theorem orderThreeRhs_def (γc γ₂ u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (qc ψ₀₁ ψ₀₂ : ℝ)
    (A AT dXAsq : ℂ) (B₀ : ℝ) (x : ℝ) :
    orderThreeRhs γc γ₂ u₁bar u₂bar K qc ψ₀₁ ψ₀₂ A AT dXAsq B₀ x =
      let e1 := Complex.exp (Complex.I * (qc : ℂ) * (x : ℂ))
      let em1 := Complex.exp (-Complex.I * (qc : ℂ) * (x : ℂ))
      let e2 := Complex.exp (Complex.I * (2 * qc : ℂ) * (x : ℂ))
      let em2 := Complex.exp (-Complex.I * (2 * qc : ℂ) * (x : ℂ))
      let e3 := Complex.exp (Complex.I * (3 * qc : ℂ) * (x : ℂ))
      let em3 := Complex.exp (-Complex.I * (3 * qc : ℂ) * (x : ℂ))
      let c1 : Fin 2 → ℂ :=
        AT • (fun i ↦ (modeVectorRho γc u₁bar K qc i : ℂ)) +
          A • (fun i ↦ (forcingCoeffG₁ γc γ₂ u₁bar u₂bar K qc i : ℂ)) +
          (A * (B₀ : ℂ)) • (fun i ↦ (forcingCoeffG₁₂ γc u₁bar K qc ψ₀₁ ψ₀₂ i : ℂ)) +
          ((Complex.normSq A : ℂ) * A) • (fun i ↦ (forcingCoeffG₁₃ γc u₁bar u₂bar K qc i : ℂ))
      let g2 := forcingCoeffG₂ γc u₁bar u₂bar K qc
      let g3 : Fin 2 → ℂ := fun i ↦ (forcingCoeffG₃ γc u₁bar u₂bar K qc i : ℂ)
      fun i ↦ c1 i * e1 + star (c1 i) * em1 + g2 i * dXAsq * e2 + star (g2 i * dXAsq) * em2 +
        g3 i * A ^ 3 * e3 + g3 i * star A ^ 3 * em3 := rfl

/-- Derivation of `orderThreeRhs` (`\eqref{eq:G}`--`\eqref{eq:GG}`) directly from the 8
multiple-scale PDE terms at order `ε³` via `periodicKernelConvC` and `deriv`. -/
theorem orderThreeRhs_from_pde_derivs {γc γ₂ u₁bar u₂bar : ℝ} {K : ℝ → ℝ} {qc : ℝ}
    (hK : IsSymmetricCompactKernel 1 K)
    (hc : γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K qc ^ 2 = 1)
    (ψ₀₁ ψ₀₂ : ℝ) (A A_X A_XX AT : ℂ) (B₀ : ℝ) (x : ℝ) :
    let e1 : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * (qc : ℂ) * (y : ℂ))
    let em1 : ℝ → ℂ := fun y ↦ Complex.exp (-Complex.I * (qc : ℂ) * (y : ℂ))
    let e2 : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * (2 * qc : ℂ) * (y : ℂ))
    let em2 : ℝ → ℂ := fun y ↦ Complex.exp (-Complex.I * (2 * qc : ℂ) * (y : ℂ))
    let ρ : Fin 2 → ℂ := fun i ↦ (modeVectorRho γc u₁bar K qc i : ℂ)
    let ψ : Fin 2 → ℂ := fun i ↦ (harmonicVectorPsi γc u₁bar u₂bar K qc i : ℂ)
    let ψ₀ : Fin 2 → ℂ := fun i ↦ match i with | 0 => (ψ₀₁ : ℂ) | 1 => (ψ₀₂ : ℂ)
    let w₁ : Fin 2 → ℝ → ℂ := fun i y ↦ ρ i * (A * e1 y + star A * em1 y)
    let w₁X : Fin 2 → ℝ → ℂ := fun i y ↦ ρ i * (A_X * e1 y + star A_X * em1 y)
    let w₁XX : Fin 2 → ℝ → ℂ := fun i y ↦ ρ i * (A_XX * e1 y + star A_XX * em1 y)
    let w₂ : Fin 2 → ℝ → ℂ :=
      fun i y ↦ ψ₀ i * (B₀ : ℂ) + ψ i * (A ^ 2 * e2 y + star A ^ 2 * em2 y)
    let w₂X : Fin 2 → ℝ → ℂ := fun i y ↦
      ψ i * (2 * A * A_X * e2 y + 2 * star A * star A_X * em2 y)
    let lw₂X : Fin 2 → ℝ → ℂ := fun i y ↦ match i with
      | 0 => w₂X 0 y + (γc * u₁bar : ℂ) * periodicKernelConvC 1 K (w₂X 1) y
      | 1 => w₂X 1 y + (γc * u₂bar : ℂ) * periodicKernelConvC 1 K (w₂X 0) y
    let lw₁XX : Fin 2 → ℝ → ℂ := fun i y ↦ match i with
      | 0 => w₁XX 0 y + (γc * u₁bar : ℂ) * periodicKernelConvC 1 K (w₁XX 1) y
      | 1 => w₁XX 1 y + (γc * u₂bar : ℂ) * periodicKernelConvC 1 K (w₁XX 0) y
    let g2xx : Fin 2 → ℝ → ℂ := fun i y ↦ match i with
      | 0 => (γ₂ * u₁bar : ℂ) * iteratedDeriv 2 (periodicKernelConvC 1 K (w₁ 1)) y
      | 1 => (γ₂ * u₂bar : ℂ) * iteratedDeriv 2 (periodicKernelConvC 1 K (w₁ 0)) y
    let kw₁x : Fin 2 → ℝ → ℂ := fun i y ↦ deriv (periodicKernelConvC 1 K (w₁ i)) y
    let kw₂x : Fin 2 → ℝ → ℂ := fun i y ↦ deriv (periodicKernelConvC 1 K (w₂ i)) y
    let kw₁X : Fin 2 → ℝ → ℂ := fun i y ↦ periodicKernelConvC 1 K (w₁X i) y
    let q12 : Fin 2 → ℝ → ℂ := fun i y ↦
      match i with | 0 => (γc : ℂ) * w₁ 0 y * kw₂x 1 y | 1 => (γc : ℂ) * w₁ 1 y * kw₂x 0 y
    let q21 : Fin 2 → ℝ → ℂ := fun i y ↦
      match i with | 0 => (γc : ℂ) * w₂ 0 y * kw₁x 1 y | 1 => (γc : ℂ) * w₂ 1 y * kw₁x 0 y
    let q1X : Fin 2 → ℝ → ℂ := fun i y ↦
      match i with | 0 => (γc : ℂ) * w₁ 0 y * kw₁X 1 y | 1 => (γc : ℂ) * w₁ 1 y * kw₁X 0 y
    let qX1 : Fin 2 → ℝ → ℂ := fun i y ↦ match i with
      | 0 => (γc : ℂ) * (w₁X 0 y * kw₁x 1 y + w₁ 0 y * deriv (kw₁X 1) y)
      | 1 => (γc : ℂ) * (w₁X 1 y * kw₁x 0 y + w₁ 1 y * deriv (kw₁X 0) y)
    (fun i ↦ ρ i * (AT * e1 x + star AT * em1 x) - 2 * deriv (lw₂X i) x - lw₁XX i x - g2xx i x -
        deriv (q12 i) x - deriv (q21 i) x - deriv (q1X i) x - qX1 i x) =
      orderThreeRhs γc γ₂ u₁bar u₂bar K qc ψ₀₁ ψ₀₂ A AT (2 * A * A_X) B₀ x := by
  intro e1 em1 e2 em2 ρ ψ ψ₀ w₁ w₁X w₁XX w₂ w₂X lw₂X lw₁XX g2xx kw₁x kw₂x kw₁X q12 q21 q1X qX1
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
  have he2_eq : ∀ y : ℝ, e2 y = Complex.exp (Complex.I * ((2 * qc : ℝ) : ℂ) * (y : ℂ)) :=
    fun y ↦ by simp only [e2]; push_cast; rfl
  have hem2_eq : ∀ y : ℝ, em2 y = Complex.exp (-Complex.I * ((2 * qc : ℝ) : ℂ) * (y : ℂ)) :=
    fun y ↦ by simp only [em2]; push_cast; rfl
  have hcw1 : ∀ (Z : ℂ) (i : Fin 2) (y : ℝ),
      periodicKernelConvC 1 K (fun z ↦ ρ i * (Z * e1 z + star Z * em1 z)) y =
        (kernelFourierCos K qc : ℂ) * ρ i * (Z * e1 y + star Z * em1 y) := fun Z i y ↦ by
    rw [show (fun z ↦ ρ i * (Z * e1 z + star Z * em1 z)) =
        fun z ↦ (ρ i * Z) * e1 z + (ρ i * star Z) * em1 z from funext fun z ↦ by ring,
      periodicKernelConvC_conj_pair hK]; ring
  have hcw2 : ∀ i y, periodicKernelConvC 1 K (w₂ i) y = ψ₀ i * (B₀ : ℂ) +
      (kernelFourierCos K (2 * qc) : ℂ) * ψ i * (A ^ 2 * e2 y + star A ^ 2 * em2 y) :=
    fun i y ↦ by
      have hw2_eq : w₂ i = (fun _ : ℝ ↦ ψ₀ i * (B₀ : ℂ)) + fun z : ℝ ↦
          (ψ i * A ^ 2) * Complex.exp (Complex.I * ((2 * qc : ℝ) : ℂ) * (z : ℂ)) +
            (ψ i * star A ^ 2) * Complex.exp (-Complex.I * ((2 * qc : ℝ) : ℂ) * (z : ℂ)) :=
        funext fun z ↦ by simp only [w₂, Pi.add_apply, he2_eq, hem2_eq]; ring
      rw [hw2_eq, periodicKernelConvC_add_right hK.integrable continuous_const
          (continuous_conjPair _ _ _),
        Pi.add_apply, periodicKernelConvC_const hK, periodicKernelConvC_conj_pair hK,
        ← he2_eq, ← hem2_eq]
      ring
  have hcw2X : ∀ i y, periodicKernelConvC 1 K (w₂X i) y =
      (kernelFourierCos K (2 * qc) : ℂ) * ψ i *
        (2 * A * A_X * e2 y + 2 * star A * star A_X * em2 y) := fun i y ↦ by
    rw [show w₂X i = fun z : ℝ ↦
        (ψ i * (2 * A * A_X)) * Complex.exp (Complex.I * ((2 * qc : ℝ) : ℂ) * (z : ℂ)) +
        (ψ i * (2 * star A * star A_X)) *
          Complex.exp (-Complex.I * ((2 * qc : ℝ) : ℂ) * (z : ℂ)) from
        funext fun z ↦ by simp only [w₂X, he2_eq, hem2_eq]; ring,
      periodicKernelConvC_conj_pair hK, ← he2_eq, ← hem2_eq]
    ring
  have hlw1XX0 : lw₁XX 0 x = 0 := by
    change w₁XX 0 x + (γc * u₁bar : ℂ) * periodicKernelConvC 1 K (w₁XX 1) x = 0
    rw [show w₁XX 1 = fun z ↦ ρ 1 * (A_XX * e1 z + star A_XX * em1 z) from rfl, hcw1 A_XX 1 x]
    simp only [w₁XX, ρ, modeVectorRho_0, modeVectorRho_1, Complex.ofReal_one, one_mul]
    linear_combination (A_XX * e1 x + star A_XX * em1 x) * hker0
  have hlw1XX1 : lw₁XX 1 x = 0 := by
    change w₁XX 1 x + (γc * u₂bar : ℂ) * periodicKernelConvC 1 K (w₁XX 0) x = 0
    rw [show w₁XX 0 = fun z ↦ ρ 0 * (A_XX * e1 z + star A_XX * em1 z) from rfl, hcw1 A_XX 0 x]
    simp only [w₁XX, ρ, modeVectorRho_0, modeVectorRho_1, Complex.ofReal_one]
    linear_combination (A_XX * e1 x + star A_XX * em1 x) * hker1
  have hdlw2X : ∀ i, deriv (lw₂X i) x = 2 * Complex.I * (qc : ℂ) *
      ((linearSymbolAt γc u₁bar u₂bar K (2 * qc) *ᵥ harmonicVectorPsi γc u₁bar u₂bar K qc) i : ℂ) *
      (2 * A * A_X * e2 x - 2 * star A * star A_X * em2 x) := by
    have hL0 : lw₂X 0 = fun y ↦
        ((linearSymbolAt γc u₁bar u₂bar K (2 * qc) *ᵥ
          harmonicVectorPsi γc u₁bar u₂bar K qc) 0 : ℂ) *
          (2 * A * A_X * e2 y + 2 * star A * star A_X * em2 y) := by
      ext y; change w₂X 0 y + (γc * u₁bar : ℂ) * periodicKernelConvC 1 K (w₂X 1) y = _
      rw [hcw2X 1 y]; simp only [w₂X, ψ, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        linearSymbolAt_00, linearSymbolAt_01, harmonicVectorPsi_0, harmonicVectorPsi_1, one_mul]
      push_cast; ring
    have hL1 : lw₂X 1 = fun y ↦
        ((linearSymbolAt γc u₁bar u₂bar K (2 * qc) *ᵥ
          harmonicVectorPsi γc u₁bar u₂bar K qc) 1 : ℂ) *
          (2 * A * A_X * e2 y + 2 * star A * star A_X * em2 y) := by
      ext y; change w₂X 1 y + (γc * u₂bar : ℂ) * periodicKernelConvC 1 K (w₂X 0) y = _
      rw [hcw2X 0 y]; simp only [w₂X, ψ, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        linearSymbolAt_10, linearSymbolAt_11, harmonicVectorPsi_0, harmonicVectorPsi_1, one_mul]
      push_cast; ring
    intro i
    have hL : lw₂X i = fun y ↦
        ((linearSymbolAt γc u₁bar u₂bar K (2 * qc) *ᵥ
          harmonicVectorPsi γc u₁bar u₂bar K qc) i : ℂ) *
          (2 * A * A_X * e2 y + 2 * star A * star A_X * em2 y) := by
      fin_cases i
      · exact hL0
      · exact hL1
    rw [hL, deriv_const_mul_field,
      show (fun y : ℝ ↦ 2 * A * A_X * e2 y + 2 * star A * star A_X * em2 y) = fun y : ℝ ↦
        (2 * A * A_X) * Complex.exp (Complex.I * ((2 * qc : ℝ) : ℂ) * (y : ℂ)) +
        (2 * star A * star A_X) * Complex.exp (-Complex.I * ((2 * qc : ℝ) : ℂ) * (y : ℂ)) from
        funext fun y ↦ by simp only [he2_eq, hem2_eq],
      deriv_conj_pair, ← he2_eq, ← hem2_eq]
    push_cast; ring
  have hg2xx : ∀ i, g2xx i x = match i with
      | 0 => -((qc : ℂ) ^ 2 * (γ₂ * u₁bar * kernelFourierCos K qc : ℂ) * ρ 1) *
          (A * e1 x + star A * em1 x)
      | 1 => -((qc : ℂ) ^ 2 * (γ₂ * u₂bar * kernelFourierCos K qc : ℂ) * ρ 0) *
          (A * e1 x + star A * em1 x) := by
    have hd2 : ∀ j, iteratedDeriv 2 (periodicKernelConvC 1 K (w₁ j)) x =
        -((qc : ℂ) ^ 2) * (kernelFourierCos K qc : ℂ) * ρ j *
          (A * e1 x + star A * em1 x) := by
      intro j
      have hc0 : periodicKernelConvC 1 K (w₁ j) = fun y ↦
          ((kernelFourierCos K qc : ℂ) * ρ j * A) * e1 y +
          ((kernelFourierCos K qc : ℂ) * ρ j * star A) * em1 y := funext fun y ↦ by
        rw [show w₁ j = fun z ↦ ρ j * (A * e1 z + star A * em1 z) from rfl, hcw1 A j y]; ring
      rw [hc0, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero,
        show deriv (fun y : ℝ ↦ ((kernelFourierCos K qc : ℂ) * ρ j * A) * e1 y +
          ((kernelFourierCos K qc : ℂ) * ρ j * star A) * em1 y) = fun y : ℝ ↦
            (Complex.I * (qc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ j * A) * e1 y +
            (-Complex.I * (qc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ j * star A) * em1 y from
          funext fun y ↦ by simp only [e1, em1]; rw [deriv_conj_pair]; ring]
      simp only [e1, em1]; rw [deriv_conj_pair]
      have hI2 : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
      calc Complex.I * (qc : ℂ) * _ = (Complex.I * Complex.I) * (qc : ℂ) ^ 2 *
          (kernelFourierCos K qc : ℂ) * ρ j * (A * e1 x + star A * em1 x) := by ring
        _ = _ := by rw [hI2]; ring
    intro i; fin_cases i <;> simp only [g2xx, hd2] <;> ring
  have hkw1 : ∀ i, kw₁x i = fun y ↦
      Complex.I * (qc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ i *
        (A * e1 y - star A * em1 y) := by
    intro i; ext y; simp only [kw₁x]
    rw [show periodicKernelConvC 1 K (w₁ i) = fun z ↦
        ((kernelFourierCos K qc : ℂ) * ρ i * A) * e1 z +
        ((kernelFourierCos K qc : ℂ) * ρ i * star A) * em1 z from funext fun z ↦ by
        rw [show w₁ i = fun s ↦ ρ i * (A * e1 s + star A * em1 s) from rfl, hcw1 A i z]; ring]
    simp only [e1, em1]; rw [deriv_conj_pair]; ring
  have hkw2 : ∀ i, kw₂x i = fun y ↦
      2 * Complex.I * (qc : ℂ) * (kernelFourierCos K (2 * qc) : ℂ) *
        ψ i * (A ^ 2 * e2 y - star A ^ 2 * em2 y) := by
    intro i; ext y; simp only [kw₂x]
    rw [show periodicKernelConvC 1 K (w₂ i) = fun z : ℝ ↦ ψ₀ i * (B₀ : ℂ) +
        (((kernelFourierCos K (2 * qc) : ℂ) * ψ i * A ^ 2) *
          Complex.exp (Complex.I * ((2 * qc : ℝ) : ℂ) * (z : ℂ)) +
          ((kernelFourierCos K (2 * qc) : ℂ) * ψ i * star A ^ 2) *
          Complex.exp (-Complex.I * ((2 * qc : ℝ) : ℂ) * (z : ℂ))) from
        funext fun z ↦ by rw [hcw2 i z, he2_eq, hem2_eq]; ring,
      deriv_const_add', deriv_conj_pair, ← he2_eq, ← hem2_eq]
    push_cast; ring
  have hkw1X : ∀ i, kw₁X i = fun y ↦
      (kernelFourierCos K qc : ℂ) * ρ i * (A_X * e1 y + star A_X * em1 y) := fun i ↦ by
    ext y; exact hcw1 A_X i y
  have hdkw1X : ∀ i, deriv (kw₁X i) x = Complex.I * (qc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ i *
      (A_X * e1 x - star A_X * em1 x) := fun i ↦ by
    rw [show kw₁X i = fun y ↦ ((kernelFourierCos K qc : ℂ) * ρ i * A_X) * e1 y +
        ((kernelFourierCos K qc : ℂ) * ρ i * star A_X) * em1 y from
        funext fun y ↦ by rw [hkw1X i]; ring]
    simp only [e1, em1]; rw [deriv_conj_pair]; ring
  have he_mul : ∀ y : ℝ, e1 y * em1 y = 1 ∧
      e1 y * e2 y = Complex.exp (Complex.I * (3 * qc : ℂ) * (y : ℂ)) ∧
      em1 y * em2 y = Complex.exp (-Complex.I * (3 * qc : ℂ) * (y : ℂ)) ∧
      e1 y * em2 y = em1 y ∧ em1 y * e2 y = e1 y ∧
      e1 y * e1 y = e2 y ∧ em1 y * em1 y = em2 y := fun y ↦
    ⟨by simp only [e1, em1, ← Complex.exp_add]; ring_nf; exact Complex.exp_zero,
     by simp only [e1, e2, ← Complex.exp_add]; congr 1; ring,
     by simp only [em1, em2, ← Complex.exp_add]; congr 1; ring,
     by simp only [e1, em2, em1, ← Complex.exp_add]; congr 1; ring,
     by simp only [em1, e2, e1, ← Complex.exp_add]; congr 1; ring,
     by simp only [e1, e2, ← Complex.exp_add]; congr 1; ring,
     by simp only [em1, em2, ← Complex.exp_add]; congr 1; ring⟩
  have hnsq : (Complex.normSq A : ℂ) = A * star A := by
    rw [Complex.star_def, Complex.mul_conj]
  have hd_q12 : ∀ i, deriv (q12 i) x =
      -((match i with | 0 => (γc : ℂ) * ρ 0 * ψ 1 | 1 => (γc : ℂ) * ρ 1 * ψ 0) *
        (2 * (qc : ℂ) ^ 2 * (kernelFourierCos K (2 * qc) : ℂ)) *
        ((Complex.normSq A : ℂ) * (A * e1 x + star A * em1 x) +
          3 * (A ^ 3 * Complex.exp (Complex.I * (3 * qc : ℂ) * (x : ℂ)) +
            star A ^ 3 * Complex.exp (-Complex.I * (3 * qc : ℂ) * (x : ℂ))))) := by
    have hprod_deriv : ∀ (C : ℂ), deriv (fun y : ℝ ↦
        C * (A * e1 y + star A * em1 y) * (A ^ 2 * e2 y - star A ^ 2 * em2 y)) x =
        C * Complex.I * (qc : ℂ) * ((Complex.normSq A : ℂ) * (A * e1 x + star A * em1 x) +
          3 * (A ^ 3 * Complex.exp (Complex.I * (3 * qc : ℂ) * (x : ℂ)) +
            star A ^ 3 * Complex.exp (-Complex.I * (3 * qc : ℂ) * (x : ℂ)))) := fun C ↦ by
      rw [show (fun y : ℝ ↦ C * (A * e1 y + star A * em1 y) * (A ^ 2 * e2 y - star A ^ 2 * em2 y)) =
          fun y ↦ C * ((((Complex.normSq A : ℂ) * A) * e1 y +
              (-(Complex.normSq A : ℂ) * star A) * em1 y) +
            (0 * e2 y + 0 * em2 y) +
            ((A ^ 3) * Complex.exp (Complex.I * (3 * qc : ℂ) * (y : ℂ)) +
              (-(star A ^ 3)) * Complex.exp (-Complex.I * (3 * qc : ℂ) * (y : ℂ)))) from
          funext fun y ↦ by
            have h := he_mul y
            calc C * (A * e1 y + star A * em1 y) * (A ^ 2 * e2 y - star A ^ 2 * em2 y)
                = C * (A ^ 3 * (e1 y * e2 y) - star A ^ 3 * (em1 y * em2 y) +
                    (A * star A) * A * (em1 y * e2 y) -
                    (A * star A) * star A * (e1 y * em2 y)) := by ring
              _ = _ := by rw [h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hnsq]; ring,
        deriv_const_mul_field, deriv_three_conj_pairs]
      ring
    intro i; fin_cases i
    · have hq : q12 0 = fun y ↦ ((γc : ℂ) * ρ 0 * ψ 1 * (2 * Complex.I * (qc : ℂ) *
          (kernelFourierCos K (2 * qc) : ℂ))) * (A * e1 y + star A * em1 y) *
          (A ^ 2 * e2 y - star A ^ 2 * em2 y) := funext fun y ↦ by
        change (γc : ℂ) * w₁ 0 y * kw₂x 1 y = _; rw [hkw2 1]; simp only [w₁]; ring
      rw [hq, hprod_deriv]
      have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
      linear_combination (2 * (qc : ℂ) ^ 2 * ((γc : ℂ) * ρ 0 * ψ 1 *
        (kernelFourierCos K (2 * qc) : ℂ)) * ((Complex.normSq A : ℂ) * (A * e1 x + star A * em1 x) +
        3 * (A ^ 3 * Complex.exp (Complex.I * (3 * qc : ℂ) * (x : ℂ)) +
          star A ^ 3 * Complex.exp (-Complex.I * (3 * qc : ℂ) * (x : ℂ))))) * hI2
    · have hq : q12 1 = fun y ↦ ((γc : ℂ) * ρ 1 * ψ 0 * (2 * Complex.I * (qc : ℂ) *
          (kernelFourierCos K (2 * qc) : ℂ))) * (A * e1 y + star A * em1 y) *
          (A ^ 2 * e2 y - star A ^ 2 * em2 y) := funext fun y ↦ by
        change (γc : ℂ) * w₁ 1 y * kw₂x 0 y = _; rw [hkw2 0]; simp only [w₁]; ring
      rw [hq, hprod_deriv]
      have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
      linear_combination (2 * (qc : ℂ) ^ 2 * ((γc : ℂ) * ρ 1 * ψ 0 *
        (kernelFourierCos K (2 * qc) : ℂ)) * ((Complex.normSq A : ℂ) * (A * e1 x + star A * em1 x) +
        3 * (A ^ 3 * Complex.exp (Complex.I * (3 * qc : ℂ) * (x : ℂ)) +
          star A ^ 3 * Complex.exp (-Complex.I * (3 * qc : ℂ) * (x : ℂ))))) * hI2
  have hd_q21 : ∀ i, deriv (q21 i) x =
      -((qc : ℂ) ^ 2 * (γc : ℂ) * (kernelFourierCos K qc : ℂ) *
        (match i with | 0 => ψ₀ 0 * ρ 1 | 1 => ψ₀ 1 * ρ 0) * (B₀ : ℂ) *
        (A * e1 x + star A * em1 x)) +
      (match i with | 0 => (γc : ℂ) * ψ 0 * ρ 1 | 1 => (γc : ℂ) * ψ 1 * ρ 0) *
        ((qc : ℂ) ^ 2 * (kernelFourierCos K qc : ℂ)) *
        ((Complex.normSq A : ℂ) * (A * e1 x + star A * em1 x) -
          3 * (A ^ 3 * Complex.exp (Complex.I * (3 * qc : ℂ) * (x : ℂ)) +
            star A ^ 3 * Complex.exp (-Complex.I * (3 * qc : ℂ) * (x : ℂ)))) := by
    have hprod_deriv : ∀ (C D : ℂ), deriv (fun y : ℝ ↦
        C * (A * e1 y - star A * em1 y) +
        D * (A ^ 2 * e2 y + star A ^ 2 * em2 y) * (A * e1 y - star A * em1 y)) x =
        C * Complex.I * (qc : ℂ) * (A * e1 x + star A * em1 x) +
        D * Complex.I * (qc : ℂ) * (-(Complex.normSq A : ℂ) * (A * e1 x + star A * em1 x) +
          3 * (A ^ 3 * Complex.exp (Complex.I * (3 * qc : ℂ) * (x : ℂ)) +
            star A ^ 3 * Complex.exp (-Complex.I * (3 * qc : ℂ) * (x : ℂ)))) := fun C D ↦ by
      rw [show (fun y : ℝ ↦ C * (A * e1 y - star A * em1 y) +
          D * (A ^ 2 * e2 y + star A ^ 2 * em2 y) * (A * e1 y - star A * em1 y)) = fun y ↦
          (((C * A - D * (Complex.normSq A : ℂ) * A) * e1 y +
            (-(C * star A - D * (Complex.normSq A : ℂ) * star A)) * em1 y) +
            (0 * e2 y + 0 * em2 y) +
            ((D * A ^ 3) * Complex.exp (Complex.I * (3 * qc : ℂ) * (y : ℂ)) +
              (-(D * star A ^ 3)) * Complex.exp (-Complex.I * (3 * qc : ℂ) * (y : ℂ)))) from
          funext fun y ↦ by
            have h := he_mul y
            calc C * (A * e1 y - star A * em1 y) + D * (A ^ 2 * e2 y + star A ^ 2 * em2 y) *
                  (A * e1 y - star A * em1 y)
                = C * (A * e1 y - star A * em1 y) + D * (A ^ 3 * (e1 y * e2 y) -
                    star A ^ 3 * (em1 y * em2 y) - (A * star A) * A * (em1 y * e2 y) +
                    (A * star A) * star A * (e1 y * em2 y)) := by ring
              _ = _ := by rw [h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, hnsq]; ring,
        deriv_three_conj_pairs]
      ring
    intro i; fin_cases i
    · have hq : q21 0 = fun y ↦
          ((γc : ℂ) * ψ₀ 0 * (B₀ : ℂ) *
            (Complex.I * (qc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ 1)) *
            (A * e1 y - star A * em1 y) +
          ((γc : ℂ) * ψ 0 * (Complex.I * (qc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ 1)) *
            (A ^ 2 * e2 y + star A ^ 2 * em2 y) * (A * e1 y - star A * em1 y) := funext fun y ↦ by
        change (γc : ℂ) * w₂ 0 y * kw₁x 1 y = _; rw [hkw1 1]; simp only [w₂]; ring
      rw [hq, hprod_deriv]
      have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
      linear_combination ((qc : ℂ) ^ 2 * (γc : ℂ) * (kernelFourierCos K qc : ℂ) *
        (ψ₀ 0 * ρ 1) * (B₀ : ℂ) * (A * e1 x + star A * em1 x) -
        ((γc : ℂ) * ψ 0 * ρ 1) * ((qc : ℂ) ^ 2 * (kernelFourierCos K qc : ℂ)) *
        ((Complex.normSq A : ℂ) * (A * e1 x + star A * em1 x) -
          3 * (A ^ 3 * Complex.exp (Complex.I * (3 * qc : ℂ) * (x : ℂ)) +
            star A ^ 3 * Complex.exp (-Complex.I * (3 * qc : ℂ) * (x : ℂ))))) * hI2
    · have hq : q21 1 = fun y ↦
          ((γc : ℂ) * ψ₀ 1 * (B₀ : ℂ) *
            (Complex.I * (qc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ 0)) *
            (A * e1 y - star A * em1 y) +
          ((γc : ℂ) * ψ 1 * (Complex.I * (qc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ 0)) *
            (A ^ 2 * e2 y + star A ^ 2 * em2 y) * (A * e1 y - star A * em1 y) := funext fun y ↦ by
        change (γc : ℂ) * w₂ 1 y * kw₁x 0 y = _; rw [hkw1 0]; simp only [w₂]; ring
      rw [hq, hprod_deriv]
      have hI2 : (Complex.I : ℂ) ^ 2 = -1 := Complex.I_sq
      linear_combination ((qc : ℂ) ^ 2 * (γc : ℂ) * (kernelFourierCos K qc : ℂ) *
        (ψ₀ 1 * ρ 0) * (B₀ : ℂ) * (A * e1 x + star A * em1 x) -
        ((γc : ℂ) * ψ 1 * ρ 0) * ((qc : ℂ) ^ 2 * (kernelFourierCos K qc : ℂ)) *
        ((Complex.normSq A : ℂ) * (A * e1 x + star A * em1 x) -
          3 * (A ^ 3 * Complex.exp (Complex.I * (3 * qc : ℂ) * (x : ℂ)) +
            star A ^ 3 * Complex.exp (-Complex.I * (3 * qc : ℂ) * (x : ℂ))))) * hI2
  have hd_q1X_qX1 : ∀ i, deriv (q1X i) x + qX1 i x =
      2 * Complex.I * (qc : ℂ) * (γc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ 0 * ρ 1 *
        (2 * A * A_X * e2 x - 2 * star A * star A_X * em2 x) := by
    have hd_q1X : ∀ i, deriv (q1X i) x =
        2 * Complex.I * (qc : ℂ) * (γc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ 0 * ρ 1 *
          (A * A_X * e2 x - star A * star A_X * em2 x) := fun i ↦ by
      have hq : q1X i = fun y ↦ ((γc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ 0 * ρ 1) *
          (0 * e1 y + 0 * em1 y + (A * A_X * e2 y + star A * star A_X * em2 y) +
            ((A * star A_X + star A * A_X) +
              0 * Complex.exp (Complex.I * (3 * qc : ℂ) * (y : ℂ)) +
              0 * Complex.exp (-Complex.I * (3 * qc : ℂ) * (y : ℂ)))) := by
        fin_cases i <;> ext y
        · change (γc : ℂ) * w₁ 0 y * kw₁X 1 y = _; rw [hkw1X 1]; simp only [w₁]
          have h := he_mul y
          calc (γc : ℂ) * (ρ 0 * (A * e1 y + star A * em1 y)) *
                ((kernelFourierCos K qc : ℂ) * ρ 1 * (A_X * e1 y + star A_X * em1 y))
              = ((γc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ 0 * ρ 1) *
                  (A * A_X * (e1 y * e1 y) + star A * star A_X * (em1 y * em1 y) +
                    A * star A_X * (e1 y * em1 y) + star A * A_X * (em1 y * e1 y)) := by ring
            _ = _ := by
                rw [h.2.2.2.2.2.1, h.2.2.2.2.2.2, h.1, mul_comm (em1 y) (e1 y), h.1]; ring
        · change (γc : ℂ) * w₁ 1 y * kw₁X 0 y = _; rw [hkw1X 0]; simp only [w₁]
          have h := he_mul y
          calc (γc : ℂ) * (ρ 1 * (A * e1 y + star A * em1 y)) *
                ((kernelFourierCos K qc : ℂ) * ρ 0 * (A_X * e1 y + star A_X * em1 y))
              = ((γc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ 0 * ρ 1) *
                  (A * A_X * (e1 y * e1 y) + star A * star A_X * (em1 y * em1 y) +
                    A * star A_X * (e1 y * em1 y) + star A * A_X * (em1 y * e1 y)) := by ring
            _ = _ := by
                rw [h.2.2.2.2.2.1, h.2.2.2.2.2.2, h.1, mul_comm (em1 y) (e1 y), h.1]; ring
      have hd_const_add : deriv (fun y : ℝ ↦
          (0 * e1 y + 0 * em1 y) + (A * A_X * e2 y + star A * star A_X * em2 y) +
          (0 * Complex.exp (Complex.I * (3 * qc : ℂ) * (y : ℂ)) +
            0 * Complex.exp (-Complex.I * (3 * qc : ℂ) * (y : ℂ))) +
          (A * star A_X + star A * A_X)) x =
          Complex.I * (2 * qc : ℂ) * (A * A_X * e2 x - star A * star A_X * em2 x) := by
        rw [deriv_add_const, deriv_three_conj_pairs]; ring
      rw [hq, deriv_const_mul_field,
        show deriv (fun y : ℝ ↦
            0 * e1 y + 0 * em1 y + (A * A_X * e2 y + star A * star A_X * em2 y) +
            (A * star A_X + star A * A_X +
              0 * Complex.exp (Complex.I * (3 * qc : ℂ) * (y : ℂ)) +
              0 * Complex.exp (-Complex.I * (3 * qc : ℂ) * (y : ℂ)))) x =
          deriv (fun y : ℝ ↦
            (0 * e1 y + 0 * em1 y) + (A * A_X * e2 y + star A * star A_X * em2 y) +
            (0 * Complex.exp (Complex.I * (3 * qc : ℂ) * (y : ℂ)) +
              0 * Complex.exp (-Complex.I * (3 * qc : ℂ) * (y : ℂ))) +
            (A * star A_X + star A * A_X)) x from
          congrArg (fun f ↦ deriv f x) (funext fun y ↦ by ring),
        hd_const_add]
      ring
    intro i
    have hqX1 : qX1 i x = 2 * Complex.I * (qc : ℂ) * (γc : ℂ) * (kernelFourierCos K qc : ℂ) *
        ρ 0 * ρ 1 * (A * A_X * e2 x - star A * star A_X * em2 x) := by
      have h := he_mul x
      fin_cases i
      · change (γc : ℂ) * (w₁X 0 x * kw₁x 1 x + w₁ 0 x * deriv (kw₁X 1) x) = _
        rw [hkw1 1, hdkw1X 1]; simp only [w₁, w₁X]
        calc (γc : ℂ) * (ρ 0 * (A_X * e1 x + star A_X * em1 x) *
              (Complex.I * (qc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ 1 *
                (A * e1 x - star A * em1 x)) +
              ρ 0 * (A * e1 x + star A * em1 x) *
                (Complex.I * (qc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ 1 *
                  (A_X * e1 x - star A_X * em1 x)))
            = 2 * Complex.I * (qc : ℂ) * (γc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ 0 * ρ 1 *
                (A * A_X * (e1 x * e1 x) - star A * star A_X * (em1 x * em1 x)) := by ring
          _ = _ := by rw [h.2.2.2.2.2.1, h.2.2.2.2.2.2]
      · change (γc : ℂ) * (w₁X 1 x * kw₁x 0 x + w₁ 1 x * deriv (kw₁X 0) x) = _
        rw [hkw1 0, hdkw1X 0]; simp only [w₁, w₁X]
        calc (γc : ℂ) * (ρ 1 * (A_X * e1 x + star A_X * em1 x) *
              (Complex.I * (qc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ 0 *
                (A * e1 x - star A * em1 x)) +
              ρ 1 * (A * e1 x + star A * em1 x) *
                (Complex.I * (qc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ 0 *
                  (A_X * e1 x - star A_X * em1 x)))
            = 2 * Complex.I * (qc : ℂ) * (γc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ 0 * ρ 1 *
                (A * A_X * (e1 x * e1 x) - star A * star A_X * (em1 x * em1 x)) := by ring
          _ = _ := by rw [h.2.2.2.2.2.1, h.2.2.2.2.2.2]
    rw [hd_q1X i, hqX1]; ring
  have hstI : star Complex.I = -Complex.I := by
    change starRingEnd ℂ Complex.I = _; simp [Complex.conj_I]
  have hr0 : ρ 0 * (AT * e1 x + star AT * em1 x) - 2 * deriv (lw₂X 0) x - lw₁XX 0 x - g2xx 0 x -
      deriv (q12 0) x - deriv (q21 0) x - deriv (q1X 0) x - qX1 0 x =
      orderThreeRhs γc γ₂ u₁bar u₂bar K qc ψ₀₁ ψ₀₂ A AT (2 * A * A_X) B₀ x 0 := by
    rw [hlw1XX0, hdlw2X 0, hg2xx 0, hd_q12 0, hd_q21 0]
    have hqX := hd_q1X_qX1 0
    calc _ = ρ 0 * (AT * e1 x + star AT * em1 x) -
          2 * (2 * Complex.I * (qc : ℂ) *
            ((linearSymbolAt γc u₁bar u₂bar K (2 * qc) *ᵥ
              harmonicVectorPsi γc u₁bar u₂bar K qc) 0 : ℂ) *
            (2 * A * A_X * e2 x - 2 * star A * star A_X * em2 x)) - 0 -
          (-((qc : ℂ) ^ 2 * (γ₂ * u₁bar * kernelFourierCos K qc : ℂ) * ρ 1) *
            (A * e1 x + star A * em1 x)) -
          (-((γc : ℂ) * ρ 0 * ψ 1 * (2 * (qc : ℂ) ^ 2 * (kernelFourierCos K (2 * qc) : ℂ)) *
            ((Complex.normSq A : ℂ) * (A * e1 x + star A * em1 x) +
              3 * (A ^ 3 * Complex.exp (Complex.I * (3 * qc : ℂ) * (x : ℂ)) +
                star A ^ 3 * Complex.exp (-Complex.I * (3 * qc : ℂ) * (x : ℂ)))))) -
          (-((qc : ℂ) ^ 2 * (γc : ℂ) * (kernelFourierCos K qc : ℂ) * (ψ₀ 0 * ρ 1) * (B₀ : ℂ) *
              (A * e1 x + star A * em1 x)) +
            (γc : ℂ) * ψ 0 * ρ 1 * ((qc : ℂ) ^ 2 * (kernelFourierCos K qc : ℂ)) *
              ((Complex.normSq A : ℂ) * (A * e1 x + star A * em1 x) -
                3 * (A ^ 3 * Complex.exp (Complex.I * (3 * qc : ℂ) * (x : ℂ)) +
                  star A ^ 3 * Complex.exp (-Complex.I * (3 * qc : ℂ) * (x : ℂ))))) -
          (deriv (q1X 0) x + qX1 0 x) := by ring
      _ = _ := by
          rw [hqX, orderThreeRhs_def]
          dsimp only [e1, em1, e2, em2]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.ofNat_apply,
            forcingCoeffG₁_def, forcingCoeffG₁₂_def, forcingCoeffG₁₃_def, forcingCoeffG₂_def,
            forcingCoeffG₃_def, Matrix.cons_val_zero, Pi.sub_apply, ρ, ψ, ψ₀, modeVectorRho_0,
            modeVectorRho_1, harmonicVectorPsi_0, harmonicVectorPsi_1, Complex.ofReal_one,
            star_add, star_mul', Complex.star_def, Complex.conj_ofReal, map_one, map_neg,
            map_ofNat, hstI]
          push_cast; ring
  have hr1 : ρ 1 * (AT * e1 x + star AT * em1 x) - 2 * deriv (lw₂X 1) x - lw₁XX 1 x - g2xx 1 x -
      deriv (q12 1) x - deriv (q21 1) x - deriv (q1X 1) x - qX1 1 x =
      orderThreeRhs γc γ₂ u₁bar u₂bar K qc ψ₀₁ ψ₀₂ A AT (2 * A * A_X) B₀ x 1 := by
    rw [hlw1XX1, hdlw2X 1, hg2xx 1, hd_q12 1, hd_q21 1]
    have hqX := hd_q1X_qX1 1
    calc _ = ρ 1 * (AT * e1 x + star AT * em1 x) -
          2 * (2 * Complex.I * (qc : ℂ) *
            ((linearSymbolAt γc u₁bar u₂bar K (2 * qc) *ᵥ
              harmonicVectorPsi γc u₁bar u₂bar K qc) 1 : ℂ) *
            (2 * A * A_X * e2 x - 2 * star A * star A_X * em2 x)) - 0 -
          (-((qc : ℂ) ^ 2 * (γ₂ * u₂bar * kernelFourierCos K qc : ℂ) * ρ 0) *
            (A * e1 x + star A * em1 x)) -
          (-((γc : ℂ) * ρ 1 * ψ 0 * (2 * (qc : ℂ) ^ 2 * (kernelFourierCos K (2 * qc) : ℂ)) *
            ((Complex.normSq A : ℂ) * (A * e1 x + star A * em1 x) +
              3 * (A ^ 3 * Complex.exp (Complex.I * (3 * qc : ℂ) * (x : ℂ)) +
                star A ^ 3 * Complex.exp (-Complex.I * (3 * qc : ℂ) * (x : ℂ)))))) -
          (-((qc : ℂ) ^ 2 * (γc : ℂ) * (kernelFourierCos K qc : ℂ) * (ψ₀ 1 * ρ 0) * (B₀ : ℂ) *
              (A * e1 x + star A * em1 x)) +
            (γc : ℂ) * ψ 1 * ρ 0 * ((qc : ℂ) ^ 2 * (kernelFourierCos K qc : ℂ)) *
              ((Complex.normSq A : ℂ) * (A * e1 x + star A * em1 x) -
                3 * (A ^ 3 * Complex.exp (Complex.I * (3 * qc : ℂ) * (x : ℂ)) +
                  star A ^ 3 * Complex.exp (-Complex.I * (3 * qc : ℂ) * (x : ℂ))))) -
          (deriv (q1X 1) x + qX1 1 x) := by ring
      _ = _ := by
          rw [hqX, orderThreeRhs_def]
          dsimp only [e1, em1, e2, em2]
          simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply, Pi.ofNat_apply,
            forcingCoeffG₁_def, forcingCoeffG₁₂_def, forcingCoeffG₁₃_def, forcingCoeffG₂_def,
            forcingCoeffG₃_def, Matrix.cons_val_one, Matrix.cons_val_zero, Pi.sub_apply, ρ, ψ, ψ₀,
            modeVectorRho_0, modeVectorRho_1, harmonicVectorPsi_0, harmonicVectorPsi_1,
            Complex.ofReal_one, star_add, star_mul', Complex.star_def, Complex.conj_ofReal,
            map_neg, map_ofNat, hstI]
          push_cast; ring
  ext i; fin_cases i
  · exact hr0
  · exact hr1

/-! ### 3. Fredholm Inner Products & Stuart–Landau (`\eqref{eq:A}`, `\eqref{eq:Acoeff}`) -/

/-- Higher harmonics `m ∈ {2, 3}` in `\eqref{eq:GG}` are orthogonal to the adjoint kernel `a`
on `[-L/2, L/2]`. -/
theorem l2InnerProdC_higher_harmonic_adjoint_eq_zero {L : ℝ} (hL : L ≠ 0) {k : ℤ} (hk : k ≠ 0)
    (γc u₂bar : ℝ) (K : ℝ → ℝ) (m : ℤ) (hm : m = 2 ∨ m = 3) (z₁ z₂ : ℂ) (v : Fin 2 → ℂ) :
    let qc : ℝ := 2 * Real.pi * (k : ℝ) / L
    l2InnerProdC L
        (fun x ↦ (z₁ * Complex.exp (Complex.I * (m : ℂ) * (qc : ℂ) * (x : ℂ)) +
          z₂ * Complex.exp (-Complex.I * (m : ℂ) * (qc : ℂ) * (x : ℂ))) • v)
        (fun x ↦ orderTwoAdjoint γc u₂bar qc x K) = 0 := by
  intro qc
  have hm0 : 0 ≤ m := by rcases hm with rfl | rfl <;> norm_num
  have hm1 : m ≠ 1 := by rcases hm with rfl | rfl <;> norm_num
  rw [show (fun x : ℝ ↦ orderTwoAdjoint γc u₂bar qc x K) = fun x : ℝ ↦
      ((1 : ℂ) * Complex.exp (Complex.I * (qc : ℂ) * (x : ℂ)) +
        (1 : ℂ) * Complex.exp (-Complex.I * (qc : ℂ) * (x : ℂ))) •
        fun i ↦ (adjointVectorA γc u₂bar K qc i : ℂ) from funext fun x ↦ by
      simp only [orderTwoAdjoint_def, one_mul],
    l2InnerProdC_conj_pair_adjoint_pair hL hk m hm0]
  simp [hm1]

/-- Exact dot-product identity `-(G₁ ⬝ᵥ a) / 2 = σ` (Equation `\eqref{eq:Acoeff}`). -/
theorem neg_dotProduct_forcingCoeffG₁_adjointVectorA_div_two {γc γ₂ u₁bar u₂bar : ℝ}
    {K : ℝ → ℝ} {qc : ℝ} (hγc : γc ≠ 0) (hu₁ : u₁bar ≠ 0) (hu₂ : u₂bar ≠ 0)
    (hKqc : kernelFourierCos K qc ≠ 0) :
    -(dotProduct (forcingCoeffG₁ γc γ₂ u₁bar u₂bar K qc)
        (adjointVectorA γc u₂bar K qc)) / 2 =
      stuartLandauSigma γc γ₂ qc := by
  simp only [dotProduct, Fin.sum_univ_two, forcingCoeffG₁_def, adjointVectorA_0, adjointVectorA_1,
    Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, modeVectorRho₂_def,
    adjointVectorA₂_def, stuartLandauSigma_def]
  field_simp [hγc, hu₁, hu₂, hKqc]; ring

/-- Exact dot-product identity `(G₁⁽³⁾ ⬝ᵥ a) / 2 = Λ` (Equation `\eqref{eq:Acoeff}`). -/
theorem dotProduct_forcingCoeffG₁₃_adjointVectorA_div_two {γc u₁bar u₂bar : ℝ}
    {K : ℝ → ℝ} {qc : ℝ} (hc : γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K qc ^ 2 = 1) :
    dotProduct (forcingCoeffG₁₃ γc u₁bar u₂bar K qc) (adjointVectorA γc u₂bar K qc) / 2 =
      stuartLandauLambda γc u₁bar u₂bar K qc := by
  have hρa := modeVectorRho₂_mul_adjointVectorA₂ hc
  simp only [dotProduct, Fin.sum_univ_two, forcingCoeffG₁₃_def, adjointVectorA_0,
    adjointVectorA_1, Pi.smul_apply, smul_eq_mul, Pi.sub_apply, Pi.mul_apply, Pi.ofNat_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, stuartLandauLambda_def]
  linear_combination ((1 / 2 : ℝ) * qc ^ 2 * γc * 2 * kernelFourierCos K (2 * qc) *
    harmonicCoeffPsi₁ γc u₁bar u₂bar K qc) * hρa

/-- Exact dot-product identity `-(G₁⁽²⁾ ⬝ᵥ a) / 2 = δ` (Equation `\eqref{eq:Acoeff}`). -/
theorem neg_dotProduct_forcingCoeffG₁₂_adjointVectorA_div_two {γc u₁bar u₂bar : ℝ}
    {K : ℝ → ℝ} {qc ψ₀₁ ψ₀₂ : ℝ} (hγc : γc ≠ 0) (hu₁ : u₁bar ≠ 0) (hu₂ : u₂bar ≠ 0)
    (hKqc : kernelFourierCos K qc ≠ 0) :
    -(dotProduct (forcingCoeffG₁₂ γc u₁bar K qc ψ₀₁ ψ₀₂)
        (adjointVectorA γc u₂bar K qc)) / 2 =
      zeroModeCouplingDelta u₁bar u₂bar qc ψ₀₁ ψ₀₂ := by
  simp only [dotProduct, Fin.sum_univ_two, forcingCoeffG₁₂_def, adjointVectorA_0,
    adjointVectorA_1, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one,
    modeVectorRho₂_def, adjointVectorA₂_def, zeroModeCouplingDelta_def]
  field_simp [hγc, hu₁, hu₂, hKqc]; ring

private theorem orderThree_l2InnerProdC_mode {L : ℝ} (hL : L ≠ 0) {k : ℤ} (hk : k ≠ 0)
    {γc γ₂ u₁bar u₂bar : ℝ} {K : ℝ → ℝ} (ψ₀₁ ψ₀₂ : ℝ) (A AT dXAsq : ℂ) (B₀ : ℝ) :
    let qc : ℝ := 2 * Real.pi * (k : ℝ) / L
    let c1 : Fin 2 → ℂ :=
      AT • (fun i ↦ (modeVectorRho γc u₁bar K qc i : ℂ)) +
        A • (fun i ↦ (forcingCoeffG₁ γc γ₂ u₁bar u₂bar K qc i : ℂ)) +
        (A * (B₀ : ℂ)) • (fun i ↦ (forcingCoeffG₁₂ γc u₁bar K qc ψ₀₁ ψ₀₂ i : ℂ)) +
        ((Complex.normSq A : ℂ) * A) • (fun i ↦ (forcingCoeffG₁₃ γc u₁bar u₂bar K qc i : ℂ))
    let aC : Fin 2 → ℂ := fun i ↦ (adjointVectorA γc u₂bar K qc i : ℂ)
    l2InnerProdC L (orderThreeRhs γc γ₂ u₁bar u₂bar K qc ψ₀₁ ψ₀₂ A AT dXAsq B₀)
        (fun x ↦ orderTwoAdjointMode γc u₂bar qc x K) =
      (L : ℂ) * (∑ i : Fin 2, c1 i * star (aC i)) := by
  intro qc c1 aC
  let t1 : ℝ → Fin 2 → ℂ := fun x ↦
    (Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ)) +
      (0 : ℂ) * Complex.exp (-Complex.I * ((1 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ))) • c1
  let t1' : ℝ → Fin 2 → ℂ := fun x ↦
    ((0 : ℂ) * Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ)) +
      Complex.exp (-Complex.I * ((1 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ))) • (fun i ↦ star (c1 i))
  let t2 : ℝ → Fin 2 → ℂ := fun x ↦
    (dXAsq * Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ)) +
      (0 : ℂ) * Complex.exp (-Complex.I * ((2 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ))) •
      forcingCoeffG₂ γc u₁bar u₂bar K qc
  let t2' : ℝ → Fin 2 → ℂ := fun x ↦
    ((0 : ℂ) * Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ)) +
      star dXAsq * Complex.exp (-Complex.I * ((2 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ))) •
      (fun i ↦ star (forcingCoeffG₂ γc u₁bar u₂bar K qc i))
  let t3 : ℝ → Fin 2 → ℂ := fun x ↦
    (A ^ 3 * Complex.exp (Complex.I * ((3 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ)) +
      star A ^ 3 * Complex.exp (-Complex.I * ((3 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ))) •
      (fun i ↦ (forcingCoeffG₃ γc u₁bar u₂bar K qc i : ℂ))
  have hsplit : orderThreeRhs γc γ₂ u₁bar u₂bar K qc ψ₀₁ ψ₀₂ A AT dXAsq B₀ =
      (((t1 + t1') + t2) + t2') + t3 := by
    ext x i; simp only [orderThreeRhs_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      t1, t1', t2, t2', t3, c1, Int.cast_ofNat, Int.cast_one, mul_one, mul_assoc]
    simp only [star_mul']; ring
  have hc1 : Continuous t1 :=
    ((continuous_cexp_mode _).add (continuous_const.mul (continuous_cexp_mode _))).smul
      continuous_const
  have hc1' : Continuous t1' :=
    ((continuous_const.mul (continuous_cexp_mode _)).add (continuous_cexp_mode _)).smul
      continuous_const
  have hc2 : Continuous t2 :=
    ((continuous_const.mul (continuous_cexp_mode _)).add
      (continuous_const.mul (continuous_cexp_mode _))).smul continuous_const
  have hc2' : Continuous t2' :=
    ((continuous_const.mul (continuous_cexp_mode _)).add
      (continuous_const.mul (continuous_cexp_mode _))).smul continuous_const
  have hc3 : Continuous t3 :=
    ((continuous_const.mul (continuous_cexp_mode _)).add
      (continuous_const.mul (continuous_cexp_mode _))).smul continuous_const
  have hca : Continuous (fun x ↦ orderTwoAdjointMode γc u₂bar qc x K) :=
    (continuous_cexp_mode _).smul continuous_const
  rw [hsplit, l2InnerProdC_add_left L (((hc1.add hc1').add hc2).add hc2') hc3 hca,
    l2InnerProdC_add_left L ((hc1.add hc1').add hc2) hc2' hca,
    l2InnerProdC_add_left L (hc1.add hc1') hc2 hca,
    l2InnerProdC_add_left L hc1 hc1' hca]
  simp only [orderTwoAdjointMode_def]
  have i1 := l2InnerProdC_conj_pair_adjointMode hL hk 1 zero_le_one 1 0 c1 aC
  have i1' := l2InnerProdC_conj_pair_adjointMode hL hk 1 zero_le_one 0 1 (fun i ↦ star (c1 i)) aC
  have i2 := l2InnerProdC_conj_pair_adjointMode hL hk 2 (by norm_num) dXAsq 0
    (forcingCoeffG₂ γc u₁bar u₂bar K qc) aC
  have i2' := l2InnerProdC_conj_pair_adjointMode hL hk 2 (by norm_num) 0 (star dXAsq)
    (fun i ↦ star (forcingCoeffG₂ γc u₁bar u₂bar K qc i)) aC
  have i3 := l2InnerProdC_conj_pair_adjointMode hL hk 3 (by norm_num) (A ^ 3) (star A ^ 3)
    (fun i ↦ (forcingCoeffG₃ γc u₁bar u₂bar K qc i : ℂ)) aC
  simp only [one_mul, zero_mul, ↓reduceIte, show (2 : ℤ) ≠ 1 by decide,
    show (3 : ℤ) ≠ 1 by decide] at i1 i1' i2 i2' i3
  change l2InnerProdC L t1 _ + l2InnerProdC L t1' _ + l2InnerProdC L t2 _ +
      l2InnerProdC L t2' _ + l2InnerProdC L t3 _ = _
  rw [show t1 = fun x : ℝ ↦
      (Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ)) + 0) • c1 from
      funext fun x ↦ by simp [t1], i1,
    show t1' = fun x : ℝ ↦
      (0 + Complex.exp (-Complex.I * ((1 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ))) •
      (fun i ↦ star (c1 i)) from funext fun x ↦ by simp [t1'], i1',
    show t2 = fun x : ℝ ↦
      (dXAsq * Complex.exp (Complex.I * ((2 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ)) + 0) •
      forcingCoeffG₂ γc u₁bar u₂bar K qc from funext fun x ↦ by simp [t2], i2,
    show t2' = fun x : ℝ ↦
      (0 + star dXAsq * Complex.exp (-Complex.I * ((2 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ))) •
      (fun i ↦ star (forcingCoeffG₂ γc u₁bar u₂bar K qc i)) from funext fun x ↦ by simp [t2'], i2',
    show t3 = fun x : ℝ ↦
      (A ^ 3 * Complex.exp (Complex.I * ((3 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ)) +
      star A ^ 3 * Complex.exp (-Complex.I * ((3 : ℤ) : ℂ) * (qc : ℂ) * (x : ℂ))) •
      (fun i ↦ (forcingCoeffG₃ γc u₁bar u₂bar K qc i : ℂ)) from funext fun x ↦ by simp [t3], i3]
  ring

/-- Order-`ε³` Fredholm solvability equivalence (`\eqref{eq:A}`):
`⟨G, a_+⟩_{L²} = 0 ↔ A_T = σ A - Λ |A|² A + δ A B₀`. -/
theorem orderThree_fredholm_iff {L : ℝ} (hL : L ≠ 0) {k : ℤ} (hk : k ≠ 0)
    {γc u₁bar u₂bar : ℝ} {K : ℝ → ℝ}
    (hc : γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K (2 * Real.pi * (k : ℝ) / L) ^ 2 = 1)
    (γ₂ ψ₀₁ ψ₀₂ : ℝ) (A AT dXAsq : ℂ) (B₀ : ℝ) :
    let qc : ℝ := 2 * Real.pi * (k : ℝ) / L
    l2InnerProdC L (orderThreeRhs γc γ₂ u₁bar u₂bar K qc ψ₀₁ ψ₀₂ A AT dXAsq B₀)
        (fun x ↦ orderTwoAdjointMode γc u₂bar qc x K) = 0 ↔
      AT = (stuartLandauSigma γc γ₂ qc : ℂ) * A -
        (stuartLandauLambda γc u₁bar u₂bar K qc : ℂ) * ((Complex.normSq A : ℝ) : ℂ) * A +
        (zeroModeCouplingDelta u₁bar u₂bar qc ψ₀₁ ψ₀₂ : ℂ) * A * (B₀ : ℂ) := by
  intro qc
  obtain ⟨hγc, hu₁, hu₂, hKqc⟩ := critical_ne_zero hc
  rw [orderThree_l2InnerProdC_mode hL hk ψ₀₁ ψ₀₂ A AT dXAsq B₀]
  have hρ : (∑ i : Fin 2, (modeVectorRho γc u₁bar K qc i : ℂ) *
      star (adjointVectorA γc u₂bar K qc i : ℂ)) = 2 := by
    have h := dotProduct_modeVectorRho_adjointVectorA hc
    simp only [dotProduct, Fin.sum_univ_two] at h
    simp only [Fin.sum_univ_two, Complex.star_def, Complex.conj_ofReal]; exact_mod_cast h
  have hg1 : (∑ i : Fin 2, (forcingCoeffG₁ γc γ₂ u₁bar u₂bar K qc i : ℂ) *
      star (adjointVectorA γc u₂bar K qc i : ℂ)) = -2 * (stuartLandauSigma γc γ₂ qc : ℂ) := by
    have h := neg_dotProduct_forcingCoeffG₁_adjointVectorA_div_two hγc hu₁ hu₂ hKqc (γ₂ := γ₂)
    simp only [dotProduct, Fin.sum_univ_two] at h
    simp only [Fin.sum_univ_two, Complex.star_def, Complex.conj_ofReal]
    have hC : -((forcingCoeffG₁ γc γ₂ u₁bar u₂bar K qc 0 : ℂ) *
        (adjointVectorA γc u₂bar K qc 0 : ℂ) +
        (forcingCoeffG₁ γc γ₂ u₁bar u₂bar K qc 1 : ℂ) *
        (adjointVectorA γc u₂bar K qc 1 : ℂ)) / 2 =
        (stuartLandauSigma γc γ₂ qc : ℂ) := by exact_mod_cast h
    linear_combination -2 * hC
  have hg12 : (∑ i : Fin 2, (forcingCoeffG₁₂ γc u₁bar K qc ψ₀₁ ψ₀₂ i : ℂ) *
      star (adjointVectorA γc u₂bar K qc i : ℂ)) =
      -2 * (zeroModeCouplingDelta u₁bar u₂bar qc ψ₀₁ ψ₀₂ : ℂ) := by
    have h := neg_dotProduct_forcingCoeffG₁₂_adjointVectorA_div_two hγc hu₁ hu₂ hKqc
      (ψ₀₁ := ψ₀₁) (ψ₀₂ := ψ₀₂)
    simp only [dotProduct, Fin.sum_univ_two] at h
    simp only [Fin.sum_univ_two, Complex.star_def, Complex.conj_ofReal]
    have hC : -((forcingCoeffG₁₂ γc u₁bar K qc ψ₀₁ ψ₀₂ 0 : ℂ) *
        (adjointVectorA γc u₂bar K qc 0 : ℂ) +
        (forcingCoeffG₁₂ γc u₁bar K qc ψ₀₁ ψ₀₂ 1 : ℂ) *
        (adjointVectorA γc u₂bar K qc 1 : ℂ)) / 2 =
        (zeroModeCouplingDelta u₁bar u₂bar qc ψ₀₁ ψ₀₂ : ℂ) := by exact_mod_cast h
    linear_combination -2 * hC
  have hg13 : (∑ i : Fin 2, (forcingCoeffG₁₃ γc u₁bar u₂bar K qc i : ℂ) *
      star (adjointVectorA γc u₂bar K qc i : ℂ)) =
      2 * (stuartLandauLambda γc u₁bar u₂bar K qc : ℂ) := by
    have h := dotProduct_forcingCoeffG₁₃_adjointVectorA_div_two hc
    simp only [dotProduct, Fin.sum_univ_two] at h
    simp only [Fin.sum_univ_two, Complex.star_def, Complex.conj_ofReal]
    have hC : ((forcingCoeffG₁₃ γc u₁bar u₂bar K qc 0 : ℂ) *
        (adjointVectorA γc u₂bar K qc 0 : ℂ) +
        (forcingCoeffG₁₃ γc u₁bar u₂bar K qc 1 : ℂ) *
        (adjointVectorA γc u₂bar K qc 1 : ℂ)) / 2 =
        (stuartLandauLambda γc u₁bar u₂bar K qc : ℂ) := by exact_mod_cast h
    linear_combination 2 * hC
  have hsum : (∑ i : Fin 2, (AT * (modeVectorRho γc u₁bar K qc i : ℂ) +
      A * (forcingCoeffG₁ γc γ₂ u₁bar u₂bar K qc i : ℂ) +
      A * (B₀ : ℂ) * (forcingCoeffG₁₂ γc u₁bar K qc ψ₀₁ ψ₀₂ i : ℂ) +
      (Complex.normSq A : ℂ) * A * (forcingCoeffG₁₃ γc u₁bar u₂bar K qc i : ℂ)) *
      star (adjointVectorA γc u₂bar K qc i : ℂ)) =
      2 * (AT - ((stuartLandauSigma γc γ₂ qc : ℂ) * A -
        (stuartLandauLambda γc u₁bar u₂bar K qc : ℂ) * ((Complex.normSq A : ℝ) : ℂ) * A +
        (zeroModeCouplingDelta u₁bar u₂bar qc ψ₀₁ ψ₀₂ : ℂ) * A * (B₀ : ℂ))) := by
    simp only [Fin.sum_univ_two] at hρ hg1 hg12 hg13 ⊢
    linear_combination AT * hρ + A * hg1 + (A * (B₀ : ℂ)) * hg12 +
      ((Complex.normSq A : ℂ) * A) * hg13
  have hsum' : (∑ i : Fin 2, ((AT • (fun j ↦ (modeVectorRho γc u₁bar K qc j : ℂ)) +
      A • (fun j ↦ (forcingCoeffG₁ γc γ₂ u₁bar u₂bar K qc j : ℂ)) +
      (A * (B₀ : ℂ)) • (fun j ↦ (forcingCoeffG₁₂ γc u₁bar K qc ψ₀₁ ψ₀₂ j : ℂ)) +
      ((Complex.normSq A : ℂ) * A) • (fun j ↦ (forcingCoeffG₁₃ γc u₁bar u₂bar K qc j : ℂ))) i) *
      star (adjointVectorA γc u₂bar K qc i : ℂ)) =
      2 * (AT - ((stuartLandauSigma γc γ₂ qc : ℂ) * A -
        (stuartLandauLambda γc u₁bar u₂bar K qc : ℂ) * ((Complex.normSq A : ℝ) : ℂ) * A +
        (zeroModeCouplingDelta u₁bar u₂bar qc ψ₀₁ ψ₀₂ : ℂ) * A * (B₀ : ℂ))) := by
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hsum
  rw [hsum']
  have hL2 : (L : ℂ) * 2 ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hL) two_ne_zero
  calc (L : ℂ) * (2 * _) = 0 ↔ ((L : ℂ) * 2) * _ = 0 := by ring_nf
    _ ↔ _ = 0 := mul_eq_zero_iff_left hL2
    _ ↔ _ := sub_eq_zero

/-- Linear Stuart–Landau coefficient `σ` in the stable regime (`γ⁽²⁾ = -γ_c`,
`\eqref{eq:coefficients_ampl_eq}`). -/
theorem stuartLandauSigma_stable {γc qc : ℝ} (hγc : γc ≠ 0) :
    stuartLandauSigma γc (-γc) qc = -(qc ^ 2) := by
  rw [stuartLandauSigma_def]
  field_simp [hγc]

/-- Linear Stuart–Landau coefficient `σ` in the unstable regime (`γ⁽²⁾ = γ_c`,
`\eqref{eq:coefficients_ampl_eq}`). -/
theorem stuartLandauSigma_unstable {γc qc : ℝ} (hγc : γc ≠ 0) :
    stuartLandauSigma γc γc qc = qc ^ 2 := by
  rw [stuartLandauSigma_def]
  field_simp [hγc]

/-- Exact `ε := √|(γ - γ_c) / γ_c|` expansion `\eqref{eq:expgamma}` and linear Stuart–Landau
coefficient `\eqref{eq:coefficients_ampl_eq}` across both stable (`γ_c⁻ < γ < γ_c⁺`) and unstable
(`γ < γ_c⁻` or `γ > γ_c⁺`) regimes. -/
theorem gamma_eps_expansion_stable_unstable {γ γc qc : ℝ} (hγc : γc ≠ 0) :
    let ε : ℝ := Real.sqrt |(γ - γc) / γc|
    ((γ - γc) / γc ≤ 0 → γ = γc + ε ^ 2 * (-γc) ∧ stuartLandauSigma γc (-γc) qc = -(qc ^ 2)) ∧
    (0 ≤ (γ - γc) / γc → γ = γc + ε ^ 2 * γc ∧ stuartLandauSigma γc γc qc = qc ^ 2) ∧
    (0 < γc → -γc < γ → γ < γc →
      γ = γc + ε ^ 2 * (-γc) ∧ stuartLandauSigma γc (-γc) qc = -(qc ^ 2)) ∧
    (0 < γc → γc < γ → γ = γc + ε ^ 2 * γc ∧ stuartLandauSigma γc γc qc = qc ^ 2) ∧
    (γc < 0 → γc < γ → γ < -γc →
      γ = γc + ε ^ 2 * (-γc) ∧ stuartLandauSigma γc (-γc) qc = -(qc ^ 2)) ∧
    (γc < 0 → γ < γc → γ = γc + ε ^ 2 * γc ∧ stuartLandauSigma γc γc qc = qc ^ 2) := by
  intro ε
  have hsq : ε ^ 2 = |(γ - γc) / γc| := Real.sq_sqrt (abs_nonneg _)
  have hstab : (γ - γc) / γc ≤ 0 →
      γ = γc + ε ^ 2 * (-γc) ∧ stuartLandauSigma γc (-γc) qc = -(qc ^ 2) := fun h ↦ by
    rw [hsq, abs_of_nonpos h]
    refine ⟨?_, stuartLandauSigma_stable hγc⟩
    field_simp [hγc]; ring
  have hunstab : 0 ≤ (γ - γc) / γc →
      γ = γc + ε ^ 2 * γc ∧ stuartLandauSigma γc γc qc = qc ^ 2 := fun h ↦ by
    rw [hsq, abs_of_nonneg h]
    refine ⟨?_, stuartLandauSigma_unstable hγc⟩
    field_simp [hγc]; ring
  refine ⟨hstab, hunstab, ?_, ?_, ?_, ?_⟩
  · intro hpos _ hlt
    exact hstab (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hlt.le) hpos.le)
  · intro hpos hgt
    exact hunstab (div_nonneg (sub_nonneg.mpr hgt.le) hpos.le)
  · intro hneg hgt _
    exact hstab (div_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hgt.le) hneg.le)
  · intro hneg hlt
    exact hunstab (div_nonneg_of_nonpos (sub_nonpos.mpr hlt.le) hneg.le)

end Papers.arxiv_2305_14954
