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

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2305_14954.Defs
public import Papers.arxiv_2305_14954.WeaklyNonlinearOps
public import Papers.arxiv_2305_14954.WeaklyNonlinearOrderTwo

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FinCases
import TauCeti.Analysis.Calculus.PeriodicDeriv

/-!
# Weakly Nonlinear Analysis: Order `ε⁴` Zero Mode and Amplitude System Classification

Formalizes the order `ε⁴` solvability calculation and the `ū₁ ≠ ū₂` vs `ū₁ = ū₂`
classification in Theorem `\ref{t:theorem}` of `arXiv:2305.14954`:

1. **Zero spatial average of `∂ₓ` terms** (`\eqref{eq:eps4}`): `integral_deriv_periodic_eq_zero`
   and `orderFour_deriv_terms_integral_zero`.
2. **Zero-mode solvability residual** (`\eqref{eq:dtB0}`): `orderFourZeroModeRhs` and
   `orderFour_zero_mode_average_eq` showing that the spatial average of the non-`∂ₓ` terms in
   `\eqref{eq:eps4}` equals `L * orderFourZeroModeRhs`.
3. **Amplitude-system classification** (`\eqref{eq:A2}`, `\eqref{eq:AB2}`, `\eqref{eq:Bcoeff}`):
   `orderFour_unequal_density_stuartLandau`,
   `orderFour_unequal_density_equal_psi_forces_B0XX_zero`, `orderFour_equal_density_delta_div`,
   `orderFour_equal_density_rows_eq`, `orderFour_equal_density_vec_eq_zero_iff`,
   `orderFour_equal_density_coupled_iff`, and `orderFour_equal_density_coupled_vec_iff`.

All results are proved under standard Lean axioms.

## Source correspondence

* `main.tex` (`\label{sec:wnl_analysis}`, lines 791--820).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Complex Matrix
open scoped Interval

namespace Papers.arxiv_2305_14954

private theorem continuous_cexp_mode (c : ℂ) :
    Continuous (fun x : ℝ ↦ Complex.exp (c * (x : ℂ))) :=
  Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)

private theorem iteratedDeriv_two_const_mul (c : ℝ) (f : ℝ → ℝ) (x : ℝ) :
    iteratedDeriv 2 (fun y ↦ c * f y) x = c * iteratedDeriv 2 f x := by
  have hd : deriv (fun y ↦ c * f y) = fun y ↦ c * deriv f y := by
    ext y; exact deriv_const_mul_field c
  rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, hd,
    deriv_const_mul_field, iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero]

/-! ### 1. Spatial Average of Order-`ε⁴` Derivative Terms -/

/-- Any `L`-periodic `C¹` function has zero derivative integral over `[-L/2, L/2]`. -/
theorem integral_deriv_periodic_eq_zero {L : ℝ} {f f' : ℝ → ℝ} (hf : Function.Periodic f L)
    (hd : ∀ x, HasDerivAt f (f' x) x) (hc : Continuous f') :
    ∫ x in (-L / 2)..(L / 2), f' x = 0 := by
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hd x)
      hc.continuousOn.intervalIntegrable,
    show L / 2 = -L / 2 + L by ring, hf (-L / 2), sub_self]

/-- Every `∂ₓ(...)` term in the order-`ε⁴` equation `\eqref{eq:eps4}` (including all `w₃` terms)
has zero spatial integral over `[-L/2, L/2]` for `L`-periodic functions. -/
theorem orderFour_deriv_terms_integral_zero {L γc γ₂ u₁bar u₂bar : ℝ} {K : ℝ → ℝ}
    (hK : IsSymmetricCompactKernel 1 K)
    {w₁ w₂ w₃ w₁X w₂X w₃X : Fin 2 → ℝ → ℝ}
    (hp₁ : ∀ i, Function.Periodic (w₁ i) L) (hp₂ : ∀ i, Function.Periodic (w₂ i) L)
    (hp₃ : ∀ i, Function.Periodic (w₃ i) L) (hp₁X : ∀ i, Function.Periodic (w₁X i) L)
    (hp₂X : ∀ i, Function.Periodic (w₂X i) L) (hp₃X : ∀ i, Function.Periodic (w₃X i) L)
    (hc₁ : ∀ i, ContDiff ℝ 2 (w₁ i)) (hc₂ : ∀ i, ContDiff ℝ 2 (w₂ i))
    (hc₃ : ∀ i, ContDiff ℝ 2 (w₃ i)) (hc₁X : ∀ i, ContDiff ℝ 1 (w₁X i))
    (hc₂X : ∀ i, ContDiff ℝ 1 (w₂X i)) (hc₃X : ∀ i, ContDiff ℝ 1 (w₃X i)) :
    let d_lin3X : Fin 2 → ℝ → ℝ := fun i x ↦ match i with
      | 0 => -2 * deriv (fun y ↦ (linearAdvectionOp γc u₁bar u₂bar K (w₃X 0) (w₃X 1) y).1) x
      | 1 => -2 * deriv (fun y ↦ (linearAdvectionOp γc u₁bar u₂bar K (w₃X 0) (w₃X 1) y).2) x
    let d_g2_2 : Fin 2 → ℝ → ℝ := fun i x ↦ match i with
      | 0 => -(γ₂ * u₁bar) * deriv (deriv (periodicKernelConv 1 K (w₂ 1))) x
      | 1 => -(γ₂ * u₂bar) * deriv (deriv (periodicKernelConv 1 K (w₂ 0))) x
    let d_g2_1X : Fin 2 → ℝ → ℝ := fun i x ↦ match i with
      | 0 => -(2 * γ₂ * u₁bar) * deriv (periodicKernelConv 1 K (w₁X 1)) x
      | 1 => -(2 * γ₂ * u₂bar) * deriv (periodicKernelConv 1 K (w₁X 0)) x
    let d_q13 : Fin 2 → ℝ → ℝ := fun i x ↦ match i with
      | 0 => -deriv (fun y ↦ γc * w₁ 0 y * deriv (periodicKernelConv 1 K (w₃ 1)) y) x
      | 1 => -deriv (fun y ↦ γc * w₁ 1 y * deriv (periodicKernelConv 1 K (w₃ 0)) y) x
    let d_q31 : Fin 2 → ℝ → ℝ := fun i x ↦ match i with
      | 0 => -deriv (fun y ↦ γc * w₃ 0 y * deriv (periodicKernelConv 1 K (w₁ 1)) y) x
      | 1 => -deriv (fun y ↦ γc * w₃ 1 y * deriv (periodicKernelConv 1 K (w₁ 0)) y) x
    let d_q22 : Fin 2 → ℝ → ℝ := fun i x ↦ match i with
      | 0 => -deriv (fun y ↦ γc * w₂ 0 y * deriv (periodicKernelConv 1 K (w₂ 1)) y) x
      | 1 => -deriv (fun y ↦ γc * w₂ 1 y * deriv (periodicKernelConv 1 K (w₂ 0)) y) x
    let d_q12X : Fin 2 → ℝ → ℝ := fun i x ↦ match i with
      | 0 => -deriv (fun y ↦ γc * w₁ 0 y * periodicKernelConv 1 K (w₂X 1) y) x
      | 1 => -deriv (fun y ↦ γc * w₁ 1 y * periodicKernelConv 1 K (w₂X 0) y) x
    let d_q21X : Fin 2 → ℝ → ℝ := fun i x ↦ match i with
      | 0 => -deriv (fun y ↦ γc * w₂ 0 y * periodicKernelConv 1 K (w₁X 1) y) x
      | 1 => -deriv (fun y ↦ γc * w₂ 1 y * periodicKernelConv 1 K (w₁X 0) y) x
    let d_qg2 : Fin 2 → ℝ → ℝ := fun i x ↦ match i with
      | 0 => -deriv (fun y ↦ γ₂ * w₁ 0 y * deriv (periodicKernelConv 1 K (w₁ 1)) y) x
      | 1 => -deriv (fun y ↦ γ₂ * w₁ 1 y * deriv (periodicKernelConv 1 K (w₁ 0)) y) x
    ∀ i : Fin 2,
      (∫ x in (-L / 2)..(L / 2), d_lin3X i x) = 0 ∧
      (∫ x in (-L / 2)..(L / 2), d_g2_2 i x) = 0 ∧
      (∫ x in (-L / 2)..(L / 2), d_g2_1X i x) = 0 ∧
      (∫ x in (-L / 2)..(L / 2), d_q13 i x) = 0 ∧
      (∫ x in (-L / 2)..(L / 2), d_q31 i x) = 0 ∧
      (∫ x in (-L / 2)..(L / 2), d_q22 i x) = 0 ∧
      (∫ x in (-L / 2)..(L / 2), d_q12X i x) = 0 ∧
      (∫ x in (-L / 2)..(L / 2), d_q21X i x) = 0 ∧
      (∫ x in (-L / 2)..(L / 2), d_qg2 i x) = 0 := by
  have kill_deriv : ∀ (f : ℝ → ℝ), Function.Periodic f L → ContDiff ℝ 1 f →
      (∫ x in (-L / 2)..(L / 2), deriv f x) = 0 := fun f hpf hcf ↦
    integral_deriv_periodic_eq_zero hpf (fun x ↦ (hcf.differentiable one_ne_zero x).hasDerivAt)
      (hcf.continuous_deriv le_rfl)
  have kill_neg_deriv : ∀ (c : ℝ) (f : ℝ → ℝ), Function.Periodic f L → ContDiff ℝ 1 f →
      (∫ x in (-L / 2)..(L / 2), c * deriv f x) = 0 := fun c f hpf hcf ↦ by
    rw [intervalIntegral.integral_const_mul, kill_deriv f hpf hcf, mul_zero]
  have kill_neg : ∀ (f : ℝ → ℝ), Function.Periodic f L → ContDiff ℝ 1 f →
      (∫ x in (-L / 2)..(L / 2), -deriv f x) = 0 := fun f hpf hcf ↦ by
    rw [intervalIntegral.integral_neg, kill_deriv f hpf hcf, neg_zero]
  have hcK1 : ∀ (g : ℝ → ℝ), ContDiff ℝ 1 g → ContDiff ℝ 1 (periodicKernelConv 1 K g) :=
    fun g hg ↦ contDiff_periodicKernelConv zero_le_one hK.integrable hg
  have hcKd : ∀ (g : ℝ → ℝ), ContDiff ℝ 2 g → ContDiff ℝ 1 (deriv (periodicKernelConv 1 K g)) :=
    fun g hg ↦ (contDiff_succ_iff_deriv.mp
      (contDiff_periodicKernelConv zero_le_one hK.integrable hg)).2.2
  have hc1_le : ∀ (g : ℝ → ℝ), ContDiff ℝ 2 g → ContDiff ℝ 1 g :=
    fun g hg ↦ hg.of_le (by decide)
  have per_mul_c : ∀ (c : ℝ) {f : ℝ → ℝ}, Function.Periodic f L →
      Function.Periodic (fun x ↦ c * f x) L := fun c _ hf x ↦ by simp [hf x]
  intro d_lin3X d_g2_2 d_g2_1X d_q13 d_q31 d_q22 d_q12X d_q21X d_qg2 i
  fin_cases i
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact kill_neg_deriv (-2) _
        ((hp₃X 0).add (per_mul_c _ (periodicKernelConv_periodic K (hp₃X 1))))
        (ContDiff.add (hc₃X 0) (ContDiff.mul contDiff_const (hcK1 _ (hc₃X 1))))
    · exact kill_neg_deriv _ _ (Function.Periodic.deriv (periodicKernelConv_periodic K (hp₂ 1)))
        (hcKd _ (hc₂ 1))
    · exact kill_neg_deriv _ _ (periodicKernelConv_periodic K (hp₁X 1)) (hcK1 _ (hc₁X 1))
    · exact kill_neg _ ((per_mul_c _ (hp₁ 0)).mul
          (Function.Periodic.deriv (periodicKernelConv_periodic K (hp₃ 1))))
        (ContDiff.mul (ContDiff.mul contDiff_const (hc1_le _ (hc₁ 0))) (hcKd _ (hc₃ 1)))
    · exact kill_neg _ ((per_mul_c _ (hp₃ 0)).mul
          (Function.Periodic.deriv (periodicKernelConv_periodic K (hp₁ 1))))
        (ContDiff.mul (ContDiff.mul contDiff_const (hc1_le _ (hc₃ 0))) (hcKd _ (hc₁ 1)))
    · exact kill_neg _ ((per_mul_c _ (hp₂ 0)).mul
          (Function.Periodic.deriv (periodicKernelConv_periodic K (hp₂ 1))))
        (ContDiff.mul (ContDiff.mul contDiff_const (hc1_le _ (hc₂ 0))) (hcKd _ (hc₂ 1)))
    · exact kill_neg _ ((per_mul_c _ (hp₁ 0)).mul (periodicKernelConv_periodic K (hp₂X 1)))
        (ContDiff.mul (ContDiff.mul contDiff_const (hc1_le _ (hc₁ 0))) (hcK1 _ (hc₂X 1)))
    · exact kill_neg _ ((per_mul_c _ (hp₂ 0)).mul (periodicKernelConv_periodic K (hp₁X 1)))
        (ContDiff.mul (ContDiff.mul contDiff_const (hc1_le _ (hc₂ 0))) (hcK1 _ (hc₁X 1)))
    · exact kill_neg _ ((per_mul_c _ (hp₁ 0)).mul
          (Function.Periodic.deriv (periodicKernelConv_periodic K (hp₁ 1))))
        (ContDiff.mul (ContDiff.mul contDiff_const (hc1_le _ (hc₁ 0))) (hcKd _ (hc₁ 1)))
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact kill_neg_deriv (-2) _
        ((hp₃X 1).add (per_mul_c _ (periodicKernelConv_periodic K (hp₃X 0))))
        (ContDiff.add (hc₃X 1) (ContDiff.mul contDiff_const (hcK1 _ (hc₃X 0))))
    · exact kill_neg_deriv _ _ (Function.Periodic.deriv (periodicKernelConv_periodic K (hp₂ 0)))
        (hcKd _ (hc₂ 0))
    · exact kill_neg_deriv _ _ (periodicKernelConv_periodic K (hp₁X 0)) (hcK1 _ (hc₁X 0))
    · exact kill_neg _ ((per_mul_c _ (hp₁ 1)).mul
          (Function.Periodic.deriv (periodicKernelConv_periodic K (hp₃ 0))))
        (ContDiff.mul (ContDiff.mul contDiff_const (hc1_le _ (hc₁ 1))) (hcKd _ (hc₃ 0)))
    · exact kill_neg _ ((per_mul_c _ (hp₃ 1)).mul
          (Function.Periodic.deriv (periodicKernelConv_periodic K (hp₁ 0))))
        (ContDiff.mul (ContDiff.mul contDiff_const (hc1_le _ (hc₃ 1))) (hcKd _ (hc₁ 0)))
    · exact kill_neg _ ((per_mul_c _ (hp₂ 1)).mul
          (Function.Periodic.deriv (periodicKernelConv_periodic K (hp₂ 0))))
        (ContDiff.mul (ContDiff.mul contDiff_const (hc1_le _ (hc₂ 1))) (hcKd _ (hc₂ 0)))
    · exact kill_neg _ ((per_mul_c _ (hp₁ 1)).mul (periodicKernelConv_periodic K (hp₂X 0)))
        (ContDiff.mul (ContDiff.mul contDiff_const (hc1_le _ (hc₁ 1))) (hcK1 _ (hc₂X 0)))
    · exact kill_neg _ ((per_mul_c _ (hp₂ 1)).mul (periodicKernelConv_periodic K (hp₁X 0)))
        (ContDiff.mul (ContDiff.mul contDiff_const (hc1_le _ (hc₂ 1))) (hcK1 _ (hc₁X 0)))
    · exact kill_neg _ ((per_mul_c _ (hp₁ 1)).mul
          (Function.Periodic.deriv (periodicKernelConv_periodic K (hp₁ 0))))
        (ContDiff.mul (ContDiff.mul contDiff_const (hc1_le _ (hc₁ 1))) (hcKd _ (hc₁ 0)))

/-! ### 2. Order `ε⁴` Zero-Mode Solvability Equation (`\eqref{eq:dtB0}`) -/

/-- Zero-mode solvability residual of `\eqref{eq:dtB0}`:
`ψ₀ B₀_T - L_sym(0) ψ₀ B₀_{XX} + (1 / ū₁) ![1, 1] (|A|²)_{XX}`. -/
def orderFourZeroModeRhs (γc u₁bar u₂bar : ℝ) (K : ℝ → ℝ)
    (ψ₀₁ ψ₀₂ B₀T B₀XX normSqAXX : ℝ) : Fin 2 → ℝ :=
  ![ψ₀₁ * B₀T - (ψ₀₁ + γc * u₁bar * kernelFourierCos K 0 * ψ₀₂) * B₀XX +
      (1 / u₁bar) * normSqAXX,
    ψ₀₂ * B₀T - (γc * u₂bar * kernelFourierCos K 0 * ψ₀₁ + ψ₀₂) * B₀XX +
      (1 / u₁bar) * normSqAXX]

/-- Definitional unfolding of `orderFourZeroModeRhs`. -/
theorem orderFourZeroModeRhs_def (γc u₁bar u₂bar : ℝ) (K : ℝ → ℝ)
    (ψ₀₁ ψ₀₂ B₀T B₀XX normSqAXX : ℝ) :
    orderFourZeroModeRhs γc u₁bar u₂bar K ψ₀₁ ψ₀₂ B₀T B₀XX normSqAXX =
      ![ψ₀₁ * B₀T - (ψ₀₁ + γc * u₁bar * kernelFourierCos K 0 * ψ₀₂) * B₀XX +
          (1 / u₁bar) * normSqAXX,
        ψ₀₂ * B₀T - (γc * u₂bar * kernelFourierCos K 0 * ψ₀₁ + ψ₀₂) * B₀XX +
          (1 / u₁bar) * normSqAXX] := rfl

/-- Spatial average over `[-L/2, L/2]` of the non-`∂ₓ` terms in `\eqref{eq:eps4}` equals
`orderFourZeroModeRhs` (`\eqref{eq:dtB0}`). -/
theorem orderFour_zero_mode_average_eq {L : ℝ} (hL : L ≠ 0) {k : ℤ} (hk : k ≠ 0)
    {γc u₁bar u₂bar : ℝ} {K : ℝ → ℝ} (hK : IsSymmetricCompactKernel 1 K)
    (hu₁ : u₁bar ≠ 0) (hγc : γc ≠ 0)
    (hKqc : kernelFourierCos K (2 * Real.pi * (k : ℝ) / L) ≠ 0)
    (ψ₀₁ ψ₀₂ B₀T B₀XX : ℝ) (A A_X A_XX AT : ℂ) :
    let qc : ℝ := 2 * Real.pi * (k : ℝ) / L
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
    let w₂T : Fin 2 → ℝ → ℂ := fun i y ↦
      ψ₀ i * (B₀T : ℂ) + ψ i * (2 * A * AT * e2 y + 2 * star A * star AT * em2 y)
    let w₂XX : Fin 2 → ℝ → ℂ := fun i y ↦ ψ₀ i * (B₀XX : ℂ) +
      ψ i * ((2 * A * A_XX + 2 * A_X ^ 2) * e2 y +
        (2 * star A * star A_XX + 2 * star A_X ^ 2) * em2 y)
    let lw₂XX : Fin 2 → ℝ → ℂ := fun i y ↦ match i with
      | 0 => w₂XX 0 y + (γc * u₁bar : ℂ) * periodicKernelConvC 1 K (w₂XX 1) y
      | 1 => w₂XX 1 y + (γc * u₂bar : ℂ) * periodicKernelConvC 1 K (w₂XX 0) y
    let kw₁x : Fin 2 → ℝ → ℂ := fun i y ↦ deriv (periodicKernelConvC 1 K (w₁ i)) y
    let kw₂x : Fin 2 → ℝ → ℂ := fun i y ↦ deriv (periodicKernelConvC 1 K (fun z ↦
      ψ₀ i * (0 : ℂ) + ψ i * (A ^ 2 * e2 z + star A ^ 2 * em2 z))) y
    let kw₁X : Fin 2 → ℝ → ℂ := fun i y ↦ periodicKernelConvC 1 K (w₁X i) y
    let kw₁XX : Fin 2 → ℝ → ℂ := fun i y ↦ periodicKernelConvC 1 K (w₁XX i) y
    let w₂X : Fin 2 → ℝ → ℂ :=
      fun i y ↦ ψ i * (2 * A * A_X * e2 y + 2 * star A * star A_X * em2 y)
    let qX_12 : Fin 2 → ℝ → ℂ := fun i y ↦ match i with
      | 0 => (γc : ℂ) * (w₁X 0 y * kw₂x 1 y + w₁ 0 y * (2 * Complex.I * (2 * qc : ℂ) *
          (kernelFourierCos K (2 * qc) : ℂ) * ψ 1 * (A * A_X * e2 y - star A * star A_X * em2 y)))
      | 1 => (γc : ℂ) * (w₁X 1 y * kw₂x 0 y + w₁ 1 y * (2 * Complex.I * (2 * qc : ℂ) *
          (kernelFourierCos K (2 * qc) : ℂ) * ψ 0 * (A * A_X * e2 y - star A * star A_X * em2 y)))
    let qX_21 : Fin 2 → ℝ → ℂ := fun i y ↦ match i with
      | 0 => (γc : ℂ) * (w₂X 0 y * kw₁x 1 y +
          (ψ₀ 0 * (0 : ℂ) + ψ 0 * (A ^ 2 * e2 y + star A ^ 2 * em2 y)) *
            (Complex.I * (qc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ 1 *
              (A_X * e1 y - star A_X * em1 y)))
      | 1 => (γc : ℂ) * (w₂X 1 y * kw₁x 0 y +
          (ψ₀ 1 * (0 : ℂ) + ψ 1 * (A ^ 2 * e2 y + star A ^ 2 * em2 y)) *
            (Complex.I * (qc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ 0 *
              (A_X * e1 y - star A_X * em1 y)))
    let qX_11 : Fin 2 → ℝ → ℂ := fun i y ↦ match i with
      | 0 => (γc : ℂ) * (w₁X 0 y * kw₁X 1 y + w₁ 0 y * kw₁XX 1 y)
      | 1 => (γc : ℂ) * (w₁X 1 y * kw₁X 0 y + w₁ 1 y * kw₁XX 0 y)
    let normSqAXX : ℝ := (A_XX * star A + 2 * A_X * star A_X + A * star A_XX).re
    ∀ i : Fin 2,
      (∫ y in (-L / 2)..(L / 2), w₂T i y - lw₂XX i y - qX_12 i y - qX_21 i y - qX_11 i y) =
        (L : ℂ) * (orderFourZeroModeRhs γc u₁bar u₂bar K ψ₀₁ ψ₀₂ B₀T B₀XX normSqAXX i : ℂ) := by
  intro qc e1 em1 e2 em2 ρ ψ ψ₀ w₁ w₁X w₁XX w₂T w₂XX lw₂XX kw₁x kw₂x kw₁X kw₁XX w₂X
    qX_12 qX_21 qX_11 normSqAXX i
  let e3 : ℝ → ℂ := fun y ↦ Complex.exp (Complex.I * (3 * qc : ℂ) * (y : ℂ))
  let em3 : ℝ → ℂ := fun y ↦ Complex.exp (-Complex.I * (3 * qc : ℂ) * (y : ℂ))
  have he2_eq : ∀ y : ℝ, e2 y = Complex.exp (Complex.I * ((2 * qc : ℝ) : ℂ) * (y : ℂ)) :=
    fun y ↦ by simp only [e2]; push_cast; rfl
  have hem2_eq : ∀ y : ℝ, em2 y = Complex.exp (-Complex.I * ((2 * qc : ℝ) : ℂ) * (y : ℂ)) :=
    fun y ↦ by simp only [em2]; push_cast; rfl
  have hcw1 : ∀ (Z : ℂ) (j : Fin 2) (y : ℝ),
      periodicKernelConvC 1 K (fun z ↦ ρ j * (Z * e1 z + star Z * em1 z)) y =
        (kernelFourierCos K qc : ℂ) * ρ j * (Z * e1 y + star Z * em1 y) := fun Z j y ↦ by
    rw [show (fun z ↦ ρ j * (Z * e1 z + star Z * em1 z)) =
        fun z ↦ (ρ j * Z) * e1 z + (ρ j * star Z) * em1 z from funext fun z ↦ by ring,
      periodicKernelConvC_conj_pair hK]; ring
  have hcw2XX : ∀ j y, periodicKernelConvC 1 K (w₂XX j) y = ψ₀ j * (B₀XX : ℂ) +
      (kernelFourierCos K (2 * qc) : ℂ) * ψ j *
        ((2 * A * A_XX + 2 * A_X ^ 2) * e2 y +
          (2 * star A * star A_XX + 2 * star A_X ^ 2) * em2 y) :=
    fun j y ↦ by
      have hw2XX_eq : w₂XX j = (fun _ : ℝ ↦ ψ₀ j * (B₀XX : ℂ)) + fun z : ℝ ↦
          (ψ j * (2 * A * A_XX + 2 * A_X ^ 2)) *
            Complex.exp (Complex.I * ((2 * qc : ℝ) : ℂ) * (z : ℂ)) +
          (ψ j * (2 * star A * star A_XX + 2 * star A_X ^ 2)) *
            Complex.exp (-Complex.I * ((2 * qc : ℝ) : ℂ) * (z : ℂ)) :=
        funext fun z ↦ by simp only [w₂XX, Pi.add_apply, he2_eq, hem2_eq]; ring
      rw [hw2XX_eq, periodicKernelConvC_add_right hK.integrable continuous_const
          (continuous_conjPair _ _ _),
        Pi.add_apply, periodicKernelConvC_const hK, periodicKernelConvC_conj_pair hK,
        ← he2_eq, ← hem2_eq]
      ring
  have hkw1 : ∀ j, kw₁x j = fun y ↦
      Complex.I * (qc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ j *
        (A * e1 y - star A * em1 y) := by
    intro j; ext y; simp only [kw₁x]
    rw [show periodicKernelConvC 1 K (w₁ j) = fun z ↦
        ((kernelFourierCos K qc : ℂ) * ρ j * A) * e1 z +
        ((kernelFourierCos K qc : ℂ) * ρ j * star A) * em1 z from funext fun z ↦ by
        rw [show w₁ j = fun s ↦ ρ j * (A * e1 s + star A * em1 s) from rfl, hcw1 A j z]; ring]
    simp only [e1, em1]; rw [deriv_conj_pair]; ring
  have hkw2 : ∀ j, kw₂x j = fun y ↦
      2 * Complex.I * (qc : ℂ) * (kernelFourierCos K (2 * qc) : ℂ) *
        ψ j * (A ^ 2 * e2 y - star A ^ 2 * em2 y) := by
    intro j; ext y; simp only [kw₂x]
    have hcv : periodicKernelConvC 1 K
        (fun z ↦ ψ₀ j * (0 : ℂ) + ψ j * (A ^ 2 * e2 z + star A ^ 2 * em2 z)) =
        fun z : ℝ ↦ ((kernelFourierCos K (2 * qc) : ℂ) * ψ j * A ^ 2) *
          Complex.exp (Complex.I * ((2 * qc : ℝ) : ℂ) * (z : ℂ)) +
          ((kernelFourierCos K (2 * qc) : ℂ) * ψ j * star A ^ 2) *
          Complex.exp (-Complex.I * ((2 * qc : ℝ) : ℂ) * (z : ℂ)) := funext fun z ↦ by
      rw [show (fun z ↦ ψ₀ j * (0 : ℂ) + ψ j * (A ^ 2 * e2 z + star A ^ 2 * em2 z)) =
          fun z : ℝ ↦ (ψ j * A ^ 2) *
            Complex.exp (Complex.I * ((2 * qc : ℝ) : ℂ) * (z : ℂ)) +
            (ψ j * star A ^ 2) *
            Complex.exp (-Complex.I * ((2 * qc : ℝ) : ℂ) * (z : ℂ)) from
          funext fun z ↦ by simp [he2_eq, hem2_eq]; ring,
        periodicKernelConvC_conj_pair hK]
      ring
    rw [hcv, deriv_conj_pair, ← he2_eq, ← hem2_eq]; push_cast; ring
  have he_mul : ∀ y : ℝ, e1 y * em1 y = 1 ∧ e1 y * e2 y = e3 y ∧ em1 y * em2 y = em3 y ∧
      e1 y * em2 y = em1 y ∧ em1 y * e2 y = e1 y ∧ e1 y * e1 y = e2 y ∧ em1 y * em1 y = em2 y :=
    fun y ↦
      ⟨by simp only [e1, em1, ← Complex.exp_add]; ring_nf; exact Complex.exp_zero,
       by simp only [e1, e2, e3, ← Complex.exp_add]; congr 1; ring,
       by simp only [em1, em2, em3, ← Complex.exp_add]; congr 1; ring,
       by simp only [e1, em2, em1, ← Complex.exp_add]; congr 1; ring,
       by simp only [em1, e2, e1, ← Complex.exp_add]; congr 1; ring,
       by simp only [e1, e2, ← Complex.exp_add]; congr 1; ring,
       by simp only [em1, em2, ← Complex.exp_add]; congr 1; ring⟩
  have hrho_id : -((γc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ 0 * ρ 1) =
      ((1 / u₁bar : ℝ) : ℂ) := by
    have hKqc' : kernelFourierCos K qc ≠ 0 := hKqc
    have hR : -(γc * kernelFourierCos K qc * modeVectorRho γc u₁bar K qc 0 *
        modeVectorRho γc u₁bar K qc 1) = 1 / u₁bar := by
      simp only [modeVectorRho_0, modeVectorRho_1, modeVectorRho₂_def]
      field_simp [hγc, hKqc', hu₁]
    simpa [ρ, Complex.ofReal_mul] using congrArg ((↑) : ℝ → ℂ) hR
  have hre : (A_XX * star A + 2 * A_X * star A_X + A * star A_XX) = (normSqAXX : ℂ) := by
    have him : (A_XX * star A + 2 * A_X * star A_X + A * star A_XX).im = 0 := by
      simp; ring
    apply Complex.ext
    · simp [normSqAXX]
    · simpa using him
  have hint0 : ∀ (m : ℤ) (_ : 0 < m) (z₁ z₂ : ℂ),
      ∫ y in (-L / 2)..(L / 2),
        (z₁ * Complex.exp (Complex.I * (m : ℂ) * (qc : ℂ) * (y : ℂ)) +
          z₂ * Complex.exp (-Complex.I * (m : ℂ) * (qc : ℂ) * (y : ℂ))) = 0 := by
    intro m hm z₁ z₂
    have h0 := integral_conj_pair_exp hL hk m 0 z₁ z₂
    have hm0 : (m ≠ 0) ∧ (-m ≠ 0) := ⟨by omega, by omega⟩
    simp only [Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
      hm0.1, hm0.2, ↓reduceIte, add_zero] at h0
    exact h0
  have hint1 : ∀ (a₁ b₁ : ℂ), ∫ y in (-L / 2)..(L / 2), (a₁ * e1 y + b₁ * em1 y) = 0 :=
    fun a₁ b₁ ↦ by simpa [e1, em1] using hint0 1 one_pos a₁ b₁
  have hint2 : ∀ (a₂ b₂ : ℂ), ∫ y in (-L / 2)..(L / 2), (a₂ * e2 y + b₂ * em2 y) = 0 :=
    fun a₂ b₂ ↦ by simpa [e2, em2, mul_assoc] using hint0 2 (by norm_num) a₂ b₂
  have hint3 : ∀ (a₃ b₃ : ℂ), ∫ y in (-L / 2)..(L / 2), (a₃ * e3 y + b₃ * em3 y) = 0 :=
    fun a₃ b₃ ↦ by simpa [e3, em3, mul_assoc] using hint0 3 (by norm_num) a₃ b₃
  have hint_const : ∀ (c : ℂ), ∫ y in (-L / 2)..(L / 2), c = (L : ℂ) * c := fun c ↦ by
    rw [intervalIntegral.integral_const, Complex.real_smul,
      show (L / 2 - -L / 2 : ℝ) = L by ring]
  have hint_c0_pair2 : ∀ (c₀ a₂ b₂ : ℂ),
      ∫ y in (-L / 2)..(L / 2), (c₀ + (a₂ * e2 y + b₂ * em2 y)) = (L : ℂ) * c₀ := by
    intro c₀ a₂ b₂
    have h1 : IntervalIntegrable (fun _ : ℝ ↦ c₀) volume (-L / 2) (L / 2) :=
      continuousOn_const.intervalIntegrable
    have h2 : IntervalIntegrable (fun y : ℝ ↦ a₂ * e2 y + b₂ * em2 y) volume (-L / 2) (L / 2) :=
      ((continuous_const.mul (continuous_cexp_mode _)).add
        (continuous_const.mul (continuous_cexp_mode _))).continuousOn.intervalIntegrable
    rw [intervalIntegral.integral_add h1 h2, hint_const, hint2, add_zero]
  have hint_pair13 : ∀ (a₁ b₁ a₃ b₃ : ℂ),
      ∫ y in (-L / 2)..(L / 2), ((a₁ * e1 y + b₁ * em1 y) + (a₃ * e3 y + b₃ * em3 y)) = 0 := by
    intro a₁ b₁ a₃ b₃
    have h1 : IntervalIntegrable (fun y : ℝ ↦ a₁ * e1 y + b₁ * em1 y) volume (-L / 2) (L / 2) :=
      ((continuous_const.mul (continuous_cexp_mode _)).add
        (continuous_const.mul (continuous_cexp_mode _))).continuousOn.intervalIntegrable
    have h2 : IntervalIntegrable (fun y : ℝ ↦ a₃ * e3 y + b₃ * em3 y) volume (-L / 2) (L / 2) :=
      ((continuous_const.mul (continuous_cexp_mode _)).add
        (continuous_const.mul (continuous_cexp_mode _))).continuousOn.intervalIntegrable
    rw [intervalIntegral.integral_add h1 h2, hint1, hint3, add_zero]
  have hpair_prod : ∀ (C D X₁ X₂ Y₁ Y₂ Z₁ Z₂ W₁ W₂ : ℂ),
      ∃ a₁ b₁ a₃ b₃ : ℂ, ∀ y : ℝ,
        C * (X₁ * e1 y + X₂ * em1 y) * (Y₁ * e2 y + Y₂ * em2 y) +
          D * (Z₁ * e1 y + Z₂ * em1 y) * (W₁ * e2 y + W₂ * em2 y) =
          (a₁ * e1 y + b₁ * em1 y) + (a₃ * e3 y + b₃ * em3 y) := by
    intro C D X₁ X₂ Y₁ Y₂ Z₁ Z₂ W₁ W₂
    refine ⟨C * X₂ * Y₁ + D * Z₂ * W₁, C * X₁ * Y₂ + D * Z₁ * W₂,
      C * X₁ * Y₁ + D * Z₁ * W₁, C * X₂ * Y₂ + D * Z₂ * W₂, fun y ↦ ?_⟩
    have h := he_mul y
    calc C * (X₁ * e1 y + X₂ * em1 y) * (Y₁ * e2 y + Y₂ * em2 y) +
          D * (Z₁ * e1 y + Z₂ * em1 y) * (W₁ * e2 y + W₂ * em2 y)
        = (C * X₂ * Y₁ + D * Z₂ * W₁) * (em1 y * e2 y) +
          (C * X₁ * Y₂ + D * Z₁ * W₂) * (e1 y * em2 y) +
          (C * X₁ * Y₁ + D * Z₁ * W₁) * (e1 y * e2 y) +
          (C * X₂ * Y₂ + D * Z₂ * W₂) * (em1 y * em2 y) := by ring
      _ = _ := by rw [h.2.2.2.2.1, h.2.2.2.1, h.2.1, h.2.2.1]; ring
  have hw2T_prop : Continuous (w₂T i) ∧
      ∫ y in (-L / 2)..(L / 2), w₂T i y = (L : ℂ) * (ψ₀ i * (B₀T : ℂ)) := by
    have hfn : w₂T i = fun y ↦ (ψ₀ i * (B₀T : ℂ)) +
        ((ψ i * 2 * A * AT) * e2 y + (ψ i * 2 * star A * star AT) * em2 y) := by
      ext y; simp only [w₂T]; ring
    rw [hfn]
    exact ⟨continuous_const.add ((continuous_const.mul (continuous_cexp_mode _)).add
      (continuous_const.mul (continuous_cexp_mode _))), hint_c0_pair2 _ _ _⟩
  have hlw2XX0 : Continuous (lw₂XX 0) ∧
      ∫ y in (-L / 2)..(L / 2), lw₂XX 0 y =
        (L : ℂ) * ((ψ₀ 0 + (γc * u₁bar : ℂ) * ψ₀ 1) * (B₀XX : ℂ)) := by
    have hfn : lw₂XX 0 = fun y ↦ ((ψ₀ 0 + (γc * u₁bar : ℂ) * ψ₀ 1) * (B₀XX : ℂ)) +
        ((ψ 0 * (2 * A * A_XX + 2 * A_X ^ 2) +
          (γc * u₁bar : ℂ) * (kernelFourierCos K (2 * qc) : ℂ) * ψ 1 *
            (2 * A * A_XX + 2 * A_X ^ 2)) * e2 y +
         (ψ 0 * (2 * star A * star A_XX + 2 * star A_X ^ 2) +
          (γc * u₁bar : ℂ) * (kernelFourierCos K (2 * qc) : ℂ) * ψ 1 *
            (2 * star A * star A_XX + 2 * star A_X ^ 2)) * em2 y) := by
      ext y; change w₂XX 0 y + (γc * u₁bar : ℂ) * periodicKernelConvC 1 K (w₂XX 1) y = _
      rw [hcw2XX 1 y]; simp only [w₂XX]; ring
    rw [hfn]
    exact ⟨continuous_const.add ((continuous_const.mul (continuous_cexp_mode _)).add
      (continuous_const.mul (continuous_cexp_mode _))), hint_c0_pair2 _ _ _⟩
  have hlw2XX1 : Continuous (lw₂XX 1) ∧
      ∫ y in (-L / 2)..(L / 2), lw₂XX 1 y =
        (L : ℂ) * ((ψ₀ 1 + (γc * u₂bar : ℂ) * ψ₀ 0) * (B₀XX : ℂ)) := by
    have hfn : lw₂XX 1 = fun y ↦ ((ψ₀ 1 + (γc * u₂bar : ℂ) * ψ₀ 0) * (B₀XX : ℂ)) +
        ((ψ 1 * (2 * A * A_XX + 2 * A_X ^ 2) +
          (γc * u₂bar : ℂ) * (kernelFourierCos K (2 * qc) : ℂ) * ψ 0 *
            (2 * A * A_XX + 2 * A_X ^ 2)) * e2 y +
         (ψ 1 * (2 * star A * star A_XX + 2 * star A_X ^ 2) +
          (γc * u₂bar : ℂ) * (kernelFourierCos K (2 * qc) : ℂ) * ψ 0 *
            (2 * star A * star A_XX + 2 * star A_X ^ 2)) * em2 y) := by
      ext y; change w₂XX 1 y + (γc * u₂bar : ℂ) * periodicKernelConvC 1 K (w₂XX 0) y = _
      rw [hcw2XX 0 y]; simp only [w₂XX]; ring
    rw [hfn]
    exact ⟨continuous_const.add ((continuous_const.mul (continuous_cexp_mode _)).add
      (continuous_const.mul (continuous_cexp_mode _))), hint_c0_pair2 _ _ _⟩
  have hlw2XX_prop : Continuous (lw₂XX i) ∧
      ∫ y in (-L / 2)..(L / 2), lw₂XX i y = (L : ℂ) *
        (if i = 0 then (ψ₀ 0 + (γc * u₁bar : ℂ) * ψ₀ 1) * (B₀XX : ℂ)
         else (ψ₀ 1 + (γc * u₂bar : ℂ) * ψ₀ 0) * (B₀XX : ℂ)) := by
    fin_cases i
    · simpa using hlw2XX0
    · simpa using hlw2XX1
  have hqX12_prop : Continuous (qX_12 i) ∧ ∫ y in (-L / 2)..(L / 2), qX_12 i y = 0 := by
    have hex : ∃ a₁ b₁ a₃ b₃ : ℂ, qX_12 i = fun y ↦
        (a₁ * e1 y + b₁ * em1 y) + (a₃ * e3 y + b₃ * em3 y) := by
      fin_cases i
      · obtain ⟨a₁, b₁, a₃, b₃, h⟩ := hpair_prod
          ((γc : ℂ) * ρ 0 * (2 * Complex.I * (qc : ℂ) * (kernelFourierCos K (2 * qc) : ℂ) * ψ 1))
          ((γc : ℂ) * ρ 0 *
            (2 * Complex.I * (2 * qc : ℂ) * (kernelFourierCos K (2 * qc) : ℂ) * ψ 1))
          A_X (star A_X) (A ^ 2) (-(star A ^ 2)) A (star A) (A * A_X) (-(star A * star A_X))
        refine ⟨a₁, b₁, a₃, b₃, funext fun y ↦ ?_⟩
        rw [← h y]; simp only [qX_12, w₁X, w₁, hkw2 1]; ring
      · obtain ⟨a₁, b₁, a₃, b₃, h⟩ := hpair_prod
          ((γc : ℂ) * ρ 1 * (2 * Complex.I * (qc : ℂ) * (kernelFourierCos K (2 * qc) : ℂ) * ψ 0))
          ((γc : ℂ) * ρ 1 *
            (2 * Complex.I * (2 * qc : ℂ) * (kernelFourierCos K (2 * qc) : ℂ) * ψ 0))
          A_X (star A_X) (A ^ 2) (-(star A ^ 2)) A (star A) (A * A_X) (-(star A * star A_X))
        refine ⟨a₁, b₁, a₃, b₃, funext fun y ↦ ?_⟩
        rw [← h y]; simp only [qX_12, w₁X, w₁, hkw2 0]; ring
    obtain ⟨a₁, b₁, a₃, b₃, hfn⟩ := hex
    rw [hfn]
    exact ⟨((continuous_const.mul (continuous_cexp_mode _)).add
        (continuous_const.mul (continuous_cexp_mode _))).add
        ((continuous_const.mul (continuous_cexp_mode _)).add
        (continuous_const.mul (continuous_cexp_mode _))),
      hint_pair13 a₁ b₁ a₃ b₃⟩
  have hqX21_prop : Continuous (qX_21 i) ∧ ∫ y in (-L / 2)..(L / 2), qX_21 i y = 0 := by
    have hex : ∃ a₁ b₁ a₃ b₃ : ℂ, qX_21 i = fun y ↦
        (a₁ * e1 y + b₁ * em1 y) + (a₃ * e3 y + b₃ * em3 y) := by
      fin_cases i
      · obtain ⟨a₁, b₁, a₃, b₃, h⟩ := hpair_prod
          ((γc : ℂ) * ψ 0 * (Complex.I * (qc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ 1))
          ((γc : ℂ) * ψ 0 * (Complex.I * (qc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ 1))
          A (-(star A)) (2 * A * A_X) (2 * star A * star A_X)
          A_X (-(star A_X)) (A ^ 2) (star A ^ 2)
        refine ⟨a₁, b₁, a₃, b₃, funext fun y ↦ ?_⟩
        rw [← h y]; simp only [qX_21, w₂X, hkw1 1]; ring
      · obtain ⟨a₁, b₁, a₃, b₃, h⟩ := hpair_prod
          ((γc : ℂ) * ψ 1 * (Complex.I * (qc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ 0))
          ((γc : ℂ) * ψ 1 * (Complex.I * (qc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ 0))
          A (-(star A)) (2 * A * A_X) (2 * star A * star A_X)
          A_X (-(star A_X)) (A ^ 2) (star A ^ 2)
        refine ⟨a₁, b₁, a₃, b₃, funext fun y ↦ ?_⟩
        rw [← h y]; simp only [qX_21, w₂X, hkw1 0]; ring
    obtain ⟨a₁, b₁, a₃, b₃, hfn⟩ := hex
    rw [hfn]
    exact ⟨((continuous_const.mul (continuous_cexp_mode _)).add
        (continuous_const.mul (continuous_cexp_mode _))).add
        ((continuous_const.mul (continuous_cexp_mode _)).add
        (continuous_const.mul (continuous_cexp_mode _))),
      hint_pair13 a₁ b₁ a₃ b₃⟩
  have hqX11_prop : Continuous (qX_11 i) ∧
      ∫ y in (-L / 2)..(L / 2), qX_11 i y =
        (L : ℂ) * (-((1 / u₁bar : ℝ) : ℂ) * (normSqAXX : ℂ)) := by
    have hex : ∃ a₂ b₂ : ℂ, qX_11 i = fun y ↦
        (-((1 / u₁bar : ℝ) : ℂ) * (normSqAXX : ℂ)) + (a₂ * e2 y + b₂ * em2 y) := by
      refine ⟨((γc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ 0 * ρ 1) * (A_X ^ 2 + A * A_XX),
        ((γc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ 0 * ρ 1) *
          (star A_X ^ 2 + star A * star A_XX),
        funext fun y ↦ ?_⟩
      have h := he_mul y
      have hconst : -((1 / u₁bar : ℝ) : ℂ) * (normSqAXX : ℂ) =
          ((γc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ 0 * ρ 1) *
            (A_XX * star A + 2 * A_X * star A_X + A * star A_XX) := by
        rw [← hrho_id, hre]; ring
      rw [hconst]
      fin_cases i
      · change (γc : ℂ) * (w₁X 0 y * periodicKernelConvC 1 K (w₁X 1) y +
          w₁ 0 y * periodicKernelConvC 1 K (w₁XX 1) y) = _
        have h1X := hcw1 A_X 1 y; have h1XX := hcw1 A_XX 1 y
        rw [show w₁X 1 = fun z ↦ ρ 1 * (A_X * e1 z + star A_X * em1 z) from rfl,
          show w₁XX 1 = fun z ↦ ρ 1 * (A_XX * e1 z + star A_XX * em1 z) from rfl, h1X, h1XX]
        simp only [w₁, w₁X]
        calc _ = ((γc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ 0 * ρ 1) *
              ((A_X ^ 2 + A * A_XX) * (e1 y * e1 y) +
               (star A_X ^ 2 + star A * star A_XX) * (em1 y * em1 y) +
               (A_XX * star A + 2 * A_X * star A_X + A * star A_XX) * (e1 y * em1 y)) := by ring
          _ = _ := by rw [h.2.2.2.2.2.1, h.2.2.2.2.2.2, h.1]; ring
      · change (γc : ℂ) * (w₁X 1 y * periodicKernelConvC 1 K (w₁X 0) y +
          w₁ 1 y * periodicKernelConvC 1 K (w₁XX 0) y) = _
        have h1X := hcw1 A_X 0 y; have h1XX := hcw1 A_XX 0 y
        rw [show w₁X 0 = fun z ↦ ρ 0 * (A_X * e1 z + star A_X * em1 z) from rfl,
          show w₁XX 0 = fun z ↦ ρ 0 * (A_XX * e1 z + star A_XX * em1 z) from rfl, h1X, h1XX]
        simp only [w₁, w₁X]
        calc _ = ((γc : ℂ) * (kernelFourierCos K qc : ℂ) * ρ 0 * ρ 1) *
              ((A_X ^ 2 + A * A_XX) * (e1 y * e1 y) +
               (star A_X ^ 2 + star A * star A_XX) * (em1 y * em1 y) +
               (A_XX * star A + 2 * A_X * star A_X + A * star A_XX) * (e1 y * em1 y)) := by ring
          _ = _ := by rw [h.2.2.2.2.2.1, h.2.2.2.2.2.2, h.1]; ring
    obtain ⟨a₂, b₂, hfn⟩ := hex
    rw [hfn]
    exact ⟨continuous_const.add ((continuous_const.mul (continuous_cexp_mode _)).add
        (continuous_const.mul (continuous_cexp_mode _))),
      hint_c0_pair2 _ a₂ b₂⟩
  have hsub1 : IntervalIntegrable (fun y ↦ w₂T i y - lw₂XX i y) volume (-L / 2) (L / 2) :=
    (hw2T_prop.1.sub hlw2XX_prop.1).continuousOn.intervalIntegrable
  have hsub2 : IntervalIntegrable (fun y ↦ w₂T i y - lw₂XX i y - qX_12 i y)
      volume (-L / 2) (L / 2) :=
    ((hw2T_prop.1.sub hlw2XX_prop.1).sub hqX12_prop.1).continuousOn.intervalIntegrable
  have hsub3 : IntervalIntegrable (fun y ↦ w₂T i y - lw₂XX i y - qX_12 i y - qX_21 i y)
      volume (-L / 2) (L / 2) :=
    (((hw2T_prop.1.sub hlw2XX_prop.1).sub hqX12_prop.1).sub
      hqX21_prop.1).continuousOn.intervalIntegrable
  rw [intervalIntegral.integral_sub hsub3 hqX11_prop.1.continuousOn.intervalIntegrable,
    intervalIntegral.integral_sub hsub2 hqX21_prop.1.continuousOn.intervalIntegrable,
    intervalIntegral.integral_sub hsub1 hqX12_prop.1.continuousOn.intervalIntegrable,
    intervalIntegral.integral_sub hw2T_prop.1.continuousOn.intervalIntegrable
      hlw2XX_prop.1.continuousOn.intervalIntegrable,
    hw2T_prop.2, hlw2XX_prop.2, hqX12_prop.2, hqX21_prop.2, hqX11_prop.2]
  have hK0 : kernelFourierCos K 0 = 1 := kernelFourierCos_zero hK
  fin_cases i
  · simp only [ψ₀, orderFourZeroModeRhs_def, hK0, mul_one]
    push_cast; ring
  · simp only [ψ₀, orderFourZeroModeRhs_def, hK0, mul_one]
    push_cast; ring

/-! ### 3. Amplitude System Classification (`\eqref{eq:A2}`, `\eqref{eq:AB2}`) -/

/-- Case 1 (`ū₁ ≠ ū₂`): setting `ψ₀₁ = ψ₀₂ = 0` and `(|A|²)_{XX} = 0` solves `\eqref{eq:dtB0}`
and makes `\eqref{eq:A}` equivalent to `IsStuartLandauSol σ Λ A B` (`\eqref{eq:A2}`). -/
theorem orderFour_unequal_density_stuartLandau {σ Λ : ℝ} (u₁bar u₂bar qc : ℝ)
    (A : ℝ → ℝ → ℂ) (B : ℝ → ℝ → ℝ) (hB : ∀ X T, B X T = 0)
    (hAXX : ∀ X T, iteratedDeriv 2 (fun x ↦ Complex.normSq (A x T)) X = 0)
    (hA : ∀ X T, HasDerivAt (fun t ↦ A X t)
      ((σ : ℂ) * A X T - (Λ : ℂ) * ((Complex.normSq (A X T) : ℝ) : ℂ) * A X T +
        (zeroModeCouplingDelta u₁bar u₂bar qc 0 0 : ℂ) * A X T * (0 : ℂ)) T) :
    (∀ γc K B₀T B₀XX X T,
      orderFourZeroModeRhs γc u₁bar u₂bar K 0 0 B₀T B₀XX
        (iteratedDeriv 2 (fun x ↦ Complex.normSq (A x T)) X) = 0) ∧
    IsStuartLandauSol σ Λ A B := by
  refine ⟨fun γc K B₀T B₀XX X T ↦ ?_, isStuartLandauSol_iff.mpr ⟨fun X T ↦ ?_, hB⟩⟩
  · simp [orderFourZeroModeRhs_def, hAXX X T]
  · simpa only [mul_zero, add_zero] using hA X T

/-- For unequal densities `ū₁ ≠ ū₂` (`γ_c ≠ 0`), any symmetric zero-mode ansatz `ψ₀₁ = ψ₀₂ ≠ 0`
in `\eqref{eq:dtB0}` forces `(B₀)_{XX} = 0` (explaining why `ψ₀₁ = ψ₀₂ = 0` is taken in Case 1 of
Theorem `\ref{t:theorem}`). -/
theorem orderFour_unequal_density_equal_psi_forces_B0XX_zero
    {γc u₁bar u₂bar : ℝ} {K : ℝ → ℝ} {ψ₀₁ B₀T B₀XX normSqAXX : ℝ}
    (hK : IsSymmetricCompactKernel 1 K) (hγc : γc ≠ 0)
    (hne : u₁bar ≠ u₂bar) (hψ : ψ₀₁ ≠ 0)
    (hrhs : orderFourZeroModeRhs γc u₁bar u₂bar K ψ₀₁ ψ₀₁ B₀T B₀XX normSqAXX = 0) :
    B₀XX = 0 := by
  have hsub : γc * (u₁bar - u₂bar) * ψ₀₁ * B₀XX =
      orderFourZeroModeRhs γc u₁bar u₂bar K ψ₀₁ ψ₀₁ B₀T B₀XX normSqAXX 1 -
        orderFourZeroModeRhs γc u₁bar u₂bar K ψ₀₁ ψ₀₁ B₀T B₀XX normSqAXX 0 := by
    simp only [orderFourZeroModeRhs_def, Matrix.cons_val_zero, Matrix.cons_val_one,
      kernelFourierCos_zero hK, mul_one]
    ring
  have h1 : orderFourZeroModeRhs γc u₁bar u₂bar K ψ₀₁ ψ₀₁ B₀T B₀XX normSqAXX 1 = 0 :=
    congrFun hrhs 1
  have h0 : orderFourZeroModeRhs γc u₁bar u₂bar K ψ₀₁ ψ₀₁ B₀T B₀XX normSqAXX 0 = 0 :=
    congrFun hrhs 0
  have hprod : γc * (u₁bar - u₂bar) * ψ₀₁ * B₀XX = 0 := by
    rw [hsub, h1, h0, sub_zero]
  simp only [mul_eq_zero, hγc, sub_ne_zero.mpr hne, hψ, false_or] at hprod
  exact hprod

/-- Scaling identity `δ / ψ₀₁ = ν` when `ū₁ = ū₂` and `ψ₀₁ = ψ₀₂ ≠ 0` (`\eqref{eq:Bcoeff}`). -/
theorem orderFour_equal_density_delta_div {u₁bar qc ψ₀₁ : ℝ} (hψ : ψ₀₁ ≠ 0) :
    zeroModeCouplingDelta u₁bar u₁bar qc ψ₀₁ ψ₀₁ / ψ₀₁ = amplitudeNu u₁bar qc := by
  rw [zeroModeCouplingDelta_def, amplitudeNu_def]; field_simp [hψ]; ring

/-- When `ū₁ = ū₂` and `ψ₀₁ = ψ₀₂`, both rows of `orderFourZeroModeRhs` (`\eqref{eq:dtB0}`)
coincide identically. -/
theorem orderFour_equal_density_rows_eq (γc u₁bar : ℝ) (K : ℝ → ℝ)
    (ψ₀₁ B₀T B₀XX normSqAXX : ℝ) :
    orderFourZeroModeRhs γc u₁bar u₁bar K ψ₀₁ ψ₀₁ B₀T B₀XX normSqAXX 1 =
      orderFourZeroModeRhs γc u₁bar u₁bar K ψ₀₁ ψ₀₁ B₀T B₀XX normSqAXX 0 := by
  simp only [orderFourZeroModeRhs_def, Matrix.cons_val_one, Matrix.cons_val_zero]
  ring

/-- When `ū₁ = ū₂` and `ψ₀₁ = ψ₀₂`, vanishing of the full `2`-vector `orderFourZeroModeRhs`
(`\eqref{eq:dtB0}`) is equivalent to vanishing of its first row. -/
theorem orderFour_equal_density_vec_eq_zero_iff (γc u₁bar : ℝ) (K : ℝ → ℝ)
    (ψ₀₁ B₀T B₀XX normSqAXX : ℝ) :
    orderFourZeroModeRhs γc u₁bar u₁bar K ψ₀₁ ψ₀₁ B₀T B₀XX normSqAXX = 0 ↔
      orderFourZeroModeRhs γc u₁bar u₁bar K ψ₀₁ ψ₀₁ B₀T B₀XX normSqAXX 0 = 0 := by
  refine ⟨fun h ↦ congrFun h 0, fun h0 ↦ ?_⟩
  ext i
  fin_cases i
  · exact h0
  · exact (orderFour_equal_density_rows_eq γc u₁bar K ψ₀₁ B₀T B₀XX normSqAXX).trans h0

/-- Case 2 (`ū₁ = ū₂`): with `ψ₀₁ = ψ₀₂ ≠ 0` and `B = ψ₀₁ B₀`, `\eqref{eq:A}` and
`\eqref{eq:dtB0}` are equivalent to `IsCoupledAmplitudeSol σ Λ ν μ η A B`
(`\eqref{eq:AB2}`, `\eqref{eq:Bcoeff}`). -/
theorem orderFour_equal_density_coupled_iff {σ Λ γc u₁bar qc ψ₀₁ : ℝ} {K : ℝ → ℝ}
    (hψ : ψ₀₁ ≠ 0) (A : ℝ → ℝ → ℂ) (B₀ : ℝ → ℝ → ℝ)
    (hB₀_diff : ∀ X T, DifferentiableAt ℝ (fun t ↦ B₀ X t) T) :
    let B : ℝ → ℝ → ℝ := fun X T ↦ ψ₀₁ * B₀ X T
    ((∀ X T, HasDerivAt (fun t ↦ A X t)
        ((σ : ℂ) * A X T - (Λ : ℂ) * ((Complex.normSq (A X T) : ℝ) : ℂ) * A X T +
          (zeroModeCouplingDelta u₁bar u₁bar qc ψ₀₁ ψ₀₁ : ℂ) * A X T * (B₀ X T : ℂ)) T) ∧
      (∀ X T, orderFourZeroModeRhs γc u₁bar u₁bar K ψ₀₁ ψ₀₁
        (deriv (fun t ↦ B₀ X t) T) (iteratedDeriv 2 (fun x ↦ B₀ x T) X)
        (iteratedDeriv 2 (fun x ↦ Complex.normSq (A x T)) X) 0 = 0)) ↔
    IsCoupledAmplitudeSol σ Λ (amplitudeNu u₁bar qc) (zeroModeMu γc u₁bar K)
      (amplitudeEta u₁bar) A B := by
  intro B
  have hdeltaR : zeroModeCouplingDelta u₁bar u₁bar qc ψ₀₁ ψ₀₁ = amplitudeNu u₁bar qc * ψ₀₁ := by
    calc zeroModeCouplingDelta u₁bar u₁bar qc ψ₀₁ ψ₀₁
        = (zeroModeCouplingDelta u₁bar u₁bar qc ψ₀₁ ψ₀₁ / ψ₀₁) * ψ₀₁ :=
          (div_mul_cancel₀ _ hψ).symm
      _ = amplitudeNu u₁bar qc * ψ₀₁ := by
          rw [orderFour_equal_density_delta_div (u₁bar := u₁bar) (qc := qc) hψ]
  have hdelta : ∀ X T,
      (zeroModeCouplingDelta u₁bar u₁bar qc ψ₀₁ ψ₀₁ : ℂ) * A X T * (B₀ X T : ℂ) =
        (amplitudeNu u₁bar qc : ℂ) * A X T * (B X T : ℂ) := fun X T ↦ by
    have hC : (zeroModeCouplingDelta u₁bar u₁bar qc ψ₀₁ ψ₀₁ : ℂ) =
        (amplitudeNu u₁bar qc : ℂ) * (ψ₀₁ : ℂ) := by exact_mod_cast hdeltaR
    rw [hC]; simp only [B, Complex.ofReal_mul]; ring
  have hBxx : ∀ X T, iteratedDeriv 2 (fun x ↦ B x T) X =
      ψ₀₁ * iteratedDeriv 2 (fun x ↦ B₀ x T) X := fun X T ↦ by
    exact iteratedDeriv_two_const_mul ψ₀₁ (fun x ↦ B₀ x T) X
  have hrhs_iff : ∀ X T,
      orderFourZeroModeRhs γc u₁bar u₁bar K ψ₀₁ ψ₀₁
        (deriv (fun t ↦ B₀ X t) T) (iteratedDeriv 2 (fun x ↦ B₀ x T) X)
        (iteratedDeriv 2 (fun x ↦ Complex.normSq (A x T)) X) 0 = 0 ↔
      ψ₀₁ * deriv (fun t ↦ B₀ X t) T =
        zeroModeMu γc u₁bar K * iteratedDeriv 2 (fun x ↦ B x T) X -
          amplitudeEta u₁bar * iteratedDeriv 2 (fun x ↦ Complex.normSq (A x T)) X := fun X T ↦ by
    rw [orderFourZeroModeRhs_def, Matrix.cons_val_zero, hBxx X T, zeroModeMu_def, amplitudeEta_def]
    constructor
    · intro h; linarith
    · intro h; linarith
  rw [isCoupledAmplitudeSol_iff]
  refine ⟨fun ⟨hA, hB⟩ ↦ ⟨fun X T ↦ ?_, fun X T ↦ ?_⟩,
    fun ⟨hA, hB⟩ ↦ ⟨fun X T ↦ ?_, fun X T ↦ ?_⟩⟩
  · simpa only [hdelta X T] using hA X T
  · have hd := ((hB₀_diff X T).hasDerivAt).const_mul ψ₀₁
    have heq := (hrhs_iff X T).mp (hB X T)
    simpa only [B, ← heq] using hd
  · simpa only [← hdelta X T] using hA X T
  · refine (hrhs_iff X T).mpr ?_
    have hd : deriv (fun t ↦ ψ₀₁ * B₀ X t) T =
        zeroModeMu γc u₁bar K * iteratedDeriv 2 (fun x ↦ B x T) X -
          amplitudeEta u₁bar * iteratedDeriv 2 (fun x ↦ Complex.normSq (A x T)) X :=
      (hB X T).deriv
    rwa [deriv_const_mul_field] at hd

/-- Full-vector form of `orderFour_equal_density_coupled_iff`: with `ū₁ = ū₂`, `ψ₀₁ = ψ₀₂ ≠ 0`,
and `B = ψ₀₁ B₀`, `\eqref{eq:A}` and the full `2`-vector equation `\eqref{eq:dtB0}` are equivalent
to `IsCoupledAmplitudeSol σ Λ ν μ η A B` (`\eqref{eq:AB2}`, `\eqref{eq:Bcoeff}`). -/
theorem orderFour_equal_density_coupled_vec_iff {σ Λ γc u₁bar qc ψ₀₁ : ℝ} {K : ℝ → ℝ}
    (hψ : ψ₀₁ ≠ 0) (A : ℝ → ℝ → ℂ) (B₀ : ℝ → ℝ → ℝ)
    (hB₀_diff : ∀ X T, DifferentiableAt ℝ (fun t ↦ B₀ X t) T) :
    let B : ℝ → ℝ → ℝ := fun X T ↦ ψ₀₁ * B₀ X T
    ((∀ X T, HasDerivAt (fun t ↦ A X t)
        ((σ : ℂ) * A X T - (Λ : ℂ) * ((Complex.normSq (A X T) : ℝ) : ℂ) * A X T +
          (zeroModeCouplingDelta u₁bar u₁bar qc ψ₀₁ ψ₀₁ : ℂ) * A X T * (B₀ X T : ℂ)) T) ∧
      (∀ X T, orderFourZeroModeRhs γc u₁bar u₁bar K ψ₀₁ ψ₀₁
        (deriv (fun t ↦ B₀ X t) T) (iteratedDeriv 2 (fun x ↦ B₀ x T) X)
        (iteratedDeriv 2 (fun x ↦ Complex.normSq (A x T)) X) = 0)) ↔
    IsCoupledAmplitudeSol σ Λ (amplitudeNu u₁bar qc) (zeroModeMu γc u₁bar K)
      (amplitudeEta u₁bar) A B := by
  simp_rw [orderFour_equal_density_vec_eq_zero_iff]
  exact orderFour_equal_density_coupled_iff hψ A B₀ hB₀_diff

end Papers.arxiv_2305_14954
