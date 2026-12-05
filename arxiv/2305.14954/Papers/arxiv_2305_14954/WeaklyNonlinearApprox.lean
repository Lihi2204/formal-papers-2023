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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Basic.Complex.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2305_14954.Defs
public import Papers.arxiv_2305_14954.WeaklyNonlinearOps
public import Papers.arxiv_2305_14954.WeaklyNonlinearOrderTwo
public import Papers.arxiv_2305_14954.WeaklyNonlinearOrderThree

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Weakly Nonlinear Analysis: Stationary Expansion, Periodicity, and Uniform `O(ε³)` Residual

Formalizes the asymptotic solution representation (`\eqref{eq:u1u2}` and Theorem `\ref{t:theorem}`)
from `arXiv:2305.14954`:

1. **Weakly nonlinear asymptotic expansion**: `asymptoticApprox₁`, `asymptoticApprox₂`, and their
   definitional unfoldings `asymptoticApprox₁_def` and `asymptoticApprox₂_def`.
2. **Spatial periodicity, regularity, and mass preservation**:
   `asymptoticApprox_stationary_periodic` and `asymptoticApprox_stationary_mass`, verifying
   `L`-periodicity (`\eqref{eq:nd_bc}`), `C²` spatial regularity, and conserved equilibrium mass
   (`\eqref{eq:int_condnd}`).
3. **Uniform `O(ε³)` PDE residual and Fredholm compatibility**:
   `asymptoticApprox_stationary_pde_residual` and `asymptoticApprox_stationary_o3_fredholm`.

All results are proved under standard Lean axioms.

## Source correspondence

* `main.tex` (`\label{t:theorem}`, `\eqref{eq:u1u2}`,
  lines 482--497, 983--989).
-/

@[expose] public section

noncomputable section

open MeasureTheory Set Complex Matrix
open scoped Interval

namespace Papers.arxiv_2305_14954

/-! ### 1. Asymptotic Expansion Definitions (`\eqref{eq:u1u2}`) -/

/-- First-species weakly nonlinear expansion `u₁^ε(x, t)` (`\eqref{eq:u1u2}`). -/
def asymptoticApprox₁ (u₁bar γc u₂bar : ℝ) (K : ℝ → ℝ) (qc ε : ℝ)
    (A : ℝ → ℝ → ℂ) (B : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  u₁bar +
    ε * (A (ε * x) (ε ^ 2 * t) * Complex.exp (Complex.I * (qc : ℂ) * (x : ℂ)) +
      star (A (ε * x) (ε ^ 2 * t)) * Complex.exp (-Complex.I * (qc : ℂ) * (x : ℂ))).re +
    ε ^ 2 * (harmonicCoeffPsi₁ γc u₁bar u₂bar K qc *
      ((A (ε * x) (ε ^ 2 * t)) ^ 2 * Complex.exp (Complex.I * (2 * qc : ℂ) * (x : ℂ)) +
        (star (A (ε * x) (ε ^ 2 * t))) ^ 2 *
          Complex.exp (-Complex.I * (2 * qc : ℂ) * (x : ℂ))).re + B (ε * x) (ε ^ 2 * t))

/-- Definitional unfolding of `asymptoticApprox₁`. -/
theorem asymptoticApprox₁_def (u₁bar γc u₂bar : ℝ) (K : ℝ → ℝ) (qc ε : ℝ)
    (A : ℝ → ℝ → ℂ) (B : ℝ → ℝ → ℝ) (x t : ℝ) :
    asymptoticApprox₁ u₁bar γc u₂bar K qc ε A B x t =
      u₁bar +
        ε * (A (ε * x) (ε ^ 2 * t) * Complex.exp (Complex.I * (qc : ℂ) * (x : ℂ)) +
          star (A (ε * x) (ε ^ 2 * t)) * Complex.exp (-Complex.I * (qc : ℂ) * (x : ℂ))).re +
        ε ^ 2 * (harmonicCoeffPsi₁ γc u₁bar u₂bar K qc *
          ((A (ε * x) (ε ^ 2 * t)) ^ 2 * Complex.exp (Complex.I * (2 * qc : ℂ) * (x : ℂ)) +
            (star (A (ε * x) (ε ^ 2 * t))) ^ 2 *
              Complex.exp (-Complex.I * (2 * qc : ℂ) * (x : ℂ))).re +
          B (ε * x) (ε ^ 2 * t)) := rfl

/-- Second-species weakly nonlinear expansion `u₂^ε(x, t)` (`\eqref{eq:u1u2}`). -/
def asymptoticApprox₂ (γc u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (qc ε : ℝ)
    (A : ℝ → ℝ → ℂ) (B : ℝ → ℝ → ℝ) (x t : ℝ) : ℝ :=
  u₂bar +
    ε * (modeVectorRho₂ γc u₁bar K qc *
      (A (ε * x) (ε ^ 2 * t) * Complex.exp (Complex.I * (qc : ℂ) * (x : ℂ)) +
        star (A (ε * x) (ε ^ 2 * t)) * Complex.exp (-Complex.I * (qc : ℂ) * (x : ℂ))).re) +
    ε ^ 2 * (harmonicCoeffPsi₂ γc u₁bar u₂bar K qc *
      ((A (ε * x) (ε ^ 2 * t)) ^ 2 * Complex.exp (Complex.I * (2 * qc : ℂ) * (x : ℂ)) +
        (star (A (ε * x) (ε ^ 2 * t))) ^ 2 *
          Complex.exp (-Complex.I * (2 * qc : ℂ) * (x : ℂ))).re + B (ε * x) (ε ^ 2 * t))

/-- Definitional unfolding of `asymptoticApprox₂`. -/
theorem asymptoticApprox₂_def (γc u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (qc ε : ℝ)
    (A : ℝ → ℝ → ℂ) (B : ℝ → ℝ → ℝ) (x t : ℝ) :
    asymptoticApprox₂ γc u₁bar u₂bar K qc ε A B x t =
      u₂bar +
        ε * (modeVectorRho₂ γc u₁bar K qc *
          (A (ε * x) (ε ^ 2 * t) * Complex.exp (Complex.I * (qc : ℂ) * (x : ℂ)) +
            star (A (ε * x) (ε ^ 2 * t)) * Complex.exp (-Complex.I * (qc : ℂ) * (x : ℂ))).re) +
        ε ^ 2 * (harmonicCoeffPsi₂ γc u₁bar u₂bar K qc *
          ((A (ε * x) (ε ^ 2 * t)) ^ 2 * Complex.exp (Complex.I * (2 * qc : ℂ) * (x : ℂ)) +
            (star (A (ε * x) (ε ^ 2 * t))) ^ 2 *
              Complex.exp (-Complex.I * (2 * qc : ℂ) * (x : ℂ))).re +
          B (ε * x) (ε ^ 2 * t)) := rfl

/-! ### 2. Real Harmonic Form, Periodicity, Regularity, and Mass Conservation -/

private theorem stationary_conjPair_re (a₀ φ θ : ℝ) :
    ((a₀ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) +
      star ((a₀ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
        Complex.exp (-Complex.I * (θ : ℂ))).re = 2 * a₀ * Real.cos (θ + φ) := by
  have hst : star ((a₀ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) =
      (a₀ : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) := by
    rw [star_mul', star_cexp_I_mul]; simp
  rw [hst]
  have h1 : (a₀ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (θ : ℂ)) =
      (a₀ : ℂ) * Complex.exp (((θ + φ : ℝ) : ℂ) * Complex.I) := by
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  have h2 : (a₀ : ℂ) * Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (θ : ℂ)) =
      (a₀ : ℂ) * Complex.exp ((-((θ + φ : ℝ) : ℂ)) * Complex.I) := by
    rw [mul_assoc, ← Complex.exp_add]; congr 2; push_cast; ring
  rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I, Complex.cos_neg, Complex.sin_neg]
  simp only [← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.neg_re,
    Complex.neg_im]
  ring

private theorem stationary_conjPair_sq_re (a₀ φ θ : ℝ) :
    (((a₀ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ^ 2 * Complex.exp (Complex.I * (2 * θ : ℂ)) +
      (star ((a₀ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) ^ 2 *
        Complex.exp (-Complex.I * (2 * θ : ℂ))).re = 2 * a₀ ^ 2 * Real.cos (2 * (θ + φ)) := by
  have hsq : ((a₀ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ^ 2 =
      ((a₀ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * φ : ℝ) : ℂ)) := by
    rw [mul_pow, ← Complex.exp_nat_mul]; push_cast; ring_nf
  have hsq' : (star ((a₀ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) ^ 2 =
      star (((a₀ ^ 2 : ℝ) : ℂ) * Complex.exp (Complex.I * ((2 * φ : ℝ) : ℂ))) := by
    rw [← star_pow, hsq]
  rw [hsq, hsq', show (2 * θ : ℂ) = ((2 * θ : ℝ) : ℂ) by push_cast; ring,
    show 2 * (θ + φ) = 2 * θ + 2 * φ by ring]
  exact stationary_conjPair_re (a₀ ^ 2) (2 * φ) (2 * θ)

private theorem stationary_u1_eq (u₁bar γc u₂bar : ℝ) (K : ℝ → ℝ) (qc ε a₀ φ x t : ℝ) :
    asymptoticApprox₁ u₁bar γc u₂bar K qc ε
        (fun _ _ ↦ (a₀ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) (fun _ _ ↦ 0) x t =
      u₁bar + (2 * a₀ * ε) * Real.cos (qc * x + φ) +
        (2 * a₀ ^ 2 * harmonicCoeffPsi₁ γc u₁bar u₂bar K qc * ε ^ 2) *
          Real.cos (2 * (qc * x + φ)) := by
  rw [asymptoticApprox₁_def]
  have h1 : ((a₀ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) *
        Complex.exp (Complex.I * (qc : ℂ) * (x : ℂ)) +
      star ((a₀ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
        Complex.exp (-Complex.I * (qc : ℂ) * (x : ℂ))).re =
      2 * a₀ * Real.cos (qc * x + φ) := by
    rw [show Complex.I * (qc : ℂ) * (x : ℂ) = Complex.I * ((qc * x : ℝ) : ℂ) by push_cast; ring,
      show -Complex.I * (qc : ℂ) * (x : ℂ) = -Complex.I * ((qc * x : ℝ) : ℂ) by push_cast; ring]
    exact stationary_conjPair_re a₀ φ (qc * x)
  have h2 : (((a₀ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ^ 2 *
        Complex.exp (Complex.I * (2 * qc : ℂ) * (x : ℂ)) +
      (star ((a₀ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) ^ 2 *
        Complex.exp (-Complex.I * (2 * qc : ℂ) * (x : ℂ))).re =
      2 * a₀ ^ 2 * Real.cos (2 * (qc * x + φ)) := by
    rw [show Complex.I * (2 * qc : ℂ) * (x : ℂ) =
        Complex.I * (2 * ((qc * x : ℝ) : ℂ)) by push_cast; ring,
      show -Complex.I * (2 * qc : ℂ) * (x : ℂ) =
        -Complex.I * (2 * ((qc * x : ℝ) : ℂ)) by push_cast; ring]
    exact stationary_conjPair_sq_re a₀ φ (qc * x)
  rw [h1, h2]
  ring

private theorem stationary_u2_eq (γc u₁bar u₂bar : ℝ) (K : ℝ → ℝ) (qc ε a₀ φ x t : ℝ) :
    asymptoticApprox₂ γc u₁bar u₂bar K qc ε
        (fun _ _ ↦ (a₀ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) (fun _ _ ↦ 0) x t =
      u₂bar + (2 * a₀ * modeVectorRho₂ γc u₁bar K qc * ε) * Real.cos (qc * x + φ) +
        (2 * a₀ ^ 2 * harmonicCoeffPsi₂ γc u₁bar u₂bar K qc * ε ^ 2) *
          Real.cos (2 * (qc * x + φ)) := by
  rw [asymptoticApprox₂_def]
  have h1 : ((a₀ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)) *
        Complex.exp (Complex.I * (qc : ℂ) * (x : ℂ)) +
      star ((a₀ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) *
        Complex.exp (-Complex.I * (qc : ℂ) * (x : ℂ))).re =
      2 * a₀ * Real.cos (qc * x + φ) := by
    rw [show Complex.I * (qc : ℂ) * (x : ℂ) = Complex.I * ((qc * x : ℝ) : ℂ) by push_cast; ring,
      show -Complex.I * (qc : ℂ) * (x : ℂ) = -Complex.I * ((qc * x : ℝ) : ℂ) by push_cast; ring]
    exact stationary_conjPair_re a₀ φ (qc * x)
  have h2 : (((a₀ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))) ^ 2 *
        Complex.exp (Complex.I * (2 * qc : ℂ) * (x : ℂ)) +
      (star ((a₀ : ℂ) * Complex.exp (Complex.I * (φ : ℂ)))) ^ 2 *
        Complex.exp (-Complex.I * (2 * qc : ℂ) * (x : ℂ))).re =
      2 * a₀ ^ 2 * Real.cos (2 * (qc * x + φ)) := by
    rw [show Complex.I * (2 * qc : ℂ) * (x : ℂ) =
        Complex.I * (2 * ((qc * x : ℝ) : ℂ)) by push_cast; ring,
      show -Complex.I * (2 * qc : ℂ) * (x : ℂ) =
        -Complex.I * (2 * ((qc * x : ℝ) : ℂ)) by push_cast; ring]
    exact stationary_conjPair_sq_re a₀ φ (qc * x)
  rw [h1, h2]
  ring

/-- The stationary asymptotic expansion `(u₁^ε, u₂^ε)` at an admissible wavenumber
`q_c = 2 π k / L` is `L`-periodic and `C²` in `x` (satisfying `\eqref{eq:nd_bc}`). -/
theorem asymptoticApprox_stationary_periodic {L : ℝ} (hL : L ≠ 0) (k : ℤ)
    (u₁bar γc u₂bar : ℝ) (K : ℝ → ℝ) (ε a₀ φ t : ℝ) :
    let qc : ℝ := 2 * Real.pi * (k : ℝ) / L
    let A : ℝ → ℝ → ℂ := fun _ _ ↦ (a₀ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
    let B : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    Function.Periodic (fun x ↦ asymptoticApprox₁ u₁bar γc u₂bar K qc ε A B x t) L ∧
    Function.Periodic (fun x ↦ asymptoticApprox₂ γc u₁bar u₂bar K qc ε A B x t) L ∧
    ContDiff ℝ 2 (fun x ↦ asymptoticApprox₁ u₁bar γc u₂bar K qc ε A B x t) ∧
    ContDiff ℝ 2 (fun x ↦ asymptoticApprox₂ γc u₁bar u₂bar K qc ε A B x t) := by
  intro qc A B
  have hcos1 : ∀ x : ℝ, Real.cos (qc * (x + L) + φ) = Real.cos (qc * x + φ) := fun x ↦ by
    have harg : qc * (x + L) + φ = (qc * x + φ) + (k : ℤ) * (2 * Real.pi) := by
      dsimp only [qc]; field_simp [hL]; ring
    rw [harg, Real.cos_add_int_mul_two_pi]
  have hcos2 : ∀ x : ℝ, Real.cos (2 * (qc * (x + L) + φ)) = Real.cos (2 * (qc * x + φ)) :=
    fun x ↦ by
      have harg : 2 * (qc * (x + L) + φ) = 2 * (qc * x + φ) + (2 * k : ℤ) * (2 * Real.pi) := by
        dsimp only [qc]; push_cast; field_simp [hL]; ring
      rw [harg, Real.cos_add_int_mul_two_pi]
  have hu1_fn : (fun x ↦ asymptoticApprox₁ u₁bar γc u₂bar K qc ε A B x t) = fun x ↦
      u₁bar + (2 * a₀ * ε) * Real.cos (qc * x + φ) +
        (2 * a₀ ^ 2 * harmonicCoeffPsi₁ γc u₁bar u₂bar K qc * ε ^ 2) *
          Real.cos (2 * (qc * x + φ)) :=
    funext fun x ↦ stationary_u1_eq u₁bar γc u₂bar K qc ε a₀ φ x t
  have hu2_fn : (fun x ↦ asymptoticApprox₂ γc u₁bar u₂bar K qc ε A B x t) = fun x ↦
      u₂bar + (2 * a₀ * modeVectorRho₂ γc u₁bar K qc * ε) * Real.cos (qc * x + φ) +
        (2 * a₀ ^ 2 * harmonicCoeffPsi₂ γc u₁bar u₂bar K qc * ε ^ 2) *
          Real.cos (2 * (qc * x + φ)) :=
    funext fun x ↦ stationary_u2_eq γc u₁bar u₂bar K qc ε a₀ φ x t
  refine ⟨fun x ↦ ?_, fun x ↦ ?_, ?_, ?_⟩
  · rw [hu1_fn]; dsimp only; rw [hcos1 x, hcos2 x]
  · rw [hu2_fn]; dsimp only; rw [hcos1 x, hcos2 x]
  · rw [hu1_fn]; fun_prop
  · rw [hu2_fn]; fun_prop

private theorem integral_cos_mode_shift {L : ℝ} (hL : L ≠ 0) {k : ℤ} (hk : k ≠ 0)
    (m : ℤ) (hm : m ≠ 0) (θ : ℝ) :
    let qc : ℝ := 2 * Real.pi * (k : ℝ) / L
    ∫ x in (-L / 2)..(L / 2), Real.cos ((m : ℝ) * qc * x + θ) = 0 := by
  intro qc
  have hmq_ne : (m : ℝ) * qc ≠ 0 := by
    have hk' : (k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hk
    have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hm
    dsimp only [qc]
    exact mul_ne_zero hm' (div_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hk')
      hL)
  have hd : ∀ x ∈ Set.uIcc (-L / 2) (L / 2),
      HasDerivAt (fun y : ℝ ↦ Real.sin ((m : ℝ) * qc * y + θ) / ((m : ℝ) * qc))
        (Real.cos ((m : ℝ) * qc * x + θ)) x := fun x _ ↦ by
    have hlin : HasDerivAt (fun y : ℝ ↦ (m : ℝ) * qc * y + θ) ((m : ℝ) * qc) x := by
      simpa using ((hasDerivAt_id x).const_mul ((m : ℝ) * qc)).add_const θ
    have hsin : HasDerivAt (fun y : ℝ ↦ Real.sin ((m : ℝ) * qc * y + θ))
        (Real.cos ((m : ℝ) * qc * x + θ) * ((m : ℝ) * qc)) x :=
      (Real.hasDerivAt_sin _).comp x hlin
    convert hsin.div_const ((m : ℝ) * qc) using 1
    exact (mul_div_cancel_right₀ _ hmq_ne).symm
  have hint : IntervalIntegrable (fun x : ℝ ↦ Real.cos ((m : ℝ) * qc * x + θ))
      volume (-L / 2) (L / 2) :=
    (Continuous.intervalIntegrable (by fun_prop) (-L / 2) (L / 2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hint]
  have harg : (m : ℝ) * qc * (L / 2) + θ =
      ((m : ℝ) * qc * (-L / 2) + θ) + ((m * k : ℤ) : ℝ) * (2 * Real.pi) := by
    dsimp only [qc]; push_cast; field_simp [hL]; ring
  rw [harg, Real.sin_add_int_mul_two_pi, sub_self]

/-- The stationary asymptotic expansion `(u₁^ε, u₂^ε)` at a nonzero admissible wavenumber
`q_c = 2 π k / L` (`k ≠ 0`) preserves the exact equilibrium mass (`\eqref{eq:int_condnd}`). -/
theorem asymptoticApprox_stationary_mass {L : ℝ} (hL : L ≠ 0) {k : ℤ} (hk : k ≠ 0)
    (u₁bar γc u₂bar : ℝ) (K : ℝ → ℝ) (ε a₀ φ t : ℝ) :
    let qc : ℝ := 2 * Real.pi * (k : ℝ) / L
    let A : ℝ → ℝ → ℂ := fun _ _ ↦ (a₀ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
    let B : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    (∫ x in (-L / 2)..(L / 2), asymptoticApprox₁ u₁bar γc u₂bar K qc ε A B x t =
      L * u₁bar) ∧
    (∫ x in (-L / 2)..(L / 2), asymptoticApprox₂ γc u₁bar u₂bar K qc ε A B x t =
      L * u₂bar) := by
  intro qc A B
  have hi0 : ∀ c : ℝ, ∫ _ in (-L / 2)..(L / 2), c = L * c := fun c ↦ by
    rw [intervalIntegral.integral_const, smul_eq_mul, show L / 2 - -L / 2 = L by ring]
  have hi1 : ∫ x in (-L / 2)..(L / 2), Real.cos (qc * x + φ) = 0 := by
    simpa only [Int.cast_one, one_mul] using integral_cos_mode_shift hL hk 1 one_ne_zero φ
  have hi2 : ∫ x in (-L / 2)..(L / 2), Real.cos (2 * (qc * x + φ)) = 0 := by
    have h := integral_cos_mode_shift hL hk 2 (by decide) (2 * φ)
    dsimp only at h
    have hfn : (fun x : ℝ ↦ Real.cos (2 * (qc * x + φ))) =
        fun x ↦ Real.cos (((2 : ℤ) : ℝ) * (2 * Real.pi * (k : ℝ) / L) * x + 2 * φ) :=
      funext fun x ↦ by dsimp only [qc]; push_cast; ring_nf
    rw [hfn]; exact h
  have hc0 : IntervalIntegrable (fun _ : ℝ ↦ u₁bar) volume (-L / 2) (L / 2) :=
    continuousOn_const.intervalIntegrable
  have hc0' : IntervalIntegrable (fun _ : ℝ ↦ u₂bar) volume (-L / 2) (L / 2) :=
    continuousOn_const.intervalIntegrable
  have hc1 : ∀ r : ℝ, IntervalIntegrable (fun x : ℝ ↦ r * Real.cos (qc * x + φ))
      volume (-L / 2) (L / 2) := fun r ↦
    (Continuous.intervalIntegrable (by fun_prop) (-L / 2) (L / 2))
  have hc2 : ∀ r : ℝ, IntervalIntegrable (fun x : ℝ ↦ r * Real.cos (2 * (qc * x + φ)))
      volume (-L / 2) (L / 2) := fun r ↦
    (Continuous.intervalIntegrable (by fun_prop) (-L / 2) (L / 2))
  refine ⟨?_, ?_⟩
  · have hu1_fn : (fun x ↦ asymptoticApprox₁ u₁bar γc u₂bar K qc ε A B x t) = fun x ↦
        u₁bar + (2 * a₀ * ε) * Real.cos (qc * x + φ) +
          (2 * a₀ ^ 2 * harmonicCoeffPsi₁ γc u₁bar u₂bar K qc * ε ^ 2) *
            Real.cos (2 * (qc * x + φ)) :=
      funext fun x ↦ stationary_u1_eq u₁bar γc u₂bar K qc ε a₀ φ x t
    rw [hu1_fn, intervalIntegral.integral_add (hc0.add (hc1 _)) (hc2 _),
      intervalIntegral.integral_add hc0 (hc1 _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hi0, hi1, hi2, mul_zero, mul_zero, add_zero, add_zero]
  · have hu2_fn : (fun x ↦ asymptoticApprox₂ γc u₁bar u₂bar K qc ε A B x t) = fun x ↦
        u₂bar + (2 * a₀ * modeVectorRho₂ γc u₁bar K qc * ε) * Real.cos (qc * x + φ) +
          (2 * a₀ ^ 2 * harmonicCoeffPsi₂ γc u₁bar u₂bar K qc * ε ^ 2) *
            Real.cos (2 * (qc * x + φ)) :=
      funext fun x ↦ stationary_u2_eq γc u₁bar u₂bar K qc ε a₀ φ x t
    rw [hu2_fn, intervalIntegral.integral_add (hc0'.add (hc1 _)) (hc2 _),
      intervalIntegral.integral_add hc0' (hc1 _), intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, hi0, hi1, hi2, mul_zero, mul_zero, add_zero, add_zero]

/-! ### 3. Uniform `O(ε³)` Stationary PDE Residual & Fredholm Compatibility -/

private theorem periodicKernelConv_cos_shift {K : ℝ → ℝ} (hK : IsSymmetricCompactKernel 1 K)
    (q φ x : ℝ) :
    periodicKernelConv 1 K (fun z ↦ Real.cos (q * z + φ)) x =
      kernelFourierCos K q * Real.cos (q * x + φ) := by
  let f₁ : ℝ → ℝ := fun z ↦ Real.cos (q * z)
  let f₂ : ℝ → ℝ := fun z ↦ Real.sin (q * z)
  have hadd : (fun z ↦ Real.cos (q * z + φ)) = Real.cos φ • f₁ + (-Real.sin φ) • f₂ :=
    funext fun z ↦ by simp [f₁, f₂, Real.cos_add]; ring
  have hf₁ : Continuous (Real.cos φ • f₁) :=
    Continuous.smul continuous_const (Real.continuous_cos.comp (by fun_prop))
  have hf₂ : Continuous ((-Real.sin φ) • f₂) :=
    Continuous.smul continuous_const (Real.continuous_sin.comp (by fun_prop))
  rw [hadd, periodicKernelConv_add_right hK.integrable hf₁ hf₂, Pi.add_apply,
    periodicKernelConv_smul_right, periodicKernelConv_smul_right, Pi.smul_apply, Pi.smul_apply,
    smul_eq_mul, smul_eq_mul, periodicKernelConv_cos hK, periodicKernelConv_sin hK, Real.cos_add]
  ring

/-- Rigorous uniform `O(ε³)` stationary PDE residual bound (`\eqref{eq:u1u2}`): substituting the
two-mode small-amplitude expansion `(u₁^ε, u₂^ε)` at `A = a₀ e^{i φ}`, `B = 0`, and
`γ(ε) = γc + ε² γ₂` into the exact `IsNDAdvectionDiffusionSol` operator (`periodicKernelConv 1 K`)
gives a residual bounded uniformly by `C * ε³` for all `ε ∈ (0, 1]` and all `x, t : ℝ`. -/
theorem asymptoticApprox_stationary_pde_residual {γc γ₂ u₁bar u₂bar qc a₀ φ : ℝ} {K : ℝ → ℝ}
    (hK : IsSymmetricCompactKernel 1 K)
    (hc : γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K qc ^ 2 = 1)
    (h2qc : 1 - γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K (2 * qc) ^ 2 ≠ 0) :
    let A : ℝ → ℝ → ℂ := fun _ _ ↦ (a₀ : ℂ) * Complex.exp (Complex.I * (φ : ℂ))
    let B : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let u₁ : ℝ → ℝ → ℝ → ℝ := fun ε ↦ asymptoticApprox₁ u₁bar γc u₂bar K qc ε A B
    let u₂ : ℝ → ℝ → ℝ → ℝ := fun ε ↦ asymptoticApprox₂ γc u₁bar u₂bar K qc ε A B
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Ioc (0 : ℝ) 1, ∀ x t : ℝ,
      |deriv (fun s ↦ u₁ ε x s) t - (1 * iteratedDeriv 2 (fun y ↦ u₁ ε y t) x +
          (γc + ε ^ 2 * γ₂) * deriv (fun y ↦ u₁ ε y t *
            deriv (periodicKernelConv 1 K (fun z ↦ u₂ ε z t)) y) x)| ≤ C * ε ^ 3 ∧
      |deriv (fun s ↦ u₂ ε x s) t - (1 * iteratedDeriv 2 (fun y ↦ u₂ ε y t) x +
          (γc + ε ^ 2 * γ₂) * deriv (fun y ↦ u₂ ε y t *
            deriv (periodicKernelConv 1 K (fun z ↦ u₁ ε z t)) y) x)| ≤ C * ε ^ 3 := by
  intro A B u₁ u₂
  obtain ⟨hγc, hu₁, _, hKqc⟩ := critical_ne_zero hc
  let ρ₂ := modeVectorRho₂ γc u₁bar K qc
  let ψ₁ := harmonicCoeffPsi₁ γc u₁bar u₂bar K qc
  let ψ₂ := harmonicCoeffPsi₂ γc u₁bar u₂bar K qc
  let K₁ := kernelFourierCos K qc
  let K₂ := kernelFourierCos K (2 * qc)
  let c₁ : ℝ → ℝ := fun y ↦ Real.cos (qc * y + φ)
  let s₁ : ℝ → ℝ := fun y ↦ Real.sin (qc * y + φ)
  let c₂ : ℝ → ℝ := fun y ↦ Real.cos (2 * (qc * y + φ))
  let s₂ : ℝ → ℝ := fun y ↦ Real.sin (2 * (qc * y + φ))
  have hc₁_deriv : ∀ y, HasDerivAt c₁ (-qc * s₁ y) y := fun y ↦ by
    have hlin : HasDerivAt (fun z ↦ qc * z + φ) qc y :=
      (((hasDerivAt_id y).const_mul qc).add_const φ).congr_deriv (by ring)
    have h := (Real.hasDerivAt_cos (qc * y + φ)).comp y hlin
    exact h.congr_deriv (by dsimp only [s₁]; ring)
  have hs₁_deriv : ∀ y, HasDerivAt s₁ (qc * c₁ y) y := fun y ↦ by
    have hlin : HasDerivAt (fun z ↦ qc * z + φ) qc y :=
      (((hasDerivAt_id y).const_mul qc).add_const φ).congr_deriv (by ring)
    have h := (Real.hasDerivAt_sin (qc * y + φ)).comp y hlin
    exact h.congr_deriv (by dsimp only [c₁]; ring)
  have hc₂_deriv : ∀ y, HasDerivAt c₂ (-2 * qc * s₂ y) y := fun y ↦ by
    have hlin : HasDerivAt (fun z ↦ 2 * (qc * z + φ)) (2 * qc) y :=
      ((((hasDerivAt_id y).const_mul qc).add_const φ).const_mul 2).congr_deriv (by ring)
    have h := (Real.hasDerivAt_cos (2 * (qc * y + φ))).comp y hlin
    exact h.congr_deriv (by dsimp only [s₂]; ring)
  have hs₂_deriv : ∀ y, HasDerivAt s₂ (2 * qc * c₂ y) y := fun y ↦ by
    have hlin : HasDerivAt (fun z ↦ 2 * (qc * z + φ)) (2 * qc) y :=
      ((((hasDerivAt_id y).const_mul qc).add_const φ).const_mul 2).congr_deriv (by ring)
    have h := (Real.hasDerivAt_sin (2 * (qc * y + φ))).comp y hlin
    exact h.congr_deriv (by dsimp only [c₂]; ring)
  have hu₁_eq : ∀ ε t y, u₁ ε y t =
      u₁bar + (2 * a₀ * ε) * c₁ y + (2 * a₀ ^ 2 * ψ₁ * ε ^ 2) * c₂ y := fun ε t y ↦
    stationary_u1_eq u₁bar γc u₂bar K qc ε a₀ φ y t
  have hu₂_eq : ∀ ε t y, u₂ ε y t =
      u₂bar + (2 * a₀ * ρ₂ * ε) * c₁ y + (2 * a₀ ^ 2 * ψ₂ * ε ^ 2) * c₂ y := fun ε t y ↦
    stationary_u2_eq γc u₁bar u₂bar K qc ε a₀ φ y t
  have hconv : ∀ (b₀ b₁ b₂ y : ℝ),
      periodicKernelConv 1 K (fun z ↦ b₀ + b₁ * c₁ z + b₂ * c₂ z) y =
        b₀ + (b₁ * K₁) * c₁ y + (b₂ * K₂) * c₂ y := fun b₀ b₁ b₂ y ↦ by
    have hc_c1 : Continuous (b₁ • c₁) :=
      continuous_const.smul (Real.continuous_cos.comp (by fun_prop))
    have hc_c2 : Continuous (b₂ • c₂) :=
      continuous_const.smul (Real.continuous_cos.comp (by fun_prop))
    have hsplit : (fun z ↦ b₀ + b₁ * c₁ z + b₂ * c₂ z) = ((fun _ ↦ b₀) + b₁ • c₁) + b₂ • c₂ := rfl
    rw [hsplit, periodicKernelConv_add_right hK.integrable (continuous_const.add hc_c1) hc_c2,
      Pi.add_apply, periodicKernelConv_add_right hK.integrable continuous_const hc_c1, Pi.add_apply,
      periodicKernelConv_const hK, periodicKernelConv_smul_right, periodicKernelConv_smul_right,
      Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul,
      periodicKernelConv_cos_shift hK qc φ y]
    have hc2_eq : periodicKernelConv 1 K c₂ y = K₂ * c₂ y := by
      have hc2_fun : c₂ = fun z ↦ Real.cos (2 * qc * z + 2 * φ) :=
        funext fun z ↦ congrArg Real.cos (by ring)
      simp only [K₂]
      rw [hc2_fun, periodicKernelConv_cos_shift hK (2 * qc) (2 * φ) y]
    rw [hc2_eq]; dsimp only [K₁]; ring
  have hlin_d2 : ∀ (b₀ b₁ b₂ x : ℝ),
      iteratedDeriv 2 (fun y ↦ b₀ + b₁ * c₁ y + b₂ * c₂ y) x =
        -(qc ^ 2 * b₁ * c₁ x) - 4 * qc ^ 2 * b₂ * c₂ x := fun b₀ b₁ b₂ x ↦ by
    have hd1_at : ∀ y, HasDerivAt (fun z ↦ b₀ + b₁ * c₁ z + b₂ * c₂ z)
        ((-qc * b₁) * s₁ y + (-2 * qc * b₂) * s₂ y) y := fun y ↦ by
      convert ((hasDerivAt_const y b₀).add ((hc₁_deriv y).const_mul b₁)).add
        ((hc₂_deriv y).const_mul b₂) using 1
      ring
    have hd1 : deriv (fun y ↦ b₀ + b₁ * c₁ y + b₂ * c₂ y) =
        fun y ↦ (-qc * b₁) * s₁ y + (-2 * qc * b₂) * s₂ y := funext fun y ↦ (hd1_at y).deriv
    have hd2_at : HasDerivAt (fun y ↦ (-qc * b₁) * s₁ y + (-2 * qc * b₂) * s₂ y)
        (-(qc ^ 2 * b₁ * c₁ x) - 4 * qc ^ 2 * b₂ * c₂ x) x := by
      convert ((hs₁_deriv x).const_mul (-qc * b₁)).add
        ((hs₂_deriv x).const_mul (-2 * qc * b₂)) using 1
      ring
    rw [iteratedDeriv_succ, iteratedDeriv_succ, iteratedDeriv_zero, hd1, hd2_at.deriv]
  have hprod_deriv : ∀ (a₀' a₁' a₂' b₀' k₁ k₂ x : ℝ),
      deriv (fun y ↦ (a₀' + a₁' * c₁ y + a₂' * c₂ y) *
        deriv (fun z ↦ b₀' + k₁ * c₁ z + k₂ * c₂ z) y) x =
        -(a₀' * qc ^ 2 * k₁ * c₁ x) - 4 * a₀' * qc ^ 2 * k₂ * c₂ x +
          a₁' * k₁ * qc ^ 2 * (s₁ x ^ 2 - c₁ x ^ 2) +
          qc ^ 2 * (a₁' * k₂ * (2 * s₁ x * s₂ x - 4 * c₁ x * c₂ x) +
            a₂' * k₁ * (2 * s₂ x * s₁ x - c₂ x * c₁ x)) +
          a₂' * k₂ * qc ^ 2 * (4 * s₂ x ^ 2 - 4 * c₂ x ^ 2) := by
    intro a₀' a₁' a₂' b₀' k₁ k₂ x
    have hk_at : ∀ z, HasDerivAt (fun w ↦ b₀' + k₁ * c₁ w + k₂ * c₂ w)
        ((-qc * k₁) * s₁ z + (-2 * qc * k₂) * s₂ z) z := fun z ↦ by
      convert ((hasDerivAt_const z b₀').add ((hc₁_deriv z).const_mul k₁)).add
        ((hc₂_deriv z).const_mul k₂) using 1
      ring
    have hk_deriv : deriv (fun z ↦ b₀' + k₁ * c₁ z + k₂ * c₂ z) =
        fun z ↦ (-qc * k₁) * s₁ z + (-2 * qc * k₂) * s₂ z := funext fun z ↦ (hk_at z).deriv
    have hda : HasDerivAt (fun y ↦ a₀' + a₁' * c₁ y + a₂' * c₂ y)
        (a₁' * (-qc * s₁ x) + a₂' * (-2 * qc * s₂ x)) x := by
      convert ((hasDerivAt_const x a₀').add ((hc₁_deriv x).const_mul a₁')).add
        ((hc₂_deriv x).const_mul a₂') using 1
      ring
    have hdk : HasDerivAt (fun y ↦ (-qc * k₁) * s₁ y + (-2 * qc * k₂) * s₂ y)
        ((-qc * k₁) * (qc * c₁ x) + (-2 * qc * k₂) * (2 * qc * c₂ x)) x := by
      convert ((hs₁_deriv x).const_mul (-qc * k₁)).add
        ((hs₂_deriv x).const_mul (-2 * qc * k₂)) using 1
    have hm : (fun y ↦ (a₀' + a₁' * c₁ y + a₂' * c₂ y) *
        deriv (fun z ↦ b₀' + k₁ * c₁ z + k₂ * c₂ z) y) =
        (fun y ↦ a₀' + a₁' * c₁ y + a₂' * c₂ y) *
          (fun y ↦ (-qc * k₁) * s₁ y + (-2 * qc * k₂) * s₂ y) := by
      ext y; simp only [hk_deriv, Pi.mul_apply]
    rw [hm, (hda.mul hdk).deriv]
    ring
  have hhtrig : ∀ y, s₁ y ^ 2 - c₁ y ^ 2 = -c₂ y := fun y ↦ by
    simp only [c₂, c₁, s₁]; rw [Real.cos_two_mul, ← Real.sin_sq_add_cos_sq (qc * y + φ)]; ring
  have h1_crit : γc * u₁bar * ρ₂ * K₁ = -1 := by
    dsimp only [ρ₂, K₁]; rw [modeVectorRho₂_def]; field_simp [hγc, hu₁, hKqc]
  have hpsi1_id : ψ₁ + γc * u₁bar * K₂ * ψ₂ = 1 / (2 * u₁bar) := by
    have h := congr_fun (linearSymbolAt_two_mulVec_harmonicVectorPsi h2qc) 0
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, linearSymbolAt_00, linearSymbolAt_01,
      harmonicVectorPsi_0, harmonicVectorPsi_1, ψ₁, ψ₂, K₂] using h
  have hpsi2_id : γc * u₂bar * K₂ * ψ₁ + ψ₂ = 1 / (2 * u₁bar) := by
    have h := congr_fun (linearSymbolAt_two_mulVec_harmonicVectorPsi h2qc) 1
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, linearSymbolAt_10, linearSymbolAt_11,
      harmonicVectorPsi_0, harmonicVectorPsi_1, ψ₁, ψ₂, K₂] using h
  have hrhs1 : ∀ ε x t, 1 * iteratedDeriv 2 (fun y ↦ u₁ ε y t) x +
      (γc + ε ^ 2 * γ₂) * deriv (fun y ↦ u₁ ε y t *
        deriv (periodicKernelConv 1 K (fun z ↦ u₂ ε z t)) y) x =
      ε ^ 3 * (
        (-2 * a₀ * γ₂ * u₁bar * qc ^ 2 * ρ₂ * K₁ * c₁ x +
          4 * a₀ ^ 3 * γc * qc ^ 2 * ψ₂ * K₂ * (2 * s₁ x * s₂ x - 4 * c₁ x * c₂ x) +
          4 * a₀ ^ 3 * γc * qc ^ 2 * ψ₁ * ρ₂ * K₁ * (2 * s₂ x * s₁ x - c₂ x * c₁ x)) +
        ε * (-8 * a₀ ^ 2 * γ₂ * qc ^ 2 * u₁bar * ψ₂ * K₂ * c₂ x +
          4 * a₀ ^ 2 * γ₂ * qc ^ 2 * ρ₂ * K₁ * (-c₂ x) +
          4 * a₀ ^ 4 * γc * qc ^ 2 * ψ₁ * ψ₂ * K₂ * (4 * s₂ x ^ 2 - 4 * c₂ x ^ 2)) +
        ε ^ 2 * (4 * a₀ ^ 3 * γ₂ * qc ^ 2 * ψ₂ * K₂ * (2 * s₁ x * s₂ x - 4 * c₁ x * c₂ x) +
          4 * a₀ ^ 3 * γ₂ * qc ^ 2 * ψ₁ * ρ₂ * K₁ * (2 * s₂ x * s₁ x - c₂ x * c₁ x)) +
        ε ^ 3 * (4 * a₀ ^ 4 * γ₂ * qc ^ 2 * ψ₁ * ψ₂ * K₂ * (4 * s₂ x ^ 2 - 4 * c₂ x ^ 2))) := by
    intro ε x t
    simp_rw [hu₁_eq, hu₂_eq]
    have hcv : periodicKernelConv 1 K (fun z ↦ u₂bar + 2 * a₀ * ρ₂ * ε * c₁ z +
        2 * a₀ ^ 2 * ψ₂ * ε ^ 2 * c₂ z) = fun y ↦ u₂bar +
        (2 * a₀ * ρ₂ * ε * K₁) * c₁ y + (2 * a₀ ^ 2 * ψ₂ * ε ^ 2 * K₂) * c₂ y :=
      funext fun y ↦ hconv u₂bar (2 * a₀ * ρ₂ * ε) (2 * a₀ ^ 2 * ψ₂ * ε ^ 2) y
    rw [hcv, hlin_d2, hprod_deriv u₁bar (2 * a₀ * ε) (2 * a₀ ^ 2 * ψ₁ * ε ^ 2)
      u₂bar (2 * a₀ * ρ₂ * ε * K₁) (2 * a₀ ^ 2 * ψ₂ * ε ^ 2 * K₂) x, hhtrig x]
    have h_o1 : 2 * a₀ * qc ^ 2 * (1 + γc * u₁bar * ρ₂ * K₁) = 0 := by rw [h1_crit]; ring
    have h_o2 : 8 * a₀ ^ 2 * qc ^ 2 * (ψ₁ + γc * u₁bar * K₂ * ψ₂) +
        4 * a₀ ^ 2 * qc ^ 2 * (γc * ρ₂ * K₁) = 0 := by
      rw [hpsi1_id]
      have hr : γc * ρ₂ * K₁ = -1 / u₁bar := by
        calc γc * ρ₂ * K₁ = (γc * u₁bar * ρ₂ * K₁) / u₁bar := by field_simp [hu₁]
          _ = -1 / u₁bar := by rw [h1_crit]
      rw [hr]; field_simp [hu₁]; ring
    apply eq_of_sub_eq_zero
    calc _ = -(ε * (2 * a₀ * qc ^ 2 * (1 + γc * u₁bar * ρ₂ * K₁)) * c₁ x) -
          ε ^ 2 * (8 * a₀ ^ 2 * qc ^ 2 * (ψ₁ + γc * u₁bar * K₂ * ψ₂) +
            4 * a₀ ^ 2 * qc ^ 2 * (γc * ρ₂ * K₁)) * c₂ x := by ring
      _ = 0 := by rw [h_o1, h_o2]; ring
  have hrhs2 : ∀ ε x t, 1 * iteratedDeriv 2 (fun y ↦ u₂ ε y t) x +
      (γc + ε ^ 2 * γ₂) * deriv (fun y ↦ u₂ ε y t *
        deriv (periodicKernelConv 1 K (fun z ↦ u₁ ε z t)) y) x =
      ε ^ 3 * (
        (-2 * a₀ * γ₂ * u₂bar * qc ^ 2 * K₁ * c₁ x +
          4 * a₀ ^ 3 * γc * qc ^ 2 * ρ₂ * ψ₁ * K₂ * (2 * s₁ x * s₂ x - 4 * c₁ x * c₂ x) +
          4 * a₀ ^ 3 * γc * qc ^ 2 * ψ₂ * K₁ * (2 * s₂ x * s₁ x - c₂ x * c₁ x)) +
        ε * (-8 * a₀ ^ 2 * γ₂ * qc ^ 2 * u₂bar * ψ₁ * K₂ * c₂ x +
          4 * a₀ ^ 2 * γ₂ * qc ^ 2 * ρ₂ * K₁ * (-c₂ x) +
          4 * a₀ ^ 4 * γc * qc ^ 2 * ψ₂ * ψ₁ * K₂ * (4 * s₂ x ^ 2 - 4 * c₂ x ^ 2)) +
        ε ^ 2 * (4 * a₀ ^ 3 * γ₂ * qc ^ 2 * ρ₂ * ψ₁ * K₂ * (2 * s₁ x * s₂ x - 4 * c₁ x * c₂ x) +
          4 * a₀ ^ 3 * γ₂ * qc ^ 2 * ψ₂ * K₁ * (2 * s₂ x * s₁ x - c₂ x * c₁ x)) +
        ε ^ 3 * (4 * a₀ ^ 4 * γ₂ * qc ^ 2 * ψ₂ * ψ₁ * K₂ * (4 * s₂ x ^ 2 - 4 * c₂ x ^ 2))) := by
    intro ε x t
    simp_rw [hu₁_eq, hu₂_eq]
    have hcv : periodicKernelConv 1 K (fun z ↦ u₁bar + 2 * a₀ * ε * c₁ z +
        2 * a₀ ^ 2 * ψ₁ * ε ^ 2 * c₂ z) = fun y ↦ u₁bar +
        (2 * a₀ * ε * K₁) * c₁ y + (2 * a₀ ^ 2 * ψ₁ * ε ^ 2 * K₂) * c₂ y :=
      funext fun y ↦ hconv u₁bar (2 * a₀ * ε) (2 * a₀ ^ 2 * ψ₁ * ε ^ 2) y
    rw [hcv, hlin_d2, hprod_deriv u₂bar (2 * a₀ * ρ₂ * ε) (2 * a₀ ^ 2 * ψ₂ * ε ^ 2)
      u₁bar (2 * a₀ * ε * K₁) (2 * a₀ ^ 2 * ψ₁ * ε ^ 2 * K₂) x, hhtrig x]
    have h_o1 : 2 * a₀ * qc ^ 2 * (ρ₂ + γc * u₂bar * K₁) = 0 := by
      have : ρ₂ + γc * u₂bar * K₁ = 0 := by
        dsimp only [ρ₂, K₁]; rw [modeVectorRho₂_def]; field_simp [hγc, hu₁, hKqc]; linarith [hc]
      rw [this, mul_zero]
    have h_o2 : 8 * a₀ ^ 2 * qc ^ 2 * (ψ₂ + γc * u₂bar * K₂ * ψ₁) +
        4 * a₀ ^ 2 * qc ^ 2 * (γc * ρ₂ * K₁) = 0 := by
      rw [add_comm ψ₂ _, hpsi2_id]
      have hr : γc * ρ₂ * K₁ = -1 / u₁bar := by
        calc γc * ρ₂ * K₁ = (γc * u₁bar * ρ₂ * K₁) / u₁bar := by field_simp [hu₁]
          _ = -1 / u₁bar := by rw [h1_crit]
      rw [hr]; field_simp [hu₁]; ring
    apply eq_of_sub_eq_zero
    calc _ = -(ε * (2 * a₀ * qc ^ 2 * (ρ₂ + γc * u₂bar * K₁)) * c₁ x) -
          ε ^ 2 * (8 * a₀ ^ 2 * qc ^ 2 * (ψ₂ + γc * u₂bar * K₂ * ψ₁) +
            4 * a₀ ^ 2 * qc ^ 2 * (γc * ρ₂ * K₁)) * c₂ x := by ring
      _ = 0 := by rw [h_o1, h_o2]; ring
  let M₁ : ℝ :=
    (|-2 * a₀ * γ₂ * u₁bar * qc ^ 2 * ρ₂ * K₁| +
      |4 * a₀ ^ 3 * γc * qc ^ 2 * ψ₂ * K₂| * 6 +
      |4 * a₀ ^ 3 * γc * qc ^ 2 * ψ₁ * ρ₂ * K₁| * 3) +
    (|-8 * a₀ ^ 2 * γ₂ * qc ^ 2 * u₁bar * ψ₂ * K₂| +
      |4 * a₀ ^ 2 * γ₂ * qc ^ 2 * ρ₂ * K₁| +
      |4 * a₀ ^ 4 * γc * qc ^ 2 * ψ₁ * ψ₂ * K₂| * 8) +
    (|4 * a₀ ^ 3 * γ₂ * qc ^ 2 * ψ₂ * K₂| * 6 +
      |4 * a₀ ^ 3 * γ₂ * qc ^ 2 * ψ₁ * ρ₂ * K₁| * 3) +
    |4 * a₀ ^ 4 * γ₂ * qc ^ 2 * ψ₁ * ψ₂ * K₂| * 8
  let M₂ : ℝ :=
    (|-2 * a₀ * γ₂ * u₂bar * qc ^ 2 * K₁| +
      |4 * a₀ ^ 3 * γc * qc ^ 2 * ρ₂ * ψ₁ * K₂| * 6 +
      |4 * a₀ ^ 3 * γc * qc ^ 2 * ψ₂ * K₁| * 3) +
    (|-8 * a₀ ^ 2 * γ₂ * qc ^ 2 * u₂bar * ψ₁ * K₂| +
      |4 * a₀ ^ 2 * γ₂ * qc ^ 2 * ρ₂ * K₁| +
      |4 * a₀ ^ 4 * γc * qc ^ 2 * ψ₂ * ψ₁ * K₂| * 8) +
    (|4 * a₀ ^ 3 * γ₂ * qc ^ 2 * ρ₂ * ψ₁ * K₂| * 6 +
      |4 * a₀ ^ 3 * γ₂ * qc ^ 2 * ψ₂ * K₁| * 3) +
    |4 * a₀ ^ 4 * γ₂ * qc ^ 2 * ψ₂ * ψ₁ * K₂| * 8
  refine ⟨max M₁ M₂, le_trans (by positivity) (le_max_left M₁ M₂), fun ε hε x t ↦ ?_⟩
  have hε0 : 0 < ε := hε.1
  have hε1 : ε ≤ 1 := hε.2
  have hεp2 : ε ^ 2 ≤ 1 := pow_le_one₀ hε0.le hε1
  have hεp3 : ε ^ 3 ≤ 1 := pow_le_one₀ hε0.le hε1
  have hc1b : |c₁ x| ≤ 1 := Real.abs_cos_le_one _
  have hs1b : |s₁ x| ≤ 1 := Real.abs_sin_le_one _
  have hc2b : |c₂ x| ≤ 1 := Real.abs_cos_le_one _
  have hs2b : |s₂ x| ≤ 1 := Real.abs_sin_le_one _
  have hbA : |2 * s₁ x * s₂ x - 4 * c₁ x * c₂ x| ≤ 6 :=
    (abs_sub _ _).trans (by
      calc |2 * s₁ x * s₂ x| + |4 * c₁ x * c₂ x|
          = 2 * |s₁ x| * |s₂ x| + 4 * |c₁ x| * |c₂ x| := by simp [abs_mul, mul_assoc]
        _ ≤ 2 * 1 * 1 + 4 * 1 * 1 := by gcongr
        _ = 6 := by norm_num)
  have hbB : |2 * s₂ x * s₁ x - c₂ x * c₁ x| ≤ 3 :=
    (abs_sub _ _).trans (by
      calc |2 * s₂ x * s₁ x| + |c₂ x * c₁ x|
          = 2 * |s₂ x| * |s₁ x| + |c₂ x| * |c₁ x| := by simp [abs_mul, mul_assoc]
        _ ≤ 2 * 1 * 1 + 1 * 1 := by gcongr
        _ = 3 := by norm_num)
  have hbC : |4 * s₂ x ^ 2 - 4 * c₂ x ^ 2| ≤ 8 :=
    (abs_sub _ _).trans (by
      calc |4 * s₂ x ^ 2| + |4 * c₂ x ^ 2|
          = 4 * |s₂ x| ^ 2 + 4 * |c₂ x| ^ 2 := by simp [abs_mul, abs_pow]
        _ ≤ 4 * 1 ^ 2 + 4 * 1 ^ 2 := by gcongr
        _ = 8 := by norm_num)
  have hdt1 : deriv (fun s ↦ u₁ ε x s) t = 0 := by simp [u₁, asymptoticApprox₁_def, A, B]
  have hdt2 : deriv (fun s ↦ u₂ ε x s) t = 0 := by simp [u₂, asymptoticApprox₂_def, A, B]
  refine ⟨?_, ?_⟩
  · rw [hdt1, zero_sub, abs_neg, hrhs1 ε x t, abs_mul, abs_of_pos (pow_pos hε0 3)]
    have hbound : |(-2 * a₀ * γ₂ * u₁bar * qc ^ 2 * ρ₂ * K₁ * c₁ x +
          4 * a₀ ^ 3 * γc * qc ^ 2 * ψ₂ * K₂ * (2 * s₁ x * s₂ x - 4 * c₁ x * c₂ x) +
          4 * a₀ ^ 3 * γc * qc ^ 2 * ψ₁ * ρ₂ * K₁ * (2 * s₂ x * s₁ x - c₂ x * c₁ x)) +
        ε * (-8 * a₀ ^ 2 * γ₂ * qc ^ 2 * u₁bar * ψ₂ * K₂ * c₂ x +
          4 * a₀ ^ 2 * γ₂ * qc ^ 2 * ρ₂ * K₁ * (-c₂ x) +
          4 * a₀ ^ 4 * γc * qc ^ 2 * ψ₁ * ψ₂ * K₂ * (4 * s₂ x ^ 2 - 4 * c₂ x ^ 2)) +
        ε ^ 2 * (4 * a₀ ^ 3 * γ₂ * qc ^ 2 * ψ₂ * K₂ * (2 * s₁ x * s₂ x - 4 * c₁ x * c₂ x) +
          4 * a₀ ^ 3 * γ₂ * qc ^ 2 * ψ₁ * ρ₂ * K₁ * (2 * s₂ x * s₁ x - c₂ x * c₁ x)) +
        ε ^ 3 * (4 * a₀ ^ 4 * γ₂ * qc ^ 2 * ψ₁ * ψ₂ * K₂ *
          (4 * s₂ x ^ 2 - 4 * c₂ x ^ 2))| ≤ M₁ := by
      refine (abs_add_le _ _).trans ?_
      refine add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hc1b)
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hbA (abs_nonneg _))))
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hbB (abs_nonneg _))))
        (by rw [abs_mul, abs_of_pos hε0]
            refine le_trans (mul_le_of_le_one_left (abs_nonneg _) hε1)
              ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
                (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hc2b)
                (by rw [abs_mul, abs_neg]; exact mul_le_of_le_one_right (abs_nonneg _) hc2b)))
                (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hbC (abs_nonneg _)))))))
        (by rw [abs_mul, abs_of_pos (pow_pos hε0 2)]
            refine le_trans (mul_le_of_le_one_left (abs_nonneg _) hεp2)
              ((abs_add_le _ _).trans (add_le_add
                (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hbA (abs_nonneg _))
                (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hbB (abs_nonneg _)))))))
        (by rw [abs_mul, abs_of_pos (pow_pos hε0 3)]
            exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hεp3)
              (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hbC (abs_nonneg _)))
    calc ε ^ 3 * _ ≤ ε ^ 3 * M₁ := mul_le_mul_of_nonneg_left hbound (pow_nonneg hε0.le 3)
      _ ≤ ε ^ 3 * max M₁ M₂ := mul_le_mul_of_nonneg_left (le_max_left M₁ M₂) (pow_nonneg hε0.le 3)
      _ = max M₁ M₂ * ε ^ 3 := mul_comm _ _
  · rw [hdt2, zero_sub, abs_neg, hrhs2 ε x t, abs_mul, abs_of_pos (pow_pos hε0 3)]
    have hbound : |(-2 * a₀ * γ₂ * u₂bar * qc ^ 2 * K₁ * c₁ x +
          4 * a₀ ^ 3 * γc * qc ^ 2 * ρ₂ * ψ₁ * K₂ * (2 * s₁ x * s₂ x - 4 * c₁ x * c₂ x) +
          4 * a₀ ^ 3 * γc * qc ^ 2 * ψ₂ * K₁ * (2 * s₂ x * s₁ x - c₂ x * c₁ x)) +
        ε * (-8 * a₀ ^ 2 * γ₂ * qc ^ 2 * u₂bar * ψ₁ * K₂ * c₂ x +
          4 * a₀ ^ 2 * γ₂ * qc ^ 2 * ρ₂ * K₁ * (-c₂ x) +
          4 * a₀ ^ 4 * γc * qc ^ 2 * ψ₂ * ψ₁ * K₂ * (4 * s₂ x ^ 2 - 4 * c₂ x ^ 2)) +
        ε ^ 2 * (4 * a₀ ^ 3 * γ₂ * qc ^ 2 * ρ₂ * ψ₁ * K₂ * (2 * s₁ x * s₂ x - 4 * c₁ x * c₂ x) +
          4 * a₀ ^ 3 * γ₂ * qc ^ 2 * ψ₂ * K₁ * (2 * s₂ x * s₁ x - c₂ x * c₁ x)) +
        ε ^ 3 * (4 * a₀ ^ 4 * γ₂ * qc ^ 2 * ψ₂ * ψ₁ * K₂ *
          (4 * s₂ x ^ 2 - 4 * c₂ x ^ 2))| ≤ M₂ := by
      refine (abs_add_le _ _).trans ?_
      refine add_le_add ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
        ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
          (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hc1b)
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hbA (abs_nonneg _))))
          (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hbB (abs_nonneg _))))
        (by rw [abs_mul, abs_of_pos hε0]
            refine le_trans (mul_le_of_le_one_left (abs_nonneg _) hε1)
              ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add
                (by rw [abs_mul]; exact mul_le_of_le_one_right (abs_nonneg _) hc2b)
                (by rw [abs_mul, abs_neg]; exact mul_le_of_le_one_right (abs_nonneg _) hc2b)))
                (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hbC (abs_nonneg _)))))))
        (by rw [abs_mul, abs_of_pos (pow_pos hε0 2)]
            refine le_trans (mul_le_of_le_one_left (abs_nonneg _) hεp2)
              ((abs_add_le _ _).trans (add_le_add
                (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hbA (abs_nonneg _))
                (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hbB (abs_nonneg _)))))))
        (by rw [abs_mul, abs_of_pos (pow_pos hε0 3)]
            exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hεp3)
              (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left hbC (abs_nonneg _)))
    calc ε ^ 3 * _ ≤ ε ^ 3 * M₂ := mul_le_mul_of_nonneg_left hbound (pow_nonneg hε0.le 3)
      _ ≤ ε ^ 3 * max M₁ M₂ := mul_le_mul_of_nonneg_left (le_max_right M₁ M₂) (pow_nonneg hε0.le 3)
      _ = max M₁ M₂ * ε ^ 3 := mul_comm _ _

/-- Fredholm compatibility of the order-`ε³` `cos(qc * x + φ)` residual vector at
`a₀² = σ / Λ`. -/
theorem asymptoticApprox_stationary_o3_fredholm {γc γ₂ u₁bar u₂bar qc a₀ : ℝ} {K : ℝ → ℝ}
    (hc : γc ^ 2 * u₁bar * u₂bar * kernelFourierCos K qc ^ 2 = 1)
    (ha₀ : a₀ ^ 2 = stuartLandauSigma γc γ₂ qc / stuartLandauLambda γc u₁bar u₂bar K qc)
    (hΛ : stuartLandauLambda γc u₁bar u₂bar K qc ≠ 0) :
    dotProduct
      (a₀ • forcingCoeffG₁ γc γ₂ u₁bar u₂bar K qc +
        a₀ ^ 3 • forcingCoeffG₁₃ γc u₁bar u₂bar K qc)
      (adjointVectorA γc u₂bar K qc) = 0 := by
  obtain ⟨hγc, hu₁, hu₂, hKqc⟩ := critical_ne_zero hc
  have h1 := neg_dotProduct_forcingCoeffG₁_adjointVectorA_div_two hγc hu₁ hu₂ hKqc (γ₂ := γ₂)
  have h3 := dotProduct_forcingCoeffG₁₃_adjointVectorA_div_two hc
  rw [add_dotProduct, smul_dotProduct, smul_dotProduct, smul_eq_mul, smul_eq_mul]
  have ha1 : dotProduct (forcingCoeffG₁ γc γ₂ u₁bar u₂bar K qc) (adjointVectorA γc u₂bar K qc) =
      -2 * stuartLandauSigma γc γ₂ qc := by linarith
  have ha3 : dotProduct (forcingCoeffG₁₃ γc u₁bar u₂bar K qc) (adjointVectorA γc u₂bar K qc) =
      2 * stuartLandauLambda γc u₁bar u₂bar K qc := by linarith
  rw [ha1, ha3]
  have hΛa : stuartLandauLambda γc u₁bar u₂bar K qc * a₀ ^ 2 = stuartLandauSigma γc γ₂ qc := by
    rw [ha₀]; exact mul_div_cancel₀ _ hΛ
  calc a₀ * (-2 * stuartLandauSigma γc γ₂ qc) +
        a₀ ^ 3 * (2 * stuartLandauLambda γc u₁bar u₂bar K qc)
      = 2 * a₀ * (stuartLandauLambda γc u₁bar u₂bar K qc * a₀ ^ 2 -
          stuartLandauSigma γc γ₂ qc) := by ring
    _ = 0 := by rw [hΛa, sub_self, mul_zero]

end Papers.arxiv_2305_14954
