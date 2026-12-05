module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Navarro-Obregón, L. M. Nieto, J. M.
   Queiruga, "Inclusion of radiation in the CCM approach of the $\phi^4$ model", arXiv:2305.00497
   (v1), https://arxiv.org/abs/2305.00497, DOI: https://doi.org/10.1103/PhysRevE.108.044216.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Variational.NullLagrangian
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2305_00497.Basic
public import Papers.arxiv_2305_00497.OscillonSech
public import Papers.arxiv_2305_00497.Spectrum

import PaperLib.Analysis.SpecialFunctions.SechPowerFourier
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.Analysis.SpecialFunctions.Hyperbolic

/-!
# Radiating Sech Oscillon Lagrangian and Derrick Width Mode

This module formalizes Section 6 Eqs. `(6.4)` and `(6.11)–(6.16)` of S. Navarro-Obregón,
L. M. Nieto, and J. M. Queiruga, *Inclusion of radiation in the CCM approach of the $\phi^4$ model*
(`arXiv:2305.00497v1`, Phys. Rev. E 108, 044216 (2023)):

- Discrete `N`-mode and continuum effective radiating Lagrangians `(6.4)`, Euler–Lagrange
  variations wrt `a(t)` and `c_q(t)`, and exact Schwartz wave-packet reduction.
- Width-perturbed sech oscillon ansatz `(6.11)`, first-order expansion `(6.12)`, null-vector
  degeneracy at `a = 0`, and coordinate reparametrization `δ ↦ δ / a` yielding `(6.13)`.
- Exact field-theory spatial reduction `(6.14)` (`sechOscillonDerrickLagrangian`) with the restored
  factor `R` on `-R ω_o^2 a^2`, positive definiteness of its kinetic quadratic form (curing the
  null-vector problem at `a = 0`), a standard-axioms counterexample refuting the literal printed
  `-ω_o^2 a^2` term, and exact variational Euler–Lagrange equations `(6.15)–(6.16)`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2305_00497

open Filter MeasureTheory Set
open Real (sech)
open scoped BigOperators SchwartzMap Topology

/-! ## Private Calculus, Integral, and Norm Helpers -/

private lemma radNorm_ne_zero (q : ℝ) : Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) ≠ 0 :=
  (Real.sqrt_pos.mpr (by positivity)).ne'

private lemma sq_add_two_le_radNorm (q : ℝ) : q ^ 2 + 2 ≤ Real.sqrt ((q ^ 2 + 1) * (q ^ 2 + 4)) :=
  (Real.sqrt_sq (by positivity : 0 ≤ q ^ 2 + 2)).symm.trans_le
    (Real.sqrt_le_sqrt (by nlinarith [sq_nonneg q]))

private lemma differentiableAt_deriv_of_contDiffAt {f : ℝ → ℝ} {t : ℝ} (hf : ContDiffAt ℝ 2 f t) :
    DifferentiableAt ℝ (deriv f) t := by
  simpa [derivWithin_univ] using (hf.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero

private lemma integral_add4_real {f₁ f₂ f₃ f₄ : ℝ → ℝ} (h₁ : Integrable f₁)
    (h₂ : Integrable f₂) (h₃ : Integrable f₃) (h₄ : Integrable f₄) :
    (∫ x : ℝ, f₁ x + f₂ x + f₃ x + f₄ x) =
      (∫ x, f₁ x) + (∫ x, f₂ x) + (∫ x, f₃ x) + (∫ x, f₄ x) := by
  rw [integral_add (f := fun x ↦ f₁ x + f₂ x + f₃ x) (g := f₄) ((h₁.add h₂).add h₃) h₄,
    integral_add (f := fun x ↦ f₁ x + f₂ x) (g := f₃) (h₁.add h₂) h₃, integral_add h₁ h₂]

private lemma integral_add5_real {f₁ f₂ f₃ f₄ f₅ : ℝ → ℝ} (h₁ : Integrable f₁)
    (h₂ : Integrable f₂) (h₃ : Integrable f₃) (h₄ : Integrable f₄) (h₅ : Integrable f₅) :
    (∫ x : ℝ, f₁ x + f₂ x + f₃ x + f₄ x + f₅ x) =
      (∫ x, f₁ x) + (∫ x, f₂ x) + (∫ x, f₃ x) + (∫ x, f₄ x) + (∫ x, f₅ x) := by
  rw [integral_add (f := fun x ↦ f₁ x + f₂ x + f₃ x + f₄ x) (g := f₅)
      (((h₁.add h₂).add h₃).add h₄) h₅,
    integral_add (f := fun x ↦ f₁ x + f₂ x + f₃ x) (g := f₄) ((h₁.add h₂).add h₃) h₄,
    integral_add (f := fun x ↦ f₁ x + f₂ x) (g := f₃) (h₁.add h₂) h₃, integral_add h₁ h₂]

/-! ## Section 1: Effective Radiating Oscillon Lagrangian `(6.4)` and Variations -/

/-- Discrete `N`-mode effective Lagrangian `(6.4)`. -/
noncomputable def sechOscillonRadLagrangian {N : ℕ} (R a aDot : ℝ) (cq cqDot : Fin N → ℂ)
    (q w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) : ℂ :=
  (Real.pi : ℂ) * ∑ i : Fin N, (w i : ℂ) *
      (cqDot i * cqDot (σ i) - (omegaRadScaled R (q i) ^ 2 : ℂ) * cq i * cq (σ i)) +
    ((aDot ^ 2 - sechOscillonFreq R ^ 2 * a ^ 2 + Real.pi * a ^ 3 - 2 / 3 * a ^ 4 : ℝ) : ℂ) +
    ∑ i : Fin N, ∑ j : Fin N,
      (w i : ℂ) * (w j : ℂ) * (oscillonCouplingF1 (q i) (q j) R : ℂ) * cq i * cq j +
    (aDot : ℂ) * ∑ i : Fin N, (w i : ℂ) * (oscillonCouplingF2 (q i) : ℂ) * cqDot i +
    (a : ℂ) * ∑ i : Fin N, (w i : ℂ) * (oscillonCouplingF3 (q i) R : ℂ) * cq i +
    (a : ℂ) * ∑ i : Fin N, ∑ j : Fin N,
      (w i : ℂ) * (w j : ℂ) * (oscillonCouplingF4 (q i) (q j) : ℂ) * cq i * cq j +
    (a : ℂ) ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
      (w i : ℂ) * (w j : ℂ) * (oscillonCouplingF5 (q i) (q j) : ℂ) * cq i * cq j +
    (a : ℂ) ^ 3 * ∑ i : Fin N, (w i : ℂ) * (oscillonCouplingF6 (q i) : ℂ) * cq i

theorem sechOscillonRadLagrangian_def {N : ℕ} : @sechOscillonRadLagrangian N =
    fun (R a aDot : ℝ) (cq cqDot : Fin N → ℂ) (q w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) ↦
      (Real.pi : ℂ) * ∑ i : Fin N, (w i : ℂ) *
          (cqDot i * cqDot (σ i) - (omegaRadScaled R (q i) ^ 2 : ℂ) * cq i * cq (σ i)) +
        ((aDot ^ 2 - sechOscillonFreq R ^ 2 * a ^ 2 + Real.pi * a ^ 3 -
          2 / 3 * a ^ 4 : ℝ) : ℂ) + ∑ i : Fin N, ∑ j : Fin N,
          (w i : ℂ) * (w j : ℂ) * (oscillonCouplingF1 (q i) (q j) R : ℂ) * cq i * cq j +
        (aDot : ℂ) * ∑ i : Fin N, (w i : ℂ) * (oscillonCouplingF2 (q i) : ℂ) * cqDot i +
        (a : ℂ) * ∑ i : Fin N, (w i : ℂ) * (oscillonCouplingF3 (q i) R : ℂ) * cq i +
        (a : ℂ) * ∑ i : Fin N, ∑ j : Fin N,
          (w i : ℂ) * (w j : ℂ) * (oscillonCouplingF4 (q i) (q j) : ℂ) * cq i * cq j +
        (a : ℂ) ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
          (w i : ℂ) * (w j : ℂ) * (oscillonCouplingF5 (q i) (q j) : ℂ) * cq i * cq j +
        (a : ℂ) ^ 3 * ∑ i : Fin N, (w i : ℂ) * (oscillonCouplingF6 (q i) : ℂ) * cq i := by rfl

@[simp] theorem sechOscillonRadLagrangian_apply {N : ℕ} (R a aDot : ℝ) (cq cqDot : Fin N → ℂ)
    (q w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    sechOscillonRadLagrangian R a aDot cq cqDot q w σ =
      (Real.pi : ℂ) * ∑ i : Fin N, (w i : ℂ) *
          (cqDot i * cqDot (σ i) - (omegaRadScaled R (q i) ^ 2 : ℂ) * cq i * cq (σ i)) +
        ((aDot ^ 2 - sechOscillonFreq R ^ 2 * a ^ 2 + Real.pi * a ^ 3 -
          2 / 3 * a ^ 4 : ℝ) : ℂ) + ∑ i : Fin N, ∑ j : Fin N,
          (w i : ℂ) * (w j : ℂ) * (oscillonCouplingF1 (q i) (q j) R : ℂ) * cq i * cq j +
        (aDot : ℂ) * ∑ i : Fin N, (w i : ℂ) * (oscillonCouplingF2 (q i) : ℂ) * cqDot i +
        (a : ℂ) * ∑ i : Fin N, (w i : ℂ) * (oscillonCouplingF3 (q i) R : ℂ) * cq i +
        (a : ℂ) * ∑ i : Fin N, ∑ j : Fin N,
          (w i : ℂ) * (w j : ℂ) * (oscillonCouplingF4 (q i) (q j) : ℂ) * cq i * cq j +
        (a : ℂ) ^ 2 * ∑ i : Fin N, ∑ j : Fin N,
          (w i : ℂ) * (w j : ℂ) * (oscillonCouplingF5 (q i) (q j) : ℂ) * cq i * cq j +
        (a : ℂ) ^ 3 * ∑ i : Fin N, (w i : ℂ) * (oscillonCouplingF6 (q i) : ℂ) * cq i := by rfl

/-- Continuum effective radiating oscillon Lagrangian functional `(6.4)`. -/
noncomputable def sechOscillonRadLagrangianCont (R a aDot : ℝ) (cq cqDot : ℝ → ℂ) : ℂ :=
  (Real.pi : ℂ) *
      (∫ q : ℝ, cqDot q * cqDot (-q) - ∫ q : ℝ, (omegaRadScaled R q ^ 2 : ℂ) * cq q * cq (-q)) +
    ((aDot ^ 2 - sechOscillonFreq R ^ 2 * a ^ 2 + Real.pi * a ^ 3 - 2 / 3 * a ^ 4 : ℝ) : ℂ) +
    (∫ q : ℝ, ∫ q' : ℝ, (oscillonCouplingF1 q q' R : ℂ) * cq q * cq q') +
    (aDot : ℂ) * (∫ q : ℝ, (oscillonCouplingF2 q : ℂ) * cqDot q) +
    (a : ℂ) * (∫ q : ℝ, (oscillonCouplingF3 q R : ℂ) * cq q) +
    (a : ℂ) * (∫ q : ℝ, ∫ q' : ℝ, (oscillonCouplingF4 q q' : ℂ) * cq q * cq q') +
    (a : ℂ) ^ 2 * (∫ q : ℝ, ∫ q' : ℝ, (oscillonCouplingF5 q q' : ℂ) * cq q * cq q') +
    (a : ℂ) ^ 3 * (∫ q : ℝ, (oscillonCouplingF6 q : ℂ) * cq q)

theorem sechOscillonRadLagrangianCont_def : sechOscillonRadLagrangianCont =
    fun (R a aDot : ℝ) (cq cqDot : ℝ → ℂ) ↦
      (Real.pi : ℂ) * (∫ q : ℝ, cqDot q * cqDot (-q) -
          ∫ q : ℝ, (omegaRadScaled R q ^ 2 : ℂ) * cq q * cq (-q)) +
        ((aDot ^ 2 - sechOscillonFreq R ^ 2 * a ^ 2 + Real.pi * a ^ 3 -
          2 / 3 * a ^ 4 : ℝ) : ℂ) +
        (∫ q : ℝ, ∫ q' : ℝ, (oscillonCouplingF1 q q' R : ℂ) * cq q * cq q') +
        (aDot : ℂ) * (∫ q : ℝ, (oscillonCouplingF2 q : ℂ) * cqDot q) +
        (a : ℂ) * (∫ q : ℝ, (oscillonCouplingF3 q R : ℂ) * cq q) +
        (a : ℂ) * (∫ q : ℝ, ∫ q' : ℝ, (oscillonCouplingF4 q q' : ℂ) * cq q * cq q') +
        (a : ℂ) ^ 2 * (∫ q : ℝ, ∫ q' : ℝ, (oscillonCouplingF5 q q' : ℂ) * cq q * cq q') +
        (a : ℂ) ^ 3 * (∫ q : ℝ, (oscillonCouplingF6 q : ℂ) * cq q) := by rfl

@[simp] theorem sechOscillonRadLagrangianCont_apply (R a aDot : ℝ) (cq cqDot : ℝ → ℂ) :
    sechOscillonRadLagrangianCont R a aDot cq cqDot =
      (Real.pi : ℂ) * (∫ q : ℝ, cqDot q * cqDot (-q) -
          ∫ q : ℝ, (omegaRadScaled R q ^ 2 : ℂ) * cq q * cq (-q)) +
        ((aDot ^ 2 - sechOscillonFreq R ^ 2 * a ^ 2 + Real.pi * a ^ 3 -
          2 / 3 * a ^ 4 : ℝ) : ℂ) +
        (∫ q : ℝ, ∫ q' : ℝ, (oscillonCouplingF1 q q' R : ℂ) * cq q * cq q') +
        (aDot : ℂ) * (∫ q : ℝ, (oscillonCouplingF2 q : ℂ) * cqDot q) +
        (a : ℂ) * (∫ q : ℝ, (oscillonCouplingF3 q R : ℂ) * cq q) +
        (a : ℂ) * (∫ q : ℝ, ∫ q' : ℝ, (oscillonCouplingF4 q q' : ℂ) * cq q * cq q') +
        (a : ℂ) ^ 2 * (∫ q : ℝ, ∫ q' : ℝ, (oscillonCouplingF5 q q' : ℂ) * cq q * cq q') +
        (a : ℂ) ^ 3 * (∫ q : ℝ, (oscillonCouplingF6 q : ℂ) * cq q) := by rfl

/-- Amplitude Euler–Lagrange residual `d/dt(∂_{a'} L^o_r) - ∂_a L^o_r` of `(6.4)`. -/
noncomputable def sechOscillonRadEqA {N : ℕ} (R a aDdot : ℝ) (cq cqDdot : Fin N → ℂ)
    (q w : Fin N → ℝ) : ℂ :=
  2 * (aDdot : ℂ) + 2 * (sechOscillonFreq R ^ 2 : ℂ) * (a : ℂ) -
    3 * (Real.pi : ℂ) * (a : ℂ) ^ 2 + (8 / 3 : ℂ) * (a : ℂ) ^ 3 +
    ∑ i : Fin N, (w i : ℂ) * (oscillonCouplingF2 (q i) : ℂ) * cqDdot i -
    ∑ i : Fin N, (w i : ℂ) * (oscillonCouplingF3 (q i) R : ℂ) * cq i -
    ∑ i : Fin N, ∑ j : Fin N, (w i : ℂ) * (w j : ℂ) *
      ((oscillonCouplingF4 (q i) (q j) : ℂ) + 2 * (a : ℂ) * (oscillonCouplingF5 (q i) (q j) : ℂ)) *
      cq i * cq j -
    3 * (a : ℂ) ^ 2 * ∑ i : Fin N, (w i : ℂ) * (oscillonCouplingF6 (q i) : ℂ) * cq i

theorem sechOscillonRadEqA_def {N : ℕ} : @sechOscillonRadEqA N =
    fun (R a aDdot : ℝ) (cq cqDdot : Fin N → ℂ) (q w : Fin N → ℝ) ↦
      2 * (aDdot : ℂ) + 2 * (sechOscillonFreq R ^ 2 : ℂ) * (a : ℂ) -
        3 * (Real.pi : ℂ) * (a : ℂ) ^ 2 + (8 / 3 : ℂ) * (a : ℂ) ^ 3 +
        ∑ i : Fin N, (w i : ℂ) * (oscillonCouplingF2 (q i) : ℂ) * cqDdot i -
        ∑ i : Fin N, (w i : ℂ) * (oscillonCouplingF3 (q i) R : ℂ) * cq i -
        ∑ i : Fin N, ∑ j : Fin N, (w i : ℂ) * (w j : ℂ) *
          ((oscillonCouplingF4 (q i) (q j) : ℂ) +
            2 * (a : ℂ) * (oscillonCouplingF5 (q i) (q j) : ℂ)) * cq i * cq j -
        3 * (a : ℂ) ^ 2 * ∑ i : Fin N, (w i : ℂ) * (oscillonCouplingF6 (q i) : ℂ) * cq i := by rfl

@[simp] theorem sechOscillonRadEqA_apply {N : ℕ} (R a aDdot : ℝ) (cq cqDdot : Fin N → ℂ)
    (q w : Fin N → ℝ) : sechOscillonRadEqA R a aDdot cq cqDdot q w =
      2 * (aDdot : ℂ) + 2 * (sechOscillonFreq R ^ 2 : ℂ) * (a : ℂ) -
        3 * (Real.pi : ℂ) * (a : ℂ) ^ 2 + (8 / 3 : ℂ) * (a : ℂ) ^ 3 +
        ∑ i : Fin N, (w i : ℂ) * (oscillonCouplingF2 (q i) : ℂ) * cqDdot i -
        ∑ i : Fin N, (w i : ℂ) * (oscillonCouplingF3 (q i) R : ℂ) * cq i -
        ∑ i : Fin N, ∑ j : Fin N, (w i : ℂ) * (w j : ℂ) *
          ((oscillonCouplingF4 (q i) (q j) : ℂ) +
            2 * (a : ℂ) * (oscillonCouplingF5 (q i) (q j) : ℂ)) * cq i * cq j -
        3 * (a : ℂ) ^ 2 * ∑ i : Fin N, (w i : ℂ) * (oscillonCouplingF6 (q i) : ℂ) * cq i := by rfl

/-- Radiation-mode Euler–Lagrange residual of `(6.4)` for mode `k` (divided by `2 π w_k`). -/
noncomputable def sechOscillonRadEqC {N : ℕ} (R a aDdot : ℝ) (cq cqDdot : Fin N → ℂ)
    (q w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (k : Fin N) : ℂ :=
  cqDdot (σ k) + (omegaRadScaled R (q k) ^ 2 : ℂ) * cq (σ k) +
    (1 / (2 * (Real.pi : ℂ))) * ((aDdot : ℂ) * (oscillonCouplingF2 (q k) : ℂ) -
      (a : ℂ) * (oscillonCouplingF3 (q k) R : ℂ) -
      (a : ℂ) ^ 3 * (oscillonCouplingF6 (q k) : ℂ)) -
    (1 / (Real.pi : ℂ)) * ∑ j : Fin N, (w j : ℂ) *
      ((oscillonCouplingF1 (q k) (q j) R : ℂ) + (a : ℂ) * (oscillonCouplingF4 (q k) (q j) : ℂ) +
        (a : ℂ) ^ 2 * (oscillonCouplingF5 (q k) (q j) : ℂ)) * cq j

theorem sechOscillonRadEqC_def {N : ℕ} : @sechOscillonRadEqC N =
    fun (R a aDdot : ℝ) (cq cqDdot : Fin N → ℂ) (q w : Fin N → ℝ)
        (σ : Equiv.Perm (Fin N)) (k : Fin N) ↦
      cqDdot (σ k) + (omegaRadScaled R (q k) ^ 2 : ℂ) * cq (σ k) +
        (1 / (2 * (Real.pi : ℂ))) * ((aDdot : ℂ) * (oscillonCouplingF2 (q k) : ℂ) -
          (a : ℂ) * (oscillonCouplingF3 (q k) R : ℂ) -
          (a : ℂ) ^ 3 * (oscillonCouplingF6 (q k) : ℂ)) -
        (1 / (Real.pi : ℂ)) * ∑ j : Fin N, (w j : ℂ) *
          ((oscillonCouplingF1 (q k) (q j) R : ℂ) +
            (a : ℂ) * (oscillonCouplingF4 (q k) (q j) : ℂ) +
            (a : ℂ) ^ 2 * (oscillonCouplingF5 (q k) (q j) : ℂ)) * cq j := by rfl

@[simp] theorem sechOscillonRadEqC_apply {N : ℕ} (R a aDdot : ℝ) (cq cqDdot : Fin N → ℂ)
    (q w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) (k : Fin N) :
    sechOscillonRadEqC R a aDdot cq cqDdot q w σ k =
      cqDdot (σ k) + (omegaRadScaled R (q k) ^ 2 : ℂ) * cq (σ k) +
        (1 / (2 * (Real.pi : ℂ))) * ((aDdot : ℂ) * (oscillonCouplingF2 (q k) : ℂ) -
          (a : ℂ) * (oscillonCouplingF3 (q k) R : ℂ) -
          (a : ℂ) ^ 3 * (oscillonCouplingF6 (q k) : ℂ)) -
        (1 / (Real.pi : ℂ)) * ∑ j : Fin N, (w j : ℂ) *
          ((oscillonCouplingF1 (q k) (q j) R : ℂ) +
            (a : ℂ) * (oscillonCouplingF4 (q k) (q j) : ℂ) +
            (a : ℂ) ^ 2 * (oscillonCouplingF5 (q k) (q j) : ℂ)) * cq j := by rfl

/-- Exact amplitude variational derivatives of `sechOscillonRadLagrangian`. -/
theorem eulerLagrange_sechOscillonRad_a_variation {N : ℕ} {R : ℝ} (_hR : R ≠ 0) (a aDot aDdot : ℝ)
    (cq cqDot cqDdot : Fin N → ℂ) (q w : Fin N → ℝ) (σ : Equiv.Perm (Fin N)) :
    HasDerivAt (fun v : ℝ ↦ sechOscillonRadLagrangian R a v cq cqDot q w σ)
      (2 * (aDot : ℂ) + ∑ i : Fin N, (w i : ℂ) * (oscillonCouplingF2 (q i) : ℂ) * cqDot i)
      aDot ∧
    HasDerivAt (fun u : ℝ ↦ sechOscillonRadLagrangian R u aDot cq cqDot q w σ)
      ((2 * (aDdot : ℂ) + ∑ i : Fin N, (w i : ℂ) * (oscillonCouplingF2 (q i) : ℂ) * cqDdot i) -
        sechOscillonRadEqA R a aDdot cq cqDdot q w) a := by
  have hpow (n : ℕ) (x : ℝ) :
      HasDerivAt (fun y : ℝ ↦ (y : ℂ) ^ n) ((n : ℂ) * (x : ℂ) ^ (n - 1)) x := by
    simpa [Function.comp_def] using (hasDerivAt_pow n x).ofReal_comp
  have hid2 : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 a := by
    simpa [Function.comp_def] using (hasDerivAt_id a).ofReal_comp
  have hid_v : HasDerivAt (fun y : ℝ ↦ (y : ℂ)) 1 aDot := by
    simpa [Function.comp_def] using (hasDerivAt_id aDot).ofReal_comp
  constructor
  · simp_rw [sechOscillonRadLagrangian_apply]
    have hpoly : HasDerivAt (fun v : ℝ ↦
        ((v ^ 2 - sechOscillonFreq R ^ 2 * a ^ 2 + Real.pi * a ^ 3 - 2 / 3 * a ^ 4 : ℝ) : ℂ))
        (2 * (aDot : ℂ)) aDot := by
      rw [show (fun v : ℝ ↦ ((v ^ 2 - sechOscillonFreq R ^ 2 * a ^ 2 + Real.pi * a ^ 3 -
          2 / 3 * a ^ 4 : ℝ) : ℂ)) = fun v : ℝ ↦ (v : ℂ) ^ 2 -
          ((sechOscillonFreq R ^ 2 * a ^ 2 - Real.pi * a ^ 3 + 2 / 3 * a ^ 4 : ℝ) : ℂ) by
        ext v; push_cast; ring]
      exact ((hpow 2 aDot).sub_const _).congr_deriv (by simp)
    refine ((((((((hasDerivAt_const aDot _).add hpoly).add (hasDerivAt_const aDot _)).add
      (hid_v.mul_const _)).add (hasDerivAt_const aDot _)).add (hasDerivAt_const aDot _)).add
      (hasDerivAt_const aDot _)).add (hasDerivAt_const aDot _)).congr_deriv (by simp)
  · simp_rw [sechOscillonRadLagrangian_apply]
    have hpoly : HasDerivAt (fun u : ℝ ↦
        ((aDot ^ 2 - sechOscillonFreq R ^ 2 * u ^ 2 + Real.pi * u ^ 3 - 2 / 3 * u ^ 4 : ℝ) : ℂ))
        (-2 * (sechOscillonFreq R ^ 2 : ℂ) * (a : ℂ) + 3 * (Real.pi : ℂ) * (a : ℂ) ^ 2 -
          (8 / 3 : ℂ) * (a : ℂ) ^ 3) a := by
      rw [show (fun u : ℝ ↦ ((aDot ^ 2 - sechOscillonFreq R ^ 2 * u ^ 2 + Real.pi * u ^ 3 -
          2 / 3 * u ^ 4 : ℝ) : ℂ)) = fun u : ℝ ↦ ((aDot ^ 2 : ℝ) : ℂ) -
          (sechOscillonFreq R ^ 2 : ℂ) * (u : ℂ) ^ 2 + (Real.pi : ℂ) * (u : ℂ) ^ 3 -
          (2 / 3 : ℂ) * (u : ℂ) ^ 4 by ext u; push_cast; ring]
      refine ((((hasDerivAt_const a _).sub ((hpow 2 a).const_mul _)).add
        ((hpow 3 a).const_mul _)).sub ((hpow 4 a).const_mul _)).congr_deriv ?_
      simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]; ring
    refine ((((((((hasDerivAt_const a _).add hpoly).add (hasDerivAt_const a _)).add
      (hasDerivAt_const a _)).add (hid2.mul_const _)).add (hid2.mul_const _)).add
      ((hpow 2 a).mul_const _)).add ((hpow 3 a).mul_const _)).congr_deriv ?_
    rw [sechOscillonRadEqA_apply]; simp only [Nat.add_one_sub_one, pow_one, Nat.cast_ofNat]
    have hsum : (∑ i : Fin N, ∑ j : Fin N, (w i : ℂ) * (w j : ℂ) *
          ((oscillonCouplingF4 (q i) (q j) : ℂ) +
            2 * (a : ℂ) * (oscillonCouplingF5 (q i) (q j) : ℂ)) * cq i * cq j) =
        (∑ i : Fin N, ∑ j : Fin N, (w i : ℂ) * (w j : ℂ) *
          (oscillonCouplingF4 (q i) (q j) : ℂ) * cq i * cq j) +
        (2 * (a : ℂ) * ∑ i : Fin N, ∑ j : Fin N, (w i : ℂ) * (w j : ℂ) *
          (oscillonCouplingF5 (q i) (q j) : ℂ) * cq i * cq j) := by
      simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum]; ring

/-- Exact radiation-mode variational derivatives of `sechOscillonRadLagrangian` under a symmetric
`N`-mode discretization, yielding `sechOscillonRadEqC`. -/
theorem eulerLagrange_sechOscillonRad_c_variation {N : ℕ} {R : ℝ} (_hR : R ≠ 0) (a aDot aDdot : ℝ)
    (cq cqDot cqDdot : Fin N → ℂ) (q w : Fin N → ℝ) (σ : Equiv.Perm (Fin N))
    (hσ : ∀ i, σ (σ i) = i) (hq : ∀ i, q (σ i) = -q i) (hw : ∀ i, w (σ i) = w i) (k : Fin N) :
    let e : Fin N → ℂ := fun i ↦ if i = k then 1 else 0
    HasDerivAt (fun v : ℂ ↦ sechOscillonRadLagrangian R a aDot cq (fun i ↦ cqDot i + v * e i)
      q w σ) (2 * (Real.pi : ℂ) * (w k : ℂ) * cqDot (σ k) +
        (aDot : ℂ) * (w k : ℂ) * (oscillonCouplingF2 (q k) : ℂ)) 0 ∧
    HasDerivAt (fun u : ℂ ↦ sechOscillonRadLagrangian R a aDot (fun i ↦ cq i + u * e i) cqDot
      q w σ) (2 * (Real.pi : ℂ) * (w k : ℂ) * cqDdot (σ k) +
        (aDdot : ℂ) * (w k : ℂ) * (oscillonCouplingF2 (q k) : ℂ) -
        2 * (Real.pi : ℂ) * (w k : ℂ) * sechOscillonRadEqC R a aDdot cq cqDdot q w σ k) 0 := by
  intro e
  have heσ (i : Fin N) : e (σ i) = if i = σ k then 1 else 0 := by
    dsimp only [e]
    simp only [show σ i = k ↔ i = σ k from
      ⟨fun p ↦ by rw [← p, hσ], fun p ↦ by rw [p, hσ]⟩]
  have hbilin (c x : Fin N → ℂ) (hc : ∀ i, c (σ i) = c i) (z : ℂ) :
      (∑ i : Fin N, c i * (x i + z * e i) * (x (σ i) + z * e (σ i))) =
        (∑ i : Fin N, c i * x i * x (σ i)) + (2 * c k * x (σ k)) * z +
          (∑ i : Fin N, c i * e i * e (σ i)) * z ^ 2 := by
    simp_rw [show ∀ i, c i * (x i + z * e i) * (x (σ i) + z * e (σ i)) = c i * x i * x (σ i) +
      (c i * e i * x (σ i) + c i * x i * e (σ i)) * z + (c i * e i * e (σ i)) * z ^ 2
      from fun i ↦ by ring, Finset.sum_add_distrib, ← Finset.sum_mul]
    congr 2; congr 1
    rw [Finset.sum_add_distrib, show (∑ i, c i * e i * x (σ i)) = c k * x (σ k) by simp [e],
      show (∑ i, c i * x i * e (σ i)) = c k * x (σ k) by simp_rw [heσ]; simp [hc k]]
    ring
  have hsplit (x y : Fin N → ℂ) : (∑ i : Fin N, (w i : ℂ) *
      (x i * x (σ i) - (omegaRadScaled R (q i) ^ 2 : ℂ) * y i * y (σ i))) =
      (∑ i : Fin N, (w i : ℂ) * x i * x (σ i)) -
      (∑ i : Fin N, ((w i : ℂ) * (omegaRadScaled R (q i) ^ 2 : ℂ)) * y i * y (σ i)) := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
  have hpoly_d (c₀ c₁ c₂ : ℂ) : HasDerivAt (fun z : ℂ ↦ c₀ + c₁ * z + c₂ * z ^ 2) c₁ 0 :=
    (((hasDerivAt_const (0 : ℂ) c₀).add ((hasDerivAt_id (0 : ℂ)).const_mul c₁)).add
      ((hasDerivAt_pow 2 (0 : ℂ)).const_mul c₂)).congr_deriv (by simp)
  have hlinSum (g x : Fin N → ℂ) (z : ℂ) :
      (∑ i : Fin N, g i * (x i + z * e i)) = (∑ i : Fin N, g i * x i) + g k * z := by
    simp_rw [show ∀ i, g i * (x i + z * e i) = g i * x i + (g i * e i) * z from fun i ↦ by ring,
      Finset.sum_add_distrib, ← Finset.sum_mul]; congr 1; simp [e]
  have hdblSum (K : Fin N → Fin N → ℂ) (hK : ∀ i j, K j i = K i j) (z : ℂ) :
      (∑ i : Fin N, ∑ j : Fin N, K i j * (cq i + z * e i) * (cq j + z * e j)) =
        (∑ i : Fin N, ∑ j : Fin N, K i j * cq i * cq j) +
        (2 * ∑ j : Fin N, K k j * cq j) * z +
        (∑ i : Fin N, ∑ j : Fin N, K i j * e i * e j) * z ^ 2 := by
    simp_rw [show ∀ i j, K i j * (cq i + z * e i) * (cq j + z * e j) = K i j * cq i * cq j +
      (K i j * e i * cq j + K i j * cq i * e j) * z + (K i j * e i * e j) * z ^ 2
      from fun i j ↦ by ring, Finset.sum_add_distrib, ← Finset.sum_mul]
    congr 2; congr 1; simp_rw [Finset.sum_add_distrib]
    rw [show (∑ i, ∑ j, K i j * e i * cq j) = ∑ j, K k j * cq j by simp [e],
      show (∑ i, ∑ j, K i j * cq i * e j) = ∑ j, K k j * cq j by
        simp only [e, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [hK i k]]
    ring
  constructor
  · rw [show (fun v : ℂ ↦ sechOscillonRadLagrangian R a aDot cq
        (fun i ↦ cqDot i + v * e i) q w σ) = fun v : ℂ ↦
        sechOscillonRadLagrangian R a aDot cq cqDot q w σ +
          (2 * (Real.pi : ℂ) * (w k : ℂ) * cqDot (σ k) +
            (aDot : ℂ) * (w k : ℂ) * (oscillonCouplingF2 (q k) : ℂ)) * v +
          ((Real.pi : ℂ) * ∑ i : Fin N, (w i : ℂ) * e i * e (σ i)) * v ^ 2 from funext fun v ↦ by
      simp only [sechOscillonRadLagrangian_apply]
      rw [hsplit (fun i ↦ cqDot i + v * e i) cq, hsplit cqDot cq,
        hbilin (fun i ↦ (w i : ℂ)) cqDot (fun i ↦ by rw [hw i]) v,
        hlinSum (fun i ↦ (w i : ℂ) * (oscillonCouplingF2 (q i) : ℂ)) cqDot v]; ring]
    exact hpoly_d _ _ _
  · let K1 (i j : Fin N) : ℂ := (w i : ℂ) * (w j : ℂ) * (oscillonCouplingF1 (q i) (q j) R : ℂ)
    let K4 (i j : Fin N) : ℂ := (w i : ℂ) * (w j : ℂ) * (oscillonCouplingF4 (q i) (q j) : ℂ)
    let K5 (i j : Fin N) : ℂ := (w i : ℂ) * (w j : ℂ) * (oscillonCouplingF5 (q i) (q j) : ℂ)
    have hK1 : ∀ i j, K1 j i = K1 i j := fun i j ↦ by dsimp [K1]; rw [oscillonCouplingF1_swap]; ring
    have hK4 : ∀ i j, K4 j i = K4 i j := fun i j ↦ by dsimp [K4]; rw [oscillonCouplingF4_swap]; ring
    have hK5 : ∀ i j, K5 j i = K5 i j := fun i j ↦ by dsimp [K5]; rw [oscillonCouplingF5_swap]; ring
    have ha (i : Fin N) : (w (σ i) : ℂ) * (omegaRadScaled R (q (σ i)) ^ 2 : ℂ) =
        (w i : ℂ) * (omegaRadScaled R (q i) ^ 2 : ℂ) := by rw [hw i, hq i, omegaRadScaled_neg]
    have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    rw [show (fun u : ℂ ↦ sechOscillonRadLagrangian R a aDot (fun i ↦ cq i + u * e i)
        cqDot q w σ) = fun u : ℂ ↦ sechOscillonRadLagrangian R a aDot cq cqDot q w σ +
        (2 * (Real.pi : ℂ) * (w k : ℂ) * cqDdot (σ k) +
          (aDdot : ℂ) * (w k : ℂ) * (oscillonCouplingF2 (q k) : ℂ) -
          2 * (Real.pi : ℂ) * (w k : ℂ) * sechOscillonRadEqC R a aDdot cq cqDdot q w σ k) * u +
        (-(Real.pi : ℂ) * ∑ i : Fin N, (w i : ℂ) * (omegaRadScaled R (q i) ^ 2 : ℂ) *
            e i * e (σ i) + ∑ i : Fin N, ∑ j : Fin N, K1 i j * e i * e j +
          (a : ℂ) * ∑ i : Fin N, ∑ j : Fin N, K4 i j * e i * e j +
          (a : ℂ) ^ 2 * ∑ i : Fin N, ∑ j : Fin N, K5 i j * e i * e j) * u ^ 2 from
      funext fun u ↦ by
        simp only [sechOscillonRadLagrangian_apply, sechOscillonRadEqC_apply]
        rw [hsplit cqDot (fun i ↦ cq i + u * e i), hsplit cqDot cq, hbilin _ cq ha u,
          hdblSum K1 hK1 u, hlinSum (fun i ↦ (w i : ℂ) * (oscillonCouplingF3 (q i) R : ℂ)) cq u,
          hdblSum K4 hK4 u, hdblSum K5 hK5 u,
          hlinSum (fun i ↦ (w i : ℂ) * (oscillonCouplingF6 (q i) : ℂ)) cq u]
        have hsum_split : (∑ j : Fin N, (w j : ℂ) * ((oscillonCouplingF1 (q k) (q j) R : ℂ) +
            (a : ℂ) * (oscillonCouplingF4 (q k) (q j) : ℂ) +
            (a : ℂ) ^ 2 * (oscillonCouplingF5 (q k) (q j) : ℂ)) * cq j) =
            (∑ j : Fin N, (w j : ℂ) * (oscillonCouplingF1 (q k) (q j) R : ℂ) * cq j) +
            (a : ℂ) * (∑ j : Fin N, (w j : ℂ) * (oscillonCouplingF4 (q k) (q j) : ℂ) * cq j) +
            (a : ℂ) ^ 2 *
              (∑ j : Fin N, (w j : ℂ) * (oscillonCouplingF5 (q k) (q j) : ℂ) * cq j) := by
          simp_rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun j _ ↦ by ring
        have hpull (F : Fin N → ℂ) : (∑ j : Fin N, (w k : ℂ) * (w j : ℂ) * F j * cq j) =
            (w k : ℂ) * ∑ j : Fin N, (w j : ℂ) * F j * cq j := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by ring
        dsimp only [K1, K4, K5]; rw [hpull, hpull, hpull, hsum_split]; field_simp [hpi]; ring]
    exact hpoly_d _ _ _

private lemma norm_etaRad_le_four (q x : ℝ) : ‖etaRad q x‖ ≤ 4 := by
  rw [etaRad_apply, norm_mul, norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    show Complex.I * (q : ℂ) * (x : ℂ) = ((q * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]
  refine div_le_of_le_mul₀ (Real.sqrt_nonneg _) (by norm_num) ?_
  have ht1 : Real.tanh x ^ 2 ≤ 1 := by nlinarith [Real.tanh_sq_add_sech_sq x, sq_nonneg (sech x)]
  have h1 : ‖((3 * Real.tanh x ^ 2 - q ^ 2 - 1 : ℝ) : ℂ)‖ ≤ q ^ 2 + 4 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]; constructor <;> nlinarith [sq_nonneg q]
  have h2 : ‖3 * Complex.I * (q : ℂ) * (Real.tanh x : ℂ)‖ ≤ 3 * |q| := by
    simp only [norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs]
    exact mul_le_of_le_one_right (by positivity) (Real.abs_tanh_le_one x)
  have hq : q ^ 2 + 4 + 3 * |q| ≤ 4 * (q ^ 2 + 2) := by
    nlinarith [sq_nonneg (|q| - 1 / 2), sq_abs q]
  linarith [norm_sub_le ((3 * Real.tanh x ^ 2 - q ^ 2 - 1 : ℝ) : ℂ)
    (3 * Complex.I * (q : ℂ) * (Real.tanh x : ℂ)), sq_add_two_le_radNorm q]

private lemma norm_deriv_etaRad_le (q x : ℝ) : ‖deriv (etaRad q) x‖ ≤ |q| + 5 := by
  rw [deriv_etaRad_eq, norm_mul, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), show Complex.I * (q : ℂ) * (x : ℂ) =
      ((q * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one, inv_mul_eq_div]
  refine div_le_of_le_mul₀ (Real.sqrt_nonneg _) (by positivity) ?_
  have hs0 : 0 ≤ sech x ^ 2 := sq_nonneg _
  have hs1 : sech x ^ 2 ≤ 1 := by nlinarith [Real.tanh_sq_add_sech_sq x, sq_nonneg (Real.tanh x)]
  have hre : ‖((3 * q ^ 2 * Real.tanh x + 6 * Real.tanh x * sech x ^ 2 : ℝ) : ℂ)‖ ≤
      3 * q ^ 2 + 6 := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
    have h1 : |3 * q ^ 2 * Real.tanh x| ≤ 3 * q ^ 2 := by
      rw [abs_mul, abs_of_nonneg (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (Real.abs_tanh_le_one x)
    have h2 : |6 * Real.tanh x * sech x ^ 2| ≤ 6 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num), abs_of_nonneg hs0]
      nlinarith [Real.abs_tanh_le_one x]
    constructor <;> linarith [abs_le.mp h1, abs_le.mp h2]
  have him : ‖Complex.I * ((q * (2 - q ^ 2 - 6 * sech x ^ 2) : ℝ) : ℂ)‖ ≤ |q| * (q ^ 2 + 6) := by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (abs_le.mpr ⟨by nlinarith [sq_nonneg q], by nlinarith [sq_nonneg q]⟩) (abs_nonneg q)
  have hpoly : 3 * q ^ 2 + 6 + |q| * (q ^ 2 + 6) ≤ (|q| + 5) * (q ^ 2 + 2) := by
    have hsq : |q| ^ 2 = q ^ 2 := sq_abs q; nlinarith [sq_nonneg (|q| - 1), sq_nonneg |q|]
  linarith [norm_add_le ((3 * q ^ 2 * Real.tanh x + 6 * Real.tanh x * sech x ^ 2 : ℝ) : ℂ)
    (Complex.I * ((q * (2 - q ^ 2 - 6 * sech x ^ 2) : ℝ) : ℂ)),
    mul_le_mul_of_nonneg_left (sq_add_two_le_radNorm q) (by positivity : 0 ≤ |q| + 5)]

private lemma continuous_etaRad_prod : Continuous (fun p : ℝ × ℝ ↦ etaRad p.2 p.1) := by
  rw [show (fun p : ℝ × ℝ ↦ etaRad p.2 p.1) = fun p ↦
      ((3 * Real.tanh p.1 ^ 2 - p.2 ^ 2 - 1 : ℝ) - 3 * Complex.I * (p.2 : ℂ) *
        (Real.tanh p.1 : ℂ)) / (Real.sqrt ((p.2 ^ 2 + 1) * (p.2 ^ 2 + 4)) : ℂ) *
        Complex.exp (Complex.I * (p.2 : ℂ) * (p.1 : ℂ)) from funext fun p ↦ etaRad_apply p.2 p.1]
  fun_prop (disch := exact fun p ↦ Complex.ofReal_ne_zero.mpr (radNorm_ne_zero p.2))

private lemma continuous_deriv_etaRad_prod :
    Continuous (fun p : ℝ × ℝ ↦ deriv (etaRad p.2) p.1) := by
  have hsc : Continuous sech := (Real.contDiff_sech (n := 0)).continuous
  rw [show (fun p : ℝ × ℝ ↦ deriv (etaRad p.2) p.1) = fun p ↦
      (Real.sqrt ((p.2 ^ 2 + 1) * (p.2 ^ 2 + 4)) : ℂ)⁻¹ *
        (((3 * p.2 ^ 2 * Real.tanh p.1 + 6 * Real.tanh p.1 * sech p.1 ^ 2 : ℝ) : ℂ) +
          Complex.I * ((p.2 * (2 - p.2 ^ 2 - 6 * sech p.1 ^ 2) : ℝ) : ℂ)) *
        Complex.exp (Complex.I * (p.2 : ℂ) * (p.1 : ℂ)) from funext fun p ↦ deriv_etaRad_eq p.2 p.1]
  fun_prop (disch := exact fun p ↦ Complex.ofReal_ne_zero.mpr (radNorm_ne_zero p.2))

private lemma schwartz_rad_swap {φ : ℝ → ℂ} {C : ℝ} (hφC : Continuous φ) (hC : 0 ≤ C)
    (hφB : ∀ u, ‖φ u‖ ≤ C * sech u) (d : SchwartzMap ℝ ℂ) :
    Integrable (fun p : ℝ × ℝ ↦ φ p.1 * (d p.2 * etaRad p.2 p.1)) (volume.prod volume) ∧
      (∫ u : ℝ, φ u * radiationField d u) = ∫ q : ℝ, d q * ∫ u : ℝ, φ u * etaRad q u := by
  have hs1 : Integrable (fun u : ℝ ↦ sech u) := by simpa using integrable_sech_pow le_rfl
  have hprod : Integrable (fun p : ℝ × ℝ ↦ φ p.1 * (d p.2 * etaRad p.2 p.1))
      (volume.prod volume) := by
    refine ((hs1.const_mul (4 * C)).mul_prod d.integrable.norm).mono'
      ((hφC.comp continuous_fst).aestronglyMeasurable.mul
        (d.continuous.aestronglyMeasurable.comp_snd.mul
          continuous_etaRad_prod.aestronglyMeasurable))
      (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_mul]
    calc ‖φ p.1‖ * (‖d p.2‖ * ‖etaRad p.2 p.1‖)
        ≤ (C * sech p.1) * (‖d p.2‖ * 4) :=
          mul_le_mul (hφB p.1) (mul_le_mul_of_nonneg_left (norm_etaRad_le_four p.2 p.1)
            (norm_nonneg _)) (by positivity) (mul_nonneg hC (Real.sech_nonneg p.1))
      _ = 4 * C * sech p.1 * ‖d p.2‖ := by ring
  refine ⟨hprod, ?_⟩
  rw [show (fun u ↦ φ u * radiationField d u) = fun u ↦ ∫ q, φ u * (d q * etaRad q u) from
      funext fun u ↦ by rw [radiationField_apply, integral_const_mul],
    MeasureTheory.integral_integral_swap (f := fun u q ↦ φ u * (d q * etaRad q u)) hprod]
  refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_); dsimp only
  rw [← integral_const_mul]; exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by ring)

/-- Exact Schwartz wave-packet reduction of the linear and quadratic `c_q` coupling integrals in
`(6.4)` from the field-theory expansion of `(6.3)`. -/
theorem sechOscillonRad_schwartz_couplings {R a aDot : ℝ} (hR : R ≠ 0) (c cDot : SchwartzMap ℝ ℂ) :
    (aDot : ℂ) * (∫ u : ℝ, (sech u : ℂ) * radiationField cDot u) =
        (aDot : ℂ) * ∫ q : ℝ, (oscillonCouplingF2 q : ℂ) * cDot q ∧
      -(a : ℂ) / (R : ℂ) ^ 2 * (∫ u : ℝ, ((deriv sech u : ℝ) : ℂ) * deriv (radiationField c) u) -
          4 * (a : ℂ) * (∫ u : ℝ, (sech u : ℂ) * radiationField c u) =
        (a : ℂ) * ∫ q : ℝ, (oscillonCouplingF3 q R : ℂ) * c q ∧
      6 * (a : ℂ) ^ 2 * (∫ u : ℝ, ((sech u ^ 2 : ℝ) : ℂ) * radiationField c u) = 0 ∧
      -2 * (a : ℂ) ^ 3 * (∫ u : ℝ, ((sech u ^ 3 : ℝ) : ℂ) * radiationField c u) =
        (a : ℂ) ^ 3 * ∫ q : ℝ, (oscillonCouplingF6 q : ℂ) * c q ∧
      6 * (a : ℂ) * (∫ u : ℝ, (sech u : ℂ) * radiationField c u * radiationField c u) =
        (a : ℂ) * ∫ q : ℝ, ∫ q' : ℝ, (oscillonCouplingF4 q q' : ℂ) * c q * c q' ∧
      -3 * (a : ℂ) ^ 2 *
          (∫ u : ℝ, ((sech u ^ 2 : ℝ) : ℂ) * radiationField c u * radiationField c u) =
        (a : ℂ) ^ 2 * ∫ q : ℝ, ∫ q' : ℝ, (oscillonCouplingF5 q q' : ℂ) * c q * c q' := by
  have hs1 : Integrable (fun u : ℝ ↦ sech u) := by simpa using integrable_sech_pow le_rfl
  have hc_s1 : Continuous (fun u : ℝ ↦ (sech u : ℂ)) :=
    Complex.continuous_ofReal.comp (Real.contDiff_sech (n := 0)).continuous
  have hb_s1 : ∀ u, ‖(sech u : ℂ)‖ ≤ 1 * sech u := fun u ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (Real.sech_nonneg u), one_mul]
  have hc_s2 : Continuous (fun u : ℝ ↦ ((sech u ^ 2 : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp ((Real.contDiff_sech (n := 0)).continuous.pow 2)
  have hb_s2 : ∀ u, ‖((sech u ^ 2 : ℝ) : ℂ)‖ ≤ 1 * sech u := fun u ↦ by
    simp only [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), one_mul]
    nlinarith [Real.sech_nonneg u, Real.sech_le_one u]
  have hb_q : Integrable (fun q : ℝ ↦ ‖c q‖ * (|q| + 5)) := by
    have h1 : Integrable (fun q : ℝ ↦ |q| * ‖c q‖) := (c.integrable_pow_mul volume 1).congr
      (Filter.Eventually.of_forall fun q ↦ by simp [Real.norm_eq_abs])
    exact (h1.add (c.integrable.norm.const_mul 5)).congr (Filter.Eventually.of_forall fun q ↦ by
      dsimp only [Pi.add_apply]; ring)
  have hder_rad (u : ℝ) : deriv (radiationField c) u = ∫ q : ℝ, c q * deriv (etaRad q) u := by
    have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume)
      (F := fun y q ↦ c q * etaRad q y) (F' := fun y q ↦ c q * deriv (etaRad q) y)
      (bound := fun q : ℝ ↦ ‖c q‖ * (|q| + 5)) (s := univ) (x₀ := u) univ_mem
      (Filter.Eventually.of_forall fun y ↦ (c.continuous.mul
        (continuous_etaRad_prod.comp (.prodMk_right y))).aestronglyMeasurable)
      ((c.integrable.norm.const_mul 4).mono' (c.continuous.mul
        (continuous_etaRad_prod.comp (.prodMk_right u))).aestronglyMeasurable
        (Filter.Eventually.of_forall fun q ↦ by
          rw [norm_mul, mul_comm 4]
          exact mul_le_mul_of_nonneg_left (norm_etaRad_le_four q u) (norm_nonneg _)))
      (c.continuous.mul (continuous_deriv_etaRad_prod.comp (.prodMk_right u))).aestronglyMeasurable
      (Filter.Eventually.of_forall fun q y _ ↦ by
        rw [norm_mul]; exact mul_le_mul_of_nonneg_left (norm_deriv_etaRad_le q y) (norm_nonneg _))
      hb_q (Filter.Eventually.of_forall fun q y _ ↦
        ((contDiff_one_etaRad q).differentiable one_ne_zero y).hasDerivAt.const_mul (c q))
    rw [show radiationField c = fun y ↦ ∫ q, c q * etaRad q y from funext (radiationField_apply _)]
    exact hd.2.deriv
  have hprod_d : Integrable (fun p : ℝ × ℝ ↦
      ((deriv sech p.1 : ℝ) : ℂ) * (c p.2 * deriv (etaRad p.2) p.1)) (volume.prod volume) := by
    have hcont_ds : Continuous (fun u : ℝ ↦ ((deriv sech u : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((Real.contDiff_sech (n := 1)).continuous_deriv le_rfl)
    refine (hs1.mul_prod hb_q).mono' ((hcont_ds.comp continuous_fst).aestronglyMeasurable.mul
      ((c.continuous.comp continuous_snd).aestronglyMeasurable.mul
        continuous_deriv_etaRad_prod.aestronglyMeasurable)) (Filter.Eventually.of_forall fun p ↦ ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Real.deriv_sech, abs_mul, abs_neg,
      abs_of_nonneg (Real.sech_nonneg p.1), mul_comm (sech p.1)]
    calc |Real.tanh p.1| * sech p.1 * (‖c p.2‖ * ‖deriv (etaRad p.2) p.1‖)
        ≤ (1 * sech p.1) * (‖c p.2‖ * (|p.2| + 5)) :=
          mul_le_mul (mul_le_mul_of_nonneg_right (Real.abs_tanh_le_one p.1) (Real.sech_nonneg p.1))
            (mul_le_mul_of_nonneg_left (norm_deriv_etaRad_le p.2 p.1) (norm_nonneg _))
            (by positivity) (mul_nonneg zero_le_one (Real.sech_nonneg p.1))
      _ = sech p.1 * (‖c p.2‖ * (|p.2| + 5)) := by ring
  have hdbl_swap : ∀ (φ : ℝ → ℂ) (C : ℝ), Continuous φ → (0 ≤ C) → (∀ u, ‖φ u‖ ≤ C * sech u) →
      (∫ u : ℝ, φ u * radiationField c u * radiationField c u) =
        ∫ q : ℝ, ∫ q' : ℝ, c q * c q' * ∫ u : ℝ, φ u * etaRad q u * etaRad q' u := by
    intro φ C hφC hC hφB
    let G : ℝ → ℝ × ℝ → ℂ := fun u p ↦ φ u * (c p.1 * etaRad p.1 u) * (c p.2 * etaRad p.2 u)
    have hG : Integrable (Function.uncurry G) (volume.prod (volume.prod volume)) := by
      refine ((hs1.const_mul (16 * C)).mul_prod
          (c.integrable.norm.mul_prod c.integrable.norm)).mono'
        (((hφC.comp continuous_fst).aestronglyMeasurable.mul
          ((c.continuous.comp (continuous_fst.comp continuous_snd)).aestronglyMeasurable.mul
            (continuous_etaRad_prod.comp (continuous_fst.prodMk
              (continuous_fst.comp continuous_snd))).aestronglyMeasurable)).mul
          ((c.continuous.comp (continuous_snd.comp continuous_snd)).aestronglyMeasurable.mul
            (continuous_etaRad_prod.comp (continuous_fst.prodMk
              (continuous_snd.comp continuous_snd))).aestronglyMeasurable))
        (Filter.Eventually.of_forall fun p ↦ ?_)
      rw [Function.uncurry_apply_pair]; dsimp only [G]; rw [norm_mul, norm_mul, norm_mul, norm_mul]
      calc ‖φ p.1‖ * (‖c p.2.1‖ * ‖etaRad p.2.1 p.1‖) * (‖c p.2.2‖ * ‖etaRad p.2.2 p.1‖)
          ≤ (C * sech p.1) * (‖c p.2.1‖ * 4) * (‖c p.2.2‖ * 4) :=
            mul_le_mul (mul_le_mul (hφB p.1) (mul_le_mul_of_nonneg_left
              (norm_etaRad_le_four p.2.1 p.1) (norm_nonneg _)) (by positivity)
              (mul_nonneg hC (Real.sech_nonneg p.1)))
              (mul_le_mul_of_nonneg_left (norm_etaRad_le_four p.2.2 p.1) (norm_nonneg _))
              (by positivity) (mul_nonneg (mul_nonneg hC (Real.sech_nonneg p.1)) (by positivity))
        _ = 16 * C * sech p.1 * (‖c p.2.1‖ * ‖c p.2.2‖) := by ring
    have hL : (∫ u : ℝ, φ u * radiationField c u * radiationField c u) =
        ∫ u : ℝ, ∫ p : ℝ × ℝ, G u p ∂(volume.prod volume) := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun u ↦ ?_)
      dsimp only; rw [radiationField_apply, mul_assoc (φ u),
        show (∫ q, c q * etaRad q u) * (∫ q', c q' * etaRad q' u) =
          ∫ p : ℝ × ℝ, (c p.1 * etaRad p.1 u) * (c p.2 * etaRad p.2 u) ∂(volume.prod volume) from
          (MeasureTheory.integral_prod_mul (fun q ↦ c q * etaRad q u)
            (fun q' ↦ c q' * etaRad q' u)).symm, ← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun p ↦ by dsimp only [G]; ring)
    rw [hL, MeasureTheory.integral_integral_swap hG,
      MeasureTheory.integral_prod (fun p : ℝ × ℝ ↦ ∫ x : ℝ, G x p) hG.integral_prod_right]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦
      integral_congr_ae (Filter.Eventually.of_forall fun q' ↦ ?_))
    simp only [G, ← integral_const_mul]
    exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by ring)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [(schwartz_rad_swap hc_s1 zero_le_one hb_s1 cDot).2]; congr 1
    exact integral_congr_ae (Filter.Eventually.of_forall fun q ↦ by
      dsimp only; rw [integral_sech_mul_etaRad, mul_comm])
  · have hder_swap : (∫ u : ℝ, ((deriv sech u : ℝ) : ℂ) * deriv (radiationField c) u) =
        ∫ q : ℝ, c q * ∫ u : ℝ, ((deriv sech u : ℝ) : ℂ) * deriv (etaRad q) u := by
      rw [show (fun u ↦ ((deriv sech u : ℝ) : ℂ) * deriv (radiationField c) u) = fun u ↦
          ∫ q, ((deriv sech u : ℝ) : ℂ) * (c q * deriv (etaRad q) u) from funext fun u ↦ by
        rw [hder_rad u, integral_const_mul], MeasureTheory.integral_integral_swap hprod_d]
      refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_); dsimp only
      rw [← integral_const_mul]
      exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by ring)
    have hi1 : Integrable
        (fun q : ℝ ↦ c q * ∫ u : ℝ, ((deriv sech u : ℝ) : ℂ) * deriv (etaRad q) u) :=
      hprod_d.integral_prod_right.congr (Filter.Eventually.of_forall fun q ↦ by
        dsimp only; rw [← integral_const_mul]
        exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by ring))
    have hi2 : Integrable (fun q : ℝ ↦ c q * ∫ u : ℝ, (sech u : ℂ) * etaRad q u) :=
      ((schwartz_rad_swap hc_s1 zero_le_one hb_s1 c).1.integral_prod_right).congr
        (Filter.Eventually.of_forall fun q ↦ by
          dsimp only; rw [← integral_const_mul]
          exact integral_congr_ae (Filter.Eventually.of_forall fun u ↦ by ring))
    rw [hder_swap, (schwartz_rad_swap hc_s1 zero_le_one hb_s1 c).2,
      show -(a : ℂ) / (R : ℂ) ^ 2 * _ - 4 * (a : ℂ) * _ = (a : ℂ) *
        (-(1 / (R : ℂ) ^ 2) * (∫ q, c q * ∫ u, ((deriv sech u : ℝ) : ℂ) * deriv (etaRad q) u) -
          4 * ∫ q, c q * ∫ u, (sech u : ℂ) * etaRad q u) by ring,
      ← integral_const_mul, ← integral_const_mul,
      ← integral_sub (hi1.const_mul _) (hi2.const_mul _)]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_); dsimp only
    rw [mul_left_comm (-(1 / (R : ℂ) ^ 2)), mul_left_comm (4 : ℂ), ← mul_sub,
      integral_deriv_sech_mul_deriv_etaRad_sub hR q, mul_comm]
  · rw [(schwartz_rad_swap hc_s2 zero_le_one hb_s2 c).2]
    simp_rw [integral_sech_sq_mul_etaRad]; simp
  · have hc_s3 : Continuous (fun u : ℝ ↦ ((sech u ^ 3 : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp ((Real.contDiff_sech (n := 0)).continuous.pow 3)
    have hb_s3 : ∀ u, ‖((sech u ^ 3 : ℝ) : ℂ)‖ ≤ 1 * sech u := fun u ↦ by
      simp only [Complex.norm_real, Real.norm_of_nonneg (pow_nonneg (Real.sech_nonneg u) 3),
        one_mul]
      nlinarith [Real.sech_nonneg u, Real.sech_le_one u, sq_nonneg (sech u)]
    rw [(schwartz_rad_swap hc_s3 zero_le_one hb_s3 c).2, mul_comm (-2 : ℂ) ((a : ℂ) ^ 3),
      mul_assoc, ← integral_const_mul]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_); dsimp only
    rw [mul_left_comm, integral_sech_cube_mul_etaRad, mul_comm]
  · rw [hdbl_swap (fun u ↦ (sech u : ℂ)) 1 hc_s1 zero_le_one hb_s1,
      mul_comm (6 : ℂ) (a : ℂ), mul_assoc, ← integral_const_mul]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only; rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q' ↦ ?_); dsimp only
    rw [show 6 * (c q * c q' * ∫ u, (sech u : ℂ) * etaRad q u * etaRad q' u) =
      (6 * ∫ u, (sech u : ℂ) * etaRad q u * etaRad q' u) * c q * c q' by ring,
      integral_sech_mul_etaRad_mul_etaRad]
  · rw [hdbl_swap (fun u ↦ ((sech u ^ 2 : ℝ) : ℂ)) 1 hc_s2 zero_le_one hb_s2,
      mul_comm (-3 : ℂ) ((a : ℂ) ^ 2), mul_assoc, ← integral_const_mul]
    congr 1; refine integral_congr_ae (Filter.Eventually.of_forall fun q ↦ ?_)
    dsimp only; rw [← integral_const_mul]
    refine integral_congr_ae (Filter.Eventually.of_forall fun q' ↦ ?_); dsimp only
    rw [show -3 * (c q * c q' * ∫ u, ((sech u ^ 2 : ℝ) : ℂ) * etaRad q u * etaRad q' u) =
      (-3 * ∫ u, ((sech u ^ 2 : ℝ) : ℂ) * etaRad q u * etaRad q' u) * c q * c q' by ring,
      integral_sech_sq_mul_etaRad_mul_etaRad q q']

/-! ## Section 2: Width-Perturbed Ansatz `(6.11)–(6.13)` and Null-Vector Reparametrization -/

/-- Width-perturbed sech oscillon ansatz `(6.11)`:
`Φ_o(x; a, δ) = -1 + a sech(x / (R + δ))`. -/
noncomputable def sechOscillonWidthAnsatz (a R δ x : ℝ) : ℝ := -1 + a * sech (x / (R + δ))

theorem sechOscillonWidthAnsatz_def :
    sechOscillonWidthAnsatz = fun a R δ x ↦ -1 + a * sech (x / (R + δ)) := by rfl

@[simp] theorem sechOscillonWidthAnsatz_apply (a R δ x : ℝ) :
    sechOscillonWidthAnsatz a R δ x = -1 + a * sech (x / (R + δ)) := by rfl

theorem sechOscillonWidthAnsatz_zero_delta (a R x : ℝ) :
    sechOscillonWidthAnsatz a R 0 x = sechOscillonAnsatz a R x := by simp

/-- Null-vector degeneracy `(6.11)` at `a = 0`: `Φ_o(x; 0, δ) ≡ -1` is independent of `δ`. -/
theorem sechOscillonWidthAnsatz_zero_amp (R δ x : ℝ) :
    sechOscillonWidthAnsatz 0 R δ x = -1 := by simp

/-- First-order width derivative `(6.12)` around `δ = 0`. -/
theorem hasDerivAt_sechOscillonWidthAnsatz_delta {a R : ℝ} (hR : R ≠ 0) (x : ℝ) :
    HasDerivAt (fun d : ℝ ↦ sechOscillonWidthAnsatz a R d x)
      (a / R ^ 2 * x * sech (x / R) * Real.tanh (x / R)) 0 := by
  have hadd : HasDerivAt (fun d : ℝ ↦ R + d) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add R
  have hdiv : HasDerivAt (fun d : ℝ ↦ x / (R + d)) (-(x / R ^ 2)) 0 := by
    refine ((hasDerivAt_const (0 : ℝ) x).div hadd (by simp [hR])).congr_deriv ?_
    simp [neg_div]
  have hs : HasDerivAt (fun d : ℝ ↦ sech (x / (R + d)))
      (-sech (x / (R + 0)) * Real.tanh (x / (R + 0)) * (-(x / R ^ 2))) 0 :=
    hdiv.sech
  rw [show (fun d : ℝ ↦ sechOscillonWidthAnsatz a R d x) =
    fun d : ℝ ↦ (-1 : ℝ) + a * sech (x / (R + d)) from rfl]
  refine ((hasDerivAt_const (0 : ℝ) (-1 : ℝ)).add (hs.const_mul a)).congr_deriv ?_
  rw [add_zero]; ring

/-- First-order Taylor expansion `(6.12)` around `δ = 0`:
`Φ_o(x; a, δ) = -1 + a sech(x/R) + (a δ / R^2) x sech(x/R) tanh(x/R) + o(δ)`. -/
theorem sechOscillonWidthAnsatz_taylor1 {a R : ℝ} (hR : R ≠ 0) (x : ℝ) :
    (fun d : ℝ ↦ sechOscillonWidthAnsatz a R d x -
      (-1 + a * sech (x / R) + a * d / R ^ 2 * x * sech (x / R) * Real.tanh (x / R))) =o[𝓝 0]
      (fun d : ℝ ↦ d) := by
  have hd := (hasDerivAt_sechOscillonWidthAnsatz_delta (a := a) hR x).isLittleO
  refine hd.congr' (Filter.Eventually.of_forall fun d ↦ ?_) (Filter.Eventually.of_forall fun d ↦ ?_)
  · simp only [sechOscillonWidthAnsatz_apply, add_zero, sub_zero, smul_eq_mul]; ring
  · simp

/-- Vanishing of the `δ`-tangent vector of `(6.11)` at `a = 0` (`deriv_δ Φ_o|_{a=0} = 0`). -/
theorem deriv_sechOscillonWidthAnsatz_zero_amp (R d x : ℝ) :
    deriv (fun δ : ℝ ↦ sechOscillonWidthAnsatz 0 R δ x) d = 0 := by
  simp [sechOscillonWidthAnsatz_def]

/-- Reparametrized Derrick-mode sech oscillon ansatz `(6.13)`:
`Φ_{o,s}(x; a, δ) = -1 + a sech(x / R) + (δ / R^2) x sech(x / R) tanh(x / R)`. -/
noncomputable def sechOscillonDerrickAnsatz (R a δ x : ℝ) : ℝ :=
  -1 + a * sech (x / R) + δ / R ^ 2 * x * sech (x / R) * Real.tanh (x / R)

theorem sechOscillonDerrickAnsatz_def : sechOscillonDerrickAnsatz = fun R a δ x ↦
    -1 + a * sech (x / R) + δ / R ^ 2 * x * sech (x / R) * Real.tanh (x / R) := by rfl

@[simp] theorem sechOscillonDerrickAnsatz_apply (R a δ x : ℝ) :
    sechOscillonDerrickAnsatz R a δ x =
      -1 + a * sech (x / R) + δ / R ^ 2 * x * sech (x / R) * Real.tanh (x / R) := by rfl

/-- Matching `(6.12)` and `(6.13)` under `δ_new = a * δ_old`. -/
theorem sechOscillonAnsatz_add_derrick_eq (R a δ x : ℝ) :
    sechOscillonAnsatz a R x + (a * δ) / R ^ 2 * x * sech (x / R) * Real.tanh (x / R) =
      sechOscillonDerrickAnsatz R a (a * δ) x := by
  simp [sechOscillonAnsatz_apply, sechOscillonDerrickAnsatz_apply]

/-- Coordinate reparametrization `δ ↦ δ / a` for `a ≠ 0` transforming `(6.12)` into `(6.13)`. -/
theorem sechOscillonAnsatz_reparam_derrick {a : ℝ} (ha : a ≠ 0) (R δ x : ℝ) :
    sechOscillonAnsatz a R x +
        a * (δ / a) / R ^ 2 * x * sech (x / R) * Real.tanh (x / R) =
      sechOscillonDerrickAnsatz R a δ x := by
  rw [sechOscillonAnsatz_apply, sechOscillonDerrickAnsatz_apply, mul_div_cancel₀ δ ha]

theorem hasDerivAt_sechOscillonDerrickAnsatz_time {R : ℝ} (_hR : R ≠ 0) {a δ : ℝ → ℝ} (x : ℝ)
    {t : ℝ} (ha : DifferentiableAt ℝ a t) (hδ : DifferentiableAt ℝ δ t) :
    HasDerivAt (fun s : ℝ ↦ sechOscillonDerrickAnsatz R (a s) (δ s) x)
      (deriv a t * sech (x / R) +
        deriv δ t / R ^ 2 * x * sech (x / R) * Real.tanh (x / R)) t := by
  simp_rw [sechOscillonDerrickAnsatz_apply]
  have h1 : HasDerivAt (fun s : ℝ ↦ -1 + a s * sech (x / R)) (deriv a t * sech (x / R)) t :=
    ((hasDerivAt_const t (-1 : ℝ)).add (ha.hasDerivAt.mul_const (sech (x / R)))).congr_deriv
      (by ring)
  have h2 : HasDerivAt (fun s : ℝ ↦ δ s / R ^ 2 * x * sech (x / R) * Real.tanh (x / R))
      (deriv δ t / R ^ 2 * x * sech (x / R) * Real.tanh (x / R)) t := by
    simpa [div_eq_mul_inv, mul_assoc] using
      hδ.hasDerivAt.mul_const (R ^ 2)⁻¹ |>.mul_const x |>.mul_const (sech (x / R))
        |>.mul_const (Real.tanh (x / R))
  exact h1.add h2

theorem hasDerivAt_sechOscillonDerrickAnsatz_space {R : ℝ} (hR : R ≠ 0) (a δ x : ℝ) :
    HasDerivAt (sechOscillonDerrickAnsatz R a δ)
      (1 / R * (-a * sech (x / R) * Real.tanh (x / R) +
        δ / R * (sech (x / R) * Real.tanh (x / R) +
          (x / R) * (2 * sech (x / R) ^ 3 - sech (x / R))))) x := by
  have hu : HasDerivAt (fun y : ℝ ↦ y / R) (1 / R) x := by
    simpa [one_div] using (hasDerivAt_id x).div_const R
  have hs : HasDerivAt (fun y : ℝ ↦ sech (y / R))
      (-sech (x / R) * Real.tanh (x / R) * (1 / R)) x := hu.sech
  have ht : HasDerivAt (fun y : ℝ ↦ Real.tanh (y / R)) (sech (x / R) ^ 2 * (1 / R)) x := by
    have hraw := (Real.hasDerivAt_tanh (x / R)).comp x hu
    rw [hasDerivAt_iff_tendsto] at hraw ⊢
    simpa [Function.comp_def, one_div, inv_pow, Real.sech_def] using hraw
  have hprod : HasDerivAt (fun y : ℝ ↦ y * sech (y / R) * Real.tanh (y / R))
      ((1 * sech (x / R) + x * (-sech (x / R) * Real.tanh (x / R) * (1 / R))) *
          Real.tanh (x / R) + (x * sech (x / R)) * (sech (x / R) ^ 2 * (1 / R))) x :=
    ((hasDerivAt_id x).mul hs).mul ht
  have ht2 : Real.tanh (x / R) ^ 2 = 1 - sech (x / R) ^ 2 := by
    linarith [Real.tanh_sq_add_sech_sq (x / R)]
  rw [show sechOscillonDerrickAnsatz R a δ = fun y : ℝ ↦ (-1 : ℝ) + a * sech (y / R) +
      δ / R ^ 2 * (y * sech (y / R) * Real.tanh (y / R)) from
    funext fun y ↦ by simp only [sechOscillonDerrickAnsatz_apply]; ring]
  refine (((hasDerivAt_const x (-1 : ℝ)).add (hs.const_mul a)).add
    (hprod.const_mul (δ / R ^ 2))).congr_deriv ?_
  field_simp [hR]; linear_combination -(δ * x * sech (x / R) * ht2)

/-! ## Section 3: Hyperbolic Secant and Tangent Polynomial Moments -/

private lemma integrable_pow_mul_sech_pow (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun u : ℝ ↦ u ^ m * sech u ^ n) := by
  simpa [Real.sech_def] using Real.integrable_pow_mul_inv_cosh_pow m hn

private lemma integrable_pow_mul_tanh_mul_sech_pow (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    Integrable (fun u : ℝ ↦ u ^ m * Real.tanh u * sech u ^ n) := by
  refine (integrable_pow_mul_sech_pow m hn).norm.mono'
    ((((continuous_pow m).mul Real.continuous_tanh).mul
      ((Real.contDiff_sech (n := 0)).continuous.pow n)).aestronglyMeasurable)
    (Filter.Eventually.of_forall fun u ↦ ?_)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_mul]
  exact mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_tanh_le_one u)) (abs_nonneg _)

private lemma hasDerivAt_sech_pow {n : ℕ} (hn : 1 ≤ n) (u : ℝ) :
    HasDerivAt (fun y : ℝ ↦ sech y ^ n) (-(n : ℝ) * Real.tanh u * sech u ^ n) u := by
  refine ((Real.hasDerivAt_sech u).pow n).congr_deriv ?_
  have hsub : sech u ^ (n - 1) * sech u = sech u ^ n := by rw [← pow_succ, Nat.sub_add_cancel hn]
  linear_combination -(n : ℝ) * Real.tanh u * hsub

private lemma integral_pow_succ_mul_tanh_mul_sech_pow (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (∫ u : ℝ, u ^ (m + 1) * Real.tanh u * sech u ^ n) =
      ((m : ℝ) + 1) / (n : ℝ) * ∫ u : ℝ, u ^ m * sech u ^ n := by
  let f₁ : ℝ → ℝ := fun u ↦ ((m : ℝ) + 1) * (u ^ m * sech u ^ n)
  let f₂ : ℝ → ℝ := fun u ↦ (n : ℝ) * (u ^ (m + 1) * Real.tanh u * sech u ^ n)
  have hdf : ∀ u : ℝ, HasDerivAt (fun y ↦ y ^ (m + 1) * sech y ^ n) (f₁ u - f₂ u) u := fun u ↦ by
    refine ((hasDerivAt_pow (m + 1) u).mul (hasDerivAt_sech_pow hn u)).congr_deriv ?_
    simp only [Nat.cast_add, Nat.cast_one, Nat.add_one_sub_one, f₁, f₂]; ring
  have hi1 : Integrable f₁ := (integrable_pow_mul_sech_pow m hn).const_mul _
  have hi2 : Integrable f₂ := (integrable_pow_mul_tanh_mul_sech_pow (m + 1) hn).const_mul _
  have h0 := MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hdf (hi1.sub hi2)
    (integrable_pow_mul_sech_pow (m + 1) hn)
  rw [integral_sub hi1 hi2] at h0
  simp only [f₁, f₂, integral_const_mul] at h0
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt hn
  field_simp [hn_ne]; linarith

private lemma integral_pow_add_two_mul_sech_add_two (m : ℕ) {n : ℕ} (hn : 1 ≤ n) :
    (∫ u : ℝ, u ^ (m + 2) * sech u ^ (n + 2)) =
      (n : ℝ) / ((n : ℝ) + 1) * (∫ u : ℝ, u ^ (m + 2) * sech u ^ n) -
        ((m : ℝ) + 2) * ((m : ℝ) + 1) / ((n : ℝ) * ((n : ℝ) + 1)) *
          (∫ u : ℝ, u ^ m * sech u ^ n) := by
  let g₁ : ℝ → ℝ := fun u ↦ ((m : ℝ) + 2) * (u ^ (m + 1) * Real.tanh u * sech u ^ n)
  let g₂ : ℝ → ℝ := fun u ↦ ((n : ℝ) + 1) * (u ^ (m + 2) * sech u ^ (n + 2))
  let g₃ : ℝ → ℝ := fun u ↦ (n : ℝ) * (u ^ (m + 2) * sech u ^ n)
  have hdg : ∀ u : ℝ, HasDerivAt (fun y ↦ y ^ (m + 2) * Real.tanh y * sech y ^ n)
      (g₁ u + g₂ u - g₃ u) u := fun u ↦ by
    have ht : HasDerivAt Real.tanh (sech u ^ 2) u := by
      simpa [one_div, inv_pow, Real.sech_def] using Real.hasDerivAt_tanh u
    have hts : HasDerivAt (fun y : ℝ ↦ Real.tanh y * sech y ^ n)
        (((n : ℝ) + 1) * sech u ^ (n + 2) - (n : ℝ) * sech u ^ n) u := by
      refine (ht.mul (hasDerivAt_sech_pow hn u)).congr_deriv ?_
      have ht2 : Real.tanh u ^ 2 = 1 - sech u ^ 2 := by linarith [Real.tanh_sq_add_sech_sq u]
      rw [pow_add]; linear_combination -(n : ℝ) * sech u ^ n * ht2
    refine (((hasDerivAt_pow (m + 2) u).mul hts).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by dsimp only [Pi.mul_apply]; ring)).congr_deriv ?_
    simp only [Nat.cast_add, Nat.cast_ofNat, Nat.add_one_sub_one, g₁, g₂, g₃]; ring
  have hi1 : Integrable g₁ := (integrable_pow_mul_tanh_mul_sech_pow (m + 1) hn).const_mul _
  have hi2 : Integrable g₂ := (integrable_pow_mul_sech_pow (m + 2) (by omega)).const_mul _
  have hi3 : Integrable g₃ := (integrable_pow_mul_sech_pow (m + 2) hn).const_mul _
  have hi12 : Integrable (fun u ↦ g₁ u + g₂ u) := hi1.add hi2
  have h0 := MeasureTheory.integral_eq_zero_of_hasDerivAt_of_integrable hdg (hi12.sub hi3)
    (integrable_pow_mul_tanh_mul_sech_pow (m + 2) hn)
  rw [integral_sub hi12 hi3, integral_add hi1 hi2] at h0
  simp only [g₁, g₂, g₃, integral_const_mul, integral_pow_succ_mul_tanh_mul_sech_pow m hn] at h0
  have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_zero_of_lt hn
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp [hn_ne] at h0
  field_simp [hn_ne, hn1_ne]; linarith

private lemma integral_sech_one : ∫ u : ℝ, sech u = Real.pi := by
  simpa [Real.sech_def] using Real.integral_inv_cosh

private lemma integral_sq_sech_aux : ∫ u : ℝ, sech u ^ 2 = 2 := by
  simp_rw [Real.sech_def]; exact Real.integral_inv_cosh_sq

private lemma integral_sech_pow_four_aux : ∫ u : ℝ, sech u ^ 4 = 4 / 3 := by
  simp_rw [Real.sech_def]; exact Real.integral_inv_cosh_pow_four_eq

private lemma integral_sq_mul_sech : ∫ u : ℝ, u ^ 2 * sech u = Real.pi ^ 3 / 4 := by
  simpa [Real.sech_def] using Real.integral_sq_mul_inv_cosh

private lemma integral_sq_mul_sech_sq : ∫ u : ℝ, u ^ 2 * sech u ^ 2 = Real.pi ^ 2 / 6 := by
  simpa [Real.sech_def] using Real.integral_sq_mul_inv_cosh_sq

private lemma integral_pow_four_mul_sech_sq :
    ∫ u : ℝ, u ^ 4 * sech u ^ 2 = 7 * Real.pi ^ 4 / 120 := by
  simpa [Real.sech_def] using Real.integral_pow_four_mul_inv_cosh_sq

private lemma integral_sq_mul_sech_cube :
    ∫ u : ℝ, u ^ 2 * sech u ^ 3 = Real.pi ^ 3 / 8 - Real.pi := by
  have h := integral_pow_add_two_mul_sech_add_two 0 (n := 1) le_rfl
  norm_num only [pow_zero, pow_one, one_mul, integral_sq_mul_sech, integral_sech_one] at h
  linarith

private lemma integral_sq_mul_sech_pow_four :
    ∫ u : ℝ, u ^ 2 * sech u ^ 4 = Real.pi ^ 2 / 9 - 2 / 3 := by
  have h := integral_pow_add_two_mul_sech_add_two 0 (n := 2) (by decide)
  norm_num only [pow_zero, one_mul, integral_sq_mul_sech_sq, integral_sq_sech_aux] at h; linarith

private lemma integral_sq_mul_sech_pow_five :
    ∫ u : ℝ, u ^ 2 * sech u ^ 5 = 3 * Real.pi ^ 3 / 32 - 5 * Real.pi / 6 := by
  have h := integral_pow_add_two_mul_sech_add_two 0 (n := 3) (by decide)
  norm_num only [pow_zero, one_mul, integral_sq_mul_sech_cube, integral_sech_cube_oscillon] at h
  linarith

private lemma integral_sq_mul_sech_pow_six :
    ∫ u : ℝ, u ^ 2 * sech u ^ 6 = 4 * Real.pi ^ 2 / 45 - 2 / 3 := by
  have h := integral_pow_add_two_mul_sech_add_two 0 (n := 4) (by decide)
  norm_num only [pow_zero, one_mul, integral_sq_mul_sech_pow_four, integral_sech_pow_four_aux] at h
  linarith

private lemma integral_pow_four_mul_sech_pow_four :
    ∫ u : ℝ, u ^ 4 * sech u ^ 4 = 7 * Real.pi ^ 4 / 180 - Real.pi ^ 2 / 3 := by
  have h := integral_pow_add_two_mul_sech_add_two 2 (n := 2) (by decide)
  norm_num only [integral_pow_four_mul_sech_sq, integral_sq_mul_sech_sq] at h; linarith

private lemma integral_pow_four_mul_sech_pow_six :
    ∫ u : ℝ, u ^ 4 * sech u ^ 6 = 7 * Real.pi ^ 4 / 225 - Real.pi ^ 2 / 3 + 2 / 5 := by
  have h := integral_pow_add_two_mul_sech_add_two 2 (n := 4) (by decide)
  norm_num only [integral_pow_four_mul_sech_pow_four, integral_sq_mul_sech_pow_four] at h
  linarith

private lemma integral_pow_four_mul_sech_pow_eight :
    ∫ u : ℝ, u ^ 4 * sech u ^ 8 = 2 * Real.pi ^ 4 / 75 - 14 * Real.pi ^ 2 / 45 + 8 / 15 := by
  have h := integral_pow_add_two_mul_sech_add_two 2 (n := 6) (by decide)
  norm_num only [integral_pow_four_mul_sech_pow_six, integral_sq_mul_sech_pow_six] at h
  linarith

private lemma integral_mul_tanh_mul_sech_sq : ∫ u : ℝ, u * Real.tanh u * sech u ^ 2 = 1 := by
  have h := integral_pow_succ_mul_tanh_mul_sech_pow 0 (n := 2) (by decide)
  norm_num only [pow_zero, pow_one, one_mul, integral_sq_sech_aux] at h; linarith

private lemma integral_mul_tanh_mul_sech_cube :
    ∫ u : ℝ, u * Real.tanh u * sech u ^ 3 = Real.pi / 6 := by
  have h := integral_pow_succ_mul_tanh_mul_sech_pow 0 (n := 3) (by decide)
  norm_num only [pow_zero, pow_one, one_mul, integral_sech_cube_oscillon] at h; linarith

private lemma integral_mul_tanh_mul_sech_pow_four :
    ∫ u : ℝ, u * Real.tanh u * sech u ^ 4 = 1 / 3 := by
  have h := integral_pow_succ_mul_tanh_mul_sech_pow 0 (n := 4) (by decide)
  norm_num only [pow_zero, pow_one, one_mul, integral_sech_pow_four_aux] at h; linarith

private lemma integral_pow_three_mul_tanh_mul_sech_cube :
    ∫ u : ℝ, u ^ 3 * Real.tanh u * sech u ^ 3 = Real.pi ^ 3 / 8 - Real.pi := by
  have h := integral_pow_succ_mul_tanh_mul_sech_pow 2 (n := 3) (by decide)
  norm_num only [integral_sq_mul_sech_cube] at h; linarith

private lemma integral_pow_three_mul_tanh_mul_sech_pow_four :
    ∫ u : ℝ, u ^ 3 * Real.tanh u * sech u ^ 4 = Real.pi ^ 2 / 12 - 1 / 2 := by
  have h := integral_pow_succ_mul_tanh_mul_sech_pow 2 (n := 4) (by decide)
  norm_num only [integral_sq_mul_sech_pow_four] at h; linarith

private lemma integral_pow_three_mul_tanh_mul_sech_pow_five :
    ∫ u : ℝ, u ^ 3 * Real.tanh u * sech u ^ 5 = 9 * Real.pi ^ 3 / 160 - Real.pi / 2 := by
  have h := integral_pow_succ_mul_tanh_mul_sech_pow 2 (n := 5) (by decide)
  norm_num only [integral_sq_mul_sech_pow_five] at h; linarith

private lemma integral_pow_three_mul_tanh_mul_sech_pow_six :
    ∫ u : ℝ, u ^ 3 * Real.tanh u * sech u ^ 6 = 2 * Real.pi ^ 2 / 45 - 1 / 3 := by
  have h := integral_pow_succ_mul_tanh_mul_sech_pow 2 (n := 6) (by decide)
  norm_num only [integral_sq_mul_sech_pow_six] at h; linarith

/-! ## Section 4: Effective Derrick Lagrangian `(6.14)` and Spatial Reduction -/

/-- Effective Lagrangian `(6.14)` for the amplitude-width sech
oscillon `(6.13)` with the restored factor `R` on `-R * sechOscillonFreq R ^ 2 * a ^ 2`. -/
noncomputable def sechOscillonDerrickLagrangian (R a aDot δ δDot : ℝ) : ℝ :=
  R * aDot ^ 2 - R * sechOscillonFreq R ^ 2 * a ^ 2 +
    (1 / R) * (Real.pi ^ 2 / 36 + 1 / 3) * δDot ^ 2 -
    (1 / R) * (Real.pi ^ 2 * (1 / 9 + 7 / (180 * R ^ 2)) + 4 / 3) * δ ^ 2 +
    Real.pi * R * a ^ 3 - (2 / 3) * R * a ^ 4 +
    (Real.pi / R ^ 2) * (11 * Real.pi ^ 2 / 80 - 1) * δ ^ 3 -
    (1 / R ^ 3) * (Real.pi ^ 4 / 600 + Real.pi ^ 2 / 90 - 2 / 15) * δ ^ 4 +
    aDot * δDot + (1 / (3 * R ^ 2) - 4) * a * δ +
    (Real.pi / R) * (3 * Real.pi ^ 2 / 16 - 1) * a * δ ^ 2 -
    (1 / R ^ 2) * (7 * Real.pi ^ 2 / 90 - 1 / 3) * a * δ ^ 3 +
    Real.pi * a ^ 2 * δ - (2 / 3) * a ^ 3 * δ - (Real.pi ^ 2 / (15 * R)) * a ^ 2 * δ ^ 2

theorem sechOscillonDerrickLagrangian_def : sechOscillonDerrickLagrangian = fun R a aDot δ δDot ↦
    R * aDot ^ 2 - R * sechOscillonFreq R ^ 2 * a ^ 2 +
      (1 / R) * (Real.pi ^ 2 / 36 + 1 / 3) * δDot ^ 2 -
      (1 / R) * (Real.pi ^ 2 * (1 / 9 + 7 / (180 * R ^ 2)) + 4 / 3) * δ ^ 2 +
      Real.pi * R * a ^ 3 - (2 / 3) * R * a ^ 4 +
      (Real.pi / R ^ 2) * (11 * Real.pi ^ 2 / 80 - 1) * δ ^ 3 -
      (1 / R ^ 3) * (Real.pi ^ 4 / 600 + Real.pi ^ 2 / 90 - 2 / 15) * δ ^ 4 +
      aDot * δDot + (1 / (3 * R ^ 2) - 4) * a * δ +
      (Real.pi / R) * (3 * Real.pi ^ 2 / 16 - 1) * a * δ ^ 2 -
      (1 / R ^ 2) * (7 * Real.pi ^ 2 / 90 - 1 / 3) * a * δ ^ 3 +
      Real.pi * a ^ 2 * δ - (2 / 3) * a ^ 3 * δ - (Real.pi ^ 2 / (15 * R)) * a ^ 2 * δ ^ 2 := by
  rfl

@[simp] theorem sechOscillonDerrickLagrangian_apply (R a aDot δ δDot : ℝ) :
    sechOscillonDerrickLagrangian R a aDot δ δDot =
      R * aDot ^ 2 - R * sechOscillonFreq R ^ 2 * a ^ 2 +
        (1 / R) * (Real.pi ^ 2 / 36 + 1 / 3) * δDot ^ 2 -
        (1 / R) * (Real.pi ^ 2 * (1 / 9 + 7 / (180 * R ^ 2)) + 4 / 3) * δ ^ 2 +
        Real.pi * R * a ^ 3 - (2 / 3) * R * a ^ 4 +
        (Real.pi / R ^ 2) * (11 * Real.pi ^ 2 / 80 - 1) * δ ^ 3 -
        (1 / R ^ 3) * (Real.pi ^ 4 / 600 + Real.pi ^ 2 / 90 - 2 / 15) * δ ^ 4 +
        aDot * δDot + (1 / (3 * R ^ 2) - 4) * a * δ +
        (Real.pi / R) * (3 * Real.pi ^ 2 / 16 - 1) * a * δ ^ 2 -
        (1 / R ^ 2) * (7 * Real.pi ^ 2 / 90 - 1 / 3) * a * δ ^ 3 +
        Real.pi * a ^ 2 * δ - (2 / 3) * a ^ 3 * δ -
        (Real.pi ^ 2 / (15 * R)) * a ^ 2 * δ ^ 2 := by rfl

/-- At `δ = δ̇ = 0`, `(6.14)` restricts identically to `(6.2)` (`sechOscillonLagrangian`). -/
theorem sechOscillonDerrickLagrangian_zero_delta {R : ℝ} (hR : R ≠ 0) (a aDot : ℝ) :
    sechOscillonDerrickLagrangian R a aDot 0 0 = sechOscillonLagrangian R a aDot := by
  rw [sechOscillonDerrickLagrangian_apply, sechOscillonLagrangian_eq_freq hR]; ring

/-- Non-degeneracy of the moduli metric after reparametrization `(6.13)`: for `0 < R`, the
kinetic quadratic form of `(6.14)` is strictly positive for all `(aDot, δDot) ≠ (0, 0)`,
including at `a = 0`. -/
theorem sechOscillonDerrickLagrangian_kinetic_pos {R : ℝ} (hR : 0 < R) {aDot δDot : ℝ}
    (hv : aDot ≠ 0 ∨ δDot ≠ 0) :
    0 < R * aDot ^ 2 + (1 / R) * (Real.pi ^ 2 / 36 + 1 / 3) * δDot ^ 2 + aDot * δDot := by
  have hid : R * aDot ^ 2 + (1 / R) * (Real.pi ^ 2 / 36 + 1 / 3) * δDot ^ 2 + aDot * δDot =
      R * (aDot + δDot / (2 * R)) ^ 2 + (Real.pi ^ 2 + 3) / (36 * R) * δDot ^ 2 := by
    field_simp [hR.ne']; ring
  rw [hid]
  rcases eq_or_ne δDot 0 with rfl | hδ
  · have ha : aDot ≠ 0 := hv.resolve_right (not_not.mpr rfl)
    simpa using mul_pos hR (sq_pos_of_ne_zero ha)
  · have h1 : 0 ≤ R * (aDot + δDot / (2 * R)) ^ 2 := mul_nonneg hR.le (sq_nonneg _)
    have h2 : 0 < (Real.pi ^ 2 + 3) / (36 * R) * δDot ^ 2 := by positivity
    linarith

/-- Literal printed form of `(6.14)` omitting the factor `R` on `-ω_o^2 a^2`. -/
noncomputable def sechOscillonDerrickLagrangianLiteral (R a aDot δ δDot : ℝ) : ℝ :=
  sechOscillonDerrickLagrangian R a aDot δ δDot + (R - 1) * sechOscillonFreq R ^ 2 * a ^ 2

theorem sechOscillonDerrickLagrangianLiteral_def : sechOscillonDerrickLagrangianLiteral =
    fun R a aDot δ δDot ↦ sechOscillonDerrickLagrangian R a aDot δ δDot +
      (R - 1) * sechOscillonFreq R ^ 2 * a ^ 2 := by rfl

@[simp] theorem sechOscillonDerrickLagrangianLiteral_apply (R a aDot δ δDot : ℝ) :
    sechOscillonDerrickLagrangianLiteral R a aDot δ δDot =
      sechOscillonDerrickLagrangian R a aDot δ δDot +
        (R - 1) * sechOscillonFreq R ^ 2 * a ^ 2 := by rfl

private lemma derrick_density_poly {R : ℝ} (hR : R ≠ 0) (a aDot δ δDot u s t : ℝ)
    (ht2 : t ^ 2 = 1 - s ^ 2) :
    1 / 2 * (aDot * s + δDot / R * u * s * t) ^ 2 -
      1 / 2 * (1 / R * (-a * s * t + δ / R * (s * t + u * (2 * s ^ 3 - s)))) ^ 2 -
      1 / 2 * ((-1 + a * s + δ / R * u * s * t) ^ 2 - 1) ^ 2 =
      ((-(4 * R ^ 4 * a ^ 2 - R ^ 4 * aDot ^ 2 + R ^ 2 * a ^ 2 - 2 * R * a * δ + δ ^ 2) /
          (2 * R ^ 4)) * s ^ 2 + (2 * a ^ 3) * s ^ 3 +
        (-(R ^ 2 * a ^ 2 - R * a + δ) * (R ^ 2 * a ^ 2 + R * a - δ) / (2 * R ^ 4)) * s ^ 4) +
      ((-(4 * R ^ 3 * a * δ - R ^ 3 * aDot * δDot + R * a * δ - δ ^ 2) / R ^ 4) *
          (u * t * s ^ 2) + (6 * a ^ 2 * δ / R) * (u * t * s ^ 3) +
        (-2 * δ * (R ^ 3 * a ^ 3 - R * a + δ) / R ^ 4) * (u * t * s ^ 4)) +
      ((-(4 * R ^ 2 * δ ^ 2 - R ^ 2 * δDot ^ 2 + δ ^ 2) / (2 * R ^ 4)) * (u ^ 2 * s ^ 2) +
        (6 * a * δ ^ 2 / R ^ 2) * (u ^ 2 * s ^ 3) +
        (-(6 * R ^ 2 * a ^ 2 * δ ^ 2 - 4 * R ^ 2 * δ ^ 2 + R ^ 2 * δDot ^ 2 - 4 * δ ^ 2) /
          (2 * R ^ 4)) * (u ^ 2 * s ^ 4) + (-6 * a * δ ^ 2 / R ^ 2) * (u ^ 2 * s ^ 5) +
        (δ ^ 2 * (3 * R ^ 2 * a ^ 2 - 2) / R ^ 4) * (u ^ 2 * s ^ 6)) +
      ((2 * δ ^ 3 / R ^ 3) * (u ^ 3 * t * s ^ 3) + (-2 * a * δ ^ 3 / R ^ 3) * (u ^ 3 * t * s ^ 4) +
        (-2 * δ ^ 3 / R ^ 3) * (u ^ 3 * t * s ^ 5) +
        (2 * a * δ ^ 3 / R ^ 3) * (u ^ 3 * t * s ^ 6)) +
      ((-δ ^ 4 / (2 * R ^ 4)) * (u ^ 4 * s ^ 4) + (δ ^ 4 / R ^ 4) * (u ^ 4 * s ^ 6) +
        (-δ ^ 4 / (2 * R ^ 4)) * (u ^ 4 * s ^ 8)) := by
  have ht3 : t ^ 3 = t * (1 - s ^ 2) := by linear_combination t * ht2
  have ht4 : t ^ 4 = (1 - s ^ 2) ^ 2 := by rw [show t ^ 4 = (t ^ 2) ^ 2 by ring, ht2]
  have hkin : (aDot * s + δDot / R * u * s * t) ^ 2 = aDot ^ 2 * s ^ 2 +
      2 * aDot * (δDot / R) * u * s ^ 2 * t + (δDot / R) ^ 2 * u ^ 2 * s ^ 2 * (1 - s ^ 2) := by
    rw [← ht2]; ring
  have hgrad : (1 / R * (-a * s * t + δ / R * (s * t + u * (2 * s ^ 3 - s)))) ^ 2 =
      (1 / R) ^ 2 * ((-a + δ / R) ^ 2 * s ^ 2 * (1 - s ^ 2) +
        2 * (-a + δ / R) * (δ / R) * u * s * (2 * s ^ 3 - s) * t +
        (δ / R) ^ 2 * u ^ 2 * (2 * s ^ 3 - s) ^ 2) := by
    rw [← ht2]; ring
  have hpot : ((-1 + a * s + δ / R * u * s * t) ^ 2 - 1) ^ 2 =
      let A := -1 + a * s; let B := δ / R * u * s
      (A ^ 2 - 1) ^ 2 + 4 * A * (A ^ 2 - 1) * B * t + (6 * A ^ 2 - 2) * B ^ 2 * (1 - s ^ 2) +
        4 * A * B ^ 3 * (t * (1 - s ^ 2)) + B ^ 4 * (1 - s ^ 2) ^ 2 := by
    rw [← ht4, ← ht3, ← ht2]; ring
  rw [hkin, hgrad, hpot]; field_simp [hR]; ring

/-- Exact field-theory spatial reduction `(6.14)`: integrating `phi4LagrangianDensity` of the
reparametrized ansatz `(6.13)` over `x ∈ ℝ` yields `sechOscillonDerrickLagrangian`. -/
theorem integral_phi4LagrangianDensity_sechOscillonDerrick {R : ℝ} (hR : 0 < R)
    {a δ : ℝ → ℝ} {t : ℝ} (ha : DifferentiableAt ℝ a t) (hδ : DifferentiableAt ℝ δ t) :
    (∫ x : ℝ, phi4LagrangianDensity (fun y s ↦ sechOscillonDerrickAnsatz R (a s) (δ s) y) x t) =
      sechOscillonDerrickLagrangian R (a t) (deriv a t) (δ t) (deriv δ t) := by
  let a₀ := a t; let a₁ := deriv a t; let d₀ := δ t; let d₁ := deriv δ t
  let c02 := -(4 * R ^ 4 * a₀ ^ 2 - R ^ 4 * a₁ ^ 2 + R ^ 2 * a₀ ^ 2 - 2 * R * a₀ * d₀ +
    d₀ ^ 2) / (2 * R ^ 4)
  let c03 := 2 * a₀ ^ 3; let c13 := 6 * a₀ ^ 2 * d₀ / R
  let c04 := -(R ^ 2 * a₀ ^ 2 - R * a₀ + d₀) * (R ^ 2 * a₀ ^ 2 + R * a₀ - d₀) / (2 * R ^ 4)
  let c12 := -(4 * R ^ 3 * a₀ * d₀ - R ^ 3 * a₁ * d₁ + R * a₀ * d₀ - d₀ ^ 2) / R ^ 4
  let c14 := -2 * d₀ * (R ^ 3 * a₀ ^ 3 - R * a₀ + d₀) / R ^ 4
  let c22 := -(4 * R ^ 2 * d₀ ^ 2 - R ^ 2 * d₁ ^ 2 + d₀ ^ 2) / (2 * R ^ 4)
  let c23 := 6 * a₀ * d₀ ^ 2 / R ^ 2; let c25 := -6 * a₀ * d₀ ^ 2 / R ^ 2
  let c24 := -(6 * R ^ 2 * a₀ ^ 2 * d₀ ^ 2 - 4 * R ^ 2 * d₀ ^ 2 + R ^ 2 * d₁ ^ 2 - 4 * d₀ ^ 2) /
    (2 * R ^ 4)
  let c26 := d₀ ^ 2 * (3 * R ^ 2 * a₀ ^ 2 - 2) / R ^ 4
  let c33 := 2 * d₀ ^ 3 / R ^ 3; let c34 := -2 * a₀ * d₀ ^ 3 / R ^ 3
  let c35 := -2 * d₀ ^ 3 / R ^ 3; let c36 := 2 * a₀ * d₀ ^ 3 / R ^ 3
  let c44 := -d₀ ^ 4 / (2 * R ^ 4); let c46 := d₀ ^ 4 / R ^ 4; let c48 := -d₀ ^ 4 / (2 * R ^ 4)
  let g0 : ℝ → ℝ := fun u ↦ c02 * sech u ^ 2 + c03 * sech u ^ 3 + c04 * sech u ^ 4
  let g1 : ℝ → ℝ := fun u ↦ c12 * (u * Real.tanh u * sech u ^ 2) +
    c13 * (u * Real.tanh u * sech u ^ 3) + c14 * (u * Real.tanh u * sech u ^ 4)
  let g2 : ℝ → ℝ := fun u ↦ c22 * (u ^ 2 * sech u ^ 2) + c23 * (u ^ 2 * sech u ^ 3) +
    c24 * (u ^ 2 * sech u ^ 4) + c25 * (u ^ 2 * sech u ^ 5) + c26 * (u ^ 2 * sech u ^ 6)
  let g3 : ℝ → ℝ := fun u ↦ c33 * (u ^ 3 * Real.tanh u * sech u ^ 3) +
    c34 * (u ^ 3 * Real.tanh u * sech u ^ 4) + c35 * (u ^ 3 * Real.tanh u * sech u ^ 5) +
    c36 * (u ^ 3 * Real.tanh u * sech u ^ 6)
  let g4 : ℝ → ℝ := fun u ↦
    c44 * (u ^ 4 * sech u ^ 4) + c46 * (u ^ 4 * sech u ^ 6) + c48 * (u ^ 4 * sech u ^ 8)
  have hpt : (fun x : ℝ ↦ phi4LagrangianDensity
      (fun y s ↦ sechOscillonDerrickAnsatz R (a s) (δ s) y) x t) =
      fun x : ℝ ↦ (g0 + g1 + g2 + g3 + g4) (x / R) := by
    ext x
    rw [phi4LagrangianDensity_apply,
      (hasDerivAt_sechOscillonDerrickAnsatz_time hR.ne' x ha hδ).deriv,
      (hasDerivAt_sechOscillonDerrickAnsatz_space hR.ne' (a t) (δ t) x).deriv,
      sechOscillonDerrickAnsatz_apply]
    have ht2 : Real.tanh (x / R) ^ 2 = 1 - sech (x / R) ^ 2 := by
      linarith [Real.tanh_sq_add_sech_sq (x / R)]
    have hxt : a₁ * sech (x / R) + d₁ / R ^ 2 * x * sech (x / R) * Real.tanh (x / R) =
        a₁ * sech (x / R) + d₁ / R * (x / R) * sech (x / R) * Real.tanh (x / R) := by
      field_simp [hR.ne']
    have hxa : -1 + a₀ * sech (x / R) + d₀ / R ^ 2 * x * sech (x / R) * Real.tanh (x / R) =
        -1 + a₀ * sech (x / R) + d₀ / R * (x / R) * sech (x / R) * Real.tanh (x / R) := by
      field_simp [hR.ne']
    dsimp only [a₀, a₁, d₀, d₁] at hxt hxa ⊢; rw [hxt, hxa]
    simpa [g0, g1, g2, g3, g4, c02, c03, c04, c12, c13, c14, c22, c23, c24, c25, c26,
      c33, c34, c35, c36, c44, c46, c48, a₀, a₁, d₀, d₁, mul_assoc] using
      derrick_density_poly hR.ne' a₀ a₁ d₀ d₁ (x / R) (sech (x / R)) (Real.tanh (x / R)) ht2
  have hi_s (m n : ℕ) (hn : 1 ≤ n) (c : ℝ) : Integrable (fun u : ℝ ↦ c * (u ^ m * sech u ^ n)) :=
    (integrable_pow_mul_sech_pow m hn).const_mul c
  have hi_t (m n : ℕ) (hn : 1 ≤ n) (c : ℝ) :
      Integrable (fun u : ℝ ↦ c * (u ^ m * Real.tanh u * sech u ^ n)) :=
    (integrable_pow_mul_tanh_mul_sech_pow m hn).const_mul c
  have hg0 : Integrable g0 := (((integrable_sech_pow (by decide : 1 ≤ 2)).const_mul c02).add
    ((integrable_sech_pow (by decide : 1 ≤ 3)).const_mul c03)).add
    ((integrable_sech_pow (by decide : 1 ≤ 4)).const_mul c04)
  have hg1 : Integrable g1 := (((hi_t 1 2 (by decide) c12).add (hi_t 1 3 (by decide) c13)).add
    (hi_t 1 4 (by decide) c14)).congr (Filter.Eventually.of_forall fun u ↦ by simp [g1])
  have hg2 : Integrable g2 := (((((hi_s 2 2 (by decide) c22).add (hi_s 2 3 (by decide) c23)).add
    (hi_s 2 4 (by decide) c24)).add (hi_s 2 5 (by decide) c25)).add (hi_s 2 6 (by decide) c26))
  have hg3 : Integrable g3 := (((hi_t 3 3 (by decide) c33).add (hi_t 3 4 (by decide) c34)).add
    (hi_t 3 5 (by decide) c35)).add (hi_t 3 6 (by decide) c36)
  have hg4 : Integrable g4 :=
    ((hi_s 4 4 (by decide) c44).add (hi_s 4 6 (by decide) c46)).add (hi_s 4 8 (by decide) c48)
  have hIg0 : ∫ u, g0 u = c02 * 2 + c03 * (Real.pi / 2) + c04 * (4 / 3) := by
    dsimp only [g0]
    rw [integral_add3_real ((integrable_sech_pow (by decide : 1 ≤ 2)).const_mul c02)
      ((integrable_sech_pow (by decide : 1 ≤ 3)).const_mul c03)
      ((integrable_sech_pow (by decide : 1 ≤ 4)).const_mul c04), integral_const_mul,
      integral_const_mul, integral_const_mul, integral_sq_sech_aux, integral_sech_cube_oscillon,
      integral_sech_pow_four_aux]
  have hIg1 : ∫ u, g1 u = c12 * 1 + c13 * (Real.pi / 6) + c14 * (1 / 3) := by
    have heq : g1 = fun u ↦ c12 * (u * Real.tanh u * sech u ^ 2) +
        c13 * (u * Real.tanh u * sech u ^ 3) + c14 * (u * Real.tanh u * sech u ^ 4) := rfl
    rw [heq, integral_add3_real (by simpa using hi_t 1 2 (by decide) c12)
        (by simpa using hi_t 1 3 (by decide) c13) (by simpa using hi_t 1 4 (by decide) c14),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_mul_tanh_mul_sech_sq,
      integral_mul_tanh_mul_sech_cube, integral_mul_tanh_mul_sech_pow_four]
  have hIg2 : ∫ u, g2 u = c22 * (Real.pi ^ 2 / 6) + c23 * (Real.pi ^ 3 / 8 - Real.pi) +
      c24 * (Real.pi ^ 2 / 9 - 2 / 3) + c25 * (3 * Real.pi ^ 3 / 32 - 5 * Real.pi / 6) +
      c26 * (4 * Real.pi ^ 2 / 45 - 2 / 3) := by
    dsimp only [g2]; rw [integral_add5_real (hi_s 2 2 (by decide) c22) (hi_s 2 3 (by decide) c23)
      (hi_s 2 4 (by decide) c24) (hi_s 2 5 (by decide) c25) (hi_s 2 6 (by decide) c26),
      integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
      integral_const_mul, integral_sq_mul_sech_sq, integral_sq_mul_sech_cube,
      integral_sq_mul_sech_pow_four, integral_sq_mul_sech_pow_five, integral_sq_mul_sech_pow_six]
  have hIg3 : ∫ u, g3 u = c33 * (Real.pi ^ 3 / 8 - Real.pi) + c34 * (Real.pi ^ 2 / 12 - 1 / 2) +
      c35 * (9 * Real.pi ^ 3 / 160 - Real.pi / 2) + c36 * (2 * Real.pi ^ 2 / 45 - 1 / 3) := by
    dsimp only [g3]; rw [integral_add4_real (hi_t 3 3 (by decide) c33) (hi_t 3 4 (by decide) c34)
      (hi_t 3 5 (by decide) c35) (hi_t 3 6 (by decide) c36), integral_const_mul,
      integral_const_mul, integral_const_mul, integral_const_mul,
      integral_pow_three_mul_tanh_mul_sech_cube, integral_pow_three_mul_tanh_mul_sech_pow_four,
      integral_pow_three_mul_tanh_mul_sech_pow_five, integral_pow_three_mul_tanh_mul_sech_pow_six]
  have hIg4 : ∫ u, g4 u = c44 * (7 * Real.pi ^ 4 / 180 - Real.pi ^ 2 / 3) +
      c46 * (7 * Real.pi ^ 4 / 225 - Real.pi ^ 2 / 3 + 2 / 5) +
      c48 * (2 * Real.pi ^ 4 / 75 - 14 * Real.pi ^ 2 / 45 + 8 / 15) := by
    dsimp only [g4]; rw [integral_add3_real (hi_s 4 4 (by decide) c44) (hi_s 4 6 (by decide) c46)
      (hi_s 4 8 (by decide) c48), integral_const_mul, integral_const_mul, integral_const_mul,
      integral_pow_four_mul_sech_pow_four, integral_pow_four_mul_sech_pow_six,
      integral_pow_four_mul_sech_pow_eight]
  rw [hpt]
  have hcomp : (∫ x : ℝ, (g0 + g1 + g2 + g3 + g4) (x / R)) =
      R * ∫ u : ℝ, g0 u + g1 u + g2 u + g3 u + g4 u := by
    simpa [smul_eq_mul, abs_of_pos hR] using
      MeasureTheory.Measure.integral_comp_div (g0 + g1 + g2 + g3 + g4) R
  rw [hcomp, integral_add5_real hg0 hg1 hg2 hg3 hg4, hIg0, hIg1, hIg2, hIg3, hIg4,
    sechOscillonDerrickLagrangian_apply, sechOscillonFreq_sq hR.ne']
  dsimp only [c02, c03, c04, c12, c13, c14, c22, c23, c24, c25, c26,
    c33, c34, c35, c36, c44, c46, c48, a₀, a₁, d₀, d₁]
  field_simp [hR.ne']; ring

/-- Counterexample refuting the literal printed `(6.14)` Lagrangian (missing the factor `R` on
`-ω_o^2 a^2`): at `R = 2, a = 1, aDot = 0, δ = 0, δDot = 0`, the spatial integral of `(6.13)`
differs from `sechOscillonDerrickLagrangianLiteral` by `49 / 12 ≠ 0`. -/
theorem integral_phi4LagrangianDensity_sechOscillonDerrick_ne_literal (t : ℝ) :
    (∫ x : ℝ, phi4LagrangianDensity
        (fun y _ ↦ sechOscillonDerrickAnsatz 2 1 0 y) x t) ≠
      sechOscillonDerrickLagrangianLiteral 2 1 0 0 0 := by
  have ha : DifferentiableAt ℝ (fun _ : ℝ ↦ (1 : ℝ)) t := differentiableAt_const _
  have hδ : DifferentiableAt ℝ (fun _ : ℝ ↦ (0 : ℝ)) t := differentiableAt_const _
  rw [integral_phi4LagrangianDensity_sechOscillonDerrick (by norm_num : (0 : ℝ) < 2) ha hδ,
    deriv_const, deriv_const, sechOscillonDerrickLagrangianLiteral_apply,
    sechOscillonFreq_sq (by norm_num : (2 : ℝ) ≠ 0)]
  norm_num

/-! ## Section 5: Variational Euler–Lagrange Equations `(6.15)–(6.16)` -/

/-- Amplitude Euler–Lagrange equation `(6.15)` of `(6.14)`: `a'' + 1/3 (1/R^2 + 12) a - ... = 0`. -/
noncomputable def sechOscillonDerrickEqA (R a aDdot δ δDdot : ℝ) : ℝ :=
  aDdot + 1 / 3 * (1 / R ^ 2 + 12) * a - 3 / 2 * Real.pi * a ^ 2 + 4 / 3 * a ^ 3 +
    1 / (2 * R) * δDdot + (12 * R ^ 2 - 1) / (6 * R ^ 3) * δ -
    Real.pi * (3 * Real.pi ^ 2 - 16) / (32 * R ^ 2) * δ ^ 2 +
    (7 * Real.pi ^ 2 - 30) / (180 * R ^ 3) * δ ^ 3 - Real.pi / R * a * δ +
    Real.pi ^ 2 / (15 * R ^ 2) * a * δ ^ 2 + 1 / R * a ^ 2 * δ

theorem sechOscillonDerrickEqA_def : sechOscillonDerrickEqA = fun R a aDdot δ δDdot ↦
    aDdot + 1 / 3 * (1 / R ^ 2 + 12) * a - 3 / 2 * Real.pi * a ^ 2 + 4 / 3 * a ^ 3 +
      1 / (2 * R) * δDdot + (12 * R ^ 2 - 1) / (6 * R ^ 3) * δ -
      Real.pi * (3 * Real.pi ^ 2 - 16) / (32 * R ^ 2) * δ ^ 2 +
      (7 * Real.pi ^ 2 - 30) / (180 * R ^ 3) * δ ^ 3 - Real.pi / R * a * δ +
      Real.pi ^ 2 / (15 * R ^ 2) * a * δ ^ 2 + 1 / R * a ^ 2 * δ := by rfl

@[simp] theorem sechOscillonDerrickEqA_apply (R a aDdot δ δDdot : ℝ) :
    sechOscillonDerrickEqA R a aDdot δ δDdot =
      aDdot + 1 / 3 * (1 / R ^ 2 + 12) * a - 3 / 2 * Real.pi * a ^ 2 + 4 / 3 * a ^ 3 +
        1 / (2 * R) * δDdot + (12 * R ^ 2 - 1) / (6 * R ^ 3) * δ -
        Real.pi * (3 * Real.pi ^ 2 - 16) / (32 * R ^ 2) * δ ^ 2 +
        (7 * Real.pi ^ 2 - 30) / (180 * R ^ 3) * δ ^ 3 - Real.pi / R * a * δ +
        Real.pi ^ 2 / (15 * R ^ 2) * a * δ ^ 2 + 1 / R * a ^ 2 * δ := by rfl

/-- Width-mode Euler–Lagrange equation `(6.16)` of `(6.14)`:
`δ'' + (π^2(20 R^2 + 7) + 240 R^2) / (5(π^2 + 12) R^2) δ - ... = 0`. -/
noncomputable def sechOscillonDerrickEqDelta (R a aDdot δ δDdot : ℝ) : ℝ :=
  δDdot +
    (Real.pi ^ 2 * (20 * R ^ 2 + 7) + 240 * R ^ 2) / (5 * (Real.pi ^ 2 + 12) * R ^ 2) * δ -
    27 * Real.pi * (11 * Real.pi ^ 2 - 80) / (40 * (Real.pi ^ 2 + 12) * R) * δ ^ 2 +
    (3 * Real.pi ^ 4 + 20 * Real.pi ^ 2 - 240) / (25 * (Real.pi ^ 2 + 12) * R ^ 2) * δ ^ 3 +
    18 * R / (Real.pi ^ 2 + 12) * aDdot + (72 * R ^ 2 - 6) / ((Real.pi ^ 2 + 12) * R) * a -
    18 * Real.pi * R / (Real.pi ^ 2 + 12) * a ^ 2 + 12 * R / (Real.pi ^ 2 + 12) * a ^ 3 -
    9 * Real.pi * (3 * Real.pi ^ 2 - 16) / (4 * (Real.pi ^ 2 + 12)) * a * δ +
    3 * (7 * Real.pi ^ 2 - 30) / (5 * (Real.pi ^ 2 + 12) * R) * a * δ ^ 2 +
    12 * Real.pi ^ 2 / (5 * Real.pi ^ 2 + 60) * a ^ 2 * δ

theorem sechOscillonDerrickEqDelta_def : sechOscillonDerrickEqDelta = fun R a aDdot δ δDdot ↦
    δDdot +
      (Real.pi ^ 2 * (20 * R ^ 2 + 7) + 240 * R ^ 2) / (5 * (Real.pi ^ 2 + 12) * R ^ 2) * δ -
      27 * Real.pi * (11 * Real.pi ^ 2 - 80) / (40 * (Real.pi ^ 2 + 12) * R) * δ ^ 2 +
      (3 * Real.pi ^ 4 + 20 * Real.pi ^ 2 - 240) / (25 * (Real.pi ^ 2 + 12) * R ^ 2) * δ ^ 3 +
      18 * R / (Real.pi ^ 2 + 12) * aDdot + (72 * R ^ 2 - 6) / ((Real.pi ^ 2 + 12) * R) * a -
      18 * Real.pi * R / (Real.pi ^ 2 + 12) * a ^ 2 + 12 * R / (Real.pi ^ 2 + 12) * a ^ 3 -
      9 * Real.pi * (3 * Real.pi ^ 2 - 16) / (4 * (Real.pi ^ 2 + 12)) * a * δ +
      3 * (7 * Real.pi ^ 2 - 30) / (5 * (Real.pi ^ 2 + 12) * R) * a * δ ^ 2 +
      12 * Real.pi ^ 2 / (5 * Real.pi ^ 2 + 60) * a ^ 2 * δ := by rfl

@[simp] theorem sechOscillonDerrickEqDelta_apply (R a aDdot δ δDdot : ℝ) :
    sechOscillonDerrickEqDelta R a aDdot δ δDdot =
      δDdot +
        (Real.pi ^ 2 * (20 * R ^ 2 + 7) + 240 * R ^ 2) / (5 * (Real.pi ^ 2 + 12) * R ^ 2) * δ -
        27 * Real.pi * (11 * Real.pi ^ 2 - 80) / (40 * (Real.pi ^ 2 + 12) * R) * δ ^ 2 +
        (3 * Real.pi ^ 4 + 20 * Real.pi ^ 2 - 240) / (25 * (Real.pi ^ 2 + 12) * R ^ 2) * δ ^ 3 +
        18 * R / (Real.pi ^ 2 + 12) * aDdot + (72 * R ^ 2 - 6) / ((Real.pi ^ 2 + 12) * R) * a -
        18 * Real.pi * R / (Real.pi ^ 2 + 12) * a ^ 2 + 12 * R / (Real.pi ^ 2 + 12) * a ^ 3 -
        9 * Real.pi * (3 * Real.pi ^ 2 - 16) / (4 * (Real.pi ^ 2 + 12)) * a * δ +
        3 * (7 * Real.pi ^ 2 - 30) / (5 * (Real.pi ^ 2 + 12) * R) * a * δ ^ 2 +
        12 * Real.pi ^ 2 / (5 * Real.pi ^ 2 + 60) * a ^ 2 * δ := by rfl

/-- Amplitude Euler–Lagrange variation of `(6.14)` equals `2 R` times `(6.15)`. -/
theorem eulerLagrange1D_sechOscillonDerrick_a {R : ℝ} (hR : R ≠ 0) {a δ : ℝ → ℝ} {t : ℝ}
    (ha : ContDiffAt ℝ 2 a t) (hδ : ContDiffAt ℝ 2 δ t) :
    TauCeti.eulerLagrange1D
        (fun (v, q, s) ↦ sechOscillonDerrickLagrangian R q v (δ s) (deriv δ s)) a t =
      2 * R * sechOscillonDerrickEqA R (a t) (deriv (deriv a) t) (δ t) (deriv (deriv δ) t) := by
  let L : ℝ × ℝ × ℝ → ℝ := fun (v, q, s) ↦
    sechOscillonDerrickLagrangian R q v (δ s) (deriv δ s)
  have hm_fun : TauCeti.lagrangianMomentum L a = fun s ↦ 2 * R * deriv a s + deriv δ s := by
    ext s; rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
    have hd : HasDerivAt (fun w : ℝ ↦ L (w, a s, s))
        (2 * R * deriv a s + deriv δ s) (deriv a s) := by
      rw [show (fun w : ℝ ↦ L (w, a s, s)) = fun w : ℝ ↦
          R * w ^ 2 + w * deriv δ s + sechOscillonDerrickLagrangian R (a s) 0 (δ s) (deriv δ s)
        from funext fun w ↦ by simp only [L, sechOscillonDerrickLagrangian_apply]; ring]
      exact ((((hasDerivAt_pow 2 (deriv a s)).const_mul R).add
        ((hasDerivAt_id (deriv a s)).mul_const (deriv δ s))).add_const _).congr_deriv (by ring)
    exact hd.deriv
  have hm_d : HasDerivAt (TauCeti.lagrangianMomentum L a)
      (2 * R * deriv (deriv a) t + deriv (deriv δ) t) t := by
    rw [hm_fun]; exact ((differentiableAt_deriv_of_contDiffAt ha).hasDerivAt.const_mul (2 * R)).add
      (differentiableAt_deriv_of_contDiffAt hδ).hasDerivAt
  have hpos : HasDerivAt (fun q : ℝ ↦ L (deriv a t, q, t))
      (-2 * R * sechOscillonFreq R ^ 2 * a t + 3 * Real.pi * R * a t ^ 2 -
        8 / 3 * R * a t ^ 3 + (1 / (3 * R ^ 2) - 4) * δ t +
        (Real.pi / R) * (3 * Real.pi ^ 2 / 16 - 1) * δ t ^ 2 -
        (1 / R ^ 2) * (7 * Real.pi ^ 2 / 90 - 1 / 3) * δ t ^ 3 + 2 * Real.pi * δ t * a t -
        2 * δ t * a t ^ 2 - 2 * (Real.pi ^ 2 / (15 * R)) * δ t ^ 2 * a t) (a t) := by
    rw [show (fun q : ℝ ↦ L (deriv a t, q, t)) = fun q : ℝ ↦
        sechOscillonDerrickLagrangian R 0 (deriv a t) (δ t) (deriv δ t) +
          (-R * sechOscillonFreq R ^ 2 + Real.pi * δ t - Real.pi ^ 2 / (15 * R) * δ t ^ 2) *
            q ^ 2 + (Real.pi * R - 2 / 3 * δ t) * q ^ 3 - (2 / 3 * R) * q ^ 4 +
          ((1 / (3 * R ^ 2) - 4) * δ t + (Real.pi / R) * (3 * Real.pi ^ 2 / 16 - 1) * δ t ^ 2 -
            (1 / R ^ 2) * (7 * Real.pi ^ 2 / 90 - 1 / 3) * δ t ^ 3) * q
      from funext fun q ↦ by simp only [L, sechOscillonDerrickLagrangian_apply]; ring]
    refine (((((hasDerivAt_const (a t) _).add ((hasDerivAt_pow 2 (a t)).const_mul _)).add
      ((hasDerivAt_pow 3 (a t)).const_mul _)).sub ((hasDerivAt_pow 4 (a t)).const_mul _)).add
      ((hasDerivAt_id (a t)).const_mul _)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  rw [TauCeti.eulerLagrange1D_def, TauCeti.lagrangianPosDeriv_def, hm_d.deriv, hpos.deriv,
    sechOscillonDerrickEqA_apply, sechOscillonFreq_sq hR]
  field_simp [hR]; ring

theorem eulerLagrange1D_sechOscillonDerrick_a_eq_zero_iff {R : ℝ} (hR : R ≠ 0)
    {a δ : ℝ → ℝ} {t : ℝ} (ha : ContDiffAt ℝ 2 a t) (hδ : ContDiffAt ℝ 2 δ t) :
    TauCeti.eulerLagrange1D
        (fun (v, q, s) ↦ sechOscillonDerrickLagrangian R q v (δ s) (deriv δ s)) a t = 0 ↔
      sechOscillonDerrickEqA R (a t) (deriv (deriv a) t) (δ t) (deriv (deriv δ) t) = 0 := by
  rw [eulerLagrange1D_sechOscillonDerrick_a hR ha hδ, mul_eq_zero]
  exact ⟨fun h ↦ h.resolve_left (mul_ne_zero two_ne_zero hR), fun h ↦ Or.inr h⟩

/-- Width-mode Euler–Lagrange variation of `(6.14)` equals `(π^2 + 12) / (18 R)` times `(6.16)`. -/
theorem eulerLagrange1D_sechOscillonDerrick_delta {R : ℝ} (hR : R ≠ 0) {a δ : ℝ → ℝ} {t : ℝ}
    (ha : ContDiffAt ℝ 2 a t) (hδ : ContDiffAt ℝ 2 δ t) :
    TauCeti.eulerLagrange1D
        (fun (v, q, s) ↦ sechOscillonDerrickLagrangian R (a s) (deriv a s) q v) δ t =
      (Real.pi ^ 2 + 12) / (18 * R) *
        sechOscillonDerrickEqDelta R (a t) (deriv (deriv a) t) (δ t) (deriv (deriv δ) t) := by
  let L : ℝ × ℝ × ℝ → ℝ := fun (v, q, s) ↦ sechOscillonDerrickLagrangian R (a s) (deriv a s) q v
  have hm_fun : TauCeti.lagrangianMomentum L δ =
      fun s ↦ 2 * ((1 / R) * (Real.pi ^ 2 / 36 + 1 / 3)) * deriv δ s + deriv a s := by
    ext s; rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
    have hd : HasDerivAt (fun w : ℝ ↦ L (w, δ s, s))
        (2 * ((1 / R) * (Real.pi ^ 2 / 36 + 1 / 3)) * deriv δ s + deriv a s) (deriv δ s) := by
      rw [show (fun w : ℝ ↦ L (w, δ s, s)) = fun w : ℝ ↦
          (1 / R) * (Real.pi ^ 2 / 36 + 1 / 3) * w ^ 2 + deriv a s * w +
            sechOscillonDerrickLagrangian R (a s) (deriv a s) (δ s) 0
        from funext fun w ↦ by simp only [L, sechOscillonDerrickLagrangian_apply]; ring]
      exact ((((hasDerivAt_pow 2 (deriv δ s)).const_mul _).add
        ((hasDerivAt_id (deriv δ s)).const_mul _)).add_const _).congr_deriv (by ring)
    exact hd.deriv
  have hm_d : HasDerivAt (TauCeti.lagrangianMomentum L δ)
      (2 * ((1 / R) * (Real.pi ^ 2 / 36 + 1 / 3)) * deriv (deriv δ) t + deriv (deriv a) t) t := by
    rw [hm_fun]; exact ((differentiableAt_deriv_of_contDiffAt hδ).hasDerivAt.const_mul _).add
      (differentiableAt_deriv_of_contDiffAt ha).hasDerivAt
  have hpos : HasDerivAt (fun q : ℝ ↦ L (deriv δ t, q, t))
      (-2 * ((1 / R) * (Real.pi ^ 2 * (1 / 9 + 7 / (180 * R ^ 2)) + 4 / 3)) * δ t +
        3 * ((Real.pi / R ^ 2) * (11 * Real.pi ^ 2 / 80 - 1)) * δ t ^ 2 -
        4 * ((1 / R ^ 3) * (Real.pi ^ 4 / 600 + Real.pi ^ 2 / 90 - 2 / 15)) * δ t ^ 3 +
        (1 / (3 * R ^ 2) - 4) * a t + 2 * ((Real.pi / R) * (3 * Real.pi ^ 2 / 16 - 1)) *
          a t * δ t - 3 * ((1 / R ^ 2) * (7 * Real.pi ^ 2 / 90 - 1 / 3)) * a t * δ t ^ 2 +
        Real.pi * a t ^ 2 - 2 / 3 * a t ^ 3 - 2 * (Real.pi ^ 2 / (15 * R)) * a t ^ 2 * δ t)
      (δ t) := by
    rw [show (fun q : ℝ ↦ L (deriv δ t, q, t)) = fun q : ℝ ↦
        sechOscillonDerrickLagrangian R (a t) (deriv a t) 0 (deriv δ t) +
          ((1 / (3 * R ^ 2) - 4) * a t + Real.pi * a t ^ 2 - 2 / 3 * a t ^ 3) * q +
          (-(1 / R) * (Real.pi ^ 2 * (1 / 9 + 7 / (180 * R ^ 2)) + 4 / 3) +
            (Real.pi / R) * (3 * Real.pi ^ 2 / 16 - 1) * a t -
            (Real.pi ^ 2 / (15 * R)) * a t ^ 2) * q ^ 2 +
          ((Real.pi / R ^ 2) * (11 * Real.pi ^ 2 / 80 - 1) -
            (1 / R ^ 2) * (7 * Real.pi ^ 2 / 90 - 1 / 3) * a t) * q ^ 3 -
          ((1 / R ^ 3) * (Real.pi ^ 4 / 600 + Real.pi ^ 2 / 90 - 2 / 15)) * q ^ 4
      from funext fun q ↦ by simp only [L, sechOscillonDerrickLagrangian_apply]; ring]
    refine (((((hasDerivAt_const (δ t) _).add ((hasDerivAt_id (δ t)).const_mul _)).add
      ((hasDerivAt_pow 2 (δ t)).const_mul _)).add ((hasDerivAt_pow 3 (δ t)).const_mul _)).sub
      ((hasDerivAt_pow 4 (δ t)).const_mul _)).congr_deriv ?_
    simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
  rw [TauCeti.eulerLagrange1D_def, TauCeti.lagrangianPosDeriv_def, hm_d.deriv, hpos.deriv,
    sechOscillonDerrickEqDelta_apply]
  have hpi12 : Real.pi ^ 2 + 12 ≠ 0 := by positivity
  have h5pi : 5 * Real.pi ^ 2 + 60 ≠ 0 := by positivity
  field_simp [hR, hpi12, h5pi]; ring

theorem eulerLagrange1D_sechOscillonDerrick_delta_eq_zero_iff {R : ℝ} (hR : R ≠ 0)
    {a δ : ℝ → ℝ} {t : ℝ} (ha : ContDiffAt ℝ 2 a t) (hδ : ContDiffAt ℝ 2 δ t) :
    TauCeti.eulerLagrange1D
        (fun (v, q, s) ↦ sechOscillonDerrickLagrangian R (a s) (deriv a s) q v) δ t = 0 ↔
      sechOscillonDerrickEqDelta R (a t) (deriv (deriv a) t) (δ t) (deriv (deriv δ) t) = 0 := by
  rw [eulerLagrange1D_sechOscillonDerrick_delta hR ha hδ, mul_eq_zero]
  have hcoeff : (Real.pi ^ 2 + 12) / (18 * R) ≠ 0 :=
    div_ne_zero (by positivity) (mul_ne_zero (by norm_num) hR)
  exact ⟨fun h ↦ h.resolve_left hcoeff, fun h ↦ Or.inr h⟩

end Papers.arxiv_2305_00497
