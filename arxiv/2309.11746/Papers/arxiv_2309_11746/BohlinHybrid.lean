module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kiyoshi Sogo, "Discrete Spinning Tops -- Difference equations for Euler, Lagrange, and Kowalevski
tops", arXiv:2309.11746, https://arxiv.org/abs/2309.11746 (DOI: 10.7566/JPSJ.92.114002). Original
paper copyright (c) 2023 Kiyoshi Sogo, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Papers.arxiv_2309_11746.KowalevskiGeometry

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Bohlin's Method, Hybrid Scheme, and Time-Reversal Analysis for the Kowalevski Top

This module formalizes Section 3.2.2 part (2) and Section 3.2.3 of Kiyoshi Sogo,
*Discrete Spinning Tops -- Difference equations for Euler, Lagrange, and Kowalevski tops*
(`dKgeneric.tex`).

We formalize:
1. **Bohlin's method** (Section 3.2.2(2), eqs. (3.15)–(3.20)):
   - The trapezoidal phase-rotation relation `ξ^{n+1} = exp(-i χ) ξ^n` with
     `χ = (h / 2) (ω₃^{n+1} + ω₃^n)` (eqs. (3.15)–(3.17)).
   - Exact conservation of Kowalevski's fourth integral `|ξ^{n+1}|² = |ξ^n|²` (eq. (3.8))
     for every solution of Bohlin's quadratic equation `w² = z` (independent of sign branch).
   - Exact time-reversal symmetry of Bohlin's relation (replacing `h` by `-h` and swapping
     `n ↔ n + 1`).
   - Explicit complex square root `complexSqrt z` satisfying `(complexSqrt z)² = z` via polar
     form `r = √‖z‖`, `φ = arg(z) / 2` (eq. (3.18)), together with the predictor step
     `ω_pred = ω - (i h / 2) (ω₃ ω - c₀ γ₃)` (eq. (3.19)) and sign-branch selection.
   - Complete three-step algorithm (eqs. (3.20) with `ω₃^{n+1} = ω₃^n - (h/2) c₀ (γ₂^{n+1} + γ₂^n)`
     and Methods (A), (B), or (C)), proving exact preservation of both `γ² = 1` and `|ξ|² = k²`,
     and verifying Yoshida's initial condition (Section 3.2.1, eq. (3.7)) gives `γ² = 1` and
     `k² = (4 - √(1 - 0.001²))² ≈ 9.000003` (bounded strictly between `9.000002` and `9.000004`).
2. **Hybrid scheme** (Section 3.2.3, eq. (3.21)):
   - Both the coupled implicit symmetric formulation (which satisfies all three properties:
     `γ² = const.`, `|ξ|² = const.`, and exact time-reversal symmetry) and the explicit
     three-stage predictor–corrector hybrid algorithm of Section 3.2.3:
     (1) compute `(ω_HK, γ_HK)` via HK,
     (2) compute `γ'` via the modified BS step `γ' - γ = (h/4)(γ' + γ) × (ω_HK + ω)`,
     (3) compute `(ω₁', ω₂')` via Bohlin's method.
   - Complete proof that the explicit three-stage hybrid algorithm preserves both `γ² = 1` and
     `|ξ|² = const.` exactly.
   - Formal counterexample (Erratum 3 in `README.md#formalization-notes`) demonstrating that,
     contrary to the claim on line 533 of `dKgeneric.tex`, the explicit three-stage hybrid
     algorithm does **not** satisfy exact time-reversal symmetry (for both interpretations of
     `ω₃^{n+1}`, whether taken from HK step (1) or updated via the trapezoidal `ω₃` step, and
     regardless of which Bohlin square-root sign branch is selected), because step (2) uses the
     HK velocity `ω_HK` rather than the post-Bohlin velocity `ω'`, so `ω' ≠ ω_HK` breaks
     reversibility of the backward HK predictor step. By contrast, the coupled symmetric
     formulation (where step (2) uses the final `ω^{n+1}`) satisfies exact time-reversal symmetry
     together with exact conservation of `γ²` and `|ξ|²`.

## Main declarations

- `RigidBody.IsBohlinStep`, `RigidBody.IsBohlinStep.normSq_xi_eq`,
  `RigidBody.isBohlinStep_timeReversal`, `RigidBody.complexSqrt`, `RigidBody.complexSqrt_sq`,
  `RigidBody.bohlinRhs`, `RigidBody.bohlinDirectPredictor`, `RigidBody.bohlinSelectRoot`,
  `RigidBody.bohlinSelectRoot_sq`, `RigidBody.IsOmega3TrapezoidalStep`,
  `RigidBody.isOmega3TrapezoidalStep_timeReversal`.
- Three-step Bohlin schemes: `RigidBody.IsThreeStepBohlinA`,
  `RigidBody.IsThreeStepBohlinA.conserves_gamma_sq_and_kowalevski`,
  `RigidBody.IsThreeStepBohlinB`,
  `RigidBody.IsThreeStepBohlinB.conserves_gamma_sq_and_kowalevski`,
  `RigidBody.IsThreeStepBohlinC`,
  `RigidBody.IsThreeStepBohlinC.conserves_gamma_sq_and_kowalevski`,
  `RigidBody.threeStepBohlinAStep`, `RigidBody.threeStepBohlinAStep_spec`,
  `RigidBody.threeStepBohlinBStep`, `RigidBody.threeStepBohlinBStep_spec`,
  `RigidBody.threeStepBohlinCStep`, `RigidBody.threeStepBohlinCStep_spec`.
- Yoshida initial condition: `RigidBody.yoshidaInitOmega`, `RigidBody.yoshidaInitGamma`,
  `RigidBody.yoshidaInitGamma_dot_self`, `RigidBody.yoshidaInit_kowalevskiIntegral_bounds`.
- Hybrid scheme & Erratum 3:
  `RigidBody.IsModifiedBSGammaStep`, `RigidBody.isModifiedBSGammaStep_timeReversal`,
  `RigidBody.IsModifiedBSGammaStep.gamma_sq_eq`,
  `RigidBody.IsExplicitHybridStep`,
  `RigidBody.IsExplicitHybridStep.conserves_gamma_sq_and_kowalevski`,
  `RigidBody.exists_explicitHybridStep_not_timeReversal`,
  `RigidBody.IsSymmetricCoupledBohlinStep`,
  `RigidBody.isSymmetricCoupledBohlinStep_timeReversal`,
  `RigidBody.IsSymmetricCoupledBohlinStep.conserves_gamma_sq_and_kowalevski`,
  `RigidBody.isSymmetricCoupledBohlinStep_steady`,
  `RigidBody.exists_isSymmetricCoupledBohlinStep_nonsteady`.

## Source correspondence

From `dKgeneric.tex` (Sections 3.2.1, 3.2.2(2), and 3.2.3,
lines 346–382 and 427–543):
- Yoshida initial condition (eq. (3.7), lines 351–362): `yoshidaInitOmega`, `yoshidaInitGamma`,
  `yoshidaInitGamma_dot_self`, `yoshidaInit_kowalevskiIntegral_bounds`.
- Bohlin's method (eqs. (3.15)–(3.17), lines 428–453): `IsBohlinStep`,
  `IsBohlinStep.normSq_xi_eq`, `isBohlinStep_timeReversal`.
- Polar square root and direct predictor `\label{direct}` (eqs. (3.18)–(3.19), lines 454–471):
  `complexSqrt`, `complexSqrt_sq`, `bohlinDirectPredictor`, `bohlinSelectRoot`.
- Three-step algorithm (lines 473–482): `IsOmega3TrapezoidalStep`, `IsThreeStepBohlinA`,
  `IsThreeStepBohlinB`, `IsThreeStepBohlinC`, `threeStepBohlinAStep`,
  `threeStepBohlinAStep_spec`, `threeStepBohlinBStep`, `threeStepBohlinBStep_spec`,
  `threeStepBohlinCStep`, `threeStepBohlinCStep_spec`.
- Hybrid scheme (eq. (3.21), lines 517–535): `IsModifiedBSGammaStep`, `IsExplicitHybridStep`,
  `IsExplicitHybridStep.conserves_gamma_sq_and_kowalevski`,
  `exists_explicitHybridStep_not_timeReversal`, `IsSymmetricCoupledBohlinStep`,
  `exists_isSymmetricCoupledBohlinStep_nonsteady`.

## Formalization notes

Two discrepancies in Section 3.2.3 (lines 532–533):
1. Minor typo on line 532: `|\omega - c_0 \gamma|^2` omits the square on `\omega` (corrected
   immediately on line 534 as `|\omega^2 - c_0 \gamma|^2`).
2. Mathematical discrepancy on line 533: the explicit three-stage hybrid algorithm (eq. (3.21))
   preserves `γ² = 1` and `|ω² - c₀ γ|² = const.` exactly, but does **not** have exact
   time-reversal symmetry. See `exists_explicitHybridStep_not_timeReversal` and the repaired
   coupled time-reversible system `IsSymmetricCoupledBohlinStep` (documented in
   `README.md#formalization-notes`).
-/

@[expose] public section

open Matrix Complex

namespace Papers.arxiv_2309_11746.RigidBody

/-! ### 1. Bohlin's Method for Exact Conservation of `|ξ|² = k²` (Section 3.2.2(2)) -/

/-- Bohlin's trapezoidal phase-rotation relation (Sogo, eqs. (3.15)–(3.17)):
`ξ' = exp(-i χ) ξ`, where `χ = (h / 2)(ω₃' + ω₃)` and `ξ = (ω₁ + i ω₂)² - c₀ (γ₁ + i γ₂)`. -/
def IsBohlinStep (c₀ h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) : Prop :=
  let χ : ℝ := (h / 2) * (ω' 2 + ω 2)
  kowalevskiXi c₀ ω' γ' = Complex.exp (-Complex.I * (χ : ℂ)) * kowalevskiXi c₀ ω γ

theorem isBohlinStep_def (c₀ h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) :
    IsBohlinStep c₀ h ω γ ω' γ' ↔
      kowalevskiXi c₀ ω' γ' =
        Complex.exp (-Complex.I * (((h / 2) * (ω' 2 + ω 2) : ℝ) : ℂ)) *
          kowalevskiXi c₀ ω γ := Iff.rfl

/-- Right-hand side of Bohlin's quadratic equation (Sogo, eq. (3.17)):
`z = exp(-i χ) [(ω₁ + i ω₂)² - c₀ (γ₁ + i γ₂)] + c₀ (γ₁' + i γ₂')`. -/
noncomputable def bohlinRhs (c₀ h : ℝ) (ω γ : Fin 3 → ℝ) (ω₃' : ℝ) (γ' : Fin 3 → ℝ) : ℂ :=
  let χ : ℝ := (h / 2) * (ω₃' + ω 2)
  Complex.exp (-Complex.I * (χ : ℂ)) * kowalevskiXi c₀ ω γ +
    (c₀ : ℂ) * kowalevskiComplexGamma γ'

theorem bohlinRhs_def (c₀ h : ℝ) (ω γ : Fin 3 → ℝ) (ω₃' : ℝ) (γ' : Fin 3 → ℝ) :
    bohlinRhs c₀ h ω γ ω₃' γ' =
      Complex.exp (-Complex.I * (((h / 2) * (ω₃' + ω 2) : ℝ) : ℂ)) * kowalevskiXi c₀ ω γ +
        (c₀ : ℂ) * kowalevskiComplexGamma γ' := rfl

/-- Equivalence of `IsBohlinStep` with the explicit quadratic equation
`(ω₁' + i ω₂')² = bohlinRhs c₀ h ω γ (ω' 2) γ'` (Sogo, eq. (3.17)). -/
theorem isBohlinStep_iff_sq_eq (c₀ h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) :
    IsBohlinStep c₀ h ω γ ω' γ' ↔
      kowalevskiComplexOmega ω' ^ 2 = bohlinRhs c₀ h ω γ (ω' 2) γ' := by
  simp only [IsBohlinStep, bohlinRhs, kowalevskiXi_def]
  constructor <;> intro heq <;> linear_combination heq

/-- Helper: `‖exp(-i χ)‖² = 1` for every real phase `χ`. -/
theorem normSq_exp_neg_I_mul_ofReal (χ : ℝ) :
    Complex.normSq (Complex.exp (-Complex.I * (χ : ℂ))) = 1 := by
  have h : -Complex.I * (χ : ℂ) = ((-χ : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow]

/-- Exact conservation of Kowalevski's fourth integral `|ξ'|² = |ξ|²` (Sogo, eq. (3.8) &
Section 3.2.2(2)) under Bohlin's step. -/
theorem IsBohlinStep.normSq_xi_eq {c₀ h : ℝ} {ω γ ω' γ' : Fin 3 → ℝ}
    (hb : IsBohlinStep c₀ h ω γ ω' γ') :
    Complex.normSq (kowalevskiXi c₀ ω' γ') = Complex.normSq (kowalevskiXi c₀ ω γ) := by
  rw [hb, map_mul, normSq_exp_neg_I_mul_ofReal, one_mul]

/-- Exact conservation of the real Kowalevski integral `kowalevskiIntegral` under Bohlin's step. -/
theorem IsBohlinStep.kowalevskiIntegral_eq {c₀ h : ℝ} {ω γ ω' γ' : Fin 3 → ℝ}
    (hb : IsBohlinStep c₀ h ω γ ω' γ') :
    kowalevskiIntegral c₀ ω' γ' = kowalevskiIntegral c₀ ω γ := by
  rw [← normSq_kowalevskiXi, ← normSq_kowalevskiXi]
  exact hb.normSq_xi_eq

/-- Exact time-reversal symmetry of Bohlin's method (Sogo, Section 3.2.2(2), line 452):
replacing `h` by `-h` is equivalent to exchanging `(ω, γ) ↔ (ω', γ')`. -/
theorem isBohlinStep_timeReversal (c₀ h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) :
    IsBohlinStep c₀ (-h) ω' γ' ω γ ↔ IsBohlinStep c₀ h ω γ ω' γ' := by
  simp only [IsBohlinStep]
  have hneg : -Complex.I * (((-h / 2) * (ω 2 + ω' 2) : ℝ) : ℂ) =
      -(-Complex.I * (((h / 2) * (ω' 2 + ω 2) : ℝ) : ℂ)) := by
    push_cast; ring
  rw [hneg, Complex.exp_neg]
  have hne : Complex.exp (-Complex.I * (((h / 2) * (ω' 2 + ω 2) : ℝ) : ℂ)) ≠ 0 :=
    Complex.exp_ne_zero _
  constructor
  · intro heq
    calc
      kowalevskiXi c₀ ω' γ'
          = Complex.exp (-Complex.I * (((h / 2) * (ω' 2 + ω 2) : ℝ) : ℂ)) *
              ((Complex.exp (-Complex.I * (((h / 2) * (ω' 2 + ω 2) : ℝ) : ℂ)))⁻¹ *
                kowalevskiXi c₀ ω' γ') := by
              rw [← mul_assoc, mul_inv_cancel₀ hne, one_mul]
      _ = Complex.exp (-Complex.I * (((h / 2) * (ω' 2 + ω 2) : ℝ) : ℂ)) *
            kowalevskiXi c₀ ω γ := by rw [← heq]
  · intro heq
    rw [heq, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- Principal complex square root in polar form `√‖z‖ · exp(i arg(z) / 2)` (Sogo, eq. (3.18)). -/
noncomputable def complexSqrt (z : ℂ) : ℂ :=
  (Real.sqrt ‖z‖ : ℂ) * Complex.exp ((z.arg / 2 : ℝ) * Complex.I)

theorem complexSqrt_def (z : ℂ) :
    complexSqrt z = (Real.sqrt ‖z‖ : ℂ) * Complex.exp ((z.arg / 2 : ℝ) * Complex.I) := rfl

/-- Exact square property `(complexSqrt z)² = z` for every `z : ℂ` (Sogo, eq. (3.18)). -/
theorem complexSqrt_sq (z : ℂ) : complexSqrt z ^ 2 = z := by
  rw [complexSqrt, mul_pow, sq (Complex.exp _), ← Complex.exp_add]
  have harg : ((z.arg / 2 : ℝ) : ℂ) * Complex.I + ((z.arg / 2 : ℝ) : ℂ) * Complex.I =
      (z.arg : ℂ) * Complex.I := by
    push_cast; ring
  have hsq : ((Real.sqrt ‖z‖ : ℂ)) ^ 2 = (‖z‖ : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (norm_nonneg z)]
  rw [harg, hsq]
  exact Complex.norm_mul_exp_arg_mul_I z

/-- Both roots `± complexSqrt z` solve `w² = z`, and they are the only solutions (Sogo, line 454).
-/
theorem sq_eq_iff_eq_complexSqrt_or_neg (w z : ℂ) :
    w ^ 2 = z ↔ w = complexSqrt z ∨ w = -complexSqrt z := by
  nth_rw 1 [← complexSqrt_sq z]
  exact sq_eq_sq_iff_eq_or_eq_neg (a := w) (b := complexSqrt z)

/-- Direct Euler predictor for `ω^{n+1}` used to select the square-root branch in Bohlin's method
(Sogo, eq. (3.19), `\label{direct}`):
`ω_pred = ω - (i h / 2)(ω₃ ω - c₀ γ₃)`. -/
noncomputable def bohlinDirectPredictor (c₀ h : ℝ) (ω γ : Fin 3 → ℝ) : ℂ :=
  kowalevskiComplexOmega ω -
    (Complex.I * (h / 2 : ℝ)) * ((ω 2 : ℂ) * kowalevskiComplexOmega ω - (c₀ : ℂ) * (γ 2 : ℂ))

theorem bohlinDirectPredictor_def (c₀ h : ℝ) (ω γ : Fin 3 → ℝ) :
    bohlinDirectPredictor c₀ h ω γ =
      kowalevskiComplexOmega ω -
        (Complex.I * (h / 2 : ℝ)) *
          ((ω 2 : ℂ) * kowalevskiComplexOmega ω - (c₀ : ℂ) * (γ 2 : ℂ)) := rfl

/-- Branch selection of `± complexSqrt z` matching the sign of `Complex.arg` against a reference
complex number `ref` (Sogo, Section 3.2.2(2), lines 467–471): returns `+complexSqrt z` if
`0 ≤ (complexSqrt z).arg * ref.arg`, and `-complexSqrt z` otherwise. -/
noncomputable def bohlinSelectRoot (z ref : ℂ) : ℂ :=
  if 0 ≤ (complexSqrt z).arg * ref.arg then complexSqrt z else -complexSqrt z

theorem bohlinSelectRoot_def (z ref : ℂ) :
    bohlinSelectRoot z ref =
      if 0 ≤ (complexSqrt z).arg * ref.arg then complexSqrt z else -complexSqrt z := rfl

/-- Regardless of branch selection, `(bohlinSelectRoot z ref)² = z`. -/
theorem bohlinSelectRoot_sq (z ref : ℂ) : bohlinSelectRoot z ref ^ 2 = z := by
  rw [bohlinSelectRoot_def]
  split_ifs <;> simp [complexSqrt_sq]

/-- Trapezoidal update for `ω₃` in Step (2) of the three-step Kowalevski algorithm
(Sogo, Section 3.2.2(2), line 478):
`ω₃' = ω₃ - (h / 2) c₀ (γ₂' + γ₂)`. -/
def IsOmega3TrapezoidalStep (c₀ h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) : Prop :=
  ω' 2 = ω 2 - (h / 2) * c₀ * (γ' 1 + γ 1)

theorem isOmega3TrapezoidalStep_def (c₀ h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) :
    IsOmega3TrapezoidalStep c₀ h ω γ ω' γ' ↔
      ω' 2 = ω 2 - (h / 2) * c₀ * (γ' 1 + γ 1) := Iff.rfl

/-- Exact time-reversal symmetry of the trapezoidal `ω₃` step. -/
theorem isOmega3TrapezoidalStep_timeReversal (c₀ h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) :
    IsOmega3TrapezoidalStep c₀ (-h) ω' γ' ω γ ↔ IsOmega3TrapezoidalStep c₀ h ω γ ω' γ' := by
  simp only [IsOmega3TrapezoidalStep]
  constructor <;> intro heq <;> linarith

/-- Complete three-step Bohlin algorithm with Method (A) for `γ` (Sogo, Section 3.2.2(2),
lines 473–482). -/
def IsThreeStepBohlinA (c₀ h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) : Prop :=
  IsGammaMethodAStep h ω γ γ' ∧
  IsOmega3TrapezoidalStep c₀ h ω γ ω' γ' ∧
  IsBohlinStep c₀ h ω γ ω' γ'

theorem isThreeStepBohlinA_def (c₀ h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) :
    IsThreeStepBohlinA c₀ h ω γ ω' γ' ↔
      IsGammaMethodAStep h ω γ γ' ∧
      IsOmega3TrapezoidalStep c₀ h ω γ ω' γ' ∧
      IsBohlinStep c₀ h ω γ ω' γ' := Iff.rfl

/-- Exact conservation of both `γ²` and `|ξ|²` under the three-step Bohlin + Method (A) scheme. -/
theorem IsThreeStepBohlinA.conserves_gamma_sq_and_kowalevski {c₀ h : ℝ} {ω γ ω' γ' : Fin 3 → ℝ}
    (hstep : IsThreeStepBohlinA c₀ h ω γ ω' γ') :
    γ' ⬝ᵥ γ' = γ ⬝ᵥ γ ∧
    Complex.normSq (kowalevskiXi c₀ ω' γ') = Complex.normSq (kowalevskiXi c₀ ω γ) :=
  ⟨hstep.1.gamma_sq_eq, hstep.2.2.normSq_xi_eq⟩

/-- Complete three-step Bohlin algorithm with Method (B) (stereographic representation
`γ' = S⁻¹(z')`, Sogo Section 3.2.2(2), lines 473–482). -/
def IsThreeStepBohlinB (c₀ h : ℝ) (z' : ℂ) (ω γ ω' γ' : Fin 3 → ℝ) : Prop :=
  γ' = stereoToGamma z' ∧
  IsOmega3TrapezoidalStep c₀ h ω γ ω' γ' ∧
  IsBohlinStep c₀ h ω γ ω' γ'

theorem isThreeStepBohlinB_def (c₀ h : ℝ) (z' : ℂ) (ω γ ω' γ' : Fin 3 → ℝ) :
    IsThreeStepBohlinB c₀ h z' ω γ ω' γ' ↔
      γ' = stereoToGamma z' ∧
      IsOmega3TrapezoidalStep c₀ h ω γ ω' γ' ∧
      IsBohlinStep c₀ h ω γ ω' γ' := Iff.rfl

/-- Exact conservation of `γ'² = 1` and `|ξ|²` under the three-step Bohlin + Method (B) scheme. -/
theorem IsThreeStepBohlinB.conserves_gamma_sq_and_kowalevski {c₀ h : ℝ} {z' : ℂ}
    {ω γ ω' γ' : Fin 3 → ℝ} (hstep : IsThreeStepBohlinB c₀ h z' ω γ ω' γ') :
    γ' ⬝ᵥ γ' = 1 ∧
    Complex.normSq (kowalevskiXi c₀ ω' γ') = Complex.normSq (kowalevskiXi c₀ ω γ) :=
  ⟨by rw [hstep.1]; exact stereoToGamma_dot_self z', hstep.2.2.normSq_xi_eq⟩

/-- Complete three-step Bohlin algorithm with Method (C) (Rodrigues rotation) for `γ`
(Sogo, Section 3.2.2(2), lines 473–482). -/
def IsThreeStepBohlinC (c₀ h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) : Prop :=
  γ' = gammaMethodCStep h ω γ ∧
  IsOmega3TrapezoidalStep c₀ h ω γ ω' γ' ∧
  IsBohlinStep c₀ h ω γ ω' γ'

theorem isThreeStepBohlinC_def (c₀ h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) :
    IsThreeStepBohlinC c₀ h ω γ ω' γ' ↔
      γ' = gammaMethodCStep h ω γ ∧
      IsOmega3TrapezoidalStep c₀ h ω γ ω' γ' ∧
      IsBohlinStep c₀ h ω γ ω' γ' := Iff.rfl

/-- Exact conservation of both `γ²` and `|ξ|²` under the three-step Bohlin + Method (C) scheme. -/
theorem IsThreeStepBohlinC.conserves_gamma_sq_and_kowalevski {c₀ h : ℝ} {ω γ ω' γ' : Fin 3 → ℝ}
    (hstep : IsThreeStepBohlinC c₀ h ω γ ω' γ') :
    γ' ⬝ᵥ γ' = γ ⬝ᵥ γ ∧
    Complex.normSq (kowalevskiXi c₀ ω' γ') = Complex.normSq (kowalevskiXi c₀ ω γ) :=
  ⟨by rw [hstep.1]; exact gammaMethodCStep_dot_self h ω γ, hstep.2.2.normSq_xi_eq⟩

/-- Constructive existence of a three-step Bohlin + Method (A) successor state `(ω', γ')` for
every input `(ω, γ)` (using `gammaMethodAStep`, trapezoidal `ω₃'`, and `bohlinSelectRoot`). -/
noncomputable def threeStepBohlinAStep (c₀ h : ℝ) (ω γ : Fin 3 → ℝ) :
    (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  let γ' := gammaMethodAStep h ω γ
  let ω₃' := ω 2 - (h / 2) * c₀ * (γ' 1 + γ 1)
  let w' := bohlinSelectRoot (bohlinRhs c₀ h ω γ ω₃' γ') (bohlinDirectPredictor c₀ h ω γ)
  (![w'.re, w'.im, ω₃'], γ')

theorem threeStepBohlinAStep_def (c₀ h : ℝ) (ω γ : Fin 3 → ℝ) :
    threeStepBohlinAStep c₀ h ω γ =
      let γ' := gammaMethodAStep h ω γ
      let ω₃' := ω 2 - (h / 2) * c₀ * (γ' 1 + γ 1)
      let w' := bohlinSelectRoot (bohlinRhs c₀ h ω γ ω₃' γ') (bohlinDirectPredictor c₀ h ω γ)
      (![w'.re, w'.im, ω₃'], γ') := rfl

/-- `threeStepBohlinAStep` satisfies `IsThreeStepBohlinA` unconditionally. -/
theorem threeStepBohlinAStep_spec (c₀ h : ℝ) (ω γ : Fin 3 → ℝ) :
    IsThreeStepBohlinA c₀ h ω γ (threeStepBohlinAStep c₀ h ω γ).1
      (threeStepBohlinAStep c₀ h ω γ).2 := by
  refine ⟨?_, ?_, ?_⟩
  · exact (isGammaMethodAStep_iff_eq h ω γ _).mpr rfl
  · simp [IsOmega3TrapezoidalStep, threeStepBohlinAStep]
  · rw [isBohlinStep_iff_sq_eq]
    have hcomp : kowalevskiComplexOmega (threeStepBohlinAStep c₀ h ω γ).1 =
        bohlinSelectRoot
          (bohlinRhs c₀ h ω γ (ω 2 - (h / 2) * c₀ * (gammaMethodAStep h ω γ 1 + γ 1))
            (gammaMethodAStep h ω γ))
          (bohlinDirectPredictor c₀ h ω γ) := by
      apply Complex.ext <;> simp [threeStepBohlinAStep]
    rw [hcomp]
    exact bohlinSelectRoot_sq _ _

/-- Constructive existence of a three-step Bohlin + Method (B) successor state `(ω', γ')` for
every input `(ω, γ)` (using `stereoEulerStep`, `gammaMethodBStep`, trapezoidal `ω₃'`, and
`bohlinSelectRoot`). -/
noncomputable def threeStepBohlinBStep (c₀ h : ℝ) (ω γ : Fin 3 → ℝ) :
    (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  let γ' := gammaMethodBStep h ω γ
  let ω₃' := ω 2 - (h / 2) * c₀ * (γ' 1 + γ 1)
  let w' := bohlinSelectRoot (bohlinRhs c₀ h ω γ ω₃' γ') (bohlinDirectPredictor c₀ h ω γ)
  (![w'.re, w'.im, ω₃'], γ')

theorem threeStepBohlinBStep_def (c₀ h : ℝ) (ω γ : Fin 3 → ℝ) :
    threeStepBohlinBStep c₀ h ω γ =
      let γ' := gammaMethodBStep h ω γ
      let ω₃' := ω 2 - (h / 2) * c₀ * (γ' 1 + γ 1)
      let w' := bohlinSelectRoot (bohlinRhs c₀ h ω γ ω₃' γ') (bohlinDirectPredictor c₀ h ω γ)
      (![w'.re, w'.im, ω₃'], γ') := rfl

/-- `threeStepBohlinBStep` satisfies `IsThreeStepBohlinB` unconditionally. -/
theorem threeStepBohlinBStep_spec (c₀ h : ℝ) (ω γ : Fin 3 → ℝ) :
    IsThreeStepBohlinB c₀ h (stereoEulerStep h ω (gammaToStereo γ)) ω γ
      (threeStepBohlinBStep c₀ h ω γ).1 (threeStepBohlinBStep c₀ h ω γ).2 := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [IsOmega3TrapezoidalStep, threeStepBohlinBStep]
  · rw [isBohlinStep_iff_sq_eq]
    have hcomp : kowalevskiComplexOmega (threeStepBohlinBStep c₀ h ω γ).1 =
        bohlinSelectRoot
          (bohlinRhs c₀ h ω γ (ω 2 - (h / 2) * c₀ * (gammaMethodBStep h ω γ 1 + γ 1))
            (gammaMethodBStep h ω γ))
          (bohlinDirectPredictor c₀ h ω γ) := by
      apply Complex.ext <;> simp [threeStepBohlinBStep]
    rw [hcomp]
    exact bohlinSelectRoot_sq _ _

/-- Constructive existence of a three-step Bohlin + Method (C) successor state `(ω', γ')` for
every input `(ω, γ)` (using `gammaMethodCStep`, trapezoidal `ω₃'`, and `bohlinSelectRoot`). -/
noncomputable def threeStepBohlinCStep (c₀ h : ℝ) (ω γ : Fin 3 → ℝ) :
    (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  let γ' := gammaMethodCStep h ω γ
  let ω₃' := ω 2 - (h / 2) * c₀ * (γ' 1 + γ 1)
  let w' := bohlinSelectRoot (bohlinRhs c₀ h ω γ ω₃' γ') (bohlinDirectPredictor c₀ h ω γ)
  (![w'.re, w'.im, ω₃'], γ')

theorem threeStepBohlinCStep_def (c₀ h : ℝ) (ω γ : Fin 3 → ℝ) :
    threeStepBohlinCStep c₀ h ω γ =
      let γ' := gammaMethodCStep h ω γ
      let ω₃' := ω 2 - (h / 2) * c₀ * (γ' 1 + γ 1)
      let w' := bohlinSelectRoot (bohlinRhs c₀ h ω γ ω₃' γ') (bohlinDirectPredictor c₀ h ω γ)
      (![w'.re, w'.im, ω₃'], γ') := rfl

/-- `threeStepBohlinCStep` satisfies `IsThreeStepBohlinC` unconditionally. -/
theorem threeStepBohlinCStep_spec (c₀ h : ℝ) (ω γ : Fin 3 → ℝ) :
    IsThreeStepBohlinC c₀ h ω γ (threeStepBohlinCStep c₀ h ω γ).1
      (threeStepBohlinCStep c₀ h ω γ).2 := by
  refine ⟨rfl, ?_, ?_⟩
  · simp [IsOmega3TrapezoidalStep, threeStepBohlinCStep]
  · rw [isBohlinStep_iff_sq_eq]
    have hcomp : kowalevskiComplexOmega (threeStepBohlinCStep c₀ h ω γ).1 =
        bohlinSelectRoot
          (bohlinRhs c₀ h ω γ (ω 2 - (h / 2) * c₀ * (gammaMethodCStep h ω γ 1 + γ 1))
            (gammaMethodCStep h ω γ))
          (bohlinDirectPredictor c₀ h ω γ) := by
      apply Complex.ext <;> simp [threeStepBohlinCStep]
    rw [hcomp]
    exact bohlinSelectRoot_sq _ _

/-! ### 2. Yoshida's Initial Condition Benchmark (Section 3.2.1, eq. (3.7)) -/

/-- Yoshida's initial angular velocity `ω = (2, 0, 0)` (Sogo, Section 3.2.1, eq. (3.7)). -/
def yoshidaInitOmega : Fin 3 → ℝ := ![2, 0, 0]

theorem yoshidaInitOmega_def : yoshidaInitOmega = ![2, 0, 0] := rfl

/-- Yoshida's initial gravity vector `γ = (√(1 - 0.001²), 0, 0.001)` (Sogo, eq. (3.7)). -/
noncomputable def yoshidaInitGamma : Fin 3 → ℝ :=
  ![Real.sqrt (1 - (1 / 1000 : ℝ) ^ 2), 0, 1 / 1000]

theorem yoshidaInitGamma_def :
    yoshidaInitGamma = ![Real.sqrt (1 - (1 / 1000 : ℝ) ^ 2), 0, 1 / 1000] := rfl

/-- Yoshida's initial gravity vector lies on the unit sphere `γ² = 1`. -/
theorem yoshidaInitGamma_dot_self : yoshidaInitGamma ⬝ᵥ yoshidaInitGamma = 1 := by
  simp only [yoshidaInitGamma, vec3_dotProduct, cons_val]
  have hnonneg : (0 : ℝ) ≤ 1 - (1 / 1000 : ℝ) ^ 2 := by norm_num
  have hsq := Real.mul_self_sqrt hnonneg
  linarith

/-- Exact bounds on Kowalevski's constant `k² = (4 - √(1 - 0.001²))²` at Yoshida's initial
condition (`c₀ = 1`): `9.000002 < k² < 9.000004` (matching Sogo's reported `9.000003` on
line 361). -/
theorem yoshidaInit_kowalevskiIntegral_bounds :
    (9.000002 : ℝ) < kowalevskiIntegral 1 yoshidaInitOmega yoshidaInitGamma ∧
    kowalevskiIntegral 1 yoshidaInitOmega yoshidaInitGamma < (9.000004 : ℝ) := by
  have hval : kowalevskiIntegral 1 yoshidaInitOmega yoshidaInitGamma =
      (4 - Real.sqrt (1 - (1 / 1000 : ℝ) ^ 2)) ^ 2 := by
    simp only [kowalevskiIntegral_def, yoshidaInitOmega, yoshidaInitGamma, cons_val]
    ring
  rw [hval]
  set s := Real.sqrt (1 - (1 / 1000 : ℝ) ^ 2) with hs_def
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hs_sq : s ^ 2 = 1 - (1 / 1000 : ℝ) ^ 2 := Real.sq_sqrt (by norm_num)
  have hs_lo : (0.9999994 : ℝ) < s := by nlinarith
  have hs_hi : s < (0.9999996 : ℝ) := by nlinarith
  constructor <;> nlinarith

/-! ### 3. Hybrid Scheme (Section 3.2.3) and Time-Reversal Symmetry Analysis -/

/-- Modified Bobenko–Suris equation for `γ` using an average angular velocity `(ω_a + ω_b) / 2`
(Sogo, Section 3.2.3, eq. (3.21)):
`γ' - γ = (h / 4) (γ' + γ) × (ω_a + ω_b)`. -/
def IsModifiedBSGammaStep (h : ℝ) (ω_a ω_b γ γ' : Fin 3 → ℝ) : Prop :=
  γ' - γ = (h / 4) • ((γ' + γ) ⨯₃ (ω_a + ω_b))

theorem isModifiedBSGammaStep_def (h : ℝ) (ω_a ω_b γ γ' : Fin 3 → ℝ) :
    IsModifiedBSGammaStep h ω_a ω_b γ γ' ↔
      γ' - γ = (h / 4) • ((γ' + γ) ⨯₃ (ω_a + ω_b)) := Iff.rfl

/-- Explicit Cayley solution of `IsModifiedBSGammaStep`. -/
theorem isModifiedBSGammaStep_iff_cayleyStep (h : ℝ) (ω_a ω_b γ γ' : Fin 3 → ℝ) :
    IsModifiedBSGammaStep h ω_a ω_b γ γ' ↔
      γ' = cayleyStep γ ((h / 4) • (ω_a + ω_b)) := by
  rw [IsModifiedBSGammaStep, ← LinearMap.map_smul, sub_eq_add_cross_iff_eq_cayleyStep]

/-- Exact conservation of `γ²` by the modified BS equation (Sogo, eq. (3.21)). -/
theorem IsModifiedBSGammaStep.gamma_sq_eq {h : ℝ} {ω_a ω_b γ γ' : Fin 3 → ℝ}
    (hm : IsModifiedBSGammaStep h ω_a ω_b γ γ') :
    γ' ⬝ᵥ γ' = γ ⬝ᵥ γ := by
  rw [IsModifiedBSGammaStep, ← LinearMap.map_smul] at hm
  exact dot_self_eq_of_sub_eq_add_cross hm

/-- Exact time-reversal symmetry of the modified BS relation itself when both velocities are
swapped: `IsModifiedBSGammaStep (-h) ω_b ω_a γ' γ ↔ IsModifiedBSGammaStep h ω_a ω_b γ γ'`. -/
theorem isModifiedBSGammaStep_timeReversal (h : ℝ) (ω_a ω_b γ γ' : Fin 3 → ℝ) :
    IsModifiedBSGammaStep (-h) ω_b ω_a γ' γ ↔ IsModifiedBSGammaStep h ω_a ω_b γ γ' := by
  simp only [IsModifiedBSGammaStep]
  constructor <;>
  · intro heq
    have hi0 := congr_fun heq 0
    have hi1 := congr_fun heq 1
    have hi2 := congr_fun heq 2
    simp only [cross_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      cons_val] at hi0 hi1 hi2
    refine funext fun
      | 0 => ?_
      | 1 => ?_
      | 2 => ?_
    all_goals
      simp only [cross_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cons_val]
      linarith

/-- The explicit three-stage hybrid algorithm of Sogo Section 3.2.3 (eq. (3.21)):
1. Solve `(ω_HK, γ_HK)` from `(ω, γ)` by the Kowalevski HK scheme once.
2. Recompute `γ'` by the modified BS step `γ' - γ = (h / 4) (γ' + γ) × (ω_HK + ω)`.
3. Keep `ω₃' = ω_HK 2` (from Step (1)) and recompute `(ω₁', ω₂')` by Bohlin's method
   `IsBohlinStep c₀ h ω γ ω' γ'`. -/
def IsExplicitHybridStep (c₀ h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) : Prop :=
  ∃ (ω_hk γ_hk : Fin 3 → ℝ),
    IsKowalevskiHKStep c₀ h ω γ ω_hk γ_hk ∧
    IsModifiedBSGammaStep h ω_hk ω γ γ' ∧
    ω' 2 = ω_hk 2 ∧
    IsBohlinStep c₀ h ω γ ω' γ'

theorem isExplicitHybridStep_def (c₀ h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) :
    IsExplicitHybridStep c₀ h ω γ ω' γ' ↔
      ∃ (ω_hk γ_hk : Fin 3 → ℝ),
        IsKowalevskiHKStep c₀ h ω γ ω_hk γ_hk ∧
        IsModifiedBSGammaStep h ω_hk ω γ γ' ∧
        ω' 2 = ω_hk 2 ∧
        IsBohlinStep c₀ h ω γ ω' γ' := Iff.rfl

/-- Variant of the explicit three-stage hybrid algorithm where Step (3) also updates `ω₃'` via the
trapezoidal rule `ω₃' = ω₃ - (h / 2) c₀ (γ₂' + γ₂)` using the recomputed `γ'`. -/
def IsExplicitHybridTrapStep (c₀ h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) : Prop :=
  ∃ (ω_hk γ_hk : Fin 3 → ℝ),
    IsKowalevskiHKStep c₀ h ω γ ω_hk γ_hk ∧
    IsModifiedBSGammaStep h ω_hk ω γ γ' ∧
    IsOmega3TrapezoidalStep c₀ h ω γ ω' γ' ∧
    IsBohlinStep c₀ h ω γ ω' γ'

theorem isExplicitHybridTrapStep_def (c₀ h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) :
    IsExplicitHybridTrapStep c₀ h ω γ ω' γ' ↔
      ∃ (ω_hk γ_hk : Fin 3 → ℝ),
        IsKowalevskiHKStep c₀ h ω γ ω_hk γ_hk ∧
        IsModifiedBSGammaStep h ω_hk ω γ γ' ∧
        IsOmega3TrapezoidalStep c₀ h ω γ ω' γ' ∧
        IsBohlinStep c₀ h ω γ ω' γ' := Iff.rfl

/-- The explicit three-stage hybrid scheme preserves both `γ²` and Kowalevski's fourth integral
`|ξ|² = |ω² - c₀ γ|²` identically (Sogo, Section 3.2.3, lines 532–534). -/
theorem IsExplicitHybridStep.conserves_gamma_sq_and_kowalevski {c₀ h : ℝ}
    {ω γ ω' γ' : Fin 3 → ℝ} (hh : IsExplicitHybridStep c₀ h ω γ ω' γ') :
    γ' ⬝ᵥ γ' = γ ⬝ᵥ γ ∧
    Complex.normSq (kowalevskiXi c₀ ω' γ') = Complex.normSq (kowalevskiXi c₀ ω γ) := by
  obtain ⟨_, _, _, hmod, _, hboh⟩ := hh
  exact ⟨hmod.gamma_sq_eq, hboh.normSq_xi_eq⟩

theorem IsExplicitHybridTrapStep.conserves_gamma_sq_and_kowalevski {c₀ h : ℝ}
    {ω γ ω' γ' : Fin 3 → ℝ} (hh : IsExplicitHybridTrapStep c₀ h ω γ ω' γ') :
    γ' ⬝ᵥ γ' = γ ⬝ᵥ γ ∧
    Complex.normSq (kowalevskiXi c₀ ω' γ') = Complex.normSq (kowalevskiXi c₀ ω γ) := by
  obtain ⟨_, _, _, hmod, _, hboh⟩ := hh
  exact ⟨hmod.gamma_sq_eq, hboh.normSq_xi_eq⟩

/-- **Erratum 3 counterexample** (Sogo, Section 3.2.3, line 533):
there exist physical Kowalevski parameters (`c₀ = 1`), step size `h = 1 > 0`, unit gravity
vector `γ = (1, 0, 0)`, initial angular velocity `ω = (0, 1, 0)`, and a forward state `(ω', γ')`
produced by the explicit three-stage hybrid scheme (holding for **both** the HK-`ω₃` version
`IsExplicitHybridStep` and the trapezoidal-`ω₃` version `IsExplicitHybridTrapStep`, and for
**either** Bohlin square-root sign branch) for which the time-reversed step with `-h` fails:
`¬ IsExplicitHybridStep 1 (-1) ω' γ' ω γ` and `¬ IsExplicitHybridTrapStep 1 (-1) ω' γ' ω γ`.

Concretely, for `γ = (1, 0, 0)`, `ω = (0, 1, 0)`, `c₀ = 1`, `h = 1`:
- Step (1) HK uniquely gives `ω_HK = (0, 11/9, 0)` and `γ_HK = (5/9, 0, 8/9)`.
- Step (2) modified BS uniquely gives `γ' = (28/53, 0, 45/53)` (unit sphere: `28² + 45² = 53²`).
- Step (3) gives `ω₃' = 0`, `χ = 0`, and `(ω₁' + i ω₂')² = -2 + 28/53 = -78/53`, so
  `ω' = (0, ±√(78/53), 0)`.
- Running backward from `(ω', γ')` with `-h = -1`, if `IsModifiedBSGammaStep (-1) ω_back ω' γ' γ`
  held with `(ω_back, γ_back)` solving the backward HK system from `(ω', γ')`, then the
  `γ`-equation forces `ω_back 1 + ω' 1 = 20/9` (matching the forward sum `11/9 + 1 = 20/9`).
  Eliminating `γ_back` from the backward HK equations for `ω' 1 = b` (`b² = 78/53`) yields a
  contradiction in `ℚ[√(78/53)]` for both signs `b = ±√(78/53)`. -/
theorem exists_explicitHybridStep_not_timeReversal :
    ∃ (c₀ h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ),
      0 < c₀ ∧ 0 < h ∧ γ ⬝ᵥ γ = 1 ∧
      IsExplicitHybridStep c₀ h ω γ ω' γ' ∧
      IsExplicitHybridTrapStep c₀ h ω γ ω' γ' ∧
      ¬ IsExplicitHybridStep c₀ (-h) ω' γ' ω γ ∧
      ¬ IsExplicitHybridTrapStep c₀ (-h) ω' γ' ω γ := by
  let b : ℝ := Real.sqrt (78 / 53)
  have hb_sq : b ^ 2 = 78 / 53 := Real.sq_sqrt (by norm_num)
  have hb_pos : 0 < b := Real.sqrt_pos.mpr (by norm_num)
  let ω : Fin 3 → ℝ := ![0, 1, 0]
  let γ : Fin 3 → ℝ := ![1, 0, 0]
  let ω_hk : Fin 3 → ℝ := ![0, 11 / 9, 0]
  let γ_hk : Fin 3 → ℝ := ![5 / 9, 0, 8 / 9]
  let ω' : Fin 3 → ℝ := ![0, b, 0]
  let γ' : Fin 3 → ℝ := ![28 / 53, 0, 45 / 53]
  have hhk_fwd : IsKowalevskiHKStep 1 1 ω γ ω_hk γ_hk := by
    simp only [isKowalevskiHKStep_def, isEulerPoissonHKStep_def, ω, γ, ω_hk, γ_hk, cons_val]
    norm_num
  have hmod_fwd : IsModifiedBSGammaStep 1 ω_hk ω γ γ' := by
    rw [IsModifiedBSGammaStep]
    refine funext fun
      | 0 => ?_
      | 1 => ?_
      | 2 => ?_
    all_goals
      simp only [ω_hk, ω, γ, γ', cross_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, cons_val]
      norm_num
  have hboh_fwd : IsBohlinStep 1 1 ω γ ω' γ' := by
    simp only [IsBohlinStep, kowalevskiXi_def, kowalevskiComplexOmega_def,
      kowalevskiComplexGamma_def, ω, γ, ω', γ', cons_val]
    have hexp : Complex.exp (-Complex.I * (((1 / 2 : ℝ) * (0 + 0) : ℝ) : ℂ)) = 1 := by
      simp
    rw [hexp, one_mul]
    apply Complex.ext
    · simp only [sq, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      nlinarith [hb_sq]
    · simp only [sq, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
      ring
  have htrap_fwd : IsOmega3TrapezoidalStep 1 1 ω γ ω' γ' := by
    simp [IsOmega3TrapezoidalStep, ω, γ, ω', γ']
  have hnot_back :
      ∀ (ω_b γ_b : Fin 3 → ℝ),
        IsKowalevskiHKStep 1 (-1) ω' γ' ω_b γ_b →
        IsModifiedBSGammaStep (-1) ω_b ω' γ' γ → False := by
    intro ω_b γ_b hhk_b hmod_b
    obtain ⟨h0, h1, h2, g0, g1, g2⟩ := hhk_b
    simp only [ω', γ', cons_val] at h0 h1 h2 g0 g1 g2
    have hm0 := congr_fun hmod_b 0
    have hm1 := congr_fun hmod_b 1
    have hm2 := congr_fun hmod_b 2
    simp only [ω', γ', γ, cross_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, cons_val] at hm0 hm1 hm2
    have hsum1 : ω_b 1 + b = 20 / 9 := by linarith
    -- The `(ω_b 1, γ_b 0, γ_b 2)` subsystem decouples completely from `(ω_b 0, ω_b 2, γ_b 1)`
    -- because `ω' 0 = ω' 2 = 0` and `γ' 1 = 0`.
    have heq1 : γ_b 2 = 4 * (b - ω_b 1) - 45 / 53 := by linarith
    have heq2 : γ_b 0 = 28 / 53 + (1 / 2) * (b * γ_b 2 + (45 / 53) * ω_b 1) := by linarith
    have heq3 : γ_b 2 - 45 / 53 = -(1 / 2) * (b * γ_b 0 + (28 / 53) * ω_b 1) := by linarith
    have hω1 : ω_b 1 = 20 / 9 - b := by linarith
    rw [hω1] at heq1 heq2 heq3
    rw [heq1] at heq2 heq3
    rw [heq2] at heq3
    have hb_cube : b ^ 3 = (78 / 53) * b := by
      calc
        b ^ 3 = b ^ 2 * b := by ring
        _ = (78 / 53) * b := by rw [hb_sq]
    have hlin : (8 + 2 * (78 / 53) + 225 / 477) * b =
        80 / 9 + 90 / 53 - 280 / 477 + (20 / 9 + 45 / 106) * (78 / 53) := by
      have hsub :
          (4 * (b - (20 / 9 - b)) - 45 / 53 - 45 / 53) -
            (-(1 / 2) * (b * (28 / 53 + (1 / 2) * (b * (4 * (b - (20 / 9 - b)) - 45 / 53) +
              (45 / 53) * (20 / 9 - b))) + (28 / 53) * (20 / 9 - b))) = 0 := by linarith
      have hexp :
          (4 * (b - (20 / 9 - b)) - 45 / 53 - 45 / 53) -
            (-(1 / 2) * (b * (28 / 53 + (1 / 2) * (b * (4 * (b - (20 / 9 - b)) - 45 / 53) +
              (45 / 53) * (20 / 9 - b))) + (28 / 53) * (20 / 9 - b))) =
          2 * b ^ 3 - (20 / 9 + 45 / 106) * b ^ 2 + (8 + 225 / 477) * b -
            (80 / 9 + 90 / 53 - 280 / 477) := by ring
      rw [hexp, hb_cube, hb_sq] at hsub
      linarith
    nlinarith [hb_sq]
  refine ⟨1, 1, ω, γ, ω', γ', by norm_num, by norm_num,
    by norm_num [γ, vec3_dotProduct], ?_, ?_, ?_, ?_⟩
  · exact ⟨ω_hk, γ_hk, hhk_fwd, hmod_fwd, rfl, hboh_fwd⟩
  · exact ⟨ω_hk, γ_hk, hhk_fwd, hmod_fwd, htrap_fwd, hboh_fwd⟩
  · rintro ⟨ω_b, γ_b, hhk_b, hmod_b, -, -⟩
    exact hnot_back ω_b γ_b hhk_b hmod_b
  · rintro ⟨ω_b, γ_b, hhk_b, hmod_b, -, -⟩
    exact hnot_back ω_b γ_b hhk_b hmod_b

/-- **Repaired coupled time-reversible Bohlin–BS scheme** (repair for Erratum 3):
using the final angular velocity `ω'` (instead of the intermediate HK predictor `ω_HK`) in the
modified BS equation together with the trapezoidal `ω₃` step and Bohlin's step yields a
coupled implicit scheme that simultaneously satisfies:
1. exact conservation of `γ² = const.` (and hence `γ² = 1`),
2. exact conservation of Kowalevski's fourth integral `|ω² - c₀ γ|² = const.`, and
3. exact time-reversal symmetry (`h ↦ -h` corresponds to `(ω, γ) ↔ (ω', γ')`). -/
def IsSymmetricCoupledBohlinStep (c₀ h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) : Prop :=
  IsModifiedBSGammaStep h ω' ω γ γ' ∧
  IsOmega3TrapezoidalStep c₀ h ω γ ω' γ' ∧
  IsBohlinStep c₀ h ω γ ω' γ'

theorem isSymmetricCoupledBohlinStep_def (c₀ h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) :
    IsSymmetricCoupledBohlinStep c₀ h ω γ ω' γ' ↔
      IsModifiedBSGammaStep h ω' ω γ γ' ∧
      IsOmega3TrapezoidalStep c₀ h ω γ ω' γ' ∧
      IsBohlinStep c₀ h ω γ ω' γ' := Iff.rfl

/-- Exact time-reversal symmetry of the coupled symmetric Bohlin–BS scheme. -/
theorem isSymmetricCoupledBohlinStep_timeReversal (c₀ h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) :
    IsSymmetricCoupledBohlinStep c₀ (-h) ω' γ' ω γ ↔
      IsSymmetricCoupledBohlinStep c₀ h ω γ ω' γ' := by
  simp only [IsSymmetricCoupledBohlinStep]
  rw [isModifiedBSGammaStep_timeReversal, isOmega3TrapezoidalStep_timeReversal,
    isBohlinStep_timeReversal]

/-- Exact conservation of both `γ²` and `|ξ|²` in the coupled symmetric Bohlin–BS scheme. -/
theorem IsSymmetricCoupledBohlinStep.conserves_gamma_sq_and_kowalevski {c₀ h : ℝ}
    {ω γ ω' γ' : Fin 3 → ℝ} (hs : IsSymmetricCoupledBohlinStep c₀ h ω γ ω' γ') :
    γ' ⬝ᵥ γ' = γ ⬝ᵥ γ ∧
    Complex.normSq (kowalevskiXi c₀ ω' γ') = Complex.normSq (kowalevskiXi c₀ ω γ) :=
  ⟨hs.1.gamma_sq_eq, hs.2.2.normSq_xi_eq⟩

/-- Non-vacuity witness for `IsSymmetricCoupledBohlinStep`: steady rotation `ω = (ω₀, 0, 0)`,
`γ = (1, 0, 0)` is an exact fixed point for all `c₀, h, ω₀ : ℝ`. -/
theorem isSymmetricCoupledBohlinStep_steady (c₀ h ω₀ : ℝ) :
    IsSymmetricCoupledBohlinStep c₀ h ![ω₀, 0, 0] ![1, 0, 0] ![ω₀, 0, 0] ![1, 0, 0] := by
  refine ⟨?_, ?_, ?_⟩
  · rw [IsModifiedBSGammaStep]
    refine funext fun
      | 0 => ?_
      | 1 => ?_
      | 2 => ?_
    all_goals simp [cross_apply]
  · simp [IsOmega3TrapezoidalStep]
  · simp [IsBohlinStep]

/-- Non-steady non-vacuity witness for `IsSymmetricCoupledBohlinStep` with `c₀ > 0`, `h > 0`,
`ω' ≠ ω`, `γ' ≠ γ`, `γ² = 1`, and `ξ ≠ 0`
(`c₀ = 1`, `h = 1`, `ω = (0, -17/8, 0)`, `γ = (0, 0, 1)`, `ω' = (0, -15/8, 0)`,
`γ' = (1, 0, 0)`). -/
theorem exists_isSymmetricCoupledBohlinStep_nonsteady :
    ∃ (c₀ h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ),
      0 < c₀ ∧ 0 < h ∧ γ ⬝ᵥ γ = 1 ∧ ω' ≠ ω ∧ γ' ≠ γ ∧
      kowalevskiXi c₀ ω γ ≠ 0 ∧
      IsSymmetricCoupledBohlinStep c₀ h ω γ ω' γ' := by
  let ω : Fin 3 → ℝ := ![0, -17 / 8, 0]
  let ω' : Fin 3 → ℝ := ![0, -15 / 8, 0]
  let γ : Fin 3 → ℝ := ![0, 0, 1]
  let γ' : Fin 3 → ℝ := ![1, 0, 0]
  refine ⟨1, 1, ω, γ, ω', γ', by norm_num, by norm_num, by norm_num [γ, vec3_dotProduct],
    ?_, ?_, ?_, ?_⟩
  · intro heq
    have h1 := congr_fun heq 1
    simp only [ω, ω', cons_val] at h1
    norm_num at h1
  · intro heq
    have h0 := congr_fun heq 0
    simp only [γ, γ', cons_val] at h0
    norm_num at h0
  · intro h0
    have hre := congr_arg Complex.re h0
    simp [kowalevskiXi_def, kowalevskiComplexOmega_def, kowalevskiComplexGamma_def,
      ω, γ, sq] at hre
  · refine ⟨?_, ?_, ?_⟩
    · rw [IsModifiedBSGammaStep]
      refine funext fun
        | 0 => ?_
        | 1 => ?_
        | 2 => ?_
      all_goals
        simp only [ω, ω', γ, γ', cross_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, cons_val]
        norm_num
    · simp [IsOmega3TrapezoidalStep, ω, ω', γ, γ']
    · simp only [IsBohlinStep, kowalevskiXi_def, kowalevskiComplexOmega_def,
        kowalevskiComplexGamma_def, ω, ω', γ, γ', cons_val]
      have hexp : Complex.exp (-Complex.I * (((1 / 2 : ℝ) * (0 + 0) : ℝ) : ℂ)) = 1 := by simp
      rw [hexp, one_mul]
      apply Complex.ext
      · simp only [sq, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        norm_num
      · simp only [sq, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
        norm_num

end Papers.arxiv_2309_11746.RigidBody
