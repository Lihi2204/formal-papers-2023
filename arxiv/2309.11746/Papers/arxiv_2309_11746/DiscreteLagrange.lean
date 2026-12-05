module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kiyoshi Sogo, "Discrete Spinning Tops -- Difference equations for Euler, Lagrange, and Kowalevski
tops", arXiv:2309.11746, https://arxiv.org/abs/2309.11746 (DOI: 10.7566/JPSJ.92.114002). Original
paper copyright (c) 2023 Kiyoshi Sogo, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2309_11746.DiscreteEuler

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Discrete Euler–Poisson Equations and Discrete Lagrange Top

This module formalizes Section 2 of Kiyoshi Sogo,
*Discrete Spinning Tops -- Difference equations for Euler, Lagrange, and Kowalevski tops*
(`dKgeneric.tex`).

We formalize:
1. The general Hirota–Kimura (HK) discretization of the Euler–Poisson equations (Section 2.1,
   eq. (2.1)) in both component and vector forms, its exact $6 \times 6$ linear-system matrix
   representation, time-reversal symmetry, specialization to the Lagrange and Kowalevski tops
   (Section 2.2), and explicit counterexamples showing that all three general conservation laws
   (`γ²`, `m · γ`, and `E`) are broken by the HK scheme. We also record the typographical
   counterexample for the last term of the printed sixth equation in eq. (2.1) (where
   `-\gamma_1^n \omega_2^{n+1}` was printed in place of `-\gamma_2^n \omega_1^{n+1}`).
2. The Bobenko–Suris (BS) / Sogo inertial-frame discretization of the Lagrange top (Section 2.3,
   eqs. (2.2)–(2.7)), its explicit two-step Cayley solver, and complete proofs of all four exact
   conservation laws:
   - `(a^n)² = const.` (in particular `1`),
   - `m^n · p = const.`,
   - `m^n · a^n = const.`,
   - `E = (1/2)(m^n)² + a^n · p + (h/2)(a^n × m^n) · p = const.`.

## Main declarations

- `RigidBody.IsEulerPoissonHKStep`, `RigidBody.isEulerPoissonHKStep_iff_div`,
  `RigidBody.isEulerPoissonHKStep_iff_vector`,
  `RigidBody.isEulerPoissonHKStep_timeReversal`, `RigidBody.eulerPoissonHKMatrix`,
  `RigidBody.eulerPoissonHKRhs`, `RigidBody.isEulerPoissonHKStep_iff_linearSystem`.
- Non-conservation witnesses in HK:
  `RigidBody.exists_eulerPoissonHKStep_breaks_all_three_invariants`,
  `RigidBody.exists_printed_dEulerPoisson_not_timeReversal`.
- `RigidBody.IsLagrangeHKStep`, `RigidBody.IsKowalevskiGeneralHKStep`,
  `RigidBody.IsKowalevskiHKStep`.
- `RigidBody.IsLagrangeBSStep`, `RigidBody.lagrangeBSStep`,
  `RigidBody.isLagrangeBSStep_iff_eq_lagrangeBSStep`,
  `RigidBody.lagrangeBSEnergy`,
  `RigidBody.IsLagrangeBSStep.axis_sq_eq`,
  `RigidBody.IsLagrangeBSStep.angularMomentum_dot_gravity_eq`,
  `RigidBody.IsLagrangeBSStep.angularMomentum_dot_axis_eq`,
  `RigidBody.IsLagrangeBSStep.energy_eq`,
  `RigidBody.exists_lagrangeBSStep_nonsteady`.

## Source correspondence

From `dKgeneric.tex` (Section 2, lines 214–289):
- General Euler–Poisson HK scheme (`\label{dEulerPoisson}`, lines 216–244):
  `IsEulerPoissonHKStep`, `isEulerPoissonHKStep_iff_div`,
  `isEulerPoissonHKStep_iff_vector`, `isEulerPoissonHKStep_timeReversal`,
  `isEulerPoissonHKStep_iff_linearSystem`,
  `exists_eulerPoissonHKStep_breaks_all_three_invariants`.
- Lagrange and Kowalevski specializations of HK (Section 2.2, lines 245–256):
  `IsLagrangeHKStep`, `IsKowalevskiGeneralHKStep`, `IsKowalevskiHKStep`.
- Discrete Lagrange top in BS scheme (`\label{L1}`, `\label{L2}`, eqs. (2.4)–(2.7),
  lines 258–289): `IsLagrangeBSStep`, `lagrangeBSStep`,
  `isLagrangeBSStep_iff_eq_lagrangeBSStep`, `IsLagrangeBSStep.axis_sq_eq`,
  `IsLagrangeBSStep.angularMomentum_dot_gravity_eq`,
  `IsLagrangeBSStep.angularMomentum_dot_axis_eq`, `IsLagrangeBSStep.energy_eq`,
  `exists_lagrangeBSStep_nonsteady`.

## Formalization notes

One typographical discrepancy in the sixth line of eq. (2.1) (`\label{dEulerPoisson}`, line 236):
the printed last term `-\gamma_1^n \omega_2^{n+1}` breaks both the cross-product structure
`\gamma \times \omega` and time-reversal symmetry, and should be `-\gamma_2^n \omega_1^{n+1}`.
See `README.md#formalization-notes` and `exists_printed_dEulerPoisson_not_timeReversal`.
-/

@[expose] public section

open Matrix

namespace Papers.arxiv_2309_11746.RigidBody

/-! ### 1. General Discrete Euler–Poisson Equations in the HK Scheme -/

/-- One step of the Hirota–Kimura (HK) scheme for the general Euler–Poisson equations
(Sogo, Section 2.1, eq. (2.1), with the typographical correction `-\gamma_2^n \omega_1^{n+1}` in
the final term of the `\gamma_3` equation), written in denominator-free form. -/
def IsEulerPoissonHKStep (p : TopParams) (h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) : Prop :=
  p.A * (ω' 0 - ω 0) = (h / 2) * (p.B - p.C) * (ω' 1 * ω 2 + ω 1 * ω' 2) +
    (h / 2) * (p.g 2 * (γ' 1 + γ 1) - p.g 1 * (γ' 2 + γ 2)) ∧
  p.B * (ω' 1 - ω 1) = (h / 2) * (p.C - p.A) * (ω' 2 * ω 0 + ω 2 * ω' 0) +
    (h / 2) * (p.g 0 * (γ' 2 + γ 2) - p.g 2 * (γ' 0 + γ 0)) ∧
  p.C * (ω' 2 - ω 2) = (h / 2) * (p.A - p.B) * (ω' 0 * ω 1 + ω 0 * ω' 1) +
    (h / 2) * (p.g 1 * (γ' 0 + γ 0) - p.g 0 * (γ' 1 + γ 1)) ∧
  γ' 0 - γ 0 = (h / 2) * (γ' 1 * ω 2 + γ 1 * ω' 2 - γ' 2 * ω 1 - γ 2 * ω' 1) ∧
  γ' 1 - γ 1 = (h / 2) * (γ' 2 * ω 0 + γ 2 * ω' 0 - γ' 0 * ω 2 - γ 0 * ω' 2) ∧
  γ' 2 - γ 2 = (h / 2) * (γ' 0 * ω 1 + γ 0 * ω' 1 - γ' 1 * ω 0 - γ 1 * ω' 0)

theorem isEulerPoissonHKStep_def (p : TopParams) (h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) :
    IsEulerPoissonHKStep p h ω γ ω' γ' ↔
      p.A * (ω' 0 - ω 0) = (h / 2) * (p.B - p.C) * (ω' 1 * ω 2 + ω 1 * ω' 2) +
        (h / 2) * (p.g 2 * (γ' 1 + γ 1) - p.g 1 * (γ' 2 + γ 2)) ∧
      p.B * (ω' 1 - ω 1) = (h / 2) * (p.C - p.A) * (ω' 2 * ω 0 + ω 2 * ω' 0) +
        (h / 2) * (p.g 0 * (γ' 2 + γ 2) - p.g 2 * (γ' 0 + γ 0)) ∧
      p.C * (ω' 2 - ω 2) = (h / 2) * (p.A - p.B) * (ω' 0 * ω 1 + ω 0 * ω' 1) +
        (h / 2) * (p.g 1 * (γ' 0 + γ 0) - p.g 0 * (γ' 1 + γ 1)) ∧
      γ' 0 - γ 0 = (h / 2) * (γ' 1 * ω 2 + γ 1 * ω' 2 - γ' 2 * ω 1 - γ 2 * ω' 1) ∧
      γ' 1 - γ 1 = (h / 2) * (γ' 2 * ω 0 + γ 2 * ω' 0 - γ' 0 * ω 2 - γ 0 * ω' 2) ∧
      γ' 2 - γ 2 = (h / 2) * (γ' 0 * ω 1 + γ 0 * ω' 1 - γ' 1 * ω 0 - γ 1 * ω' 0) := Iff.rfl

/-- Exact equivalence with the divided form of Sogo eq. (2.1) when `A, B, C ≠ 0`. -/
theorem isEulerPoissonHKStep_iff_div (p : TopParams) (hA : p.A ≠ 0) (hB : p.B ≠ 0)
    (hC : p.C ≠ 0) (h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) :
    IsEulerPoissonHKStep p h ω γ ω' γ' ↔
      ω' 0 - ω 0 = (h * (p.B - p.C) / (2 * p.A)) * (ω' 1 * ω 2 + ω 1 * ω' 2) +
        (h / (2 * p.A)) * (p.g 2 * (γ' 1 + γ 1) - p.g 1 * (γ' 2 + γ 2)) ∧
      ω' 1 - ω 1 = (h * (p.C - p.A) / (2 * p.B)) * (ω' 2 * ω 0 + ω 2 * ω' 0) +
        (h / (2 * p.B)) * (p.g 0 * (γ' 2 + γ 2) - p.g 2 * (γ' 0 + γ 0)) ∧
      ω' 2 - ω 2 = (h * (p.A - p.B) / (2 * p.C)) * (ω' 0 * ω 1 + ω 0 * ω' 1) +
        (h / (2 * p.C)) * (p.g 1 * (γ' 0 + γ 0) - p.g 0 * (γ' 1 + γ 1)) ∧
      γ' 0 - γ 0 = (h / 2) * (γ' 1 * ω 2 + γ 1 * ω' 2 - γ' 2 * ω 1 - γ 2 * ω' 1) ∧
      γ' 1 - γ 1 = (h / 2) * (γ' 2 * ω 0 + γ 2 * ω' 0 - γ' 0 * ω 2 - γ 0 * ω' 2) ∧
      γ' 2 - γ 2 = (h / 2) * (γ' 0 * ω 1 + γ 0 * ω' 1 - γ' 1 * ω 0 - γ 1 * ω' 0) := by
  simp only [IsEulerPoissonHKStep]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ Iff.rfl))
  · constructor <;> intro heq <;> [field_simp [hA]; field_simp [hA] at heq] <;> linarith
  · constructor <;> intro heq <;> [field_simp [hB]; field_simp [hB] at heq] <;> linarith
  · constructor <;> intro heq <;> [field_simp [hC]; field_simp [hC] at heq] <;> linarith

/-- Vector-form characterization of the general Euler–Poisson HK scheme:
`m' - m = (h / 2)(m' × ω + m × ω' + (γ' + γ) × g)` and
`γ' - γ = (h / 2)(γ' × ω + γ × ω')`. -/
theorem isEulerPoissonHKStep_iff_vector (p : TopParams) (h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) :
    IsEulerPoissonHKStep p h ω γ ω' γ' ↔
      angularMomentum p ω' - angularMomentum p ω =
        (h / 2) • (angularMomentum p ω' ⨯₃ ω + angularMomentum p ω ⨯₃ ω' +
          (γ' + γ) ⨯₃ p.g) ∧
      γ' - γ = (h / 2) • (γ' ⨯₃ ω + γ ⨯₃ ω') := by
  constructor
  · rintro ⟨h0, h1, h2, g0, g1, g2⟩
    constructor
    · refine funext fun
        | 0 => ?_
        | 1 => ?_
        | 2 => ?_
      all_goals
        simp only [angularMomentum_def, cross_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, cons_val]
        linarith
    · refine funext fun
        | 0 => ?_
        | 1 => ?_
        | 2 => ?_
      all_goals
        simp only [cross_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
          smul_eq_mul, cons_val]
        linarith
  · rintro ⟨hm, hγ⟩
    have cm : ∀ i, (angularMomentum p ω' - angularMomentum p ω) i =
        ((h / 2) • (angularMomentum p ω' ⨯₃ ω + angularMomentum p ω ⨯₃ ω' +
          (γ' + γ) ⨯₃ p.g)) i := fun i ↦ congr_fun hm i
    have cγ : ∀ i, (γ' - γ) i = ((h / 2) • (γ' ⨯₃ ω + γ ⨯₃ ω')) i := fun i ↦ congr_fun hγ i
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := cm 0
      simp only [angularMomentum_def, cross_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, cons_val] at this; linarith
    · have := cm 1
      simp only [angularMomentum_def, cross_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, cons_val] at this; linarith
    · have := cm 2
      simp only [angularMomentum_def, cross_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, cons_val] at this; linarith
    · have := cγ 0
      simp only [cross_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, cons_val] at this; linarith
    · have := cγ 1
      simp only [cross_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, cons_val] at this; linarith
    · have := cγ 2
      simp only [cross_apply, Pi.sub_apply, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul, cons_val] at this; linarith

/-- Exact time-reversal symmetry of the general Euler–Poisson HK scheme (Sogo, Section 2.1):
replacing `h` by `-h` is equivalent to exchanging `(ω, γ) ↔ (ω', γ')`. -/
theorem isEulerPoissonHKStep_timeReversal (p : TopParams) (h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) :
    IsEulerPoissonHKStep p (-h) ω' γ' ω γ ↔ IsEulerPoissonHKStep p h ω γ ω' γ' := by
  simp only [IsEulerPoissonHKStep]
  refine and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ (and_congr ?_ ?_)))) <;>
    (constructor <;> intro heq <;> linarith)

/-- Coefficient matrix `M(ω, γ; h) ∈ ℝ^{6 × 6}` of the one-step linear system giving
`(ω', γ')` from `(ω, γ)` in the general Euler–Poisson HK scheme (Sogo, Section 2.1).
The unknown vector is indexed by `Fin 3 ⊕ Fin 3` (`inl` for `ω'`, `inr` for `γ'`). -/
noncomputable def eulerPoissonHKMatrix (p : TopParams) (h : ℝ) (ω γ : Fin 3 → ℝ) :
    Matrix (Fin 3 ⊕ Fin 3) (Fin 3 ⊕ Fin 3) ℝ :=
  Matrix.fromBlocks
    (Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => p.A
      | 0, 1 => -(h / 2) * (p.B - p.C) * ω 2
      | 0, 2 => -(h / 2) * (p.B - p.C) * ω 1
      | 1, 0 => -(h / 2) * (p.C - p.A) * ω 2
      | 1, 1 => p.B
      | 1, 2 => -(h / 2) * (p.C - p.A) * ω 0
      | 2, 0 => -(h / 2) * (p.A - p.B) * ω 1
      | 2, 1 => -(h / 2) * (p.A - p.B) * ω 0
      | 2, 2 => p.C)
    (-(h / 2) • hatMatrix p.g)
    ((h / 2) • hatMatrix γ)
    (1 - (h / 2) • hatMatrix ω)

theorem eulerPoissonHKMatrix_def (p : TopParams) (h : ℝ) (ω γ : Fin 3 → ℝ) :
    eulerPoissonHKMatrix p h ω γ =
      Matrix.fromBlocks
        (Matrix.of fun i j ↦
          match i, j with
          | 0, 0 => p.A
          | 0, 1 => -(h / 2) * (p.B - p.C) * ω 2
          | 0, 2 => -(h / 2) * (p.B - p.C) * ω 1
          | 1, 0 => -(h / 2) * (p.C - p.A) * ω 2
          | 1, 1 => p.B
          | 1, 2 => -(h / 2) * (p.C - p.A) * ω 0
          | 2, 0 => -(h / 2) * (p.A - p.B) * ω 1
          | 2, 1 => -(h / 2) * (p.A - p.B) * ω 0
          | 2, 2 => p.C)
        (-(h / 2) • hatMatrix p.g)
        ((h / 2) • hatMatrix γ)
        (1 - (h / 2) • hatMatrix ω) := rfl

/-- Right-hand side vector `b(ω, γ; h) ∈ ℝ⁶` of the one-step HK linear system. -/
noncomputable def eulerPoissonHKRhs (p : TopParams) (h : ℝ) (ω γ : Fin 3 → ℝ) :
    Fin 3 ⊕ Fin 3 → ℝ :=
  Sum.elim (angularMomentum p ω + (h / 2) • (γ ⨯₃ p.g)) γ

theorem eulerPoissonHKRhs_def (p : TopParams) (h : ℝ) (ω γ : Fin 3 → ℝ) :
    eulerPoissonHKRhs p h ω γ =
      Sum.elim (angularMomentum p ω + (h / 2) • (γ ⨯₃ p.g)) γ := rfl

/-- Equivalence between `IsEulerPoissonHKStep` and the explicit `6 × 6` linear system
`eulerPoissonHKMatrix p h ω γ *ᵥ (Sum.elim ω' γ') = eulerPoissonHKRhs p h ω γ`
(Sogo, Section 2.1: "gives `(ω^{n+1}, γ^{n+1})` from `(ω^n, γ^n)` all six components in one step
by linear algebra"). -/
theorem isEulerPoissonHKStep_iff_linearSystem (p : TopParams) (h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) :
    IsEulerPoissonHKStep p h ω γ ω' γ' ↔
      (eulerPoissonHKMatrix p h ω γ).mulVec (Sum.elim ω' γ') = eulerPoissonHKRhs p h ω γ := by
  constructor
  · rintro ⟨h0, h1, h2, g0, g1, g2⟩
    refine funext fun
      | Sum.inl 0 | Sum.inl 1 | Sum.inl 2 => ?_
      | Sum.inr 0 | Sum.inr 1 | Sum.inr 2 => ?_
    all_goals
      simp only [eulerPoissonHKMatrix, eulerPoissonHKRhs, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_three, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.of_apply, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply, hatMatrix_def,
        Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        angularMomentum_def, cross_apply, cons_val]
      try simp only [Fin.isValue, ite_true, ite_false, Fin.reduceEq]
      linarith
  · intro heq
    have hc : ∀ x, ((eulerPoissonHKMatrix p h ω γ).mulVec (Sum.elim ω' γ')) x =
        eulerPoissonHKRhs p h ω γ x := fun x ↦ congr_fun heq x
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have h0 := hc (Sum.inl 0)
      simp only [eulerPoissonHKMatrix, eulerPoissonHKRhs, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_three, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Matrix.smul_apply, hatMatrix_def,
        Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        angularMomentum_def, cross_apply, cons_val] at h0; linarith
    · have h1 := hc (Sum.inl 1)
      simp only [eulerPoissonHKMatrix, eulerPoissonHKRhs, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_three, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Matrix.smul_apply, hatMatrix_def,
        Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        angularMomentum_def, cross_apply, cons_val] at h1; linarith
    · have h2 := hc (Sum.inl 2)
      simp only [eulerPoissonHKMatrix, eulerPoissonHKRhs, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_three, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.of_apply, Matrix.smul_apply, hatMatrix_def,
        Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        angularMomentum_def, cross_apply, cons_val] at h2; linarith
    · have g0 := hc (Sum.inr 0)
      simp only [eulerPoissonHKMatrix, eulerPoissonHKRhs, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_three, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.of_apply, hatMatrix_def, Sum.elim_inl, Sum.elim_inr, smul_eq_mul,
        Fin.isValue, ite_true, ite_false, Fin.reduceEq] at g0; linarith
    · have g1 := hc (Sum.inr 1)
      simp only [eulerPoissonHKMatrix, eulerPoissonHKRhs, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_three, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.of_apply, hatMatrix_def, Sum.elim_inl, Sum.elim_inr, smul_eq_mul,
        Fin.isValue, ite_true, ite_false, Fin.reduceEq] at g1; linarith
    · have g2 := hc (Sum.inr 2)
      simp only [eulerPoissonHKMatrix, eulerPoissonHKRhs, Matrix.mulVec, dotProduct,
        Fintype.sum_sum_type, Fin.sum_univ_three, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.sub_apply, Matrix.one_apply, Matrix.smul_apply,
        Matrix.of_apply, hatMatrix_def, Sum.elim_inl, Sum.elim_inr, smul_eq_mul,
        Fin.isValue, ite_true, ite_false, Fin.reduceEq] at g2; linarith

/-- Explicit counterexample showing that the general Euler–Poisson HK scheme breaks all three
conservation laws (`γ²`, `m · γ`, and `E`) simultaneously (Sogo, Section 2.1), even for a
physical Kowalevski top (`A = B = 2, C = 1, g = (1, 0, 0)`) starting on the unit sphere `γ² = 1`.
-/
theorem exists_eulerPoissonHKStep_breaks_all_three_invariants :
    ∃ (p : TopParams) (h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ),
      0 < p.A ∧ 0 < p.B ∧ 0 < p.C ∧ 0 < h ∧ γ ⬝ᵥ γ = 1 ∧
      IsEulerPoissonHKStep p h ω γ ω' γ' ∧
      γ' ⬝ᵥ γ' ≠ γ ⬝ᵥ γ ∧
      angularMomentum p ω' ⬝ᵥ γ' ≠ angularMomentum p ω ⬝ᵥ γ ∧
      totalEnergy p ω' γ' ≠ totalEnergy p ω γ := by
  -- Physical Kowalevski top: A = B = 2, C = 1, g = (1, 0, 0), h = 1.
  -- Initial state: γ = (0, 0, 1) (so γ² = 1), ω = (1, 0, 0).
  -- Exact HK solution: ω' = (1, 1/2, -2/5), γ' = (-1/4, 4/5, 3/5).
  refine ⟨⟨2, 2, 1, ![1, 0, 0]⟩, 1, ![1, 0, 0], ![0, 0, 1],
    ![1, 1 / 2, -2 / 5], ![-1 / 4, 4 / 5, 3 / 5],
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num [vec3_dotProduct], ?_, ?_, ?_, ?_⟩
  · simp only [IsEulerPoissonHKStep, cons_val]
    norm_num
  · simp only [vec3_dotProduct, cons_val]
    norm_num
  · simp only [angularMomentum_def, vec3_dotProduct, cons_val]
    norm_num
  · simp only [totalEnergy_def, angularMomentum_def, vec3_dotProduct, cons_val]
    norm_num

/-- Erratum witness for the printed sixth equation of `\label{dEulerPoisson}`
(`dKgeneric.tex`, line 236): the literal printed system has
`γ₃' - γ₃ = (h/2)(γ₁' ω₂ + γ₁ ω₂' - γ₂' ω₁ - γ₁ ω₂')` as its sixth equation.
For the physical rigid body `p = (1, 1, 1, 0)` with `h = 2 > 0`, unit gravity vector
`γ = (1, 0, 0)`, `ω = ω' = (0, 1, 0)`, and `γ' = (1/2, 0, 1/2)`, all six printed equations
hold, yet the time-reversed sixth equation (`h ↦ -h`, `(ω, γ) ↔ (ω', γ')`) fails
(`-1/2 ≠ -1`). Replacing the final term with `- γ₂ ω₁'` restores exact time-reversal symmetry. -/
theorem exists_printed_dEulerPoisson_not_timeReversal :
    ∃ (p : TopParams) (h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ),
      0 < p.A ∧ 0 < p.B ∧ 0 < p.C ∧ 0 < h ∧ γ ⬝ᵥ γ = 1 ∧
      p.A * (ω' 0 - ω 0) = (h / 2) * (p.B - p.C) * (ω' 1 * ω 2 + ω 1 * ω' 2) +
        (h / 2) * (p.g 2 * (γ' 1 + γ 1) - p.g 1 * (γ' 2 + γ 2)) ∧
      p.B * (ω' 1 - ω 1) = (h / 2) * (p.C - p.A) * (ω' 2 * ω 0 + ω 2 * ω' 0) +
        (h / 2) * (p.g 0 * (γ' 2 + γ 2) - p.g 2 * (γ' 0 + γ 0)) ∧
      p.C * (ω' 2 - ω 2) = (h / 2) * (p.A - p.B) * (ω' 0 * ω 1 + ω 0 * ω' 1) +
        (h / 2) * (p.g 1 * (γ' 0 + γ 0) - p.g 0 * (γ' 1 + γ 1)) ∧
      γ' 0 - γ 0 = (h / 2) * (γ' 1 * ω 2 + γ 1 * ω' 2 - γ' 2 * ω 1 - γ 2 * ω' 1) ∧
      γ' 1 - γ 1 = (h / 2) * (γ' 2 * ω 0 + γ 2 * ω' 0 - γ' 0 * ω 2 - γ 0 * ω' 2) ∧
      γ' 2 - γ 2 = (h / 2) * (γ' 0 * ω 1 + γ 0 * ω' 1 - γ' 1 * ω 0 - γ 0 * ω' 1) ∧
      γ 2 - γ' 2 ≠ ((-h) / 2) * (γ 0 * ω' 1 + γ' 0 * ω 1 - γ 1 * ω' 0 - γ' 0 * ω 1) := by
  refine ⟨⟨1, 1, 1, 0⟩, 2, ![0, 1, 0], ![1, 0, 0], ![0, 1, 0], ![1 / 2, 0, 1 / 2],
    by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num [vec3_dotProduct], ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  all_goals
    simp only [cons_val, Pi.zero_apply]
    norm_num

/-! ### 2. Lagrange and Kowalevski Specializations of the HK Scheme (Section 2.2) -/

/-- The Lagrange top specialization (`A = B`, `g = (0, 0, g₃)`) of the Euler–Poisson HK scheme
(Sogo, Section 2.2). -/
def IsLagrangeHKStep (A C g₃ h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) : Prop :=
  IsEulerPoissonHKStep ⟨A, A, C, ![0, 0, g₃]⟩ h ω γ ω' γ'

theorem isLagrangeHKStep_def (A C g₃ h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) :
    IsLagrangeHKStep A C g₃ h ω γ ω' γ' ↔
      IsEulerPoissonHKStep ⟨A, A, C, ![0, 0, g₃]⟩ h ω γ ω' γ' := Iff.rfl

/-- In the Lagrange top HK scheme, `ω₃` is conserved exactly whenever `C ≠ 0`. -/
theorem IsLagrangeHKStep.omega3_eq {A C g₃ h : ℝ} {ω γ ω' γ' : Fin 3 → ℝ}
    (hl : IsLagrangeHKStep A C g₃ h ω γ ω' γ') (hC : C ≠ 0) :
    ω' 2 = ω 2 := by
  have h2 := hl.2.2.1
  simp only [cons_val, sub_self, mul_zero, zero_mul, add_zero] at h2
  have hsub : ω' 2 - ω 2 = 0 := (mul_eq_zero.mp h2).resolve_left hC
  linarith

/-- General Kowalevski top specialization (`A = B = 2C`, `g = (g₀, 0, 0)`) of the Euler–Poisson HK
scheme (Sogo, Section 2.2, line 253). -/
def IsKowalevskiGeneralHKStep (C g₀ h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) : Prop :=
  IsEulerPoissonHKStep ⟨2 * C, 2 * C, C, ![g₀, 0, 0]⟩ h ω γ ω' γ'

theorem isKowalevskiGeneralHKStep_def (C g₀ h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) :
    IsKowalevskiGeneralHKStep C g₀ h ω γ ω' γ' ↔
      IsEulerPoissonHKStep ⟨2 * C, 2 * C, C, ![g₀, 0, 0]⟩ h ω γ ω' γ' := Iff.rfl

/-- Time-reversal symmetry of the general Kowalevski HK scheme. -/
theorem isKowalevskiGeneralHKStep_timeReversal (C g₀ h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) :
    IsKowalevskiGeneralHKStep C g₀ (-h) ω' γ' ω γ ↔
      IsKowalevskiGeneralHKStep C g₀ h ω γ ω' γ' :=
  isEulerPoissonHKStep_timeReversal ⟨2 * C, 2 * C, C, ![g₀, 0, 0]⟩ h ω γ ω' γ'

/-- Normalized Kowalevski top specialization (`A = B = 2`, `C = 1`, `g = (c₀, 0, 0)`) of the
Euler–Poisson HK scheme (Sogo, Section 2.2 and Section 3.2.1). -/
def IsKowalevskiHKStep (c₀ h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) : Prop :=
  IsEulerPoissonHKStep ⟨2, 2, 1, ![c₀, 0, 0]⟩ h ω γ ω' γ'

theorem isKowalevskiHKStep_def (c₀ h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) :
    IsKowalevskiHKStep c₀ h ω γ ω' γ' ↔
      IsEulerPoissonHKStep ⟨2, 2, 1, ![c₀, 0, 0]⟩ h ω γ ω' γ' := Iff.rfl

/-- Time-reversal symmetry of the normalized Kowalevski HK scheme. -/
theorem isKowalevskiHKStep_timeReversal (c₀ h : ℝ) (ω γ ω' γ' : Fin 3 → ℝ) :
    IsKowalevskiHKStep c₀ (-h) ω' γ' ω γ ↔ IsKowalevskiHKStep c₀ h ω γ ω' γ' :=
  isEulerPoissonHKStep_timeReversal ⟨2, 2, 1, ![c₀, 0, 0]⟩ h ω γ ω' γ'

/-! ### 3. Discrete Lagrange Top in the Bobenko–Suris (BS) Inertial-Frame Scheme -/

/-- One step of the dimensionless inertial-frame Bobenko–Suris (BS) / Sogo scheme for the
discrete Lagrange top (Sogo, Section 2.3, eqs. (2.2)–(2.3)):
- `m' - m = h (p × a)`,
- `a' - a = (h / 2) m' × (a' + a)`. -/
def IsLagrangeBSStep (p : Fin 3 → ℝ) (h : ℝ) (m a m' a' : Fin 3 → ℝ) : Prop :=
  m' - m = h • (p ⨯₃ a) ∧
  a' - a = (h / 2) • (m' ⨯₃ (a' + a))

theorem isLagrangeBSStep_def (p : Fin 3 → ℝ) (h : ℝ) (m a m' a' : Fin 3 → ℝ) :
    IsLagrangeBSStep p h m a m' a' ↔
      m' - m = h • (p ⨯₃ a) ∧ a' - a = (h / 2) • (m' ⨯₃ (a' + a)) := Iff.rfl

/-- Explicit two-step solver for the BS discrete Lagrange top (Sogo, Section 2.3):
first `m' = m + h (p × a)`, then `a' = cayleyStep a (-(h / 2) • m')`. -/
noncomputable def lagrangeBSStep (p : Fin 3 → ℝ) (h : ℝ) (m a : Fin 3 → ℝ) :
    (Fin 3 → ℝ) × (Fin 3 → ℝ) :=
  let m' := m + h • (p ⨯₃ a)
  (m', cayleyStep a (-(h / 2) • m'))

theorem lagrangeBSStep_def (p : Fin 3 → ℝ) (h : ℝ) (m a : Fin 3 → ℝ) :
    lagrangeBSStep p h m a =
      (m + h • (p ⨯₃ a), cayleyStep a (-(h / 2) • (m + h • (p ⨯₃ a)))) := rfl

/-- Exact equivalence between the BS Lagrange difference equations (2.2)–(2.3) and the explicit
two-step Cayley solver `lagrangeBSStep`. -/
theorem isLagrangeBSStep_iff_eq_lagrangeBSStep (p : Fin 3 → ℝ) (h : ℝ) (m a m' a' : Fin 3 → ℝ) :
    IsLagrangeBSStep p h m a m' a' ↔ (m', a') = lagrangeBSStep p h m a := by
  rw [IsLagrangeBSStep, lagrangeBSStep_def, Prod.mk.injEq]
  constructor
  · rintro ⟨hm, ha⟩
    have hm' : m' = m + h • (p ⨯₃ a) := eq_add_of_sub_eq' hm
    refine ⟨hm', ?_⟩
    rw [← hm', ← sub_eq_add_cross_iff_eq_cayleyStep, ha, neg_smul, map_neg, LinearMap.map_smul,
      ← smul_neg, cross_anticomm]
  · rintro ⟨hm', ha'⟩
    refine ⟨?_, ?_⟩
    · rw [hm']; abel
    · rw [← hm'] at ha'
      have hsub := (sub_eq_add_cross_iff_eq_cayleyStep a a' (-(h / 2) • m')).mpr ha'
      rw [hsub, neg_smul, map_neg, LinearMap.map_smul, ← smul_neg, cross_anticomm]

/-- Modified discrete energy of the BS Lagrange top (Sogo, eq. (2.7)):
`E(m, a) = (1/2) m² + a · p + (h/2) (a × m) · p`. -/
noncomputable def lagrangeBSEnergy (p : Fin 3 → ℝ) (h : ℝ) (m a : Fin 3 → ℝ) : ℝ :=
  (1 / 2 : ℝ) * (m ⬝ᵥ m) + a ⬝ᵥ p + (h / 2) * ((a ⨯₃ m) ⬝ᵥ p)

theorem lagrangeBSEnergy_def (p : Fin 3 → ℝ) (h : ℝ) (m a : Fin 3 → ℝ) :
    lagrangeBSEnergy p h m a =
      (1 / 2 : ℝ) * (m ⬝ᵥ m) + a ⬝ᵥ p + (h / 2) * ((a ⨯₃ m) ⬝ᵥ p) := rfl

/-- Conservation law 1 for the BS discrete Lagrange top (Sogo, eq. (2.4)):
`(a')² = a²` (in particular `a² = 1` is preserved). -/
theorem IsLagrangeBSStep.axis_sq_eq {p : Fin 3 → ℝ} {h : ℝ} {m a m' a' : Fin 3 → ℝ}
    (hbs : IsLagrangeBSStep p h m a m' a') :
    a' ⬝ᵥ a' = a ⬝ᵥ a := by
  have ha : a' - a = (a' + a) ⨯₃ (-(h / 2) • m') := by
    rw [hbs.2, neg_smul, map_neg, LinearMap.map_smul, ← smul_neg, cross_anticomm]
  exact dot_self_eq_of_sub_eq_add_cross ha

/-- Conservation law 2 for the BS discrete Lagrange top (Sogo, eq. (2.5)):
`m' · p = m · p`. -/
theorem IsLagrangeBSStep.angularMomentum_dot_gravity_eq {p : Fin 3 → ℝ} {h : ℝ}
    {m a m' a' : Fin 3 → ℝ} (hbs : IsLagrangeBSStep p h m a m' a') :
    m' ⬝ᵥ p = m ⬝ᵥ p := by
  have h1 : (m' - m) ⬝ᵥ p = 0 := by
    rw [hbs.1, smul_dotProduct, dotProduct_comm, dot_self_cross, smul_zero]
  rw [sub_dotProduct] at h1
  linarith

/-- Conservation law 3 for the BS discrete Lagrange top (Sogo, eq. (2.6)):
`m' · a' = m · a`. -/
theorem IsLagrangeBSStep.angularMomentum_dot_axis_eq {p : Fin 3 → ℝ} {h : ℝ}
    {m a m' a' : Fin 3 → ℝ} (hbs : IsLagrangeBSStep p h m a m' a') :
    m' ⬝ᵥ a' = m ⬝ᵥ a := by
  have h1 : m' ⬝ᵥ (a' - a) = 0 := by
    rw [hbs.2, dotProduct_smul, dot_self_cross, smul_zero]
  have h2 : (m' - m) ⬝ᵥ a = 0 := by
    rw [hbs.1, smul_dotProduct, dotProduct_comm, dot_cross_self, smul_zero]
  rw [dotProduct_sub] at h1
  rw [sub_dotProduct] at h2
  linarith

/-- Conservation law 4 for the BS discrete Lagrange top (Sogo, eq. (2.7)):
`E(m', a') = E(m, a)` where `E(m, a) = (1/2) m² + a · p + (h/2)(a × m) · p`. -/
theorem IsLagrangeBSStep.energy_eq {p : Fin 3 → ℝ} {h : ℝ} {m a m' a' : Fin 3 → ℝ}
    (hbs : IsLagrangeBSStep p h m a m' a') :
    lagrangeBSEnergy p h m' a' = lagrangeBSEnergy p h m a := by
  have hm : m' = m + h • (p ⨯₃ a) := eq_add_of_sub_eq' hbs.1
  have ha : (a' - a) ⬝ᵥ p = ((h / 2) • (m' ⨯₃ (a' + a))) ⬝ᵥ p := by rw [hbs.2]
  have hdot_a : a' ⬝ᵥ p - a ⬝ᵥ p = (a' - a) ⬝ᵥ p := (sub_dotProduct a' a p).symm
  rw [lagrangeBSEnergy, lagrangeBSEnergy, ← sub_eq_zero]
  have h1 : (1 / 2 : ℝ) * (m' ⬝ᵥ m' - m ⬝ᵥ m) + (a' ⬝ᵥ p - a ⬝ᵥ p) +
      (h / 2) * ((a' ⨯₃ m') ⬝ᵥ p - (a ⨯₃ m) ⬝ᵥ p) =
      (1 / 2 : ℝ) * (m' ⬝ᵥ m' - m ⬝ᵥ m) + ((h / 2) • (m' ⨯₃ (a' + a))) ⬝ᵥ p +
        (h / 2) * ((a' ⨯₃ m') ⬝ᵥ p - (a ⨯₃ m) ⬝ᵥ p) := by
    rw [hdot_a, ha]
  calc
    (1 / 2 : ℝ) * (m' ⬝ᵥ m') + a' ⬝ᵥ p + (h / 2) * ((a' ⨯₃ m') ⬝ᵥ p) -
        ((1 / 2 : ℝ) * (m ⬝ᵥ m) + a ⬝ᵥ p + (h / 2) * ((a ⨯₃ m) ⬝ᵥ p))
        = (1 / 2 : ℝ) * (m' ⬝ᵥ m' - m ⬝ᵥ m) + (a' ⬝ᵥ p - a ⬝ᵥ p) +
            (h / 2) * ((a' ⨯₃ m') ⬝ᵥ p - (a ⨯₃ m) ⬝ᵥ p) := by ring
    _ = (1 / 2 : ℝ) * (m' ⬝ᵥ m' - m ⬝ᵥ m) + ((h / 2) • (m' ⨯₃ (a' + a))) ⬝ᵥ p +
          (h / 2) * ((a' ⨯₃ m') ⬝ᵥ p - (a ⨯₃ m) ⬝ᵥ p) := h1
    _ = 0 := by
      rw [hm]
      simp only [vec3_dotProduct, cross_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, cons_val]
      ring

/-- Non-steady intended-domain witness for `IsLagrangeBSStep` on the unit sphere (`p = e_z`,
`a = (1, 0, 0)`, `a² = 1`, `h = 1`, `m = (1, 0, 0)`), verifying `a' ≠ a` and `m' ≠ m` alongside
all four conservation laws. -/
theorem exists_lagrangeBSStep_nonsteady :
    ∃ (p : Fin 3 → ℝ) (h : ℝ) (m a m' a' : Fin 3 → ℝ),
      p ⬝ᵥ p = 1 ∧ a ⬝ᵥ a = 1 ∧ 0 < h ∧ m' ≠ m ∧ a' ≠ a ∧
      IsLagrangeBSStep p h m a m' a' := by
  let p : Fin 3 → ℝ := ![0, 0, 1]
  let m : Fin 3 → ℝ := ![1, 0, 0]
  let a : Fin 3 → ℝ := ![1, 0, 0]
  let res := lagrangeBSStep p 1 m a
  have hstep : IsLagrangeBSStep p 1 m a res.1 res.2 :=
    (isLagrangeBSStep_iff_eq_lagrangeBSStep p 1 m a res.1 res.2).mpr rfl
  refine ⟨p, 1, m, a, res.1, res.2, by norm_num [p, vec3_dotProduct],
    by norm_num [a, vec3_dotProduct], by norm_num, ?_, ?_, hstep⟩
  · intro heq
    have h1 := congr_fun hstep.1 1
    rw [heq] at h1
    simp only [m, p, a, cross_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, cons_val] at h1
    norm_num at h1
  · intro heq
    have h2 := congr_fun hstep.2 2
    rw [heq] at h2
    have hm1 : res.1 = m + (1 : ℝ) • (p ⨯₃ a) := eq_add_of_sub_eq' hstep.1
    rw [hm1] at h2
    simp only [m, p, a, cross_apply, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
      cons_val] at h2
    norm_num at h2

end Papers.arxiv_2309_11746.RigidBody
