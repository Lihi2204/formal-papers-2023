module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zixuan Feng, "Spin Statistics and Field
   Equations for any Spin", arXiv:2304.11394 (v1), https://arxiv.org/abs/2304.11394v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_11394.CausalityAnalysis
public import Papers.arxiv_2304_11394.EqualTimeLimit
public import Papers.arxiv_2304_11394.FockAlgebra
public import Papers.arxiv_2304_11394.FockFreeField
public import Papers.arxiv_2304_11394.LorentzMeasure
public import Papers.arxiv_2304_11394.PauliJordan
public import Papers.arxiv_2304_11394.Spacetime
public import Papers.arxiv_2304_11394.SpinSum

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Microscopic Causality and the Spin-Statistics Theorem

This module formalizes Axiom 1 (Poincaré and Lorentz transformation of quantum fields, both
smeared on Schwartz space and pointwise), Lemma 3.1 (reduction of spacelike vanishing to
equal-time vanishing), Axiom 2 (`SatisfiesMicroscopicCausality`) on concrete Fock-space free
fields, the un-baked equal-time field commutator distribution `fieldCommutatorEqualTimeDist`, its
connection via equal-time mollification to `SatisfiesEqualTimeCausality` and
`equalTimeCommutatorDist`, the massive irreducible spin-statistics theorem (Theorem 3.2, with the
sharp unit-modulus condition `‖c‖ = 1` on the relative particle/antiparticle constant), the
Section 3 spin examples, and the canonical field normalization from Zixuan Feng, *Spin Statistics
and Field Equations for any Spin* (`arXiv:2304.11394v1`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `IsPoincareCovariantField`, `IsPoincareCovariantAdjointField`,
  `fockFreeField_isPoincareCovariant`, `fockFreeFieldAdjoint_isPoincareCovariant`,
  `gradedBracket_poincareSchwartz`: smeared Axiom 1 for operator-valued Schwartz distributions and
  its verification on `fockFreeField`.
* `IsLorentzCovariantField`, `IsLorentzCovariantAdjointField`, `gradedBracket_lorentzMatrix`,
  `lemma_3_1_equal_time_sufficient`: pointwise Lorentz transformation law and Lemma 3.1 reducing
  spacelike vanishing to equal-time vanishing.
* `SatisfiesMicroscopicCausality`, `fieldCommutatorEqualTimeDist`, `SatisfiesEqualTimeCausality`,
  `fieldCommutatorEqualTimeDist_eq_equalTimeCommutatorDist`, `satisfiesEqualTimeCausality_iff`,
  `satisfiesMicroscopicCausality_iff_equalTime`, `satisfiesMicroscopicCausality_iff`: 4D
  microscopic causality on concrete Fock free fields and its equivalence via the `ε → 0⁺`
  equal-time limit with `κ^{AB} (κ^{CD})* = σ (-1)^{2A + 2D} λ^{AB} (λ^{CD})*`.
* `diagonal_causality_iff`, `off_diagonal_ratio`, `off_diagonal_lam_eq`,
  `spin_statistics_theorem`, `spin_statistics_theorem_all_reps`: the diagonal spin-statistics
  selection rule, the off-diagonal ratio identity, and the repaired Theorem 3.2 for
  `SatisfiesMicroscopicCausality` (including the necessary and sufficient condition `‖c‖ = 1`).
* `example_massive_scalar_boson`, `example_massive_vector_boson_spin0`,
  `example_massive_vector_boson_spin1`, `example_massive_weyl_left_fermion`,
  `example_massive_weyl_right_fermion`,
  `canonical_normalization_satisfiesMicroscopicCausality`,
  `canonical_normalization_satisfiesEqualTimeCausality`, `exists_causal_canonical_family`:
  Section 3 spin examples invoking `spin_statistics_theorem` and canonical causal
  Poincaré-covariant Fock free-field witnesses.

## Source correspondence

* `main.tex` (`arXiv:2304.11394v1`):
  * Section 1 (`L148–L230`): Axiom 1 (Poincaré/Lorentz transformation of fields), Axiom 2
    (microscopic causality), and canonical normalization `κ = 1`, `λ = (-1)^{2B}`.
  * Section 3 (`L604–L707`): Lemma 3.1, mass-shell parity relations, equal-time commutator
    distribution, causality algebraic criterion, diagonal and off-diagonal steps, Theorem 3.2
    (spin statistics for massive irreducible fields), examples, and canonical normalization.
-/

public section

noncomputable section

open Matrix Complex MeasureTheory Filter Topology Real
open scoped Matrix ComplexConjugate FourierTransform RealInnerProductSpace SchwartzMap

namespace Papers.arxiv_2304_11394

/-! ### 1. Axiom 1 (Smeared Poincaré and Pointwise Lorentz Field Covariance) -/

/-- **Axiom 1 (smeared Poincaré form)** for a spin-`(dA/2, dB/2)` operator-valued distribution
`ψ : 𝓢(ℝ⁴, ℂ) → Fin (dA + 1) × Fin (dB + 1) → A`:
`U₀(Λ, a)⁻¹ ψ_r((Λ, a) · f) U₀(Λ, a) = ∑ r', D^{A,B}(Λ)_{r, r'} ψ_{r'}(f)`. -/
def IsPoincareCovariantField {A : Type*} [Ring A] [Algebra ℂ A] (dA dB : ℕ)
    (U₀ : Matrix.SpecialLinearGroup (Fin 2) ℂ → (Fin 4 → ℝ) → Aˣ)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ) → Fin (dA + 1) × Fin (dB + 1) → A) : Prop :=
  ∀ (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a : Fin 4 → ℝ)
    (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (r : Fin (dA + 1) × Fin (dB + 1)),
    (↑(U₀ Λ a)⁻¹ : A) * ψ (poincareSchwartz Λ a f) r * (U₀ Λ a : A) =
      ∑ r', repABMatrix dA dB Λ r r' • ψ f r'

/-- Definitional unfolding of `IsPoincareCovariantField`. -/
theorem isPoincareCovariantField_def {A : Type*} [Ring A] [Algebra ℂ A] (dA dB : ℕ)
    (U₀ : Matrix.SpecialLinearGroup (Fin 2) ℂ → (Fin 4 → ℝ) → Aˣ)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ) → Fin (dA + 1) × Fin (dB + 1) → A) :
    IsPoincareCovariantField dA dB U₀ ψ =
      ∀ (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a : Fin 4 → ℝ)
        (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (r : Fin (dA + 1) × Fin (dB + 1)),
        (↑(U₀ Λ a)⁻¹ : A) * ψ (poincareSchwartz Λ a f) r * (U₀ Λ a : A) =
          ∑ r', repABMatrix dA dB Λ r r' • ψ f r' := by
  rfl

/-- Characterization of `IsPoincareCovariantField`. -/
theorem isPoincareCovariantField_iff {A : Type*} [Ring A] [Algebra ℂ A] (dA dB : ℕ)
    (U₀ : Matrix.SpecialLinearGroup (Fin 2) ℂ → (Fin 4 → ℝ) → Aˣ)
    (ψ : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ) → Fin (dA + 1) × Fin (dB + 1) → A) :
    IsPoincareCovariantField dA dB U₀ ψ ↔
      ∀ (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a : Fin 4 → ℝ)
        (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (r : Fin (dA + 1) × Fin (dB + 1)),
        (↑(U₀ Λ a)⁻¹ : A) * ψ (poincareSchwartz Λ a f) r * (U₀ Λ a : A) =
          ∑ r', repABMatrix dA dB Λ r r' • ψ f r' := by
  exact Iff.rfl

/-- **Axiom 1 (smeared Poincaré adjoint form)** for `ψ†`:
`U₀(Λ, a)⁻¹ ψ†_s((Λ, a) · g) U₀(Λ, a) = ∑ s', (D^{C,D}(Λ)ᴴ)_{s', s} ψ†_{s'}(g)`. -/
def IsPoincareCovariantAdjointField {A : Type*} [Ring A] [Algebra ℂ A] (dC dD : ℕ)
    (U₀ : Matrix.SpecialLinearGroup (Fin 2) ℂ → (Fin 4 → ℝ) → Aˣ)
    (ψDag : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ) → Fin (dC + 1) × Fin (dD + 1) → A) : Prop :=
  ∀ (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a : Fin 4 → ℝ)
    (g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (s : Fin (dC + 1) × Fin (dD + 1)),
    (↑(U₀ Λ a)⁻¹ : A) * ψDag (poincareSchwartz Λ a g) s * (U₀ Λ a : A) =
      ∑ s', (repABMatrix dC dD Λ)ᴴ s' s • ψDag g s'

/-- Definitional unfolding of `IsPoincareCovariantAdjointField`. -/
theorem isPoincareCovariantAdjointField_def {A : Type*} [Ring A] [Algebra ℂ A] (dC dD : ℕ)
    (U₀ : Matrix.SpecialLinearGroup (Fin 2) ℂ → (Fin 4 → ℝ) → Aˣ)
    (ψDag : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ) → Fin (dC + 1) × Fin (dD + 1) → A) :
    IsPoincareCovariantAdjointField dC dD U₀ ψDag =
      ∀ (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a : Fin 4 → ℝ)
        (g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (s : Fin (dC + 1) × Fin (dD + 1)),
        (↑(U₀ Λ a)⁻¹ : A) * ψDag (poincareSchwartz Λ a g) s * (U₀ Λ a : A) =
          ∑ s', (repABMatrix dC dD Λ)ᴴ s' s • ψDag g s' := by
  rfl

/-- Characterization of `IsPoincareCovariantAdjointField`. -/
theorem isPoincareCovariantAdjointField_iff {A : Type*} [Ring A] [Algebra ℂ A] (dC dD : ℕ)
    (U₀ : Matrix.SpecialLinearGroup (Fin 2) ℂ → (Fin 4 → ℝ) → Aˣ)
    (ψDag : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ) → Fin (dC + 1) × Fin (dD + 1) → A) :
    IsPoincareCovariantAdjointField dC dD U₀ ψDag ↔
      ∀ (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a : Fin 4 → ℝ)
        (g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) (s : Fin (dC + 1) × Fin (dD + 1)),
        (↑(U₀ Λ a)⁻¹ : A) * ψDag (poincareSchwartz Λ a g) s * (U₀ Λ a : A) =
          ∑ s', (repABMatrix dC dD Λ)ᴴ s' s • ψDag g s' := by
  exact Iff.rfl

/-- Concrete verification of smeared Axiom 1 (`IsPoincareCovariantField`) on `fockFreeField`. -/
theorem fockFreeField_isPoincareCovariant {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (isBoson : Bool) {u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    (hu : IsRestIntertwiner dA dB dj u) (κ lam : ℂ) :
    IsPoincareCovariantField dA dB (poincareFockRep hm dj isBoson)
      (fockFreeField hm isBoson u κ lam) :=
  fun Λ a f r ↦ fockFreeField_poincare hm isBoson hu κ lam Λ a f r

/-- Concrete verification of smeared Axiom 1 (`IsPoincareCovariantAdjointField`) on
`fockFreeFieldAdjoint`. -/
theorem fockFreeFieldAdjoint_isPoincareCovariant {dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (isBoson : Bool) {u : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (hu : IsRestIntertwiner dC dD dj u) (κ lam : ℂ) :
    IsPoincareCovariantAdjointField dC dD (poincareFockRep hm dj isBoson)
      (fockFreeFieldAdjoint hm isBoson u κ lam) :=
  fun Λ a g s ↦ fockFreeFieldAdjoint_poincare hm isBoson hu κ lam Λ a g s

private theorem poincareSchwartz_inv_cancel (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (a : Fin 4 → ℝ) (f : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)) :
    poincareSchwartz Λ⁻¹ (-(lorentzMatrix Λ⁻¹ *ᵥ a)) (poincareSchwartz Λ a f) = f := by
  have hcomp := congrArg (fun T ↦ T f)
    (poincareSchwartz_mul Λ⁻¹ Λ (-(lorentzMatrix Λ⁻¹ *ᵥ a)) a)
  rw [ContinuousLinearMap.comp_apply] at hcomp
  rw [← hcomp, inv_mul_cancel, add_neg_cancel]
  ext x
  rw [poincareSchwartz_apply]
  congr 1
  apply WithLp.ofLp_injective
  simp

/-- **Smeared Poincaré covariance of field (anti)commutators**: under Axiom 1 and a Poincaré
unitary representation `U₀`, `[ψ_r(f), ψ†_s(g)]_∓` transforms covariantly under
`poincareSchwartz Λ a`. -/
theorem gradedBracket_poincareSchwartz {A : Type*} [Ring A] [Algebra ℂ A]
    {dA dB dC dD : ℕ} {U₀ : Matrix.SpecialLinearGroup (Fin 2) ℂ → (Fin 4 → ℝ) → Aˣ}
    (hU₀_one : U₀ 1 0 = 1)
    (hU₀_mul : ∀ Λ₁ Λ₂ a₁ a₂,
      U₀ (Λ₁ * Λ₂) (lorentzMatrix Λ₁ *ᵥ a₂ + a₁) = U₀ Λ₁ a₁ * U₀ Λ₂ a₂)
    {ψ : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ) → Fin (dA + 1) × Fin (dB + 1) → A}
    {ψDag : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ) → Fin (dC + 1) × Fin (dD + 1) → A}
    (hψ : IsPoincareCovariantField dA dB U₀ ψ)
    (hψDag : IsPoincareCovariantAdjointField dC dD U₀ ψDag)
    (σ : ℂ) (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (a : Fin 4 → ℝ)
    (f g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ))
    (r : Fin (dA + 1) × Fin (dB + 1)) (s : Fin (dC + 1) × Fin (dD + 1)) :
    gradedBracket σ (ψ f r) (ψDag g s) =
      (↑(U₀ Λ a)⁻¹ : A) *
        (∑ r', ∑ s',
          repABMatrix dA dB Λ⁻¹ r r' •
            ((repABMatrix dC dD Λ⁻¹)ᴴ s' s •
              gradedBracket σ (ψ (poincareSchwartz Λ a f) r')
                (ψDag (poincareSchwartz Λ a g) s'))) *
        (U₀ Λ a : A) := by
  have hUinv : U₀ Λ⁻¹ (-(lorentzMatrix Λ⁻¹ *ᵥ a)) = (U₀ Λ a)⁻¹ := by
    apply eq_inv_of_mul_eq_one_left
    have hm := (hU₀_mul Λ⁻¹ Λ (-(lorentzMatrix Λ⁻¹ *ᵥ a)) a).symm
    simpa [inv_mul_cancel, add_neg_cancel, hU₀_one] using hm
  have h1 := hψ Λ⁻¹ (-(lorentzMatrix Λ⁻¹ *ᵥ a)) (poincareSchwartz Λ a f) r
  have h2 := hψDag Λ⁻¹ (-(lorentzMatrix Λ⁻¹ *ᵥ a)) (poincareSchwartz Λ a g) s
  rw [poincareSchwartz_inv_cancel, hUinv, inv_inv] at h1 h2
  have hψ_eq : ψ f r =
      (↑(U₀ Λ a)⁻¹ : A) *
        (∑ r', repABMatrix dA dB Λ⁻¹ r r' • ψ (poincareSchwartz Λ a f) r') *
        (U₀ Λ a : A) := by
    rw [← h1]
    calc ψ f r
        = ((↑(U₀ Λ a)⁻¹ : A) * (U₀ Λ a : A)) * ψ f r *
            ((↑(U₀ Λ a)⁻¹ : A) * (U₀ Λ a : A)) := by
          rw [Units.inv_mul, one_mul, mul_one]
      _ = (↑(U₀ Λ a)⁻¹ : A) * ((U₀ Λ a : A) * ψ f r * (↑(U₀ Λ a)⁻¹ : A)) *
            (U₀ Λ a : A) := by
          simp only [mul_assoc]
  have hψDag_eq : ψDag g s =
      (↑(U₀ Λ a)⁻¹ : A) *
        (∑ s', (repABMatrix dC dD Λ⁻¹)ᴴ s' s • ψDag (poincareSchwartz Λ a g) s') *
        (U₀ Λ a : A) := by
    rw [← h2]
    calc ψDag g s
        = ((↑(U₀ Λ a)⁻¹ : A) * (U₀ Λ a : A)) * ψDag g s *
            ((↑(U₀ Λ a)⁻¹ : A) * (U₀ Λ a : A)) := by
          rw [Units.inv_mul, one_mul, mul_one]
      _ = (↑(U₀ Λ a)⁻¹ : A) * ((U₀ Λ a : A) * ψDag g s * (↑(U₀ Λ a)⁻¹ : A)) *
            (U₀ Λ a : A) := by
          simp only [mul_assoc]
  rw [hψ_eq, hψDag_eq, ← gradedBracket_conj σ (U₀ Λ a)]
  congr 2
  rw [gradedBracket_sum_left]
  refine Finset.sum_congr rfl fun r' _ ↦ ?_
  rw [gradedBracket_sum_right]
  refine Finset.sum_congr rfl fun s' _ ↦ ?_
  rw [gradedBracket_smul_left, gradedBracket_smul_right]

/-- **Axiom 1** (Lorentz transformation law for a spin-`(dA/2, dB/2)` field `ψ`):
`U₀(Λ)⁻¹ ψ_a(Λ x) U₀(Λ) = ∑ a', D^{A,B}(Λ)_{a, a'} ψ_{a'}(x)`. -/
def IsLorentzCovariantField {A : Type*} [Ring A] [Algebra ℂ A] (dA dB : ℕ)
    (U₀ : Matrix.SpecialLinearGroup (Fin 2) ℂ →* Aˣ)
    (ψ : (Fin 4 → ℝ) → Fin (dA + 1) × Fin (dB + 1) → A) : Prop :=
  ∀ (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (x : Fin 4 → ℝ)
    (a : Fin (dA + 1) × Fin (dB + 1)),
    (↑(U₀ Λ)⁻¹ : A) * ψ (lorentzMatrix Λ *ᵥ x) a * (U₀ Λ : A) =
      ∑ a', repABMatrix dA dB Λ a a' • ψ x a'

/-- Definitional unfolding of `IsLorentzCovariantField`. -/
theorem isLorentzCovariantField_def {A : Type*} [Ring A] [Algebra ℂ A] (dA dB : ℕ)
    (U₀ : Matrix.SpecialLinearGroup (Fin 2) ℂ →* Aˣ)
    (ψ : (Fin 4 → ℝ) → Fin (dA + 1) × Fin (dB + 1) → A) :
    IsLorentzCovariantField dA dB U₀ ψ =
      ∀ (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (x : Fin 4 → ℝ)
        (a : Fin (dA + 1) × Fin (dB + 1)),
        (↑(U₀ Λ)⁻¹ : A) * ψ (lorentzMatrix Λ *ᵥ x) a * (U₀ Λ : A) =
          ∑ a', repABMatrix dA dB Λ a a' • ψ x a' := by
  rfl

/-- Characterization of `IsLorentzCovariantField`. -/
theorem isLorentzCovariantField_iff {A : Type*} [Ring A] [Algebra ℂ A] (dA dB : ℕ)
    (U₀ : Matrix.SpecialLinearGroup (Fin 2) ℂ →* Aˣ)
    (ψ : (Fin 4 → ℝ) → Fin (dA + 1) × Fin (dB + 1) → A) :
    IsLorentzCovariantField dA dB U₀ ψ ↔
      ∀ (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (x : Fin 4 → ℝ)
        (a : Fin (dA + 1) × Fin (dB + 1)),
        (↑(U₀ Λ)⁻¹ : A) * ψ (lorentzMatrix Λ *ᵥ x) a * (U₀ Λ : A) =
          ∑ a', repABMatrix dA dB Λ a a' • ψ x a' := by
  exact Iff.rfl

/-- **Axiom 1 (adjoint form)** (Lorentz transformation law for the adjoint field `ψ†`):
`U₀(Λ)⁻¹ ψ†_b(Λ y) U₀(Λ) = ∑ b', (D^{C,D}(Λ)ᴴ)_{b', b} ψ†_{b'}(y)`. -/
def IsLorentzCovariantAdjointField {A : Type*} [Ring A] [Algebra ℂ A] (dC dD : ℕ)
    (U₀ : Matrix.SpecialLinearGroup (Fin 2) ℂ →* Aˣ)
    (ψDag : (Fin 4 → ℝ) → Fin (dC + 1) × Fin (dD + 1) → A) : Prop :=
  ∀ (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (y : Fin 4 → ℝ)
    (b : Fin (dC + 1) × Fin (dD + 1)),
    (↑(U₀ Λ)⁻¹ : A) * ψDag (lorentzMatrix Λ *ᵥ y) b * (U₀ Λ : A) =
      ∑ b', (repABMatrix dC dD Λ)ᴴ b' b • ψDag y b'

/-- Definitional unfolding of `IsLorentzCovariantAdjointField`. -/
theorem isLorentzCovariantAdjointField_def {A : Type*} [Ring A] [Algebra ℂ A] (dC dD : ℕ)
    (U₀ : Matrix.SpecialLinearGroup (Fin 2) ℂ →* Aˣ)
    (ψDag : (Fin 4 → ℝ) → Fin (dC + 1) × Fin (dD + 1) → A) :
    IsLorentzCovariantAdjointField dC dD U₀ ψDag =
      ∀ (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (y : Fin 4 → ℝ)
        (b : Fin (dC + 1) × Fin (dD + 1)),
        (↑(U₀ Λ)⁻¹ : A) * ψDag (lorentzMatrix Λ *ᵥ y) b * (U₀ Λ : A) =
          ∑ b', (repABMatrix dC dD Λ)ᴴ b' b • ψDag y b' := by
  rfl

/-- Characterization of `IsLorentzCovariantAdjointField`. -/
theorem isLorentzCovariantAdjointField_iff {A : Type*} [Ring A] [Algebra ℂ A] (dC dD : ℕ)
    (U₀ : Matrix.SpecialLinearGroup (Fin 2) ℂ →* Aˣ)
    (ψDag : (Fin 4 → ℝ) → Fin (dC + 1) × Fin (dD + 1) → A) :
    IsLorentzCovariantAdjointField dC dD U₀ ψDag ↔
      ∀ (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (y : Fin 4 → ℝ)
        (b : Fin (dC + 1) × Fin (dD + 1)),
        (↑(U₀ Λ)⁻¹ : A) * ψDag (lorentzMatrix Λ *ᵥ y) b * (U₀ Λ : A) =
          ∑ b', (repABMatrix dC dD Λ)ᴴ b' b • ψDag y b' := by
  exact Iff.rfl

/-- Non-vacuity of Axiom 1 in the scalar case `(0, 0)`: the constant unit scalar field on `ℂ`
with trivial representation `U₀ = 1` satisfies both field and adjoint Lorentz covariance. -/
theorem exists_nontrivial_scalar_lorentzCovariantField :
    ∃ (U₀ : Matrix.SpecialLinearGroup (Fin 2) ℂ →* ℂˣ)
      (ψ ψDag : (Fin 4 → ℝ) → Fin 1 × Fin 1 → ℂ),
      IsLorentzCovariantField 0 0 U₀ ψ ∧
      IsLorentzCovariantAdjointField 0 0 U₀ ψDag ∧
      (∀ x, ψ x (0, 0) ≠ 0) ∧ (∀ y, ψDag y (0, 0) ≠ 0) := by
  refine ⟨1, fun _ _ ↦ 1, fun _ _ ↦ 1, ?_, ?_, fun _ ↦ one_ne_zero, fun _ ↦ one_ne_zero⟩
  · intro Λ x a
    rcases a with ⟨i, j⟩
    fin_cases i; fin_cases j
    simp [repABMatrix_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
  · intro Λ y b
    rcases b with ⟨i, j⟩
    fin_cases i; fin_cases j
    simp [repABMatrix_apply, Fintype.sum_prod_type]

/-- Non-vacuity of Axiom 1 for arbitrary spins `(dA, dB)` and `(dC, dD)`: there exist a matrix
algebra `A`, a representation `U₀ : SL(2, ℂ) →* Aˣ`, and everywhere-nonzero fields `ψ`, `ψDag`
simultaneously satisfying `IsLorentzCovariantField` and `IsLorentzCovariantAdjointField`. -/
theorem exists_nontrivial_lorentzCovariantField (dA dB dC dD : ℕ) :
    let I := Unit ⊕ ((Fin (dA + 1) × Fin (dB + 1)) ⊕ (Fin (dC + 1) × Fin (dD + 1)))
    ∃ (U₀ : Matrix.SpecialLinearGroup (Fin 2) ℂ →* (Matrix I I ℂ)ˣ)
      (ψ : (Fin 4 → ℝ) → Fin (dA + 1) × Fin (dB + 1) → Matrix I I ℂ)
      (ψDag : (Fin 4 → ℝ) → Fin (dC + 1) × Fin (dD + 1) → Matrix I I ℂ),
      IsLorentzCovariantField dA dB U₀ ψ ∧
      IsLorentzCovariantAdjointField dC dD U₀ ψDag ∧
      (∀ x a, ψ x a ≠ 0) ∧ (∀ y b, ψDag y b ≠ 0) := by
  intro I
  let Umat : Matrix.SpecialLinearGroup (Fin 2) ℂ → Matrix I I ℂ := fun Λ ↦
    Matrix.fromBlocks (1 : Matrix Unit Unit ℂ) 0 0
      (Matrix.fromBlocks (repABMatrix dA dB Λ) 0 0
        (repABMatrix dC dD (conjTransposeInvSL Λ)))
  have hUmat_one : Umat 1 = 1 := by
    simp [Umat, Matrix.fromBlocks_one]
  have hUmat_mul (Λ₁ Λ₂ : Matrix.SpecialLinearGroup (Fin 2) ℂ) :
      Umat (Λ₁ * Λ₂) = Umat Λ₁ * Umat Λ₂ := by
    dsimp only [Umat]
    rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
    simp [map_mul]
  let U₀ : Matrix.SpecialLinearGroup (Fin 2) ℂ →* (Matrix I I ℂ)ˣ :=
    { toFun := fun Λ ↦
        { val := Umat Λ
          inv := Umat Λ⁻¹
          val_inv := by rw [← hUmat_mul, mul_inv_cancel, hUmat_one]
          inv_val := by rw [← hUmat_mul, inv_mul_cancel, hUmat_one] }
      map_one' := by ext; exact congrFun₂ hUmat_one _ _
      map_mul' := fun Λ₁ Λ₂ ↦ by ext; exact congrFun₂ (hUmat_mul Λ₁ Λ₂) _ _ }
  let ψ : (Fin 4 → ℝ) → Fin (dA + 1) × Fin (dB + 1) → Matrix I I ℂ := fun _ a ↦
    Matrix.of fun r c ↦ if r = Sum.inl () ∧ c = Sum.inr (Sum.inl a) then 1 else 0
  let ψDag : (Fin 4 → ℝ) → Fin (dC + 1) × Fin (dD + 1) → Matrix I I ℂ := fun _ b ↦
    Matrix.of fun r c ↦ if r = Sum.inr (Sum.inr b) ∧ c = Sum.inl () then 1 else 0
  refine ⟨U₀, ψ, ψDag, ?_, ?_, ?_, ?_⟩
  · intro Λ x a
    ext r c
    change (Umat Λ⁻¹ * ψ (lorentzMatrix Λ *ᵥ x) a * Umat Λ) r c =
      (∑ a', repABMatrix dA dB Λ a a' • ψ x a') r c
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (Sum.inr (Sum.inl a))]
    · rw [Finset.sum_eq_single (Sum.inl ())]
      · cases r with
        | inl u =>
          cases u
          cases c with
          | inl v => simp [Umat, ψ]
          | inr c' =>
            cases c' with
            | inl a₀ =>
              simp only [Umat, ψ, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
                Matrix.one_apply_eq, Matrix.of_apply, and_self, ↓reduceIte, mul_one, one_mul,
                true_and]
              rw [Finset.sum_eq_single a₀]
              · simp
              · intro a' _ ha'
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Sum.inl.inj (Sum.inr.inj h)).symm ha'),
                  mul_zero]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
            | inr b₀ =>
              simp only [Umat, ψ, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
                Matrix.fromBlocks_apply₁₂, Matrix.one_apply_eq, Matrix.of_apply, Matrix.zero_apply,
                and_self, ↓reduceIte, mul_one, mul_zero, true_and]
              exact (Finset.sum_eq_zero fun a' _ ↦ by
                rw [ite_eq_right_iff.mpr (fun h ↦ by cases h), mul_zero]).symm
        | inr r' =>
          cases r' <;> simp [Umat, ψ]
      · intro k _ hk; simp [ψ, hk]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro j _ hj
      exact mul_eq_zero_of_left (Finset.sum_eq_zero fun k _ ↦ by simp [ψ, hj]) _
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro Λ y b
    have hconj : repABMatrix dC dD (conjTransposeInvSL Λ⁻¹) = (repABMatrix dC dD Λ)ᴴ := by
      have hinv : conjTransposeInvSL Λ⁻¹ = conjTransposeSL Λ := by
        rw [map_inv, conjTransposeInvSL_apply, inv_inv]
      rw [hinv, repABMatrix_conjTransposeSL]
    ext r c
    change (Umat Λ⁻¹ * ψDag (lorentzMatrix Λ *ᵥ y) b * Umat Λ) r c =
      (∑ b', (repABMatrix dC dD Λ)ᴴ b' b • ψDag y b') r c
    simp only [Matrix.mul_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    rw [Finset.sum_eq_single (Sum.inl ())]
    · rw [Finset.sum_eq_single (Sum.inr (Sum.inr b))]
      · cases c with
        | inl u =>
          cases u
          cases r with
          | inl v => simp [Umat, ψDag]
          | inr r' =>
            cases r' with
            | inl a₀ =>
              simp only [Umat, ψDag, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
                Matrix.fromBlocks_apply₁₂, Matrix.one_apply_eq, Matrix.of_apply, Matrix.zero_apply,
                and_self, ↓reduceIte, mul_one, and_true]
              exact (Finset.sum_eq_zero fun b' _ ↦ by
                rw [ite_eq_right_iff.mpr (fun h ↦ by cases h), mul_zero]).symm
            | inr b₀ =>
              simp only [Umat, ψDag, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₂₂,
                Matrix.one_apply_eq, Matrix.of_apply, and_self, ↓reduceIte, mul_one,
                and_true, hconj]
              rw [Finset.sum_eq_single b₀]
              · simp
              · intro b' _ hb'
                rw [ite_eq_right_iff.mpr (fun h ↦ absurd (Sum.inr.inj (Sum.inr.inj h)).symm hb'),
                  mul_zero]
              · intro hmem; exact absurd (Finset.mem_univ _) hmem
        | inr c' =>
          cases c' <;> simp [Umat, ψDag]
      · intro k _ hk; simp [ψDag, hk]
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    · intro j _ hj
      exact mul_eq_zero_of_left (Finset.sum_eq_zero fun k _ ↦ by simp [ψDag, hj]) _
    · intro hmem; exact absurd (Finset.mem_univ _) hmem
  · intro x a h0
    have h1 := congrFun₂ h0 (Sum.inl ()) (Sum.inr (Sum.inl a))
    simp [ψ] at h1
  · intro y b h0
    have h1 := congrFun₂ h0 (Sum.inr (Sum.inr b)) (Sum.inl ())
    simp [ψDag] at h1

/-! ### 2. Lemma 3.1: Reduction of Spacelike Vanishing to Equal-Time Vanishing -/

private theorem lorentzMatrix_inv_mulVec_cancel (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ)
    (x : Fin 4 → ℝ) :
    lorentzMatrix Λ⁻¹ *ᵥ (lorentzMatrix Λ *ᵥ x) = x := by
  rw [Matrix.mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mulVec]

/-- **Lorentz transformation of field (anti)commutators**:
under Axiom 1, the graded bracket `[ψ_a(x), ψ†_b(y)]_∓` transforms covariantly as
`U₀(Λ)⁻¹ (∑ a' b', D^{AB}(Λ⁻¹)_{a,a'} (D^{CD}(Λ⁻¹)ᴴ)_{b',b} [ψ_{a'}(Λ x), ψ†_{b'}(Λ y)]_∓) U₀(Λ)`.
-/
theorem gradedBracket_lorentzMatrix {A : Type*} [Ring A] [Algebra ℂ A]
    {dA dB dC dD : ℕ} {U₀ : Matrix.SpecialLinearGroup (Fin 2) ℂ →* Aˣ}
    {ψ : (Fin 4 → ℝ) → Fin (dA + 1) × Fin (dB + 1) → A}
    {ψDag : (Fin 4 → ℝ) → Fin (dC + 1) × Fin (dD + 1) → A}
    (hψ : IsLorentzCovariantField dA dB U₀ ψ)
    (hψDag : IsLorentzCovariantAdjointField dC dD U₀ ψDag)
    (σ : ℂ) (Λ : Matrix.SpecialLinearGroup (Fin 2) ℂ) (x y : Fin 4 → ℝ)
    (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1)) :
    gradedBracket σ (ψ x a) (ψDag y b) =
      (↑(U₀ Λ)⁻¹ : A) *
        (∑ a', ∑ b',
          repABMatrix dA dB Λ⁻¹ a a' •
            ((repABMatrix dC dD Λ⁻¹)ᴴ b' b •
              gradedBracket σ (ψ (lorentzMatrix Λ *ᵥ x) a')
                (ψDag (lorentzMatrix Λ *ᵥ y) b'))) *
        (U₀ Λ : A) := by
  have h1 := hψ Λ⁻¹ (lorentzMatrix Λ *ᵥ x) a
  have h2 := hψDag Λ⁻¹ (lorentzMatrix Λ *ᵥ y) b
  rw [lorentzMatrix_inv_mulVec_cancel, map_inv, inv_inv] at h1 h2
  have hψ_eq : ψ x a =
      (↑(U₀ Λ)⁻¹ : A) *
        (∑ a', repABMatrix dA dB Λ⁻¹ a a' • ψ (lorentzMatrix Λ *ᵥ x) a') *
        (U₀ Λ : A) := by
    rw [← h1]
    calc ψ x a
        = ((↑(U₀ Λ)⁻¹ : A) * (U₀ Λ : A)) * ψ x a * ((↑(U₀ Λ)⁻¹ : A) * (U₀ Λ : A)) := by
          rw [Units.inv_mul, one_mul, mul_one]
      _ = (↑(U₀ Λ)⁻¹ : A) * ((U₀ Λ : A) * ψ x a * (↑(U₀ Λ)⁻¹ : A)) * (U₀ Λ : A) := by
          simp only [mul_assoc]
  have hψDag_eq : ψDag y b =
      (↑(U₀ Λ)⁻¹ : A) *
        (∑ b', (repABMatrix dC dD Λ⁻¹)ᴴ b' b • ψDag (lorentzMatrix Λ *ᵥ y) b') *
        (U₀ Λ : A) := by
    rw [← h2]
    calc ψDag y b
        = ((↑(U₀ Λ)⁻¹ : A) * (U₀ Λ : A)) * ψDag y b * ((↑(U₀ Λ)⁻¹ : A) * (U₀ Λ : A)) := by
          rw [Units.inv_mul, one_mul, mul_one]
      _ = (↑(U₀ Λ)⁻¹ : A) * ((U₀ Λ : A) * ψDag y b * (↑(U₀ Λ)⁻¹ : A)) * (U₀ Λ : A) := by
          simp only [mul_assoc]
  rw [hψ_eq, hψDag_eq, ← gradedBracket_conj σ (U₀ Λ)]
  congr 2
  rw [gradedBracket_sum_left]
  refine Finset.sum_congr rfl fun a' _ ↦ ?_
  rw [gradedBracket_sum_right]
  refine Finset.sum_congr rfl fun b' _ ↦ ?_
  rw [gradedBracket_smul_left, gradedBracket_smul_right]

/-- **Lemma 3.1**: for Lorentz-covariant fields `ψ` and `ψ†`, to prove that
`[ψ_a(x), ψ†_b(y)]_∓ = 0` for all spacelike separations `x - y`, it is sufficient that it vanishes
whenever `x⁰ = y⁰` and `x ≠ y`. -/
theorem lemma_3_1_equal_time_sufficient {A : Type*} [Ring A] [Algebra ℂ A]
    {dA dB dC dD : ℕ} {U₀ : Matrix.SpecialLinearGroup (Fin 2) ℂ →* Aˣ}
    {ψ : (Fin 4 → ℝ) → Fin (dA + 1) × Fin (dB + 1) → A}
    {ψDag : (Fin 4 → ℝ) → Fin (dC + 1) × Fin (dD + 1) → A}
    (hψ : IsLorentzCovariantField dA dB U₀ ψ)
    (hψDag : IsLorentzCovariantAdjointField dC dD U₀ ψDag)
    (σ : ℂ)
    (hEqTime : ∀ (x y : Fin 4 → ℝ), x 0 = y 0 → x ≠ y →
      ∀ (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1)),
        gradedBracket σ (ψ x a) (ψDag y b) = 0)
    (x y : Fin 4 → ℝ) (hSpace : IsSpacelike (x - y))
    (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1)) :
    gradedBracket σ (ψ x a) (ψDag y b) = 0 := by
  obtain ⟨Λ, hΛ0⟩ := exists_lorentz_time_eq_zero_of_spacelike hSpace
  have h0eq : (lorentzMatrix Λ *ᵥ x) 0 = (lorentzMatrix Λ *ᵥ y) 0 := by
    rw [Matrix.mulVec_sub, Pi.sub_apply] at hΛ0
    exact sub_eq_zero.mp hΛ0
  have hxy_ne : x ≠ y := by
    intro hxy
    subst hxy
    rw [isSpacelike_iff, sub_self, minkowskiSq_eq] at hSpace
    norm_num at hSpace
  have hΛne : lorentzMatrix Λ *ᵥ x ≠ lorentzMatrix Λ *ᵥ y := by
    intro heq
    apply hxy_ne
    have hmul := congrArg (fun v ↦ lorentzMatrix Λ⁻¹ *ᵥ v) heq
    simpa only [lorentzMatrix_inv_mulVec_cancel] using hmul
  rw [gradedBracket_lorentzMatrix hψ hψDag σ Λ x y a b]
  have hzero :
      (∑ a', ∑ b',
        repABMatrix dA dB Λ⁻¹ a a' •
          ((repABMatrix dC dD Λ⁻¹)ᴴ b' b •
            gradedBracket σ (ψ (lorentzMatrix Λ *ᵥ x) a')
              (ψDag (lorentzMatrix Λ *ᵥ y) b'))) = 0 := by
    refine Finset.sum_eq_zero fun a' _ ↦ Finset.sum_eq_zero fun b' _ ↦ ?_
    rw [hEqTime (lorentzMatrix Λ *ᵥ x) (lorentzMatrix Λ *ᵥ y) h0eq hΛne a' b',
      smul_zero, smul_zero]
  rw [hzero, mul_zero, zero_mul]

/-! ### 3. Microscopic Causality and Equal-Time Commutator Distribution -/

/-- Even mass-shell spin-sum polynomial parity: `P(-p) = (-1)^{2A + 2D} P(p)`. -/
theorem massShellPolyEven_spinSumPoly_parity {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB) (huCD : IsRestIntertwiner dC dD dj uCD)
    (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1)) :
    MvPolynomial.aeval (fun i : Fin 3 ↦ (-MvPolynomial.X i : MvPolynomial (Fin 3) ℂ))
        (massShellPolyEven m (spinSumPoly hm huAB huCD a b)) =
      ((-1 : ℂ) ^ (dA + dD)) • massShellPolyEven m (spinSumPoly hm huAB huCD a b) :=
  parity_massShellPolyEven m _ _ (spinSumPoly_parity hm huAB huCD a b)

/-- Odd mass-shell spin-sum polynomial parity: `Q(-p) = -(-1)^{2A + 2D} Q(p)`. -/
theorem massShellPolyOdd_spinSumPoly_parity {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB) (huCD : IsRestIntertwiner dC dD dj uCD)
    (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1)) :
    MvPolynomial.aeval (fun i : Fin 3 ↦ (-MvPolynomial.X i : MvPolynomial (Fin 3) ℂ))
        (massShellPolyOdd m (spinSumPoly hm huAB huCD a b)) =
      (-((-1 : ℂ) ^ (dA + dD))) • massShellPolyOdd m (spinSumPoly hm huAB huCD a b) :=
  parity_massShellPolyOdd m _ _ (spinSumPoly_parity hm huAB huCD a b)

/-- **Axiom 2 (Microscopic causality)** for the concrete Fock free fields `fockFreeField` and
`fockFreeFieldAdjoint` in `FockAlg (OneParticleSpace dj) (isBosonOf σ)`:
`[ψ^{AB}_a(f), ψ^{CD†}_b(g)]_∓ = 0` for all Schwartz test functions `f, g` with spacelike-separated
supports. -/
def SatisfiesMicroscopicCausality {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ)
    (σ κAB lamAB κCD lamCD : ℂ) : Prop :=
  ∀ (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1))
    (f g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)),
    (∀ x ∈ tsupport (f : EuclideanSpace ℝ (Fin 4) → ℂ),
      ∀ y ∈ tsupport (g : EuclideanSpace ℝ (Fin 4) → ℂ),
        IsSpacelike ((x : Fin 4 → ℝ) - y)) →
      gradedBracket σ
        (fockFreeField hm (isBosonOf σ) uAB κAB lamAB f a)
        (fockFreeFieldAdjoint hm (isBosonOf σ) uCD κCD lamCD g b) = 0

/-- Definitional unfolding of `SatisfiesMicroscopicCausality`. -/
theorem satisfiesMicroscopicCausality_def {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ)
    (σ κAB lamAB κCD lamCD : ℂ) :
    SatisfiesMicroscopicCausality hm uAB uCD σ κAB lamAB κCD lamCD =
      ∀ (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1))
        (f g : 𝓢(EuclideanSpace ℝ (Fin 4), ℂ)),
        (∀ x ∈ tsupport (f : EuclideanSpace ℝ (Fin 4) → ℂ),
          ∀ y ∈ tsupport (g : EuclideanSpace ℝ (Fin 4) → ℂ),
            IsSpacelike ((x : Fin 4 → ℝ) - y)) →
          gradedBracket σ
            (fockFreeField hm (isBosonOf σ) uAB κAB lamAB f a)
            (fockFreeFieldAdjoint hm (isBosonOf σ) uCD κCD lamCD g b) = 0 := by
  rfl

/-- The equal-time free-field (anti)commutator distribution directly from the Fock free-field
equal-time momentum integral:
`φ ↦ ∫ p, (κ^{AB} (κ^{CD})* (u^{AB}(p) u^{CD}(p)ᴴ)_{a,b} e_{+}(p, φ)
           - σ λ^{AB} (λ^{CD})* (v^{AB}(p) v^{CD}(p)ᴴ)_{a,b} e_{-}(p, φ))`. -/
def fieldCommutatorEqualTimeDist {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ)
    (σ κAB lamAB κCD lamCD : ℂ)
    (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1))
    (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) : ℂ :=
  ∫ p : EuclideanSpace ℝ (Fin 3),
    (κAB * star κCD * (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b *
        spatialPosWavePairing φ p -
      σ * (lamAB * star lamCD) *
        (boostedV hm (conjRestIntertwinerOf uAB) p *
          (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) a b *
        spatialNegWavePairing φ p)

/-- Definitional unfolding of `fieldCommutatorEqualTimeDist`. -/
theorem fieldCommutatorEqualTimeDist_def {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ)
    (σ κAB lamAB κCD lamCD : ℂ)
    (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1))
    (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)) :
    fieldCommutatorEqualTimeDist hm uAB uCD σ κAB lamAB κCD lamCD a b φ =
      ∫ p : EuclideanSpace ℝ (Fin 3),
        (κAB * star κCD * (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b *
            spatialPosWavePairing φ p -
          σ * (lamAB * star lamCD) *
            (boostedV hm (conjRestIntertwinerOf uAB) p *
              (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) a b *
            spatialNegWavePairing φ p) := by
  rfl

/-- **Axiom 2 (equal-time distributional form)**: all matrix entries of the equal-time
(anti)commutator distribution between `(dA/2, dB/2)` and `(dC/2, dD/2)` vanish on every Schwartz
test function whose support is disjoint from `{0}`. -/
def SatisfiesEqualTimeCausality {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ)
    (σ κAB lamAB κCD lamCD : ℂ) : Prop :=
  ∀ (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1))
    (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)),
    (0 : EuclideanSpace ℝ (Fin 3)) ∉ tsupport (φ : EuclideanSpace ℝ (Fin 3) → ℂ) →
      fieldCommutatorEqualTimeDist hm uAB uCD σ κAB lamAB κCD lamCD a b φ = 0

/-- Definitional unfolding of `SatisfiesEqualTimeCausality`. -/
theorem satisfiesEqualTimeCausality_def {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    (uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ)
    (uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ)
    (σ κAB lamAB κCD lamCD : ℂ) :
    SatisfiesEqualTimeCausality hm uAB uCD σ κAB lamAB κCD lamCD =
      ∀ (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1))
        (φ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ)),
        (0 : EuclideanSpace ℝ (Fin 3)) ∉ tsupport (φ : EuclideanSpace ℝ (Fin 3) → ℂ) →
          fieldCommutatorEqualTimeDist hm uAB uCD σ κAB lamAB κCD lamCD a b φ = 0 := by
  rfl

/-- Relates the un-baked equal-time field commutator distribution `fieldCommutatorEqualTimeDist`
to `equalTimeCommutatorDist` from `CausalityAnalysis`: for any test function `φ` satisfying
`φ z = ψ (-(2π)⁻¹ • z)`, `fieldCommutatorEqualTimeDist` equals `(2π)³` times
`equalTimeCommutatorDist` evaluated on `(P₀, Q₀)` with coefficients
`α = κ^{AB} (κ^{CD})* - σ (-1)^{2A+2D} λ^{AB} (λ^{CD})*` and
`β = κ^{AB} (κ^{CD})* + σ (-1)^{2A+2D} λ^{AB} (λ^{CD})*`. -/
theorem fieldCommutatorEqualTimeDist_eq_equalTimeCommutatorDist {dA dB dC dD dj : ℕ} {m : ℝ}
    (hm : 0 < m)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB) (huCD : IsRestIntertwiner dC dD dj uCD)
    (σ κAB lamAB κCD lamCD : ℂ)
    (a : Fin (dA + 1) × Fin (dB + 1)) (b : Fin (dC + 1) × Fin (dD + 1))
    (φ ψ : 𝓢(EuclideanSpace ℝ (Fin 3), ℂ))
    (hφψ : ∀ z : EuclideanSpace ℝ (Fin 3), φ z = ψ (-(2 * Real.pi)⁻¹ • z)) :
    fieldCommutatorEqualTimeDist hm uAB uCD σ κAB lamAB κCD lamCD a b φ =
      (((2 * Real.pi : ℝ) ^ 3 : ℝ) : ℂ) *
        equalTimeCommutatorDist m
          (massShellPolyEven m (spinSumPoly hm huAB huCD a b))
          (massShellPolyOdd m (spinSumPoly hm huAB huCD a b))
          (κAB * star κCD - σ * (-1 : ℂ) ^ (dA + dD) * (lamAB * star lamCD))
          (κAB * star κCD + σ * (-1 : ℂ) ^ (dA + dD) * (lamAB * star lamCD))
          ψ :=
  fieldCommutatorEqualTimeIntegral_eq_equalTimeCommutatorDist hm huAB huCD σ κAB lamAB κCD lamCD
    a b φ ψ hφψ

/-- **Causality algebraic criterion (equal-time form)**: for isometric rest-frame intertwiners
`u^{AB}` and `u^{CD}` (`m > 0`), equal-time microscopic causality holds if and only if
`κ^{AB} (κ^{CD})* = σ (-1)^{2A + 2D} λ^{AB} (λ^{CD})*`. -/
theorem satisfiesEqualTimeCausality_iff {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsIsometricRestIntertwiner dA dB dj uAB)
    (huCD : IsIsometricRestIntertwiner dC dD dj uCD)
    (σ κAB lamAB κCD lamCD : ℂ) :
    SatisfiesEqualTimeCausality hm uAB uCD σ κAB lamAB κCD lamCD ↔
      κAB * star κCD = σ * (-1 : ℂ) ^ (dA + dD) * (lamAB * star lamCD) := by
  have h2pi_ne : (((2 * Real.pi : ℝ) ^ 3 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (pow_pos Real.two_pi_pos 3).ne'
  have hc_ne : -(2 * Real.pi)⁻¹ ≠ 0 := neg_ne_zero.mpr (inv_ne_zero Real.two_pi_pos.ne')
  have hc'_ne : -(2 * Real.pi) ≠ 0 := neg_ne_zero.mpr Real.two_pi_pos.ne'
  constructor
  · intro hvan
    obtain ⟨a, b, hP₀⟩ := exists_entry_massShellPolyEven_spinSumPoly_ne_zero hm huAB huCD
    have hα : κAB * star κCD - σ * (-1 : ℂ) ^ (dA + dD) * (lamAB * star lamCD) = 0 := by
      refine (equalTimeCommutatorDist_iff hm _
        (massShellPolyOdd m (spinSumPoly hm huAB.1 huCD.1 a b)) hP₀ _
        (κAB * star κCD + σ * (-1 : ℂ) ^ (dA + dD) * (lamAB * star lamCD))).mp fun ψ hψ ↦ ?_
      let φ := spatialRescaleSchwartz (-(2 * Real.pi)⁻¹) hc_ne ψ
      have hφ0 := zero_not_mem_tsupport_spatialRescale (-(2 * Real.pi)⁻¹) hc_ne ψ hψ
      have h0 := hvan a b φ hφ0
      rw [fieldCommutatorEqualTimeDist_eq_equalTimeCommutatorDist hm huAB.1 huCD.1 σ κAB lamAB κCD
        lamCD a b φ ψ (spatialRescaleSchwartz_apply (-(2 * Real.pi)⁻¹) hc_ne ψ)] at h0
      exact (mul_eq_zero.mp h0).resolve_left h2pi_ne
    exact sub_eq_zero.mp hα
  · intro heq a b φ hφ
    let ψ := spatialRescaleSchwartz (-(2 * Real.pi)) hc'_ne φ
    have hψ0 := zero_not_mem_tsupport_spatialRescale (-(2 * Real.pi)) hc'_ne φ hφ
    have hφψ : ∀ z : EuclideanSpace ℝ (Fin 3), φ z = ψ (-(2 * Real.pi)⁻¹ • z) := fun z ↦ by
      rw [spatialRescaleSchwartz_apply, smul_smul,
        show -(2 * Real.pi) * -(2 * Real.pi)⁻¹ = 1 by field_simp [Real.two_pi_pos.ne'], one_smul]
    rw [fieldCommutatorEqualTimeDist_eq_equalTimeCommutatorDist hm huAB.1 huCD.1 σ κAB lamAB κCD
      lamCD a b φ ψ hφψ, sub_eq_zero.mpr heq,
      equalTimeCommutatorDist_eq_zero_of_alpha_eq_zero m _ _ _ ψ hψ0, mul_zero]

/-- Passing to the equal-time limit `ε → 0⁺` via `tendsto_fockCommutator_equalTime` shows that
4D microscopic causality on concrete Fock free fields implies equal-time causality. -/
theorem satisfiesEqualTimeCausality_of_satisfiesMicroscopicCausality {dA dB dC dD dj : ℕ} {m : ℝ}
    (hm : 0 < m)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) {κAB lamAB κCD lamCD : ℂ}
    (hcausal : SatisfiesMicroscopicCausality hm uAB uCD σ κAB lamAB κCD lamCD) :
    SatisfiesEqualTimeCausality hm uAB uCD σ κAB lamAB κCD lamCD := by
  intro a b φ hφ0
  have hopen : IsOpen (tsupport (φ : EuclideanSpace ℝ (Fin 3) → ℂ))ᶜ :=
    isOpen_compl_iff.mpr (isClosed_tsupport (φ : EuclideanSpace ℝ (Fin 3) → ℂ))
  obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hopen 0 hφ0
  have hlimit := tendsto_fockCommutator_equalTime hm uAB uCD σ κAB lamAB κCD lamCD a b φ
  have hev_zero : (fun ε : ℝ ↦
      if hε : 0 < ε then
        let f := tensorSchwartz (timeBump ε hε) φ
        let g := tensorSchwartz (timeBump ε hε) (spaceBump3 ε hε)
        κAB * star κCD * (∫ p : EuclideanSpace ℝ (Fin 3),
            (boostedU hm uAB p * (boostedU hm uCD p)ᴴ) a b *
              spacetimePosWavePairing m f p * spacetimeNegWavePairing m g p) -
          σ * (lamAB * star lamCD) * (∫ p : EuclideanSpace ℝ (Fin 3),
            (boostedV hm (conjRestIntertwinerOf uAB) p *
              (boostedV hm (conjRestIntertwinerOf uCD) p)ᴴ) a b *
              spacetimePosWavePairing m g p * spacetimeNegWavePairing m f p)
      else 0) =ᶠ[𝓝[>] 0] 0 := by
    filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < r / 4)] with ε hε_mem
    rcases hε_mem with ⟨hε, hεr⟩
    rw [dite_eq_left_of_eq_true (eq_true hε)]
    have hsep := isSpacelike_tensorSchwartz_bump hε hball hεr
    have hbr := hcausal a b (tensorSchwartz (timeBump ε hε) φ)
      (tensorSchwartz (timeBump ε hε) (spaceBump3 ε hε)) hsep
    have hsign : fockSign (isBosonOf σ) = σ := fockSign_isBosonOf_eq hσ
    have hbr' : gradedBracket (fockSign (isBosonOf σ))
        (fockFreeField hm (isBosonOf σ) uAB κAB lamAB (tensorSchwartz (timeBump ε hε) φ) a)
        (fockFreeFieldAdjoint hm (isBosonOf σ) uCD κCD lamCD
          (tensorSchwartz (timeBump ε hε) (spaceBump3 ε hε)) b) = 0 := by
      rwa [hsign]
    rw [gradedBracket_fockFreeField_fockFreeFieldAdjoint, hsign] at hbr'
    have h1_ne : (1 : FockAlg (OneParticleSpace dj) (isBosonOf σ)) ≠ 0 := by
      have := nontrivial_fockAlg (OneParticleSpace dj) (isBosonOf σ)
      exact one_ne_zero
    have hscal := (smul_eq_zero.mp hbr').resolve_right h1_ne
    have hpi_ne : (((2 * Real.pi : ℝ)⁻¹ ^ 3 : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (pow_pos (inv_pos.mpr Real.two_pi_pos) 3).ne'
    exact (mul_eq_zero.mp hscal).resolve_left hpi_ne
  rw [fieldCommutatorEqualTimeDist_def]
  exact tendsto_nhds_unique hlimit (tendsto_const_nhds.congr' hev_zero.symm)

/-- **Microscopic causality algebraic criterion**: for isometric rest-frame intertwiners `u^{AB}`,
`u^{CD}` (`m > 0`) and `σ ∈ {1, -1}`, 4D microscopic causality of the concrete Fock free fields
holds if and only if `κ^{AB} (κ^{CD})* = σ (-1)^{2A + 2D} λ^{AB} (λ^{CD})*`. -/
theorem satisfiesMicroscopicCausality_iff {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsIsometricRestIntertwiner dA dB dj uAB)
    (huCD : IsIsometricRestIntertwiner dC dD dj uCD)
    {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) (κAB lamAB κCD lamCD : ℂ) :
    SatisfiesMicroscopicCausality hm uAB uCD σ κAB lamAB κCD lamCD ↔
      κAB * star κCD = σ * (-1 : ℂ) ^ (dA + dD) * (lamAB * star lamCD) := by
  constructor
  · intro hcausal
    exact (satisfiesEqualTimeCausality_iff hm huAB huCD σ κAB lamAB κCD lamCD).mp
      (satisfiesEqualTimeCausality_of_satisfiesMicroscopicCausality hm hσ hcausal)
  · intro heq a b f g hsep
    have hsign : fockSign (isBosonOf σ) = σ := fockSign_isBosonOf_eq hσ
    have hbr := gradedBracket_fockFreeField_fockFreeFieldAdjoint_eq_zero_of_spacelike hm
      (isBosonOf σ) huAB.1 huCD.1 (by rwa [hsign]) f g (fun x hx y hy ↦ hsep x hx y hy) a b
    rwa [hsign] at hbr

/-- **Equivalence of 4D microscopic causality and equal-time causality** on concrete Fock free
fields for isometric rest-frame intertwiners and `σ ∈ {1, -1}`. -/
theorem satisfiesMicroscopicCausality_iff_equalTime {dA dB dC dD dj : ℕ} {m : ℝ} (hm : 0 < m)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsIsometricRestIntertwiner dA dB dj uAB)
    (huCD : IsIsometricRestIntertwiner dC dD dj uCD)
    {σ : ℂ} (hσ : σ = 1 ∨ σ = -1) (κAB lamAB κCD lamCD : ℂ) :
    SatisfiesMicroscopicCausality hm uAB uCD σ κAB lamAB κCD lamCD ↔
      SatisfiesEqualTimeCausality hm uAB uCD σ κAB lamAB κCD lamCD :=
  (satisfiesMicroscopicCausality_iff hm huAB huCD hσ κAB lamAB κCD lamCD).trans
    (satisfiesEqualTimeCausality_iff hm huAB huCD σ κAB lamAB κCD lamCD).symm

/-! ### 4. Diagonal Step, Off-Diagonal Step, and Repaired Theorem 3.2 -/

private theorem mul_star_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem neg_one_pow_mul_self (n : ℕ) : (-1 : ℂ) ^ n * (-1 : ℂ) ^ n = 1 := by
  rw [← pow_add, ← two_mul, pow_mul]
  norm_num

/-- Parity matching for a Clebsch–Gordan triple `(dA, dB, dj)`: `dA + dB` and `dj` have the same
parity. -/
theorem even_add_iff_of_isClebschGordanHalfInt {dA dB dj : ℕ}
    (hcg : IsClebschGordanHalfInt dA dB dj) :
    Even (dA + dB) ↔ Even dj := by
  have heven : Even (dA + dB + dj) := (isClebschGordanHalfInt_iff.mp hcg).2.2.2
  exact Nat.even_add.mp heven

/-- Sign equality `(-1)^{dA + dB} = (-1)^{dj}` for any Clebsch–Gordan triple `(dA, dB, dj)`. -/
theorem neg_one_pow_add_eq_of_isClebschGordanHalfInt {dA dB dj : ℕ}
    (hcg : IsClebschGordanHalfInt dA dB dj) :
    (-1 : ℂ) ^ (dA + dB) = (-1 : ℂ) ^ dj := by
  have hiff := even_add_iff_of_isClebschGordanHalfInt hcg
  by_cases hj : Even dj
  · rw [(hiff.mpr hj).neg_one_pow, hj.neg_one_pow]
  · have hAB : ¬ Even (dA + dB) := fun h ↦ hj (hiff.mp h)
    rw [(Nat.not_even_iff_odd.mp hAB).neg_one_pow, (Nat.not_even_iff_odd.mp hj).neg_one_pow]

/-- **Diagonal causality equation**: for an admissible `(dA, dB)` representation of
spin `dj/2`, statistics sign `σ ∈ {1, -1}`, and `κ ≠ 0`, the diagonal causality equation
`κ κ* = σ (-1)^{dA + dB} λ λ*` holds if and only if `σ = (-1)^{dj}` and `‖λ‖ = ‖κ‖`. -/
theorem diagonal_causality_iff {dA dB dj : ℕ} (hcg : IsClebschGordanHalfInt dA dB dj)
    {σ κ lam : ℂ} (hσ : σ = 1 ∨ σ = -1) (hκ : κ ≠ 0) :
    κ * star κ = σ * (-1 : ℂ) ^ (dA + dB) * (lam * star lam) ↔
      σ = (-1 : ℂ) ^ dj ∧ ‖lam‖ = ‖κ‖ := by
  rw [neg_one_pow_add_eq_of_isClebschGordanHalfInt hcg, mul_star_eq_norm_sq κ,
    mul_star_eq_norm_sq lam]
  have hs_cases : σ * (-1 : ℂ) ^ dj = 1 ∨ σ * (-1 : ℂ) ^ dj = -1 := by
    rcases hσ with rfl | rfl <;> rcases Nat.even_or_odd dj with h | h
    · left; rw [h.neg_one_pow, mul_one]
    · right; rw [h.neg_one_pow, one_mul]
    · right; rw [h.neg_one_pow, mul_one]
    · left; rw [h.neg_one_pow]; norm_num
  constructor
  · intro heq
    have hs1 : σ * (-1 : ℂ) ^ dj = 1 := by
      rcases hs_cases with h | h
      · exact h
      · exfalso
        rw [h] at heq
        have hre := congrArg Complex.re heq
        simp only [Complex.ofReal_re, neg_one_mul, Complex.neg_re] at hre
        have hκpos : 0 < ‖κ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hκ)
        have hlamnn : 0 ≤ ‖lam‖ ^ 2 := sq_nonneg ‖lam‖
        linarith
    have hσ_eq : σ = (-1 : ℂ) ^ dj := by
      calc σ = σ * ((-1 : ℂ) ^ dj * (-1 : ℂ) ^ dj) := by
            rw [neg_one_pow_mul_self, mul_one]
        _ = (σ * (-1 : ℂ) ^ dj) * (-1 : ℂ) ^ dj := by ring
        _ = (-1 : ℂ) ^ dj := by rw [hs1, one_mul]
    rw [hs1, one_mul] at heq
    have hsq : ‖κ‖ ^ 2 = ‖lam‖ ^ 2 := by
      have hre := congrArg Complex.re heq
      simpa only [Complex.ofReal_re] using hre
    have hnorm : ‖lam‖ = ‖κ‖ := by
      nlinarith [norm_nonneg lam, norm_nonneg κ]
    exact ⟨hσ_eq, hnorm⟩
  · rintro ⟨rfl, hnorm⟩
    rw [neg_one_pow_mul_self, one_mul, hnorm]

private theorem off_diagonal_cross_mul {dA dC dD dj : ℕ}
    (hcgCD : IsClebschGordanHalfInt dC dD dj)
    {σ κAB lamAB κCD lamCD : ℂ} (hσ : σ = (-1 : ℂ) ^ dj)
    (hκCD : κCD ≠ 0) (hnorm : ‖lamCD‖ = ‖κCD‖)
    (heq : κAB * star κCD = σ * (-1 : ℂ) ^ (dA + dD) * (lamAB * star lamCD)) :
    κAB * lamCD = (-1 : ℂ) ^ (dA + dC) * (lamAB * κCD) := by
  have hsign : σ * (-1 : ℂ) ^ (dA + dD) = (-1 : ℂ) ^ (dA + dC) := by
    rw [hσ, ← neg_one_pow_add_eq_of_isClebschGordanHalfInt hcgCD, pow_add, pow_add, pow_add]
    calc (-1 : ℂ) ^ dC * (-1 : ℂ) ^ dD * ((-1 : ℂ) ^ dA * (-1 : ℂ) ^ dD)
        = (-1 : ℂ) ^ dA * (-1 : ℂ) ^ dC * ((-1 : ℂ) ^ dD * (-1 : ℂ) ^ dD) := by ring
      _ = (-1 : ℂ) ^ dA * (-1 : ℂ) ^ dC := by rw [neg_one_pow_mul_self, mul_one]
  rw [hsign] at heq
  have hnorm_mul : lamCD * star lamCD = κCD * star κCD := by
    rw [mul_star_eq_norm_sq, mul_star_eq_norm_sq, hnorm]
  have hmul : (κAB * lamCD) * star κCD = ((-1 : ℂ) ^ (dA + dC) * (lamAB * κCD)) * star κCD := by
    calc (κAB * lamCD) * star κCD
        = (κAB * star κCD) * lamCD := by ring
      _ = ((-1 : ℂ) ^ (dA + dC) * (lamAB * star lamCD)) * lamCD := by rw [heq]
      _ = (-1 : ℂ) ^ (dA + dC) * lamAB * (lamCD * star lamCD) := by ring
      _ = (-1 : ℂ) ^ (dA + dC) * lamAB * (κCD * star κCD) := by rw [hnorm_mul]
      _ = ((-1 : ℂ) ^ (dA + dC) * (lamAB * κCD)) * star κCD := by ring
  have hstar_ne : star κCD ≠ 0 := by
    intro h0
    apply hκCD
    simpa using congrArg star h0
  exact mul_right_cancel₀ hstar_ne hmul

/-- **Off-diagonal ratio identity**:
`κ^{AB} / κ^{CD} = (-1)^{2A + 2C} (λ^{AB} / λ^{CD})`. -/
theorem off_diagonal_ratio {dA dC dD dj : ℕ}
    (hcgCD : IsClebschGordanHalfInt dC dD dj)
    {σ κAB lamAB κCD lamCD : ℂ} (hσ : σ = (-1 : ℂ) ^ dj)
    (hκCD : κCD ≠ 0) (hlamCD : lamCD ≠ 0) (hnorm : ‖lamCD‖ = ‖κCD‖)
    (heq : κAB * star κCD = σ * (-1 : ℂ) ^ (dA + dD) * (lamAB * star lamCD)) :
    κAB / κCD = (-1 : ℂ) ^ (dA + dC) * (lamAB / lamCD) := by
  have hcross := off_diagonal_cross_mul hcgCD hσ hκCD hnorm heq
  field_simp [hκCD, hlamCD]
  linear_combination hcross

/-- **Off-diagonal factorization**: expressing `λ^{AB}` in terms of `(-1)^{2B} κ^{AB}` and the
representation-independent phase `λ^{CD} / ((-1)^{2D} κ^{CD})`. -/
theorem off_diagonal_lam_eq {dA dB dC dD dj : ℕ}
    (hcgAB : IsClebschGordanHalfInt dA dB dj) (hcgCD : IsClebschGordanHalfInt dC dD dj)
    {σ κAB lamAB κCD lamCD : ℂ} (hσ : σ = (-1 : ℂ) ^ dj)
    (hκCD : κCD ≠ 0) (hnorm : ‖lamCD‖ = ‖κCD‖)
    (heq : κAB * star κCD = σ * (-1 : ℂ) ^ (dA + dD) * (lamAB * star lamCD)) :
    lamAB = (-1 : ℂ) ^ dB * κAB * (lamCD / ((-1 : ℂ) ^ dD * κCD)) := by
  have hcross := off_diagonal_cross_mul hcgCD hσ hκCD hnorm heq
  have hsign : (-1 : ℂ) ^ (dA + dC) = (-1 : ℂ) ^ (dB + dD) := by
    have hprod : (-1 : ℂ) ^ (dA + dC) * (-1 : ℂ) ^ (dB + dD) = 1 := by
      calc (-1 : ℂ) ^ (dA + dC) * (-1 : ℂ) ^ (dB + dD)
          = (-1 : ℂ) ^ (dA + dB) * (-1 : ℂ) ^ (dC + dD) := by
            simp only [pow_add]; ring
        _ = (-1 : ℂ) ^ dj * (-1 : ℂ) ^ dj := by
            rw [neg_one_pow_add_eq_of_isClebschGordanHalfInt hcgAB,
              neg_one_pow_add_eq_of_isClebschGordanHalfInt hcgCD]
        _ = 1 := neg_one_pow_mul_self dj
    calc (-1 : ℂ) ^ (dA + dC)
        = (-1 : ℂ) ^ (dA + dC) * ((-1 : ℂ) ^ (dB + dD) * (-1 : ℂ) ^ (dB + dD)) := by
          rw [neg_one_pow_mul_self, mul_one]
      _ = ((-1 : ℂ) ^ (dA + dC) * (-1 : ℂ) ^ (dB + dD)) * (-1 : ℂ) ^ (dB + dD) := by ring
      _ = (-1 : ℂ) ^ (dB + dD) := by rw [hprod, one_mul]
  rw [hsign, pow_add] at hcross
  have hDne : (-1 : ℂ) ^ dD ≠ 0 := pow_ne_zero dD (by norm_num)
  have hBsq := neg_one_pow_mul_self dB
  field_simp [hDne, hκCD]
  linear_combination (-1 : ℂ) ^ dB * (-hcross) - (-1 : ℂ) ^ dD * lamAB * κCD * hBsq

/-- **Theorem 3.2 (Spin-statistics theorem, massive irreducible case, repaired)**:
for any mass `m > 0`, doubled spin `dj = 2j`, statistics sign `σ ∈ {1, -1}`, and any nonempty
family of Clebsch–Gordan-admissible `(dA i / 2, dB i / 2)` Fock free fields with isometric
rest-frame intertwiners and nonzero constants `κ i`, four-dimensional microscopic causality holds
for all pairs of fields if and only if `σ = (-1)^{2j}` (`+1` for integer spin / bosons, `-1` for
half-integer spin / fermions) and there exists a representation-independent unit-modulus constant
`c` (`‖c‖ = 1`) such that `λ_i = (-1)^{2 B_i} κ_i c` for every `i`. -/
theorem spin_statistics_theorem {ι : Type*} [Nonempty ι] {dj : ℕ} {m : ℝ} (hm : 0 < m)
    (dA dB : ι → ℕ) (hcg : ∀ i, IsClebschGordanHalfInt (dA i) (dB i) dj)
    (u : ∀ i, Matrix (Fin (dA i + 1) × Fin (dB i + 1)) (Fin (dj + 1)) ℂ)
    (hu : ∀ i, IsIsometricRestIntertwiner (dA i) (dB i) dj (u i))
    (σ : ℂ) (hσ : σ = 1 ∨ σ = -1) (κ lam : ι → ℂ) (hκ : ∀ i, κ i ≠ 0) :
    (∀ i j, SatisfiesMicroscopicCausality hm (u i) (u j) σ (κ i) (lam i) (κ j) (lam j)) ↔
      σ = (-1 : ℂ) ^ dj ∧ ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ i, lam i = (-1 : ℂ) ^ (dB i) * κ i * c := by
  constructor
  · intro hAll
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    have hdiag₀ : κ i₀ * star (κ i₀) =
        σ * (-1 : ℂ) ^ (dA i₀ + dB i₀) * (lam i₀ * star (lam i₀)) :=
      (satisfiesMicroscopicCausality_iff hm (hu i₀) (hu i₀) hσ _ _ _ _).mp (hAll i₀ i₀)
    obtain ⟨hσ_eq, hnorm₀⟩ := (diagonal_causality_iff (hcg i₀) hσ (hκ i₀)).mp hdiag₀
    refine ⟨hσ_eq, lam i₀ / ((-1 : ℂ) ^ (dB i₀) * κ i₀), ?_, ?_⟩
    · rw [norm_div, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul, hnorm₀,
        div_self (norm_ne_zero_iff.mpr (hκ i₀))]
    · intro i
      have hij : κ i * star (κ i₀) =
          σ * (-1 : ℂ) ^ (dA i + dB i₀) * (lam i * star (lam i₀)) :=
        (satisfiesMicroscopicCausality_iff hm (hu i) (hu i₀) hσ _ _ _ _).mp (hAll i i₀)
      exact off_diagonal_lam_eq (hcg i) (hcg i₀) hσ_eq (hκ i₀) hnorm₀ hij
  · rintro ⟨rfl, c, hc_norm, hlam⟩ i j
    rw [satisfiesMicroscopicCausality_iff hm (hu i) (hu j) hσ]
    rw [hlam i, hlam j]
    have hstar_pow : star ((-1 : ℂ) ^ (dB j)) = (-1 : ℂ) ^ (dB j) := by
      simp
    have hc_mul : c * star c = 1 := by
      rw [mul_star_eq_norm_sq, hc_norm]
      norm_num
    have hsign :
        (-1 : ℂ) ^ dj * (-1 : ℂ) ^ (dA i + dB j) * ((-1 : ℂ) ^ (dB i) * (-1 : ℂ) ^ (dB j)) =
          1 := by
      calc (-1 : ℂ) ^ dj * (-1 : ℂ) ^ (dA i + dB j) * ((-1 : ℂ) ^ (dB i) * (-1 : ℂ) ^ (dB j))
          = (-1 : ℂ) ^ dj * (-1 : ℂ) ^ (dA i + dB i) *
              ((-1 : ℂ) ^ (dB j) * (-1 : ℂ) ^ (dB j)) := by simp only [pow_add]; ring
        _ = 1 * 1 := by
            rw [neg_one_pow_add_eq_of_isClebschGordanHalfInt (hcg i),
              neg_one_pow_mul_self dj, neg_one_pow_mul_self (dB j)]
        _ = 1 := one_mul 1
    simp only [star_mul, hstar_pow]
    calc κ i * star (κ j)
        = 1 * (κ i * star (κ j)) * 1 := by ring
      _ = ((-1 : ℂ) ^ dj * (-1 : ℂ) ^ (dA i + dB j) *
            ((-1 : ℂ) ^ (dB i) * (-1 : ℂ) ^ (dB j))) * (κ i * star (κ j)) * (c * star c) := by
          rw [hsign, hc_mul]
      _ = (-1 : ℂ) ^ dj * (-1 : ℂ) ^ (dA i + dB j) *
            ((-1 : ℂ) ^ (dB i) * κ i * c * (star c * (star (κ j) * (-1 : ℂ) ^ (dB j)))) := by
          ring

/-- Sharpness of the unit-modulus repair in Theorem 3.2 (equal-time form): whenever
`λ = (-1)^{2B} κ c` with `‖c‖ ≠ 1` and `κ ≠ 0`, equal-time causality fails even for a single field.
-/
theorem not_satisfiesEqualTimeCausality_of_norm_ne_one {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (hcg : IsClebschGordanHalfInt dA dB dj)
    {u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    (hu : IsIsometricRestIntertwiner dA dB dj u)
    {σ κ c : ℂ} (hσ : σ = 1 ∨ σ = -1) (hκ : κ ≠ 0) (hc : ‖c‖ ≠ 1) :
    ¬ SatisfiesEqualTimeCausality hm u u σ κ ((-1 : ℂ) ^ dB * κ * c)
        κ ((-1 : ℂ) ^ dB * κ * c) := by
  intro hcau
  have hdiag := (satisfiesEqualTimeCausality_iff hm hu hu σ _ _ _ _).mp hcau
  have hnorm := ((diagonal_causality_iff hcg hσ hκ).mp hdiag).2
  rw [norm_mul, norm_mul, norm_pow, norm_neg, norm_one, one_pow, one_mul] at hnorm
  have hκ_norm : ‖κ‖ ≠ 0 := norm_ne_zero_iff.mpr hκ
  have h1 : ‖c‖ = 1 := mul_left_cancel₀ hκ_norm (by linarith)
  exact hc h1

/-- Sharpness of the unit-modulus repair in Theorem 3.2 (4D Fock free-field form): whenever
`λ = (-1)^{2B} κ c` with `‖c‖ ≠ 1` and `κ ≠ 0`, four-dimensional microscopic causality fails even
for a single field. -/
theorem not_satisfiesMicroscopicCausality_of_norm_ne_one {dA dB dj : ℕ} {m : ℝ} (hm : 0 < m)
    (hcg : IsClebschGordanHalfInt dA dB dj)
    {u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    (hu : IsIsometricRestIntertwiner dA dB dj u)
    {σ κ c : ℂ} (hσ : σ = 1 ∨ σ = -1) (hκ : κ ≠ 0) (hc : ‖c‖ ≠ 1) :
    ¬ SatisfiesMicroscopicCausality hm u u σ κ ((-1 : ℂ) ^ dB * κ * c)
        κ ((-1 : ℂ) ^ dB * κ * c) := by
  intro hcau
  exact not_satisfiesEqualTimeCausality_of_norm_ne_one hm hcg hu hσ hκ hc
    (satisfiesEqualTimeCausality_of_satisfiesMicroscopicCausality hm hσ hcau)

/-- **Theorem 3.2 over all admissible `(A, B)` representations** of spin `dj / 2`: specializes
`spin_statistics_theorem` to the full family `{p : ℕ × ℕ // IsClebschGordanHalfInt p.1 p.2 dj}`,
which is nonempty via `(dj, 0)`. -/
theorem spin_statistics_theorem_all_reps {dj : ℕ} {m : ℝ} (hm : 0 < m)
    (u : ∀ p : {p : ℕ × ℕ // IsClebschGordanHalfInt p.1 p.2 dj},
      Matrix (Fin (p.1.1 + 1) × Fin (p.1.2 + 1)) (Fin (dj + 1)) ℂ)
    (hu : ∀ p, IsIsometricRestIntertwiner p.1.1 p.1.2 dj (u p))
    (σ : ℂ) (hσ : σ = 1 ∨ σ = -1)
    (κ lam : {p : ℕ × ℕ // IsClebschGordanHalfInt p.1 p.2 dj} → ℂ)
    (hκ : ∀ p, κ p ≠ 0) :
    (∀ p q, SatisfiesMicroscopicCausality hm (u p) (u q) σ (κ p) (lam p) (κ q) (lam q)) ↔
      σ = (-1 : ℂ) ^ dj ∧
        ∃ c : ℂ, ‖c‖ = 1 ∧ ∀ p, lam p = (-1 : ℂ) ^ p.1.2 * κ p * c := by
  have : Nonempty {p : ℕ × ℕ // IsClebschGordanHalfInt p.1 p.2 dj} :=
    ⟨⟨(dj, 0), by
      rw [isClebschGordanHalfInt_iff]
      refine ⟨by omega, by omega, by omega, ⟨dj, by omega⟩⟩⟩⟩
  exact spin_statistics_theorem hm (fun p ↦ p.1.1) (fun p ↦ p.1.2) (fun p ↦ p.2) u hu σ hσ κ
    lam hκ

/-! ### 5. Canonical Normalization and Section 3 Spin Examples -/

private theorem neg_one_pow_eq_one_or_neg_one (dj : ℕ) :
    (-1 : ℂ) ^ dj = 1 ∨ (-1 : ℂ) ^ dj = -1 := by
  rcases Nat.even_or_odd dj with h | h
  · left; exact h.neg_one_pow
  · right; exact h.neg_one_pow

/-- **Canonical normalization (4D Fock free-field form)**: setting `κ^{AB} = 1`,
`λ^{AB} = (-1)^{2B}`, and `σ = (-1)^{2j}` satisfies four-dimensional microscopic causality on
`fockFreeField` / `fockFreeFieldAdjoint` for every pair of Clebsch–Gordan-admissible `(A, B)` and
`(C, D)` representations of spin `j`. -/
theorem canonical_normalization_satisfiesMicroscopicCausality {dA dB dC dD dj : ℕ} {m : ℝ}
    (hm : 0 < m)
    (hcgAB : IsClebschGordanHalfInt dA dB dj)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB) (huCD : IsRestIntertwiner dC dD dj uCD) :
    SatisfiesMicroscopicCausality hm uAB uCD ((-1 : ℂ) ^ dj) 1 ((-1 : ℂ) ^ dB) 1
      ((-1 : ℂ) ^ dD) := by
  intro a b f g hsep
  have hsign : fockSign (isBosonOf ((-1 : ℂ) ^ dj)) = (-1 : ℂ) ^ dj :=
    fockSign_isBosonOf_eq (neg_one_pow_eq_one_or_neg_one dj)
  have hcond : (1 : ℂ) * star (1 : ℂ) =
      fockSign (isBosonOf ((-1 : ℂ) ^ dj)) * (-1 : ℂ) ^ (dA + dD) *
        ((-1 : ℂ) ^ dB * star ((-1 : ℂ) ^ dD)) := by
    rw [hsign]
    have hstar : star ((-1 : ℂ) ^ dD) = (-1 : ℂ) ^ dD := by simp
    rw [star_one, mul_one, hstar]
    calc (1 : ℂ) = 1 * 1 := (one_mul 1).symm
      _ = ((-1 : ℂ) ^ dj * (-1 : ℂ) ^ (dA + dB)) * ((-1 : ℂ) ^ dD * (-1 : ℂ) ^ dD) := by
          rw [neg_one_pow_add_eq_of_isClebschGordanHalfInt hcgAB,
            neg_one_pow_mul_self dj, neg_one_pow_mul_self dD]
      _ = (-1 : ℂ) ^ dj * (-1 : ℂ) ^ (dA + dD) * ((-1 : ℂ) ^ dB * (-1 : ℂ) ^ dD) := by
          simp only [pow_add]; ring
  have hbr := gradedBracket_fockFreeField_fockFreeFieldAdjoint_eq_zero_of_spacelike hm
    (isBosonOf ((-1 : ℂ) ^ dj)) huAB huCD hcond f g (fun x hx y hy ↦ hsep x hx y hy) a b
  rwa [hsign] at hbr

/-- **Canonical normalization (equal-time form)**: setting `κ^{AB} = 1`, `λ^{AB} = (-1)^{2B}`, and
`σ = (-1)^{2j}` satisfies equal-time microscopic causality for every pair of
Clebsch–Gordan-admissible `(A, B)` and `(C, D)` representations of spin `j`. -/
theorem canonical_normalization_satisfiesEqualTimeCausality {dA dB dC dD dj : ℕ} {m : ℝ}
    (hm : 0 < m)
    (hcgAB : IsClebschGordanHalfInt dA dB dj)
    {uAB : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ}
    {uCD : Matrix (Fin (dC + 1) × Fin (dD + 1)) (Fin (dj + 1)) ℂ}
    (huAB : IsRestIntertwiner dA dB dj uAB) (huCD : IsRestIntertwiner dC dD dj uCD) :
    SatisfiesEqualTimeCausality hm uAB uCD ((-1 : ℂ) ^ dj) 1 ((-1 : ℂ) ^ dB) 1
      ((-1 : ℂ) ^ dD) :=
  satisfiesEqualTimeCausality_of_satisfiesMicroscopicCausality hm
    (neg_one_pow_eq_one_or_neg_one dj)
    (canonical_normalization_satisfiesMicroscopicCausality hm hcgAB huAB huCD)

/-- Non-vacuity of `spin_statistics_theorem_all_reps`: for every mass `m > 0` and doubled spin
`dj`, there exists a full family of isometric rest-frame intertwiners over all admissible
`(dA, dB)` representations whose concrete Fock free fields satisfy both 4D microscopic causality
and smeared Poincaré covariance under the canonical normalization `κ = 1`, `λ = (-1)^{2B}`,
`σ = (-1)^{2j}`. -/
theorem exists_causal_canonical_family (dj : ℕ) {m : ℝ} (hm : 0 < m) :
    ∃ u : ∀ p : {p : ℕ × ℕ // IsClebschGordanHalfInt p.1 p.2 dj},
        Matrix (Fin (p.1.1 + 1) × Fin (p.1.2 + 1)) (Fin (dj + 1)) ℂ,
      (∀ p, IsIsometricRestIntertwiner p.1.1 p.1.2 dj (u p)) ∧
      (∀ p q, SatisfiesMicroscopicCausality hm (u p) (u q) ((-1 : ℂ) ^ dj) 1
        ((-1 : ℂ) ^ p.1.2) 1 ((-1 : ℂ) ^ q.1.2)) ∧
      (∀ p, IsPoincareCovariantField p.1.1 p.1.2
        (poincareFockRep hm dj (isBosonOf ((-1 : ℂ) ^ dj)))
        (fockFreeField hm (isBosonOf ((-1 : ℂ) ^ dj)) (u p) 1 ((-1 : ℂ) ^ p.1.2))) ∧
      (∀ p, IsPoincareCovariantAdjointField p.1.1 p.1.2
        (poincareFockRep hm dj (isBosonOf ((-1 : ℂ) ^ dj)))
        (fockFreeFieldAdjoint hm (isBosonOf ((-1 : ℂ) ^ dj)) (u p) 1 ((-1 : ℂ) ^ p.1.2))) := by
  let u : ∀ p : {p : ℕ × ℕ // IsClebschGordanHalfInt p.1 p.2 dj},
      Matrix (Fin (p.1.1 + 1) × Fin (p.1.2 + 1)) (Fin (dj + 1)) ℂ :=
    fun p ↦ (exists_isometricRestIntertwiner p.2).choose
  have hu : ∀ p, IsIsometricRestIntertwiner p.1.1 p.1.2 dj (u p) :=
    fun p ↦ (exists_isometricRestIntertwiner p.2).choose_spec
  refine ⟨u, hu, fun p q ↦
    canonical_normalization_satisfiesMicroscopicCausality hm p.2 (hu p).1 (hu q).1, ?_, ?_⟩
  · intro p
    exact fockFreeField_isPoincareCovariant hm _ (hu p).1 1 ((-1 : ℂ) ^ p.1.2)
  · intro p
    exact fockFreeFieldAdjoint_isPoincareCovariant hm _ (hu p).1 1 ((-1 : ℂ) ^ p.1.2)

private theorem canonical_example_realization {dA dB dj : ℕ}
    (hcg : IsClebschGordanHalfInt dA dB dj) {σ : ℂ} (hσ : (-1 : ℂ) ^ dj = σ)
    (isBoson : Bool) (hb : isBosonOf σ = isBoson) {m : ℝ} (hm : 0 < m) :
    ∃ u : Matrix (Fin (dA + 1) × Fin (dB + 1)) (Fin (dj + 1)) ℂ,
      IsIsometricRestIntertwiner dA dB dj u ∧
      SatisfiesMicroscopicCausality hm u u σ 1 ((-1 : ℂ) ^ dB) 1 ((-1 : ℂ) ^ dB) ∧
      IsPoincareCovariantField dA dB (poincareFockRep hm dj isBoson)
        (fockFreeField hm isBoson u 1 ((-1 : ℂ) ^ dB)) ∧
      IsPoincareCovariantAdjointField dA dB (poincareFockRep hm dj isBoson)
        (fockFreeFieldAdjoint hm isBoson u 1 ((-1 : ℂ) ^ dB)) := by
  obtain ⟨u, hu⟩ := exists_isometricRestIntertwiner hcg
  refine ⟨u, hu, ?_, ?_, ?_⟩
  · simpa [hσ] using canonical_normalization_satisfiesMicroscopicCausality hm hcg hu.1 hu.1
  · rw [← hb]
    exact fockFreeField_isPoincareCovariant hm _ hu.1 1 ((-1 : ℂ) ^ dB)
  · rw [← hb]
    exact fockFreeFieldAdjoint_isPoincareCovariant hm _ hu.1 1 ((-1 : ℂ) ^ dB)

/-- Massive scalar field `(A, B) = (0, 0)`, `j = 0` describes bosons (`σ = +1`): invoking
`spin_statistics_theorem` on concrete Fock free fields forces `σ = 1`, and a causal
Poincaré-covariant canonical realization exists for every `m > 0`. -/
theorem example_massive_scalar_boson :
    IsClebschGordanHalfInt 0 0 0 ∧
      (-1 : ℂ) ^ (0 : ℕ) = 1 ∧
      (∀ {m : ℝ} (hm : 0 < m) (u : Matrix (Fin 1 × Fin 1) (Fin 1) ℂ),
        IsIsometricRestIntertwiner 0 0 0 u →
        ∀ {σ κ lam : ℂ}, (σ = 1 ∨ σ = -1) → κ ≠ 0 →
          SatisfiesMicroscopicCausality hm u u σ κ lam κ lam → σ = 1) ∧
      (∀ {m : ℝ} (hm : 0 < m),
        ∃ u : Matrix (Fin 1 × Fin 1) (Fin 1) ℂ,
          IsIsometricRestIntertwiner 0 0 0 u ∧
          SatisfiesMicroscopicCausality hm u u 1 1 ((-1 : ℂ) ^ (0 : ℕ)) 1
            ((-1 : ℂ) ^ (0 : ℕ)) ∧
          IsPoincareCovariantField 0 0 (poincareFockRep hm 0 true)
            (fockFreeField hm true u 1 ((-1 : ℂ) ^ (0 : ℕ))) ∧
          IsPoincareCovariantAdjointField 0 0 (poincareFockRep hm 0 true)
            (fockFreeFieldAdjoint hm true u 1 ((-1 : ℂ) ^ (0 : ℕ)))) := by
  have hcg : IsClebschGordanHalfInt 0 0 0 := by
    rw [isClebschGordanHalfInt_iff]
    exact ⟨by omega, by omega, by omega, ⟨0, by omega⟩⟩
  refine ⟨hcg, by norm_num, ?_, fun hm ↦
    canonical_example_realization hcg (by norm_num) true isBosonOf_one hm⟩
  intro m hm u hu σ κ lam hσ hκ hcau
  have hres := (spin_statistics_theorem (ι := Unit) hm (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ hcg)
    (fun _ ↦ u) (fun _ ↦ hu) σ hσ (fun _ ↦ κ) (fun _ ↦ lam) (fun _ ↦ hκ)).mp (fun _ _ ↦ hcau)
  simpa using hres.1

/-- Massive vector field `(A, B) = (1/2, 1/2)` with `j = 0` describes bosons (`σ = +1`): invoking
`spin_statistics_theorem` on concrete Fock free fields forces `σ = 1`, and a causal
Poincaré-covariant canonical realization exists for every `m > 0`. -/
theorem example_massive_vector_boson_spin0 :
    IsClebschGordanHalfInt 1 1 0 ∧
      (-1 : ℂ) ^ (0 : ℕ) = 1 ∧
      (∀ {m : ℝ} (hm : 0 < m) (u : Matrix (Fin 2 × Fin 2) (Fin 1) ℂ),
        IsIsometricRestIntertwiner 1 1 0 u →
        ∀ {σ κ lam : ℂ}, (σ = 1 ∨ σ = -1) → κ ≠ 0 →
          SatisfiesMicroscopicCausality hm u u σ κ lam κ lam → σ = 1) ∧
      (∀ {m : ℝ} (hm : 0 < m),
        ∃ u : Matrix (Fin 2 × Fin 2) (Fin 1) ℂ,
          IsIsometricRestIntertwiner 1 1 0 u ∧
          SatisfiesMicroscopicCausality hm u u 1 1 ((-1 : ℂ) ^ (1 : ℕ)) 1
            ((-1 : ℂ) ^ (1 : ℕ)) ∧
          IsPoincareCovariantField 1 1 (poincareFockRep hm 0 true)
            (fockFreeField hm true u 1 ((-1 : ℂ) ^ (1 : ℕ))) ∧
          IsPoincareCovariantAdjointField 1 1 (poincareFockRep hm 0 true)
            (fockFreeFieldAdjoint hm true u 1 ((-1 : ℂ) ^ (1 : ℕ)))) := by
  have hcg : IsClebschGordanHalfInt 1 1 0 := by
    rw [isClebschGordanHalfInt_iff]
    exact ⟨by omega, by omega, by omega, ⟨1, by omega⟩⟩
  refine ⟨hcg, by norm_num, ?_, fun hm ↦
    canonical_example_realization hcg (by norm_num) true isBosonOf_one hm⟩
  intro m hm u hu σ κ lam hσ hκ hcau
  have hres := (spin_statistics_theorem (ι := Unit) hm (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ hcg)
    (fun _ ↦ u) (fun _ ↦ hu) σ hσ (fun _ ↦ κ) (fun _ ↦ lam) (fun _ ↦ hκ)).mp (fun _ _ ↦ hcau)
  simpa using hres.1

/-- Massive vector field `(A, B) = (1/2, 1/2)` with `j = 1` describes bosons (`σ = +1`): invoking
`spin_statistics_theorem` on concrete Fock free fields forces `σ = 1`, and a causal
Poincaré-covariant canonical realization exists for every `m > 0`. -/
theorem example_massive_vector_boson_spin1 :
    IsClebschGordanHalfInt 1 1 2 ∧
      (-1 : ℂ) ^ (2 : ℕ) = 1 ∧
      (∀ {m : ℝ} (hm : 0 < m) (u : Matrix (Fin 2 × Fin 2) (Fin 3) ℂ),
        IsIsometricRestIntertwiner 1 1 2 u →
        ∀ {σ κ lam : ℂ}, (σ = 1 ∨ σ = -1) → κ ≠ 0 →
          SatisfiesMicroscopicCausality hm u u σ κ lam κ lam → σ = 1) ∧
      (∀ {m : ℝ} (hm : 0 < m),
        ∃ u : Matrix (Fin 2 × Fin 2) (Fin 3) ℂ,
          IsIsometricRestIntertwiner 1 1 2 u ∧
          SatisfiesMicroscopicCausality hm u u 1 1 ((-1 : ℂ) ^ (1 : ℕ)) 1
            ((-1 : ℂ) ^ (1 : ℕ)) ∧
          IsPoincareCovariantField 1 1 (poincareFockRep hm 2 true)
            (fockFreeField hm true u 1 ((-1 : ℂ) ^ (1 : ℕ))) ∧
          IsPoincareCovariantAdjointField 1 1 (poincareFockRep hm 2 true)
            (fockFreeFieldAdjoint hm true u 1 ((-1 : ℂ) ^ (1 : ℕ)))) := by
  have hcg : IsClebschGordanHalfInt 1 1 2 := by
    rw [isClebschGordanHalfInt_iff]
    exact ⟨by omega, by omega, by omega, ⟨2, by omega⟩⟩
  refine ⟨hcg, by norm_num, ?_, fun hm ↦
    canonical_example_realization hcg (by norm_num) true isBosonOf_one hm⟩
  intro m hm u hu σ κ lam hσ hκ hcau
  have hres := (spin_statistics_theorem (ι := Unit) hm (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ hcg)
    (fun _ ↦ u) (fun _ ↦ hu) σ hσ (fun _ ↦ κ) (fun _ ↦ lam) (fun _ ↦ hκ)).mp (fun _ _ ↦ hcau)
  simpa using hres.1

/-- Left-handed massive Weyl field `(A, B) = (1/2, 0)`, `j = 1/2` describes fermions (`σ = -1`):
invoking `spin_statistics_theorem` on concrete Fock free fields forces `σ = -1`, and a causal
Poincaré-covariant canonical realization exists for every `m > 0`. -/
theorem example_massive_weyl_left_fermion :
    IsClebschGordanHalfInt 1 0 1 ∧
      (-1 : ℂ) ^ (1 : ℕ) = -1 ∧
      (∀ {m : ℝ} (hm : 0 < m) (u : Matrix (Fin 2 × Fin 1) (Fin 2) ℂ),
        IsIsometricRestIntertwiner 1 0 1 u →
        ∀ {σ κ lam : ℂ}, (σ = 1 ∨ σ = -1) → κ ≠ 0 →
          SatisfiesMicroscopicCausality hm u u σ κ lam κ lam → σ = -1) ∧
      (∀ {m : ℝ} (hm : 0 < m),
        ∃ u : Matrix (Fin 2 × Fin 1) (Fin 2) ℂ,
          IsIsometricRestIntertwiner 1 0 1 u ∧
          SatisfiesMicroscopicCausality hm u u (-1) 1 ((-1 : ℂ) ^ (0 : ℕ)) 1
            ((-1 : ℂ) ^ (0 : ℕ)) ∧
          IsPoincareCovariantField 1 0 (poincareFockRep hm 1 false)
            (fockFreeField hm false u 1 ((-1 : ℂ) ^ (0 : ℕ))) ∧
          IsPoincareCovariantAdjointField 1 0 (poincareFockRep hm 1 false)
            (fockFreeFieldAdjoint hm false u 1 ((-1 : ℂ) ^ (0 : ℕ)))) := by
  have hcg : IsClebschGordanHalfInt 1 0 1 := by
    rw [isClebschGordanHalfInt_iff]
    exact ⟨by omega, by omega, by omega, ⟨1, by omega⟩⟩
  refine ⟨hcg, by norm_num, ?_, fun hm ↦
    canonical_example_realization hcg (by norm_num) false isBosonOf_neg_one hm⟩
  intro m hm u hu σ κ lam hσ hκ hcau
  have hres := (spin_statistics_theorem (ι := Unit) hm (fun _ ↦ 1) (fun _ ↦ 0) (fun _ ↦ hcg)
    (fun _ ↦ u) (fun _ ↦ hu) σ hσ (fun _ ↦ κ) (fun _ ↦ lam) (fun _ ↦ hκ)).mp (fun _ _ ↦ hcau)
  simpa using hres.1

/-- Right-handed massive Weyl field `(A, B) = (0, 1/2)`, `j = 1/2` describes fermions (`σ = -1`):
invoking `spin_statistics_theorem` on concrete Fock free fields forces `σ = -1`, and a causal
Poincaré-covariant canonical realization exists for every `m > 0`. -/
theorem example_massive_weyl_right_fermion :
    IsClebschGordanHalfInt 0 1 1 ∧
      (-1 : ℂ) ^ (1 : ℕ) = -1 ∧
      (∀ {m : ℝ} (hm : 0 < m) (u : Matrix (Fin 1 × Fin 2) (Fin 2) ℂ),
        IsIsometricRestIntertwiner 0 1 1 u →
        ∀ {σ κ lam : ℂ}, (σ = 1 ∨ σ = -1) → κ ≠ 0 →
          SatisfiesMicroscopicCausality hm u u σ κ lam κ lam → σ = -1) ∧
      (∀ {m : ℝ} (hm : 0 < m),
        ∃ u : Matrix (Fin 1 × Fin 2) (Fin 2) ℂ,
          IsIsometricRestIntertwiner 0 1 1 u ∧
          SatisfiesMicroscopicCausality hm u u (-1) 1 ((-1 : ℂ) ^ (1 : ℕ)) 1
            ((-1 : ℂ) ^ (1 : ℕ)) ∧
          IsPoincareCovariantField 0 1 (poincareFockRep hm 1 false)
            (fockFreeField hm false u 1 ((-1 : ℂ) ^ (1 : ℕ))) ∧
          IsPoincareCovariantAdjointField 0 1 (poincareFockRep hm 1 false)
            (fockFreeFieldAdjoint hm false u 1 ((-1 : ℂ) ^ (1 : ℕ)))) := by
  have hcg : IsClebschGordanHalfInt 0 1 1 := by
    rw [isClebschGordanHalfInt_iff]
    exact ⟨by omega, by omega, by omega, ⟨1, by omega⟩⟩
  refine ⟨hcg, by norm_num, ?_, fun hm ↦
    canonical_example_realization hcg (by norm_num) false isBosonOf_neg_one hm⟩
  intro m hm u hu σ κ lam hσ hκ hcau
  have hres := (spin_statistics_theorem (ι := Unit) hm (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ hcg)
    (fun _ ↦ u) (fun _ ↦ hu) σ hσ (fun _ ↦ κ) (fun _ ↦ lam) (fun _ ↦ hκ)).mp (fun _ _ ↦ hcau)
  simpa using hres.1

end Papers.arxiv_2304_11394
