/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. V. Talalov, "The quantum vortices
   dynamics: spatio-temporal scale hierarchy and origin of turbulence", arXiv:2309.01085,
   https://arxiv.org/abs/2309.01085, DOI: https://doi.org/10.1088/1402-4896/ad8d90. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finsupp.Defs
public import Papers.arxiv_2309_01085.FilamentGeometry

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Finsupp.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Continuous Heisenberg Spin Chain and Linearized Kelvin Wave Dynamics

Formalization under standard Lean axioms of Section 2B (`lines 241–339`) of S. V. Talalov, *The
quantum vortices dynamics: spatio-temporal scale hierarchy and origin of turbulence*,
`arXiv:2309.01085` (`Talalov_oct24.tex`), covering:
1. Continuous Heisenberg spin chain: `SatisfiesSpinChain`, derivation from
   `SatisfiesDimensionlessLIE`, and stationarity of `ringTangent₀`.
2. Linearized Kelvin equations:
   `SatisfiesLinearizedKelvin₀`, `SatisfiesLinearizedKelvin`, and `O(ε)` Gateaux linearizations
   around `ringTangent₀`.
3. Complex perturbation equation: `SatisfiesComplexKelvin` and the exact
   bidirectional equivalence `satisfiesLinearizedKelvin_pertVecOfComplex_iff`.
4. Fourier-mode solution, conjugation reciprocity, curve closure, dispersion, and excess radius:
   `kelvinFreqCoeff`, `kelvinConjFactor`, `SatisfiesKelvinConjRelation`, `mkKelvinCoeffs`,
   `kelvinComplexSol`, zero-mean closure, temporal boundedness at `ω = 0`,
   mode decomposition (`kelvinModeZero`, `kelvinModeMinusOne`, `kelvinHelicalMode`),
   `kelvinDispersion` (`ω(k_n) / k_n² → β₁ Γ / (4π)`), and `excessRadius`.

## Formalization Notes

* **Erratum 2 (`line 323` vs `\label{sol_1}` `line 287`)**: the `-n` summand (`n ≥ 2`) of
  `\label{sol_1}` has factor `exp(i * kelvinFreqCoeff (-n) * β₁ * τ) =
  exp(-i * n * √(n² - 1) * β₁ * τ)` rather than `exp(+i * n * √(n² - 1) * β₁ * τ)` on `line 323`;
  `not_satisfiesComplexKelvin_paperKelvinComplexSol` proves the literal `+` phase fails
  `SatisfiesComplexKelvin β₁ 0`, while `kelvinHelicalMode` restores `kelvinComplexSol_eq_mode_sum`
  and `SatisfiesComplexKelvin β₁ ω`.
-/

@[expose] public section

namespace Papers.arxiv_2309_01085

open Filter MeasureTheory TauCeti Topology
open scoped Papers.arxiv_2309_01085

/-! ### 1. Continuous Heisenberg spin chain -/

section SpinChain

/-- Continuous Heisenberg spin chain: `∂_τ j = β₁ (j × ∂_ξ² j)`, `‖j‖ = 1`. -/
def SatisfiesSpinChain (β₁ : ℝ) (j : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ τ ξ, DifferentiableAt ℝ (fun u ↦ j u ξ) τ) ∧ (∀ τ, Differentiable ℝ (j τ)) ∧
    (∀ τ, Differentiable ℝ (deriv (j τ))) ∧ (∀ τ ξ, ‖j τ ξ‖ = 1) ∧
    ∀ τ ξ, deriv (fun u ↦ j u ξ) τ = β₁ • euclidCross (j τ ξ) (deriv (deriv (j τ)) ξ)

theorem satisfiesSpinChain_def (β₁ : ℝ) (j : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesSpinChain β₁ j = ((∀ τ ξ, DifferentiableAt ℝ (fun u ↦ j u ξ) τ) ∧
      (∀ τ, Differentiable ℝ (j τ)) ∧ (∀ τ, Differentiable ℝ (deriv (j τ))) ∧
      (∀ τ ξ, ‖j τ ξ‖ = 1) ∧
      ∀ τ ξ, deriv (fun u ↦ j u ξ) τ = β₁ • euclidCross (j τ ξ) (deriv (deriv (j τ)) ξ)) := rfl

/-- Tangent `j = ∂_ξ 𝔯` of `SatisfiesDimensionlessLIE β₁ 𝔯` solves `SatisfiesSpinChain β₁ j`. -/
theorem satisfiesSpinChain_deriv_of_dimensionlessLIE {β₁ : ℝ}
    {𝔯 : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)} (hLIE : SatisfiesDimensionlessLIE β₁ 𝔯)
    (h3 : ∀ τ, Differentiable ℝ (deriv (deriv (𝔯 τ))))
    (hτ : ∀ τ ξ, DifferentiableAt ℝ (fun u ↦ deriv (𝔯 u) ξ) τ)
    (hcomm : ∀ τ ξ,
      deriv (fun u ↦ deriv (𝔯 u) ξ) τ = deriv (fun y ↦ deriv (fun u ↦ 𝔯 u y) τ) ξ) :
    SatisfiesSpinChain β₁ (fun τ ξ ↦ deriv (𝔯 τ) ξ) := by
  rw [satisfiesDimensionlessLIE_def] at hLIE; rcases hLIE with ⟨_, _, hξ2, hnorm, hpde⟩
  refine ⟨hτ, hξ2, h3, hnorm, fun τ ξ ↦ ?_⟩
  have hsmul : deriv (fun y ↦ β₁ • euclidCross (deriv (𝔯 τ) y) (deriv (deriv (𝔯 τ)) y)) ξ =
      β₁ • deriv (fun y ↦ euclidCross (deriv (𝔯 τ) y) (deriv (deriv (𝔯 τ)) y)) ξ :=
    ((differentiableAt_euclidCross (hξ2 τ ξ) (h3 τ ξ)).hasDerivAt.const_smul β₁).deriv
  rw [hcomm τ ξ, funext (hpde τ), hsmul, deriv_euclidCross (hξ2 τ ξ) (h3 τ ξ),
    euclidCross_self, zero_add]

/-- Stationary circular ring tangent `(τ, ξ) ↦ ringTangent₀ φ₀ ξ` solves `SatisfiesSpinChain`. -/
theorem satisfiesSpinChain_ringTangent₀ (β₁ φ₀ : ℝ) :
    SatisfiesSpinChain β₁ (fun _ ξ ↦ ringTangent₀ φ₀ ξ) :=
  ⟨fun _ _ ↦ differentiableAt_const _, fun _ ↦ differentiable_ringTangent₀ φ₀,
    fun _ ↦ by rw [funext (deriv_ringTangent₀ φ₀)]; exact (differentiable_cylEr φ₀).neg,
    fun _ ξ ↦ norm_ringTangent₀ φ₀ ξ, fun _ _ ↦ by
      rw [deriv_const, deriv_deriv_ringTangent₀, euclidCross_neg_right, euclidCross_self,
        neg_zero, smul_zero]⟩

end SpinChain

/-! ### 2. Linearized Kelvin equations -/

section LinearizedKelvin

/-- Unperturbed linearized Kelvin equation around `ringTangent₀ φ₀`. -/
def SatisfiesLinearizedKelvin₀ (φ₀ β₁ : ℝ) (jp : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ τ ξ, DifferentiableAt ℝ (fun u ↦ jp u ξ) τ) ∧ (∀ τ, Differentiable ℝ (jp τ)) ∧
    (∀ τ, Differentiable ℝ (deriv (jp τ))) ∧ ∀ τ ξ, deriv (fun u ↦ jp u ξ) τ =
      β₁ • euclidCross (ringTangent₀ φ₀ ξ) (jp τ ξ + deriv (deriv (jp τ)) ξ)

theorem satisfiesLinearizedKelvin₀_def (φ₀ β₁ : ℝ) (jp : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesLinearizedKelvin₀ φ₀ β₁ jp = ((∀ τ ξ, DifferentiableAt ℝ (fun u ↦ jp u ξ) τ) ∧
      (∀ τ, Differentiable ℝ (jp τ)) ∧ (∀ τ, Differentiable ℝ (deriv (jp τ))) ∧
      ∀ τ ξ, deriv (fun u ↦ jp u ξ) τ =
        β₁ • euclidCross (ringTangent₀ φ₀ ξ) (jp τ ξ + deriv (deriv (jp τ)) ξ)) := rfl

/-- Core-flow perturbed linearized Kelvin equation around `ringTangent₀`. -/
def SatisfiesLinearizedKelvin (φ₀ β₁ ω : ℝ) (jp : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) : Prop :=
  (∀ τ ξ, DifferentiableAt ℝ (fun u ↦ jp u ξ) τ) ∧ (∀ τ, Differentiable ℝ (jp τ)) ∧
    (∀ τ, Differentiable ℝ (deriv (jp τ))) ∧ ∀ τ ξ, deriv (fun u ↦ jp u ξ) τ =
      β₁ • euclidCross (ringTangent₀ φ₀ ξ) (jp τ ξ + deriv (deriv (jp τ)) ξ) +
        ω • ((2 : ℝ) • deriv (deriv (deriv (ringTangent₀ φ₀))) ξ +
          (3 : ℝ) • deriv (ringTangent₀ φ₀) ξ)

theorem satisfiesLinearizedKelvin_def (φ₀ β₁ ω : ℝ) (jp : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesLinearizedKelvin φ₀ β₁ ω jp = ((∀ τ ξ, DifferentiableAt ℝ (fun u ↦ jp u ξ) τ) ∧
      (∀ τ, Differentiable ℝ (jp τ)) ∧ (∀ τ, Differentiable ℝ (deriv (jp τ))) ∧
      ∀ τ ξ, deriv (fun u ↦ jp u ξ) τ =
        β₁ • euclidCross (ringTangent₀ φ₀ ξ) (jp τ ξ + deriv (deriv (jp τ)) ξ) +
          ω • ((2 : ℝ) • deriv (deriv (deriv (ringTangent₀ φ₀))) ξ +
            (3 : ℝ) • deriv (ringTangent₀ φ₀) ξ)) := rfl

@[simp, grind =] theorem satisfiesLinearizedKelvin_zero_omega_iff (φ₀ β₁ : ℝ)
    (jp : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesLinearizedKelvin φ₀ β₁ 0 jp ↔ SatisfiesLinearizedKelvin₀ φ₀ β₁ jp := by
  simp [SatisfiesLinearizedKelvin, SatisfiesLinearizedKelvin₀]

/-- Reformulation simplifying `2 ∂_ξ³ j₀ + 3 ∂_ξ j₀ = -cylEr φ₀ ξ`. -/
theorem satisfiesLinearizedKelvin_iff_sub_cylEr (φ₀ β₁ ω : ℝ)
    (jp : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)) :
    SatisfiesLinearizedKelvin φ₀ β₁ ω jp ↔
      (∀ τ ξ, DifferentiableAt ℝ (fun u ↦ jp u ξ) τ) ∧ (∀ τ, Differentiable ℝ (jp τ)) ∧
        (∀ τ, Differentiable ℝ (deriv (jp τ))) ∧ ∀ τ ξ, deriv (fun u ↦ jp u ξ) τ =
          β₁ • euclidCross (ringTangent₀ φ₀ ξ) (jp τ ξ + deriv (deriv (jp τ)) ξ) -
            ω • cylEr φ₀ ξ := by
  have hrhs : ∀ ξ, (2 : ℝ) • deriv (deriv (deriv (ringTangent₀ φ₀))) ξ +
      (3 : ℝ) • deriv (ringTangent₀ φ₀) ξ = -cylEr φ₀ ξ := fun ξ ↦ by
    rw [two_deriv3_add_three_deriv_ringTangent₀, deriv_ringTangent₀]
  simp only [SatisfiesLinearizedKelvin, hrhs, smul_neg, sub_eq_add_neg]

private lemma deriv_pert_tangent (φ₀ ε : ℝ) {jp : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hjp : Differentiable ℝ jp) : deriv (fun y ↦ ringTangent₀ φ₀ y + ε • jp y) =
      fun y ↦ deriv (ringTangent₀ φ₀) y + ε • deriv jp y := by
  funext y
  exact (((differentiable_ringTangent₀ φ₀ y).hasDerivAt).fun_add
    ((hjp y).hasDerivAt.const_smul ε)).deriv

private lemma deriv2_pert_tangent (φ₀ ε : ℝ) {jp : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hjp : Differentiable ℝ jp) (hjp' : Differentiable ℝ (deriv jp)) :
    deriv (deriv (fun y ↦ ringTangent₀ φ₀ y + ε • jp y)) =
      fun y ↦ deriv (deriv (ringTangent₀ φ₀)) y + ε • deriv (deriv jp) y := by
  rw [deriv_pert_tangent φ₀ ε hjp]
  have hd0 : Differentiable ℝ (deriv (ringTangent₀ φ₀)) := by
    rw [funext (deriv_ringTangent₀ φ₀)]; exact (differentiable_cylEr φ₀).neg
  funext y; exact (((hd0 y).hasDerivAt).fun_add ((hjp' y).hasDerivAt.const_smul ε)).deriv

/-- First-order `O(ε)` Gateaux linearization (`\label{tang_v_per}` → `\label{lin_eq}`). -/
theorem hasDerivAt_spinChain_rhs_zero (φ₀ β₁ : ℝ) {jp : ℝ → EuclideanSpace ℝ (Fin 3)}
    (hjp : Differentiable ℝ jp) (hjp' : Differentiable ℝ (deriv jp)) (ξ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ β₁ • euclidCross (ringTangent₀ φ₀ ξ + ε • jp ξ)
        (deriv (deriv (fun y ↦ ringTangent₀ φ₀ y + ε • jp y)) ξ))
      (β₁ • euclidCross (ringTangent₀ φ₀ ξ) (jp ξ + deriv (deriv jp) ξ)) 0 := by
  rw [show (fun ε : ℝ ↦ β₁ • euclidCross (ringTangent₀ φ₀ ξ + ε • jp ξ)
        (deriv (deriv (fun y ↦ ringTangent₀ φ₀ y + ε • jp y)) ξ)) =
      fun ε : ℝ ↦ β₁ • euclidCross (ringTangent₀ φ₀ ξ + ε • jp ξ)
        (deriv (deriv (ringTangent₀ φ₀)) ξ + ε • deriv (deriv jp) ξ) by
    ext ε; rw [deriv2_pert_tangent φ₀ ε hjp hjp']]
  have h1 : HasDerivAt (fun ε : ℝ ↦ ringTangent₀ φ₀ ξ + ε • jp ξ) (jp ξ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (jp ξ)).const_add (ringTangent₀ φ₀ ξ)
  have h2 : HasDerivAt (fun ε : ℝ ↦ deriv (deriv (ringTangent₀ φ₀)) ξ + ε • deriv (deriv jp) ξ)
      (deriv (deriv jp) ξ) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const (deriv (deriv jp) ξ)).const_add
      (deriv (deriv (ringTangent₀ φ₀)) ξ)
  refine ((hasDerivAt_euclidCross h1 h2).const_smul β₁).congr_deriv ?_
  simp only [zero_smul, add_zero, deriv_deriv_ringTangent₀, euclidCross_neg_right,
    euclidCross_anticomm (ringTangent₀ φ₀ ξ) (jp ξ), neg_neg, ← euclidCross_add_right]

/-- First-order `O(ε)` Gateaux linearization (`\label{LIE_pert}` → `\label{lin_eq_1}`). -/
theorem hasDerivAt_perturbedLIE_tangent_rhs_zero (φ₀ β₁ ω : ℝ)
    {jp : ℝ → EuclideanSpace ℝ (Fin 3)} (hjp : Differentiable ℝ jp)
    (hjp' : Differentiable ℝ (deriv jp)) (hjp'' : Differentiable ℝ (deriv (deriv jp))) (ξ : ℝ) :
    HasDerivAt (fun ε : ℝ ↦
        β₁ • euclidCross (ringTangent₀ φ₀ ξ + ε • jp ξ)
          (deriv (deriv (fun y ↦ ringTangent₀ φ₀ y + ε • jp y)) ξ) +
        deriv (fun y ↦ (ε * ω) •
          ((2 : ℝ) • deriv (deriv (fun u ↦ ringTangent₀ φ₀ u + ε • jp u)) y +
            (3 * ‖deriv (fun u ↦ ringTangent₀ φ₀ u + ε • jp u) y‖ ^ 2) •
              (ringTangent₀ φ₀ y + ε • jp y))) ξ)
      (β₁ • euclidCross (ringTangent₀ φ₀ ξ) (jp ξ + deriv (deriv jp) ξ) +
        ω • ((2 : ℝ) • deriv (deriv (deriv (ringTangent₀ φ₀))) ξ +
          (3 : ℝ) • deriv (ringTangent₀ φ₀) ξ)) 0 := by
  refine (hasDerivAt_spinChain_rhs_zero φ₀ β₁ hjp hjp' ξ).add ?_
  let j₀ := ringTangent₀ φ₀; let a₀ := deriv j₀ ξ; let a₁ := deriv jp ξ
  let b₀ := deriv (deriv j₀) ξ; let b₁ := deriv (deriv jp) ξ
  let c₀ := deriv (deriv (deriv j₀)) ξ; let c₁ := deriv (deriv (deriv jp)) ξ
  let s' : ℝ → ℝ := fun ε ↦
    6 * (inner ℝ a₀ b₀ + ε * (inner ℝ a₀ b₁ + inner ℝ a₁ b₀) + ε ^ 2 * inner ℝ a₁ b₁)
  let Φ : ℝ → EuclideanSpace ℝ (Fin 3) := fun ε ↦ (2 : ℝ) • (c₀ + ε • c₁) +
    s' ε • (j₀ ξ + ε • jp ξ) +
      (3 * (inner ℝ a₀ a₀ + 2 * ε * inner ℝ a₀ a₁ + ε ^ 2 * inner ℝ a₁ a₁)) • (a₀ + ε • a₁)
  have hcore_eq : ∀ ε : ℝ, deriv (fun y ↦ (ε * ω) •
      ((2 : ℝ) • deriv (deriv (fun u ↦ j₀ u + ε • jp u)) y +
        (3 * ‖deriv (fun u ↦ j₀ u + ε • jp u) y‖ ^ 2) • (j₀ y + ε • jp y))) ξ =
      (ε * ω) • Φ ε := fun ε ↦ by
    have hd0 : Differentiable ℝ (deriv j₀) := by
      rw [funext (deriv_ringTangent₀ φ₀)]; exact (differentiable_cylEr φ₀).neg
    have hd0' : Differentiable ℝ (deriv (deriv j₀)) := by
      rw [funext (deriv_deriv_ringTangent₀ φ₀)]; exact (differentiable_ringTangent₀ φ₀).neg
    have hnorm_eq : ∀ y, 3 * ‖deriv (fun u ↦ j₀ u + ε • jp u) y‖ ^ 2 =
        3 * (inner ℝ (deriv j₀ y) (deriv j₀ y) + 2 * ε * inner ℝ (deriv j₀ y) (deriv jp y) +
          ε ^ 2 * inner ℝ (deriv jp y) (deriv jp y)) := fun y ↦ by
      rw [deriv_pert_tangent φ₀ ε hjp, ← real_inner_self_eq_norm_sq, inner_add_left,
        inner_add_right, inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left,
        inner_smul_right, real_inner_comm (deriv jp y) (deriv j₀ y)]
      simp only [conj_trivial]; ring
    have hd_j : HasDerivAt (fun y ↦ j₀ y + ε • jp y) (a₀ + ε • a₁) ξ :=
      ((differentiable_ringTangent₀ φ₀ ξ).hasDerivAt).fun_add ((hjp ξ).hasDerivAt.const_smul ε)
    have hd_dj : HasDerivAt (fun y ↦ deriv (deriv (fun u ↦ j₀ u + ε • jp u)) y)
        (c₀ + ε • c₁) ξ := by
      rw [deriv2_pert_tangent φ₀ ε hjp hjp']
      exact ((hd0' ξ).hasDerivAt).fun_add ((hjp'' ξ).hasDerivAt.const_smul ε)
    have hd_sc : HasDerivAt (fun y ↦ 3 * ‖deriv (fun u ↦ j₀ u + ε • jp u) y‖ ^ 2) (s' ε) ξ := by
      rw [funext hnorm_eq]
      refine (((((hd0 ξ).hasDerivAt.inner ℝ (hd0 ξ).hasDerivAt).fun_add
        (((hd0 ξ).hasDerivAt.inner ℝ (hjp' ξ).hasDerivAt).const_mul (2 * ε))).fun_add
        (((hjp' ξ).hasDerivAt.inner ℝ (hjp' ξ).hasDerivAt).const_mul (ε ^ 2))).const_mul
        3).congr_deriv ?_
      change 3 * (inner ℝ a₀ b₀ + inner ℝ b₀ a₀ + 2 * ε * (inner ℝ a₀ b₁ + inner ℝ b₀ a₁) +
        ε ^ 2 * (inner ℝ a₁ b₁ + inner ℝ b₁ a₁)) = s' ε
      simp only [s']
      rw [real_inner_comm b₀ a₀, real_inner_comm b₀ a₁, real_inner_comm b₁ a₁]; ring
    have hfull : HasDerivAt (fun y ↦ (ε * ω) •
          ((2 : ℝ) • deriv (deriv (fun u ↦ j₀ u + ε • jp u)) y +
            (3 * ‖deriv (fun u ↦ j₀ u + ε • jp u) y‖ ^ 2) • (j₀ y + ε • jp y)))
        ((ε * ω) • ((2 : ℝ) • (c₀ + ε • c₁) +
          ((3 * ‖deriv (fun u ↦ j₀ u + ε • jp u) ξ‖ ^ 2) • (a₀ + ε • a₁) +
          s' ε • (j₀ ξ + ε • jp ξ)))) ξ :=
      ((hd_dj.const_smul (2 : ℝ)).fun_add (hd_sc.fun_smul hd_j)).const_smul (ε * ω)
    rw [hfull.deriv, hnorm_eq ξ]
    ext i; simp only [Φ, a₀, a₁, PiLp.smul_apply, PiLp.add_apply, smul_eq_mul]; ring
  rw [funext hcore_eq]
  have hΦ_diff : DifferentiableAt ℝ Φ 0 := by simp only [Φ, s']; fun_prop
  refine (((by simpa using (hasDerivAt_id (0 : ℝ)).mul_const ω :
    HasDerivAt (fun ε : ℝ ↦ ε * ω) ω 0).fun_smul hΦ_diff.hasDerivAt)).congr_deriv ?_
  have hab0 : inner ℝ a₀ b₀ = 0 := by
    simp [a₀, b₀, j₀, deriv_ringTangent₀, deriv_deriv_ringTangent₀]
  have haa0 : inner ℝ a₀ a₀ = 1 := by simp [a₀, j₀, deriv_ringTangent₀]
  simp only [Φ, s', hab0, haa0, zero_mul, add_zero, zero_smul, mul_zero]; ext i; simp [c₀, a₀, j₀]

end LinearizedKelvin

/-! ### 3. Complex perturbation equation -/

section ComplexKelvin

/-- Complex perturbation equation for `𝔉(τ, ξ) = j_ρ + i j_z`. -/
def SatisfiesComplexKelvin (β₁ ω : ℝ) (J : ℝ → ℝ → ℂ) : Prop :=
  (∀ τ ξ, DifferentiableAt ℝ (fun u ↦ J u ξ) τ) ∧ (∀ τ, Differentiable ℝ (J τ)) ∧
    (∀ τ, Differentiable ℝ (deriv (J τ))) ∧ ∀ τ ξ, deriv (fun u ↦ J u ξ) τ =
      -Complex.I * (β₁ : ℂ) * (deriv (deriv (J τ)) ξ + (J τ ξ - star (J τ ξ)) / 2) - (ω : ℂ)

theorem satisfiesComplexKelvin_def (β₁ ω : ℝ) (J : ℝ → ℝ → ℂ) :
    SatisfiesComplexKelvin β₁ ω J = ((∀ τ ξ, DifferentiableAt ℝ (fun u ↦ J u ξ) τ) ∧
      (∀ τ, Differentiable ℝ (J τ)) ∧ (∀ τ, Differentiable ℝ (deriv (J τ))) ∧
      ∀ τ ξ, deriv (fun u ↦ J u ξ) τ =
        -Complex.I * (β₁ : ℂ) * (deriv (deriv (J τ)) ξ + (J τ ξ - star (J τ ξ)) / 2) -
          (ω : ℂ)) := rfl

/-- Norm preservation `‖pertVecOfComplex φ₀ J τ ξ‖ = ‖J τ ξ‖` from `{cylEr φ₀ ξ, cylEz}`. -/
@[simp, grind =] theorem norm_pertVecOfComplex (φ₀ : ℝ) (J : ℝ → ℝ → ℂ) (τ ξ : ℝ) :
    ‖pertVecOfComplex φ₀ J τ ξ‖ = ‖J τ ξ‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [← real_inner_self_eq_norm_sq, pertVecOfComplex_def, inner_add_left, inner_add_right,
    inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_cylEr_self, inner_cylEr_cylEz, inner_cylEz_cylEr, inner_cylEz_self]
  simp only [conj_trivial, mul_one, mul_zero, add_zero, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]; ring

private lemma hasDerivAt_re_of_complex {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun u ↦ (f u).re) f'.re x := Complex.reCLM.hasFDerivAt.comp_hasDerivAt x hf
private lemma hasDerivAt_im_of_complex {f : ℝ → ℂ} {f' : ℂ} {x : ℝ} (hf : HasDerivAt f f' x) :
    HasDerivAt (fun u ↦ (f u).im) f'.im x := Complex.imCLM.hasFDerivAt.comp_hasDerivAt x hf

private lemma diffAt_complex_of_proj {g : ℝ → ℂ} {f v₁ v₂ : ℝ → EuclideanSpace ℝ (Fin 3)} {x : ℝ}
    (hv₁ : DifferentiableAt ℝ v₁ x) (hv₂ : DifferentiableAt ℝ v₂ x) (hf : DifferentiableAt ℝ f x)
    (hre : ∀ y, (g y).re = inner ℝ (v₁ y) (f y)) (him : ∀ y, (g y).im = inner ℝ (v₂ y) (f y)) :
    DifferentiableAt ℝ g x := by
  have hd1 : DifferentiableAt ℝ (fun y ↦ (g y).re) x := by rw [funext hre]; exact hv₁.inner ℝ hf
  have hd2 : DifferentiableAt ℝ (fun y ↦ (g y).im) x := by rw [funext him]; exact hv₂.inner ℝ hf
  rw [show g = fun u ↦ ((g u).re : ℂ) + ((g u).im : ℂ) * Complex.I from
    funext fun u ↦ (Complex.re_add_im (g u)).symm]
  exact (hd1.hasDerivAt.ofReal_comp.fun_add
    (hd2.hasDerivAt.ofReal_comp.mul_const Complex.I)).differentiableAt

private lemma deriv_pertVecOfComplex_xi (φ₀ : ℝ) {J : ℝ → ℝ → ℂ} {τ : ℝ}
    (hJ : Differentiable ℝ (J τ)) (ξ : ℝ) : deriv (pertVecOfComplex φ₀ J τ) ξ =
      (deriv (J τ) ξ).re • cylEr φ₀ ξ + (J τ ξ).re • ringTangent₀ φ₀ ξ +
        (deriv (J τ) ξ).im • cylEz := by
  rw [funext (pertVecOfComplex_def φ₀ J τ)]
  exact ((((hasDerivAt_re_of_complex (hJ ξ).hasDerivAt).fun_smul (hasDerivAt_cylEr φ₀ ξ)).fun_add
    ((hasDerivAt_im_of_complex (hJ ξ).hasDerivAt).smul_const cylEz)).congr_deriv
    (by ext i; simp; ring)).deriv

/-- Exact bidirectional equivalence between `SatisfiesLinearizedKelvin` for
`pertVecOfComplex φ₀ J` and `SatisfiesComplexKelvin` for `J`. -/
theorem satisfiesLinearizedKelvin_pertVecOfComplex_iff (φ₀ β₁ ω : ℝ) (J : ℝ → ℝ → ℂ) :
    SatisfiesLinearizedKelvin φ₀ β₁ ω (pertVecOfComplex φ₀ J) ↔
      SatisfiesComplexKelvin β₁ ω J := by
  rw [satisfiesLinearizedKelvin_iff_sub_cylEr, satisfiesComplexKelvin_def]
  let jp := pertVecOfComplex φ₀ J
  have hτ_d : ∀ {τ ξ}, DifferentiableAt ℝ (fun u ↦ J u ξ) τ → HasDerivAt (fun u ↦ jp u ξ)
      ((deriv (fun u ↦ J u ξ) τ).re • cylEr φ₀ ξ + (deriv (fun u ↦ J u ξ) τ).im • cylEz) τ :=
    fun {τ ξ} h ↦ by
      rw [show (fun u ↦ jp u ξ) = fun u ↦ (J u ξ).re • cylEr φ₀ ξ + (J u ξ).im • cylEz from
        funext fun u ↦ pertVecOfComplex_def φ₀ J u ξ]
      exact ((hasDerivAt_re_of_complex h.hasDerivAt).smul_const _).fun_add
        ((hasDerivAt_im_of_complex h.hasDerivAt).smul_const _)
  have hξ2_d : ∀ {τ ξ}, (hJ : Differentiable ℝ (J τ)) → DifferentiableAt ℝ (deriv (J τ)) ξ →
      HasDerivAt (deriv (jp τ)) (((deriv (deriv (J τ)) ξ).re - (J τ ξ).re) • cylEr φ₀ ξ +
        (2 * (deriv (J τ) ξ).re) • ringTangent₀ φ₀ ξ + (deriv (deriv (J τ)) ξ).im • cylEz) ξ :=
    fun {τ ξ} hJ hJ' ↦ by
      change HasDerivAt (deriv (pertVecOfComplex φ₀ J τ)) _ ξ
      rw [funext (deriv_pertVecOfComplex_xi φ₀ hJ)]
      exact (((((hasDerivAt_re_of_complex hJ'.hasDerivAt).fun_smul
        (hasDerivAt_cylEr φ₀ ξ)).fun_add ((hasDerivAt_re_of_complex (hJ ξ).hasDerivAt).fun_smul
          (hasDerivAt_ringTangent₀ φ₀ ξ))).fun_add
        ((hasDerivAt_im_of_complex hJ'.hasDerivAt).smul_const cylEz))).congr_deriv
        (by ext i; simp; ring)
  have hτ_iff : (∀ τ ξ, DifferentiableAt ℝ (fun u ↦ jp u ξ) τ) ↔
      ∀ τ ξ, DifferentiableAt ℝ (fun u ↦ J u ξ) τ :=
    ⟨fun h τ ξ ↦ diffAt_complex_of_proj (differentiableAt_const _) (differentiableAt_const _)
      (h τ ξ) (fun u ↦ (inner_cylEr_pertVecOfComplex φ₀ J u ξ).symm)
      (fun u ↦ (inner_cylEz_pertVecOfComplex φ₀ J u ξ).symm),
      fun h τ ξ ↦ (hτ_d (h τ ξ)).differentiableAt⟩
  have hξ_iff : (∀ τ, Differentiable ℝ (jp τ)) ↔ ∀ τ, Differentiable ℝ (J τ) :=
    ⟨fun h τ ξ ↦ diffAt_complex_of_proj (differentiable_cylEr φ₀ ξ) (differentiableAt_const _)
      (h τ ξ) (fun y ↦ (inner_cylEr_pertVecOfComplex φ₀ J τ y).symm)
      (fun y ↦ (inner_cylEz_pertVecOfComplex φ₀ J τ y).symm), fun h τ ξ ↦ by
      change DifferentiableAt ℝ (pertVecOfComplex φ₀ J τ) ξ
      rw [funext (pertVecOfComplex_def φ₀ J τ)]
      exact (((hasDerivAt_re_of_complex (h τ ξ).hasDerivAt).fun_smul
        (hasDerivAt_cylEr φ₀ ξ)).fun_add
        ((hasDerivAt_im_of_complex (h τ ξ).hasDerivAt).smul_const cylEz)).differentiableAt⟩
  have hrhs_vec : ∀ (hJξ : ∀ τ, Differentiable ℝ (J τ))
      (hJξ2 : ∀ τ, Differentiable ℝ (deriv (J τ))) (τ ξ : ℝ),
      β₁ • euclidCross (ringTangent₀ φ₀ ξ) (jp τ ξ + deriv (deriv (jp τ)) ξ) - ω • cylEr φ₀ ξ =
        (β₁ * ((deriv (deriv (J τ)) ξ).im + (J τ ξ).im) - ω) • cylEr φ₀ ξ +
          (-β₁ * (deriv (deriv (J τ)) ξ).re) • cylEz := fun hJξ hJξ2 τ ξ ↦ by
    rw [show deriv (deriv (jp τ)) ξ = _ from (hξ2_d (hJξ τ) (hJξ2 τ ξ)).deriv,
      show jp τ ξ = pertVecOfComplex φ₀ J τ ξ from rfl, pertVecOfComplex_def,
      show (J τ ξ).re • cylEr φ₀ ξ + (J τ ξ).im • cylEz +
        (((deriv (deriv (J τ)) ξ).re - (J τ ξ).re) • cylEr φ₀ ξ +
          (2 * (deriv (J τ) ξ).re) • ringTangent₀ φ₀ ξ + (deriv (deriv (J τ)) ξ).im • cylEz) =
        (deriv (deriv (J τ)) ξ).re • cylEr φ₀ ξ + (2 * (deriv (J τ) ξ).re) • ringTangent₀ φ₀ ξ +
          ((J τ ξ).im + (deriv (deriv (J τ)) ξ).im) • cylEz by ext i; simp; ring]
    simp only [euclidCross_add_right, euclidCross_smul_right, euclidCross_ringTangent₀_cylEr,
      euclidCross_self, euclidCross_ringTangent₀_cylEz, smul_zero, add_zero, smul_neg]
    ext i; simp; ring
  constructor
  · rintro ⟨hτ, hξ, hξ2, hpde⟩
    have hJτ := hτ_iff.1 hτ; have hJξ := hξ_iff.1 hξ
    have hJξ2 : ∀ τ, Differentiable ℝ (deriv (J τ)) := fun τ ξ ↦
      diffAt_complex_of_proj (differentiable_cylEr φ₀ ξ) (differentiableAt_const cylEz) (hξ2 τ ξ)
        (fun y ↦ by
          rw [deriv_pertVecOfComplex_xi φ₀ (hJξ τ) y]; simp [inner_add_right, inner_smul_right])
        (fun y ↦ by
          rw [deriv_pertVecOfComplex_xi φ₀ (hJξ τ) y]; simp [inner_add_right, inner_smul_right])
    refine ⟨hJτ, hJξ, hJξ2, fun τ ξ ↦ ?_⟩
    have heq_vec := hpde τ ξ; rw [(hτ_d (hJτ τ ξ)).deriv, hrhs_vec hJξ hJξ2 τ ξ] at heq_vec
    have hre_p := congr_arg (inner ℝ (cylEr φ₀ ξ)) heq_vec
    have him_p := congr_arg (inner ℝ cylEz) heq_vec
    simp only [inner_add_right, inner_smul_right, inner_cylEr_self, inner_cylEr_cylEz,
      inner_cylEz_cylEr, inner_cylEz_self, mul_one, mul_zero, add_zero, zero_add] at hre_p him_p
    exact Complex.ext (by rw [hre_p]; simp [Complex.mul_re, Complex.div_ofNat])
      (by rw [him_p]; simp [Complex.mul_im, Complex.div_ofNat])
  · rintro ⟨hJτ, hJξ, hJξ2, hpde⟩
    refine ⟨hτ_iff.2 hJτ, hξ_iff.2 hJξ, fun τ ξ ↦ (hξ2_d (hJξ τ) (hJξ2 τ ξ)).differentiableAt,
      fun τ ξ ↦ ?_⟩
    rw [(hτ_d (hJτ τ ξ)).deriv, hrhs_vec hJξ hJξ2 τ ξ, hpde τ ξ]
    ext i; simp [Complex.mul_re, Complex.mul_im, Complex.div_ofNat]

/-- Transverse perturbation characterization via `complexPertAmp φ₀ jp`. -/
theorem satisfiesLinearizedKelvin_iff_complexPertAmp {φ₀ β₁ ω : ℝ}
    {jp : ℝ → ℝ → EuclideanSpace ℝ (Fin 3)}
    (htrans : ∀ τ ξ, inner ℝ (ringTangent₀ φ₀ ξ) (jp τ ξ) = 0) :
    SatisfiesLinearizedKelvin φ₀ β₁ ω jp ↔
      SatisfiesComplexKelvin β₁ ω (complexPertAmp φ₀ jp) := by
  rw [← satisfiesLinearizedKelvin_pertVecOfComplex_iff φ₀ β₁ ω,
    show pertVecOfComplex φ₀ (complexPertAmp φ₀ jp) = jp by
      ext τ ξ i; rw [pertVecOfComplex_complexPertAmp (htrans τ ξ)]]

end ComplexKelvin

/-! ### 4. Fourier-mode solution, conjugation reciprocity, dispersion, and excess radius -/

section KelvinModes

/-- Dimensionless Kelvin frequency coefficient `n √(n² - 1)`. -/
noncomputable def kelvinFreqCoeff (n : ℤ) : ℝ := (n : ℝ) * Real.sqrt ((n : ℝ) ^ 2 - 1)
theorem kelvinFreqCoeff_def (n : ℤ) :
    kelvinFreqCoeff n = (n : ℝ) * Real.sqrt ((n : ℝ) ^ 2 - 1) := rfl

/-- Nonnegativity of `(n : ℝ)² - 1` for every nonzero integer mode `n ≠ 0`. -/
theorem sub_one_sq_nonneg_of_ne_zero {n : ℤ} (hn : n ≠ 0) : 0 ≤ (n : ℝ) ^ 2 - 1 := by
  have hcast : (1 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hn
  nlinarith [sq_abs (n : ℝ)]

/-- Strict positivity of `(n : ℝ)² - 1` for helical modes `2 ≤ n.natAbs`. -/
theorem sub_one_sq_pos_of_two_le_natAbs {n : ℤ} (hn : 2 ≤ n.natAbs) : 0 < (n : ℝ) ^ 2 - 1 := by
  have habs : (2 : ℤ) ≤ |n| := by have := Int.natCast_natAbs n; omega
  have hcast : (2 : ℝ) ≤ |(n : ℝ)| := by rw [← Int.cast_abs]; exact_mod_cast habs
  nlinarith [sq_abs (n : ℝ)]

@[simp, grind =] theorem kelvinFreqCoeff_zero : kelvinFreqCoeff 0 = 0 := by simp [kelvinFreqCoeff]
@[simp, grind =] theorem kelvinFreqCoeff_one : kelvinFreqCoeff 1 = 0 := by simp [kelvinFreqCoeff]
@[simp, grind =] theorem kelvinFreqCoeff_neg (n : ℤ) :
    kelvinFreqCoeff (-n) = -kelvinFreqCoeff n := by simp [kelvinFreqCoeff]
theorem kelvinFreqCoeff_neg_one : kelvinFreqCoeff (-1) = 0 := by simp

/-- Algebraic square identity `(kelvinFreqCoeff n)² = n² (n² - 1)` for all `n : ℤ`. -/
theorem kelvinFreqCoeff_sq (n : ℤ) : kelvinFreqCoeff n ^ 2 = (n : ℝ) ^ 2 * ((n : ℝ) ^ 2 - 1) := by
  rcases eq_or_ne n 0 with rfl | hn; · simp
  rw [kelvinFreqCoeff, mul_pow, Real.sq_sqrt (sub_one_sq_nonneg_of_ne_zero hn)]

/-- Kelvin conjugation factor `2 (n √(n² - 1) - n² + 1 / 2)` in `\label{jn_jn-conj}`. -/
noncomputable def kelvinConjFactor (n : ℤ) : ℝ :=
  2 * ((n : ℝ) * Real.sqrt ((n : ℝ) ^ 2 - 1) - (n : ℝ) ^ 2 + 1 / 2)
theorem kelvinConjFactor_def (n : ℤ) :
    kelvinConjFactor n = 2 * ((n : ℝ) * Real.sqrt ((n : ℝ) ^ 2 - 1) - (n : ℝ) ^ 2 + 1 / 2) := rfl
theorem kelvinConjFactor_eq_freqCoeff (n : ℤ) :
    kelvinConjFactor n = 2 * (kelvinFreqCoeff n - (n : ℝ) ^ 2 + 1 / 2) := rfl

@[simp, grind =] theorem kelvinConjFactor_zero : kelvinConjFactor 0 = 1 := by
  simp [kelvinConjFactor]
@[simp, grind =] theorem kelvinConjFactor_one : kelvinConjFactor 1 = -1 := by
  simp [kelvinConjFactor]; norm_num
@[simp, grind =] theorem kelvinConjFactor_neg_one : kelvinConjFactor (-1) = -1 := by
  simp [kelvinConjFactor]; norm_num

/-- Exact reciprocity `kelvinConjFactor n * kelvinConjFactor (-n) = 1` for all `n : ℤ`. -/
theorem kelvinConjFactor_mul_neg (n : ℤ) : kelvinConjFactor n * kelvinConjFactor (-n) = 1 := by
  rw [kelvinConjFactor_eq_freqCoeff, kelvinConjFactor_eq_freqCoeff, kelvinFreqCoeff_neg]
  push_cast; linear_combination -4 * kelvinFreqCoeff_sq n

theorem kelvinConjFactor_ne_zero (n : ℤ) : kelvinConjFactor n ≠ 0 := fun h ↦ by
  have hm := kelvinConjFactor_mul_neg n; rw [h, zero_mul] at hm; exact zero_ne_one hm

/-- Conjugation reciprocity `\label{jn_jn-conj}`: `conj(j_{-n}) = kelvinConjFactor n * j_n`. -/
def SatisfiesKelvinConjRelation (jCoeff : ℤ →₀ ℂ) : Prop :=
  ∀ n : ℤ, star (jCoeff (-n)) = (kelvinConjFactor n : ℂ) * jCoeff n
theorem satisfiesKelvinConjRelation_def (jCoeff : ℤ →₀ ℂ) : SatisfiesKelvinConjRelation jCoeff =
    ∀ n : ℤ, star (jCoeff (-n)) = (kelvinConjFactor n : ℂ) * jCoeff n := rfl
@[simp, grind =] theorem satisfiesKelvinConjRelation_iff (jCoeff : ℤ →₀ ℂ) :
    SatisfiesKelvinConjRelation jCoeff ↔
      ∀ n : ℤ, star (jCoeff (-n)) = (kelvinConjFactor n : ℂ) * jCoeff n := Iff.rfl

/-- Under `SatisfiesKelvinConjRelation jCoeff`, `(jCoeff 0).im = 0` (`line 321`). -/
theorem SatisfiesKelvinConjRelation.im_zero_eq_zero {jCoeff : ℤ →₀ ℂ}
    (h : SatisfiesKelvinConjRelation jCoeff) : (jCoeff 0).im = 0 := by
  have him := congr_arg Complex.im (h 0)
  simp only [neg_zero, kelvinConjFactor_zero, Complex.ofReal_one, one_mul,
    Complex.star_def, Complex.conj_im] at him; linarith

theorem SatisfiesKelvinConjRelation.apply_zero_eq_re {jCoeff : ℤ →₀ ℂ}
    (h : SatisfiesKelvinConjRelation jCoeff) : jCoeff 0 = ((jCoeff 0).re : ℂ) :=
  Complex.ext rfl h.im_zero_eq_zero

/-- Under `SatisfiesKelvinConjRelation jCoeff`, `star (jCoeff (-1)) = -jCoeff 1` (`line 322`). -/
theorem SatisfiesKelvinConjRelation.star_neg_one {jCoeff : ℤ →₀ ℂ}
    (h : SatisfiesKelvinConjRelation jCoeff) : star (jCoeff (-1)) = -jCoeff 1 := by
  simpa using h 1

theorem SatisfiesKelvinConjRelation.apply_one {jCoeff : ℤ →₀ ℂ}
    (h : SatisfiesKelvinConjRelation jCoeff) : jCoeff 1 = -star (jCoeff (-1)) := by
  simpa using (congr_arg Neg.neg h.star_neg_one).symm

/-- Explicit expression `j_n = kelvinConjFactor (-n) * conj(j_{-n})`. -/
theorem SatisfiesKelvinConjRelation.apply_eq_conjFactor_mul_star {jCoeff : ℤ →₀ ℂ}
    (h : SatisfiesKelvinConjRelation jCoeff) (n : ℤ) :
    jCoeff n = (kelvinConjFactor (-n) : ℂ) * star (jCoeff (-n)) := by
  have hneg := h (-n); rw [neg_neg] at hneg
  refine Complex.ext (by simpa [Complex.mul_re] using congr_arg Complex.re hneg) ?_
  have hi := congr_arg Complex.im hneg
  simp only [Complex.star_def, Complex.conj_im, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, add_zero] at hi ⊢; linarith

/-- Helical-mode relation `star (jCoeff (-n)) = kelvinConjFactor n * jCoeff n` for `2 ≤ n`. -/
theorem SatisfiesKelvinConjRelation.star_neg_nat {jCoeff : ℤ →₀ ℂ}
    (h : SatisfiesKelvinConjRelation jCoeff) {n : ℕ} (_hn : 2 ≤ n) :
    star (jCoeff (-(n : ℤ))) = (kelvinConjFactor (n : ℤ) : ℂ) * jCoeff (n : ℤ) := h (n : ℤ)

theorem SatisfiesKelvinConjRelation.neg_mem_support_iff {jCoeff : ℤ →₀ ℂ}
    (h : SatisfiesKelvinConjRelation jCoeff) (n : ℤ) :
    -n ∈ jCoeff.support ↔ n ∈ jCoeff.support := by
  simp only [Finsupp.mem_support_iff, ne_eq]
  exact ⟨fun hneg hn ↦ hneg (star_eq_zero.1 (by simpa [hn] using h n)),
    fun hn hneg ↦ hn (by rw [h.apply_eq_conjFactor_mul_star n, hneg, star_zero, mul_zero])⟩

/-- Canonical constructor building `ℤ →₀ ℂ` satisfying `SatisfiesKelvinConjRelation` from
`(j0 : ℝ)`, `(jm1 : ℂ)`, and `(jNeg : ℕ →₀ ℂ)` (`lines 320–324`). -/
noncomputable def mkKelvinCoeffs (j0 : ℝ) (jm1 : ℂ) (jNeg : ℕ →₀ ℂ) : ℤ →₀ ℂ :=
  Finsupp.single 0 (j0 : ℂ) + Finsupp.single (-1) jm1 + Finsupp.single 1 (-star jm1) +
    ∑ n ∈ jNeg.support.filter (2 ≤ ·), (Finsupp.single (-(n : ℤ)) (jNeg n) +
      Finsupp.single (n : ℤ) ((kelvinConjFactor (-(n : ℤ)) : ℂ) * star (jNeg n)))

theorem mkKelvinCoeffs_def (j0 : ℝ) (jm1 : ℂ) (jNeg : ℕ →₀ ℂ) : mkKelvinCoeffs j0 jm1 jNeg =
    Finsupp.single 0 (j0 : ℂ) + Finsupp.single (-1) jm1 + Finsupp.single 1 (-star jm1) +
      ∑ n ∈ jNeg.support.filter (2 ≤ ·), (Finsupp.single (-(n : ℤ)) (jNeg n) +
        Finsupp.single (n : ℤ) ((kelvinConjFactor (-(n : ℤ)) : ℂ) * star (jNeg n))) := rfl

private lemma mkKelvinCoeffs_low (j0 : ℝ) (jm1 : ℂ) (jNeg : ℕ →₀ ℂ) {k : ℤ} (hk : k.natAbs < 2) :
    mkKelvinCoeffs j0 jm1 jNeg k = Finsupp.single 0 (j0 : ℂ) k + Finsupp.single (-1) jm1 k +
      Finsupp.single 1 (-star jm1) k := by
  rw [mkKelvinCoeffs, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.finsetSum_apply, Finset.sum_eq_zero fun n hn ↦ by
      have := (Finset.mem_filter.1 hn).2
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by omega),
        Finsupp.single_eq_of_ne (by omega), add_zero], add_zero]

@[simp, grind =] theorem mkKelvinCoeffs_zero (j0 : ℝ) (jm1 : ℂ) (jNeg : ℕ →₀ ℂ) :
    mkKelvinCoeffs j0 jm1 jNeg 0 = (j0 : ℂ) := by
  rw [mkKelvinCoeffs_low j0 jm1 jNeg (by decide)]; simp
@[simp, grind =] theorem mkKelvinCoeffs_neg_one (j0 : ℝ) (jm1 : ℂ) (jNeg : ℕ →₀ ℂ) :
    mkKelvinCoeffs j0 jm1 jNeg (-1) = jm1 := by
  rw [mkKelvinCoeffs_low j0 jm1 jNeg (by decide)]; simp
@[simp, grind =] theorem mkKelvinCoeffs_one (j0 : ℝ) (jm1 : ℂ) (jNeg : ℕ →₀ ℂ) :
    mkKelvinCoeffs j0 jm1 jNeg 1 = -star jm1 := by
  rw [mkKelvinCoeffs_low j0 jm1 jNeg (by decide)]; simp

/-- Evaluation of `mkKelvinCoeffs` at negative helical indices `-(n : ℤ)` for `2 ≤ n`. -/
theorem mkKelvinCoeffs_neg_nat (j0 : ℝ) (jm1 : ℂ) (jNeg : ℕ →₀ ℂ) {n : ℕ} (hn : 2 ≤ n) :
    mkKelvinCoeffs j0 jm1 jNeg (-(n : ℤ)) = jNeg n := by
  rw [mkKelvinCoeffs, Finsupp.add_apply, Finsupp.add_apply, Finsupp.add_apply,
    Finsupp.finsetSum_apply, Finsupp.single_eq_of_ne (by omega),
    Finsupp.single_eq_of_ne (by omega), Finsupp.single_eq_of_ne (by omega)]
  simp only [add_zero, zero_add]
  by_cases hmem : n ∈ jNeg.support
  · rw [Finset.sum_eq_single n (fun m hm hmn ↦ by
      have := (Finset.mem_filter.1 hm).2
      rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by omega),
        Finsupp.single_eq_of_ne (by omega), add_zero])
      (fun h ↦ absurd (Finset.mem_filter.2 ⟨hmem, hn⟩) h),
      Finsupp.add_apply, Finsupp.single_eq_same, Finsupp.single_eq_of_ne (by omega), add_zero]
  · rw [Finsupp.notMem_support_iff.1 hmem]; refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hmn : m ≠ n := fun h ↦ hmem (h ▸ (Finset.mem_filter.1 hm).1)
    have := (Finset.mem_filter.1 hm).2
    rw [Finsupp.add_apply, Finsupp.single_eq_of_ne (by omega),
      Finsupp.single_eq_of_ne (by omega), add_zero]

private lemma satisfiesKelvinConjRelation_add {f g : ℤ →₀ ℂ}
    (hf : SatisfiesKelvinConjRelation f) (hg : SatisfiesKelvinConjRelation g) :
    SatisfiesKelvinConjRelation (f + g) := fun n ↦ by simp [star_add, hf n, hg n, mul_add]

/-- Every mode tuple built by `mkKelvinCoeffs` satisfies `SatisfiesKelvinConjRelation`. -/
theorem satisfiesKelvinConjRelation_mkKelvinCoeffs (j0 : ℝ) (jm1 : ℂ) (jNeg : ℕ →₀ ℂ) :
    SatisfiesKelvinConjRelation (mkKelvinCoeffs j0 jm1 jNeg) := by
  rw [mkKelvinCoeffs, add_assoc (Finsupp.single 0 (j0 : ℂ))]
  refine satisfiesKelvinConjRelation_add (satisfiesKelvinConjRelation_add
    (fun n ↦ by rcases eq_or_ne n 0 with rfl | hn <;> simp [*]) (fun n ↦ by
      rcases eq_or_ne n 1 with rfl | hn1; · simp
      rcases eq_or_ne n (-1) with rfl | hnm1; · simp
      simp [show (-1 : ℤ) ≠ -n by omega, show (1 : ℤ) ≠ -n by omega,
        show (-1 : ℤ) ≠ n by omega, show (1 : ℤ) ≠ n by omega]))
    (Finset.sum_induction _ SatisfiesKelvinConjRelation
      (fun _ _ ↦ satisfiesKelvinConjRelation_add) (fun _ ↦ by simp) fun m hm n ↦ ?_)
  have := (Finset.mem_filter.1 hm).2
  rcases eq_or_ne n (m : ℤ) with rfl | hnm
  · simp only [Finsupp.add_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne (show -(m : ℤ) ≠ (m : ℤ) by omega),
      Finsupp.single_eq_of_ne (show (m : ℤ) ≠ -(m : ℤ) by omega), add_zero, zero_add, ← mul_assoc]
    norm_cast; rw [kelvinConjFactor_mul_neg, Complex.ofReal_one, one_mul]
  · rcases eq_or_ne n (-(m : ℤ)) with rfl | hnm'
    · simp [show -(m : ℤ) ≠ (m : ℤ) by omega, show (m : ℤ) ≠ -(m : ℤ) by omega]
    · simp [show -(m : ℤ) ≠ -n by omega, show (m : ℤ) ≠ -n by omega,
        show -(m : ℤ) ≠ n by omega, show (m : ℤ) ≠ n by omega]

/-- Uniqueness of `SatisfiesKelvinConjRelation` mode families from `(jCoeff 0).re`,
`jCoeff (-1)`, and `{jCoeff (-(n : ℤ)) | 2 ≤ n}` (`lines 320–324`). -/
theorem SatisfiesKelvinConjRelation.ext {f g : ℤ →₀ ℂ}
    (hf : SatisfiesKelvinConjRelation f) (hg : SatisfiesKelvinConjRelation g)
    (h0 : (f 0).re = (g 0).re) (hm1 : f (-1) = g (-1))
    (hneg : ∀ n : ℕ, 2 ≤ n → f (-(n : ℤ)) = g (-(n : ℤ))) : f = g := by
  ext k; rcases lt_trichotomy k 0 with hkneg | rfl | hkpos
  · rcases eq_or_ne k (-1) with rfl | hkm1; · exact hm1
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = -(n : ℤ) := ⟨(-k).toNat, by omega⟩; exact hneg n (by omega)
  · rw [hf.apply_zero_eq_re, hg.apply_zero_eq_re, h0]
  · rcases eq_or_ne k 1 with rfl | hk1; · rw [hf.apply_one, hg.apply_one, hm1]
    obtain ⟨n, rfl⟩ : ∃ n : ℕ, k = (n : ℤ) := ⟨k.toNat, by omega⟩
    rw [hf.apply_eq_conjFactor_mul_star, hg.apply_eq_conjFactor_mul_star, hneg n (by omega)]

/-- Fourier-series complex perturbation solution `\label{sol_1}` (`line 287`). -/
noncomputable def kelvinComplexSol (β₁ ω : ℝ) (jCoeff : ℤ →₀ ℂ) (τ ξ : ℝ) : ℂ :=
  (∑ n ∈ jCoeff.support,
    jCoeff n * Complex.exp (Complex.I * ((n : ℂ) * ξ + (kelvinFreqCoeff n * β₁ : ℝ) * τ))) -
      (ω : ℂ) * τ

theorem kelvinComplexSol_def (β₁ ω : ℝ) (jCoeff : ℤ →₀ ℂ) (τ ξ : ℝ) :
    kelvinComplexSol β₁ ω jCoeff τ ξ = (∑ n ∈ jCoeff.support,
      jCoeff n * Complex.exp (Complex.I * ((n : ℂ) * ξ + (kelvinFreqCoeff n * β₁ : ℝ) * τ))) -
        (ω : ℂ) * τ := rfl

private noncomputable def kelvinExp (β₁ : ℝ) (n : ℤ) (τ ξ : ℝ) : ℂ :=
  Complex.exp (Complex.I * ((n : ℂ) * ξ + (kelvinFreqCoeff n * β₁ : ℝ) * τ))

private lemma star_kelvinExp (β₁ : ℝ) (n : ℤ) (τ ξ : ℝ) :
    star (kelvinExp β₁ n τ ξ) = kelvinExp β₁ (-n) τ ξ := by
  simp only [kelvinExp, Complex.star_def, ← Complex.exp_conj, kelvinFreqCoeff_neg]
  congr 1; push_cast; simp; ring

private lemma hasDerivAt_kelvinExp_tau (β₁ : ℝ) (n : ℤ) (τ ξ : ℝ) :
    HasDerivAt (fun u ↦ kelvinExp β₁ n u ξ)
      (Complex.I * (kelvinFreqCoeff n * β₁ : ℝ) * kelvinExp β₁ n τ ξ) τ :=
  ((Complex.hasDerivAt_exp _).comp τ (by simpa [mul_one] using
    ((((hasDerivAt_id τ).ofReal_comp.const_mul
      ((kelvinFreqCoeff n * β₁ : ℝ) : ℂ)).const_add ((n : ℂ) * ξ)).const_mul
      Complex.I))).congr_deriv (mul_comm _ _)

private lemma hasDerivAt_kelvinExp_xi (β₁ : ℝ) (n : ℤ) (τ ξ : ℝ) :
    HasDerivAt (kelvinExp β₁ n τ) (Complex.I * (n : ℂ) * kelvinExp β₁ n τ ξ) ξ :=
  ((Complex.hasDerivAt_exp _).comp ξ (by simpa [mul_one] using
    ((((hasDerivAt_id ξ).ofReal_comp.const_mul (n : ℂ)).add_const
      ((kelvinFreqCoeff n * β₁ : ℝ) * (τ : ℂ))).const_mul Complex.I))).congr_deriv (mul_comm _ _)

/-- Exact solution theorem (`lines 283–295`): `SatisfiesKelvinConjRelation jCoeff` implies
`SatisfiesComplexKelvin β₁ ω (kelvinComplexSol β₁ ω jCoeff)`. -/
theorem satisfiesComplexKelvin_kelvinComplexSol {jCoeff : ℤ →₀ ℂ}
    (hconj : SatisfiesKelvinConjRelation jCoeff) (β₁ ω : ℝ) :
    SatisfiesComplexKelvin β₁ ω (kelvinComplexSol β₁ ω jCoeff) := by
  have hd_τ : ∀ τ ξ, HasDerivAt (fun u ↦ kelvinComplexSol β₁ ω jCoeff u ξ) ((∑ n ∈ jCoeff.support,
      jCoeff n * (Complex.I * (kelvinFreqCoeff n * β₁ : ℝ) * kelvinExp β₁ n τ ξ)) - (ω : ℂ)) τ :=
    fun τ ξ ↦ ((HasDerivAt.fun_sum fun n (_ : n ∈ jCoeff.support) ↦
      (hasDerivAt_kelvinExp_tau β₁ n τ ξ).const_mul (jCoeff n)).fun_sub
      (by simpa using ((hasDerivAt_id τ).ofReal_comp).const_mul (ω : ℂ))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun u ↦ by simp [kelvinComplexSol_def, kelvinExp])
  have hd_ξ : ∀ τ ξ, HasDerivAt (kelvinComplexSol β₁ ω jCoeff τ)
      (∑ n ∈ jCoeff.support, jCoeff n * (Complex.I * (n : ℂ) * kelvinExp β₁ n τ ξ)) ξ :=
    fun τ ξ ↦ ((HasDerivAt.fun_sum fun n (_ : n ∈ jCoeff.support) ↦
      (hasDerivAt_kelvinExp_xi β₁ n τ ξ).const_mul (jCoeff n)).sub_const
      ((ω : ℂ) * τ)).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ by simp [kelvinComplexSol_def, kelvinExp])
  have hd2_ξ : ∀ τ ξ, HasDerivAt (deriv (kelvinComplexSol β₁ ω jCoeff τ))
      (∑ n ∈ jCoeff.support, jCoeff n * (-(n : ℂ) ^ 2 * kelvinExp β₁ n τ ξ)) ξ := fun τ ξ ↦ by
    rw [funext fun y ↦ (hd_ξ τ y).deriv]
    refine (HasDerivAt.fun_sum fun n (_ : n ∈ jCoeff.support) ↦
      ((hasDerivAt_kelvinExp_xi β₁ n τ ξ).const_mul (Complex.I * (n : ℂ))).const_mul
        (jCoeff n)).congr_deriv (Finset.sum_congr rfl fun n _ ↦ ?_)
    rw [show jCoeff n * (Complex.I * (n : ℂ) * (Complex.I * (n : ℂ) * kelvinExp β₁ n τ ξ)) =
        jCoeff n * ((Complex.I * Complex.I) * (n : ℂ) ^ 2 * kelvinExp β₁ n τ ξ) by ring]
    simp [Complex.I_mul_I]
  refine ⟨fun τ ξ ↦ (hd_τ τ ξ).differentiableAt, fun τ ξ ↦ (hd_ξ τ ξ).differentiableAt,
    fun τ ξ ↦ (hd2_ξ τ ξ).differentiableAt, fun τ ξ ↦ ?_⟩
  rw [(hd_τ τ ξ).deriv, (hd2_ξ τ ξ).deriv]
  have hstar_sum : star (∑ n ∈ jCoeff.support, jCoeff n * kelvinExp β₁ n τ ξ) =
      ∑ n ∈ jCoeff.support, (kelvinConjFactor n : ℂ) * jCoeff n * kelvinExp β₁ n τ ξ := by
    rw [Complex.star_def, map_sum]; simp only [← Complex.star_def, star_mul', star_kelvinExp]
    refine Finset.sum_bij (fun n _ ↦ -n) (fun n hn ↦ (hconj.neg_mem_support_iff n).2 hn)
      (fun _ _ _ _ hab ↦ neg_inj.1 hab)
      (fun b hb ↦ ⟨-b, (hconj.neg_mem_support_iff b).2 hb, neg_neg b⟩) fun n _ ↦ ?_
    have hn := hconj (-n); rw [neg_neg] at hn; rw [hn]
  have hsub_star : (kelvinComplexSol β₁ ω jCoeff τ ξ -
      star (kelvinComplexSol β₁ ω jCoeff τ ξ)) / 2 = ∑ n ∈ jCoeff.support,
        jCoeff n * ((((n : ℝ) ^ 2 - kelvinFreqCoeff n : ℝ) : ℂ) * kelvinExp β₁ n τ ξ) := by
    rw [kelvinComplexSol_def, star_sub, star_mul', Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal, sub_sub_sub_cancel_right, ← Complex.star_def]
    change ((∑ n ∈ jCoeff.support, jCoeff n * kelvinExp β₁ n τ ξ) -
      star (∑ n ∈ jCoeff.support, jCoeff n * kelvinExp β₁ n τ ξ)) / 2 = _
    rw [hstar_sum, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    have hcf : (1 - (kelvinConjFactor n : ℂ)) / 2 = (((n : ℝ) ^ 2 - kelvinFreqCoeff n : ℝ) : ℂ) :=
      by exact_mod_cast (show (1 - kelvinConjFactor n) / 2 = (n : ℝ) ^ 2 - kelvinFreqCoeff n by
        rw [kelvinConjFactor_eq_freqCoeff]; ring)
    rw [← hcf]; ring
  rw [hsub_star, ← Finset.sum_add_distrib, Finset.mul_sum]; congr 1
  exact Finset.sum_congr rfl fun n _ ↦ by push_cast; ring

/-- Vector corollary: `pertVecOfComplex φ₀ (kelvinComplexSol β₁ ω jCoeff)` solves
`SatisfiesLinearizedKelvin`. -/
theorem satisfiesLinearizedKelvin_kelvinComplexSol {jCoeff : ℤ →₀ ℂ}
    (hconj : SatisfiesKelvinConjRelation jCoeff) (φ₀ β₁ ω : ℝ) :
    SatisfiesLinearizedKelvin φ₀ β₁ ω (pertVecOfComplex φ₀ (kelvinComplexSol β₁ ω jCoeff)) :=
  (satisfiesLinearizedKelvin_pertVecOfComplex_iff φ₀ β₁ ω _).2
    (satisfiesComplexKelvin_kelvinComplexSol hconj β₁ ω)

/-- `2π`-periodicity of `kelvinComplexSol β₁ ω jCoeff τ` in `ξ`. -/
theorem periodic_kelvinComplexSol (β₁ ω : ℝ) (jCoeff : ℤ →₀ ℂ) (τ : ℝ) :
    Function.Periodic (kelvinComplexSol β₁ ω jCoeff τ) (2 * Real.pi) := fun ξ ↦ by
  simp only [kelvinComplexSol_def]; congr 1; refine Finset.sum_congr rfl fun n _ ↦ ?_; congr 1
  rw [show Complex.I * ((n : ℂ) * (ξ + 2 * Real.pi : ℝ) + (kelvinFreqCoeff n * β₁ : ℝ) * τ) =
      Complex.I * ((n : ℂ) * ξ + (kelvinFreqCoeff n * β₁ : ℝ) * τ) +
        (n : ℂ) * (2 * Real.pi * Complex.I) by push_cast; ring,
    Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

private lemma integral_exp_int_mul_I {k : ℤ} (hk : k ≠ 0) :
    ∫ ξ in (0 : ℝ)..(2 * Real.pi), Complex.exp (Complex.I * (k : ℂ) * ξ) = 0 := by
  have hkC : Complex.I * (k : ℂ) ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.2 hk)
  have hF : ∀ ξ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun y : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * y) / (Complex.I * (k : ℂ)))
        (Complex.exp (Complex.I * (k : ℂ) * ξ)) ξ := fun ξ _ ↦
    (((Complex.hasDerivAt_exp _).comp ξ (by simpa [mul_one] using
      ((hasDerivAt_id ξ).ofReal_comp).const_mul (Complex.I * (k : ℂ)))).div_const _).congr_deriv
      (mul_div_cancel_right₀ _ hkC)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF
    ((by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)),
    show Complex.exp (Complex.I * (k : ℂ) * (2 * Real.pi : ℝ)) = 1 by
      rw [show Complex.I * (k : ℂ) * (2 * Real.pi : ℝ) = (k : ℂ) * (2 * Real.pi * Complex.I) by
        push_cast; ring, Complex.exp_int_mul_two_pi_mul_I],
    Complex.ofReal_zero, mul_zero, Complex.exp_zero, sub_self]

private lemma integral_re_exp_smul_cylEr_eq_zero (φ₀ : ℝ) (c : ℂ) {n : ℤ}
    (hn1 : n ≠ 1) (hnm1 : n ≠ -1) : ∫ ξ in (0 : ℝ)..(2 * Real.pi),
      (c * Complex.exp (Complex.I * (n : ℂ) * ξ)).re • cylEr φ₀ ξ = 0 := by
  have hexp_pm : ∀ (s : ℤ) (ξ : ℝ),
      Complex.exp (Complex.I * (n : ℂ) * ξ) * Complex.exp ((s : ℂ) * ((φ₀ + ξ : ℝ) * Complex.I)) =
        Complex.exp ((s : ℂ) * Complex.I * φ₀) *
          Complex.exp (Complex.I * ((n + s : ℤ) : ℂ) * ξ) :=
    fun s ξ ↦ by rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
  have hvanish : ∀ (a b : ℂ) (f : ℝ → ℝ), Continuous f →
      (∀ ξ : ℝ, c * Complex.exp (Complex.I * (n : ℂ) * ξ) * (f ξ : ℂ) =
        a * Complex.exp (Complex.I * ((n + 1 : ℤ) : ℂ) * ξ) +
          b * Complex.exp (Complex.I * ((n - 1 : ℤ) : ℂ) * ξ)) →
      ∫ ξ in (0 : ℝ)..(2 * Real.pi),
        (c * Complex.exp (Complex.I * (n : ℂ) * ξ)).re * f ξ = 0 := fun a b f hf hcomb ↦ by
    have hi1 : IntervalIntegrable (fun ξ : ℝ ↦
        a * Complex.exp (Complex.I * ((n + 1 : ℤ) : ℂ) * ξ)) volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)
    have hi2 : IntervalIntegrable (fun ξ : ℝ ↦
        b * Complex.exp (Complex.I * ((n - 1 : ℤ) : ℂ) * ξ)) volume 0 (2 * Real.pi) :=
      (by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi)
    have hint : IntervalIntegrable (fun ξ : ℝ ↦
        c * Complex.exp (Complex.I * (n : ℂ) * ξ) * (f ξ : ℂ)) volume 0 (2 * Real.pi) :=
      ((continuous_const.mul (by fun_prop : Continuous _)).mul
        (Complex.continuous_ofReal.comp hf)).intervalIntegrable 0 (2 * Real.pi)
    have hre := Complex.reCLM.intervalIntegral_comp_comm hint
    rw [funext hcomb, intervalIntegral.integral_add hi1 hi2, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const_mul, integral_exp_int_mul_I (by omega),
      integral_exp_int_mul_I (by omega), mul_zero, mul_zero, add_zero, map_zero] at hre
    simpa [Complex.mul_re] using hre
  have hcos := hvanish (c * Complex.exp (Complex.I * φ₀) / 2)
    (c * Complex.exp (-Complex.I * φ₀) / 2) (fun ξ ↦ Real.cos (φ₀ + ξ)) (by fun_prop) fun ξ ↦ by
      have hp := hexp_pm 1 ξ; have hm := hexp_pm (-1) ξ; simp only [Int.cast_one, Int.cast_neg,
        one_mul, neg_one_mul, ← sub_eq_add_neg] at hp hm
      rw [Complex.ofReal_cos, Complex.cos, show -↑(φ₀ + ξ) * Complex.I =
        -((φ₀ + ξ : ℝ) * Complex.I) by push_cast; ring]
      linear_combination (c / 2) * hp + (c / 2) * hm
  have hsin := hvanish (-Complex.I * c * Complex.exp (Complex.I * φ₀) / 2)
    (Complex.I * c * Complex.exp (-Complex.I * φ₀) / 2) (fun ξ ↦ Real.sin (φ₀ + ξ)) (by fun_prop)
    fun ξ ↦ by
      have hp := hexp_pm 1 ξ; have hm := hexp_pm (-1) ξ; simp only [Int.cast_one, Int.cast_neg,
        one_mul, neg_one_mul, ← sub_eq_add_neg] at hp hm
      rw [Complex.ofReal_sin, Complex.sin, show -↑(φ₀ + ξ) * Complex.I =
        -((φ₀ + ξ : ℝ) * Complex.I) by push_cast; ring]
      linear_combination -(Complex.I * c / 2) * hp + (Complex.I * c / 2) * hm
  have hc1 : Continuous (fun ξ : ℝ ↦
      ((c * Complex.exp (Complex.I * (n : ℂ) * ξ)).re * Real.cos (φ₀ + ξ)) • cylEx) := by fun_prop
  have hc2 : Continuous (fun ξ : ℝ ↦
      ((c * Complex.exp (Complex.I * (n : ℂ) * ξ)).re * Real.sin (φ₀ + ξ)) • cylEy) := by fun_prop
  rw [show (fun ξ : ℝ ↦ (c * Complex.exp (Complex.I * (n : ℂ) * ξ)).re • cylEr φ₀ ξ) =
      fun ξ : ℝ ↦ ((c * Complex.exp (Complex.I * (n : ℂ) * ξ)).re * Real.cos (φ₀ + ξ)) • cylEx +
        ((c * Complex.exp (Complex.I * (n : ℂ) * ξ)).re * Real.sin (φ₀ + ξ)) • cylEy by
    ext ξ i; rw [cylEr_def]; simp; ring,
    intervalIntegral.integral_add (hc1.intervalIntegrable 0 (2 * Real.pi))
      (hc2.intervalIntegrable 0 (2 * Real.pi)), intervalIntegral.integral_smul_const,
    intervalIntegral.integral_smul_const, hcos, hsin, zero_smul, zero_smul, add_zero]

/-- Curve-closure preservation (`\label{constr_j_0}`, `line 296`): under
`SatisfiesKelvinConjRelation jCoeff`, `pertVecOfComplex φ₀ (kelvinComplexSol β₁ ω jCoeff) τ`
has zero mean over `[0, 2π]` at every `τ`. -/
theorem hasZeroMeanTangent_kelvinComplexSol {jCoeff : ℤ →₀ ℂ}
    (hconj : SatisfiesKelvinConjRelation jCoeff) (φ₀ β₁ ω τ : ℝ) :
    HasZeroMeanTangent (fun ξ ↦ pertVecOfComplex φ₀ (kelvinComplexSol β₁ ω jCoeff) τ ξ) := by
  rw [hasZeroMeanTangent_iff]
  let J := kelvinComplexSol β₁ ω jCoeff τ
  let c : ℤ → ℂ := fun n ↦ jCoeff n * Complex.exp (Complex.I * ((kelvinFreqCoeff n * β₁ : ℝ) * τ))
  have hJ_split : J = fun ξ : ℝ ↦
      (∑ n ∈ jCoeff.support, c n * Complex.exp (Complex.I * (n : ℂ) * ξ)) - (ω : ℂ) * τ := by
    ext ξ; simp only [J, kelvinComplexSol_def, c]; congr 1
    refine Finset.sum_congr rfl fun n _ ↦ ?_; rw [mul_assoc, ← Complex.exp_add]; congr 2; ring
  have hJ_cont : Continuous J := by
    rw [hJ_split]; exact (continuous_finsetSum _ fun _ _ ↦ by fun_prop).sub continuous_const
  have hi_re : IntervalIntegrable (fun ξ ↦ (J ξ).re • cylEr φ₀ ξ) volume 0 (2 * Real.pi) :=
    ((Complex.continuous_re.comp hJ_cont).smul (continuous_cylEr φ₀)).intervalIntegrable
      0 (2 * Real.pi)
  have hi_im : IntervalIntegrable (fun ξ ↦ (J ξ).im • cylEz) volume 0 (2 * Real.pi) :=
    ((Complex.continuous_im.comp hJ_cont).smul continuous_const).intervalIntegrable
      0 (2 * Real.pi)
  rw [show (fun ξ ↦ pertVecOfComplex φ₀ (kelvinComplexSol β₁ ω jCoeff) τ ξ) =
      fun ξ ↦ (J ξ).re • cylEr φ₀ ξ + (J ξ).im • cylEz from
    funext fun ξ ↦ pertVecOfComplex_def φ₀ (kelvinComplexSol β₁ ω jCoeff) τ ξ,
    intervalIntegral.integral_add hi_re hi_im]
  have him_zero : ∫ ξ in (0 : ℝ)..(2 * Real.pi), (J ξ).im • cylEz = 0 := by
    rw [intervalIntegral.integral_smul_const]
    have hsum_cont : ∀ n ∈ jCoeff.support,
        Continuous (fun ξ : ℝ ↦ c n * Complex.exp (Complex.I * (n : ℂ) * ξ)) :=
      fun _ _ ↦ by fun_prop
    have hsum_int : IntervalIntegrable
        (fun ξ : ℝ ↦ ∑ n ∈ jCoeff.support, c n * Complex.exp (Complex.I * (n : ℂ) * ξ))
        volume 0 (2 * Real.pi) :=
      (continuous_finsetSum _ hsum_cont).intervalIntegrable 0 (2 * Real.pi)
    have hJ_intble : IntervalIntegrable J volume 0 (2 * Real.pi) :=
      hJ_cont.intervalIntegrable 0 (2 * Real.pi)
    rw [show ∫ ξ in (0 : ℝ)..(2 * Real.pi), (J ξ).im =
        (∫ ξ in (0 : ℝ)..(2 * Real.pi), J ξ).im from
      Complex.imCLM.intervalIntegral_comp_comm hJ_intble,
      hJ_split, intervalIntegral.integral_sub hsum_int intervalIntegrable_const,
      intervalIntegral.integral_finsetSum fun n hn ↦
        (hsum_cont n hn).intervalIntegrable 0 (2 * Real.pi),
      intervalIntegral.integral_const, sub_zero, Complex.sub_im, Complex.im_sum,
      Finset.sum_eq_zero fun n _ ↦ by
        rw [intervalIntegral.integral_const_mul]
        rcases eq_or_ne n 0 with rfl | hn0
        · simp [c, hconj.im_zero_eq_zero]
        · rw [integral_exp_int_mul_I hn0, mul_zero, Complex.zero_im]]
    simp [Complex.mul_im]
  have hre_zero : ∫ ξ in (0 : ℝ)..(2 * Real.pi), (J ξ).re • cylEr φ₀ ξ = 0 := by
    let S' := jCoeff.support.filter (fun n ↦ n ≠ 1 ∧ n ≠ -1)
    have hre_eq : ∀ ξ : ℝ, (J ξ).re =
        (∑ n ∈ S', (c n * Complex.exp (Complex.I * (n : ℂ) * ξ)).re) - ω * τ := fun ξ ↦ by
      rw [congr_fun hJ_split ξ, Complex.sub_re, Complex.re_sum]
      have hpm1 : ∑ n ∈ jCoeff.support.filter (fun n ↦ ¬(n ≠ 1 ∧ n ≠ -1)),
          (c n * Complex.exp (Complex.I * (n : ℂ) * ξ)).re = 0 := by
        by_cases h1 : (1 : ℤ) ∈ jCoeff.support
        · have hm1 : (-1 : ℤ) ∈ jCoeff.support := (hconj.neg_mem_support_iff 1).2 h1
          rw [show jCoeff.support.filter (fun n ↦ ¬(n ≠ 1 ∧ n ≠ -1)) = {1, -1} by
            ext n; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
            exact ⟨fun ⟨_, h⟩ ↦ by omega,
              fun h ↦ by rcases h with rfl | rfl <;> exact ⟨‹_›, by omega⟩⟩,
            Finset.sum_pair (by decide),
            show c 1 = -star (jCoeff (-1)) by simp [c, hconj.apply_one],
            show c (-1) = jCoeff (-1) by simp [c],
            show Complex.exp (Complex.I * ((-1 : ℤ) : ℂ) * ξ) =
              star (Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * ξ)) by simp [← Complex.exp_conj],
            show -star (jCoeff (-1)) * Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * ξ) =
              -star (jCoeff (-1) * star (Complex.exp (Complex.I * ((1 : ℤ) : ℂ) * ξ))) by
              simp [star_mul'],
            Complex.neg_re, Complex.star_def, Complex.conj_re, neg_add_cancel]
        · rw [show jCoeff.support.filter (fun n ↦ ¬(n ≠ 1 ∧ n ≠ -1)) = ∅ by
            ext n; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
            intro hn _
            have hm1 : (-1 : ℤ) ∉ jCoeff.support := fun hm ↦
              h1 (by simpa using (hconj.neg_mem_support_iff (-1)).2 hm)
            rcases (by omega : n = 1 ∨ n = -1) with rfl | rfl <;> exact absurd hn ‹_›,
            Finset.sum_empty]
      rw [← Finset.sum_filter_add_sum_filter_not jCoeff.support (fun n ↦ n ≠ 1 ∧ n ≠ -1)
        (fun n ↦ (c n * Complex.exp (Complex.I * (n : ℂ) * ξ)).re), hpm1, add_zero]; simp [S']
    have hterm_cont : ∀ n ∈ S', Continuous
        (fun ξ : ℝ ↦ (c n * Complex.exp (Complex.I * (n : ℂ) * ξ)).re • cylEr φ₀ ξ) :=
      fun _ _ ↦ (Complex.continuous_re.comp (by fun_prop)).smul (continuous_cylEr φ₀)
    have hcyl_zero : ∫ ξ in (0 : ℝ)..(2 * Real.pi), cylEr φ₀ ξ = 0 := by
      simpa [← Complex.ofReal_one] using
        integral_re_exp_smul_cylEr_eq_zero φ₀ 1 (n := 0) (by decide) (by decide)
    have hsum_int : IntervalIntegrable
        (fun ξ ↦ ∑ n ∈ S', (c n * Complex.exp (Complex.I * (n : ℂ) * ξ)).re • cylEr φ₀ ξ)
        volume 0 (2 * Real.pi) :=
      (continuous_finsetSum _ hterm_cont).intervalIntegrable 0 (2 * Real.pi)
    have hconst_int : IntervalIntegrable (fun ξ ↦ (ω * τ) • cylEr φ₀ ξ) volume 0 (2 * Real.pi) :=
      ((continuous_cylEr φ₀).const_smul (ω * τ)).intervalIntegrable 0 (2 * Real.pi)
    rw [show (fun ξ : ℝ ↦ (J ξ).re • cylEr φ₀ ξ) = fun ξ : ℝ ↦
        (∑ n ∈ S', (c n * Complex.exp (Complex.I * (n : ℂ) * ξ)).re • cylEr φ₀ ξ) -
          (ω * τ) • cylEr φ₀ ξ by ext ξ i; rw [hre_eq ξ, sub_smul, Finset.sum_smul],
      intervalIntegral.integral_sub hsum_int hconst_int,
      intervalIntegral.integral_finsetSum fun n hn ↦
        (hterm_cont n hn).intervalIntegrable 0 (2 * Real.pi),
      intervalIntegral.integral_smul, hcyl_zero, smul_zero, sub_zero]
    exact Finset.sum_eq_zero fun n hn ↦ integral_re_exp_smul_cylEr_eq_zero φ₀ (c n)
      (Finset.mem_filter.1 hn).2.1 (Finset.mem_filter.1 hn).2.2
  rw [hre_zero, him_zero, add_zero]

/-- Sharp temporal uniform bound for `ω = 0` (`line 308`). -/
theorem norm_kelvinComplexSol_zero_omega_le (β₁ : ℝ) (jCoeff : ℤ →₀ ℂ) (τ ξ : ℝ) :
    ‖kelvinComplexSol β₁ 0 jCoeff τ ξ‖ ≤ ∑ n ∈ jCoeff.support, ‖jCoeff n‖ := by
  rw [kelvinComplexSol_def]; simp only [Complex.ofReal_zero, zero_mul, sub_zero]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
  rw [norm_mul, show Complex.I * ((n : ℂ) * ξ + (kelvinFreqCoeff n * β₁ : ℝ) * τ) =
      (((n : ℝ) * ξ + kelvinFreqCoeff n * β₁ * τ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Uniform temporal boundedness (`line 308`) at `ω = 0` across all `(τ, ξ) ∈ ℝ × ℝ`. -/
theorem exists_norm_kelvinComplexSol_zero_omega_le (β₁ : ℝ) (jCoeff : ℤ →₀ ℂ) :
    ∃ C ≥ 0, ∀ τ ξ, ‖kelvinComplexSol β₁ 0 jCoeff τ ξ‖ ≤ C :=
  ⟨∑ n ∈ jCoeff.support, ‖jCoeff n‖, Finset.sum_nonneg fun _ _ ↦ norm_nonneg _,
    norm_kelvinComplexSol_zero_omega_le β₁ jCoeff⟩

/-- Zero-mode real dynamical variable `j₀(τ) = Re(𝔧₀) - ω τ` (`line 321`). -/
def kelvinModeZero (ω : ℝ) (jCoeff : ℤ →₀ ℂ) (τ : ℝ) : ℝ := (jCoeff 0).re - ω * τ
theorem kelvinModeZero_def (ω : ℝ) (jCoeff : ℤ →₀ ℂ) (τ : ℝ) :
    kelvinModeZero ω jCoeff τ = (jCoeff 0).re - ω * τ := rfl

@[simp, grind =] theorem deriv_kelvinModeZero (ω : ℝ) (jCoeff : ℤ →₀ ℂ) (τ : ℝ) :
    deriv (kelvinModeZero ω jCoeff) τ = -ω :=
  (show HasDerivAt (fun u ↦ (jCoeff 0).re - ω * u) (-ω) τ by
    simpa using ((hasDerivAt_id τ).const_mul ω).const_sub (jCoeff 0).re).deriv

/-- Time-independent `n = -1` complex tilt variable `j_{-1} = 𝔧_{-1}` (`line 322`). -/
def kelvinModeMinusOne (jCoeff : ℤ →₀ ℂ) : ℂ := jCoeff (-1)
theorem kelvinModeMinusOne_def (jCoeff : ℤ →₀ ℂ) : kelvinModeMinusOne jCoeff = jCoeff (-1) := rfl

/-- Helical oscillating mode variable `j_{-n}(τ)` (`n ≥ 2`, `line 323`). -/
noncomputable def kelvinHelicalMode (β₁ : ℝ) (jCoeff : ℤ →₀ ℂ) (n : ℕ) (τ : ℝ) : ℂ :=
  jCoeff (-(n : ℤ)) * Complex.exp (Complex.I * ((kelvinFreqCoeff (-(n : ℤ)) * β₁ : ℝ) * τ))
theorem kelvinHelicalMode_def (β₁ : ℝ) (jCoeff : ℤ →₀ ℂ) (n : ℕ) (τ : ℝ) :
    kelvinHelicalMode β₁ jCoeff n τ = jCoeff (-(n : ℤ)) *
      Complex.exp (Complex.I * ((kelvinFreqCoeff (-(n : ℤ)) * β₁ : ℝ) * τ)) := rfl

@[simp, grind =] theorem norm_kelvinHelicalMode (β₁ : ℝ) (jCoeff : ℤ →₀ ℂ) (n : ℕ) (τ : ℝ) :
    ‖kelvinHelicalMode β₁ jCoeff n τ‖ = ‖jCoeff (-(n : ℤ))‖ := by
  rw [kelvinHelicalMode_def, norm_mul,
    show Complex.I * ((kelvinFreqCoeff (-(n : ℤ)) * β₁ : ℝ) * (τ : ℂ)) =
      ((kelvinFreqCoeff (-(n : ℤ)) * β₁ * τ : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Harmonic time evolution `∂_τ j_{-n}(τ) = i (kelvinFreqCoeff (-n) * β₁) j_{-n}(τ)`. -/
theorem deriv_kelvinHelicalMode (β₁ : ℝ) (jCoeff : ℤ →₀ ℂ) (n : ℕ) (τ : ℝ) :
    deriv (kelvinHelicalMode β₁ jCoeff n) τ =
      Complex.I * (kelvinFreqCoeff (-(n : ℤ)) * β₁ : ℝ) * kelvinHelicalMode β₁ jCoeff n τ := by
  rw [show kelvinHelicalMode β₁ jCoeff n =
      fun u ↦ jCoeff (-(n : ℤ)) * kelvinExp β₁ (-(n : ℤ)) u 0 by
    ext u; simp [kelvinHelicalMode_def, kelvinExp],
    ((hasDerivAt_kelvinExp_tau β₁ (-(n : ℤ)) τ 0).const_mul (jCoeff (-(n : ℤ)))).deriv]
  simp only [kelvinExp, Complex.ofReal_zero, mul_zero, zero_add]; ring

/-- Complete dynamical mode decomposition (`lines 318–324`) under
`SatisfiesKelvinConjRelation`. -/
theorem kelvinComplexSol_eq_mode_sum {jCoeff : ℤ →₀ ℂ}
    (hconj : SatisfiesKelvinConjRelation jCoeff) (β₁ ω τ ξ : ℝ) :
    kelvinComplexSol β₁ ω jCoeff τ ξ =
      (kelvinModeZero ω jCoeff τ : ℂ) +
        (kelvinModeMinusOne jCoeff * Complex.exp (-Complex.I * ξ) -
          star (kelvinModeMinusOne jCoeff) * Complex.exp (Complex.I * ξ)) +
        ∑ n ∈ (jCoeff.support.image Int.natAbs).filter (2 ≤ ·),
          (kelvinHelicalMode β₁ jCoeff n τ * Complex.exp (-Complex.I * (n : ℂ) * ξ) +
            (kelvinConjFactor (-(n : ℤ)) : ℂ) * star (kelvinHelicalMode β₁ jCoeff n τ) *
              Complex.exp (Complex.I * (n : ℂ) * ξ)) := by
  rw [kelvinComplexSol_def]
  let term : ℤ → ℂ := fun k ↦
    jCoeff k * Complex.exp (Complex.I * ((k : ℂ) * ξ + (kelvinFreqCoeff k * β₁ : ℝ) * τ))
  let Nset : Finset ℕ := (jCoeff.support.image Int.natAbs).filter (2 ≤ ·)
  let B := Nset.biUnion fun n ↦ ({-(n : ℤ), (n : ℤ)} : Finset ℤ)
  have hB : ∀ k ∈ B, 2 ≤ k.natAbs := fun k hk ↦ by
    rcases Finset.mem_biUnion.1 hk with ⟨n, hn, hk'⟩; have := (Finset.mem_filter.1 hn).2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk'; omega
  have hsub : jCoeff.support ⊆ insert 0 (insert (-1) (insert 1 B)) := fun k hk ↦ by
    simp only [B, Nset, Finset.mem_insert, Finset.mem_biUnion, Finset.mem_singleton]
    rcases eq_or_ne k 0 with rfl | hk0; · left; rfl
    rcases eq_or_ne k (-1) with rfl | hkm1; · right; left; rfl
    rcases eq_or_ne k 1 with rfl | hk1; · right; right; left; rfl
    exact Or.inr (Or.inr (Or.inr
      ⟨k.natAbs, Finset.mem_filter.2 ⟨Finset.mem_image_of_mem _ hk, by omega⟩, by omega⟩))
  rw [Finset.sum_subset hsub (fun k _ hk ↦ by simp [Finsupp.notMem_support_iff.1 hk])]
  change (∑ k ∈ insert 0 (insert (-1) (insert 1 B)), term k) - (ω : ℂ) * τ = _
  rw [Finset.sum_insert (by simp only [Finset.mem_insert, not_or]; exact ⟨by decide, by decide,
      fun h ↦ absurd (hB 0 h) (by decide)⟩),
    Finset.sum_insert (by simp only [Finset.mem_insert, not_or]; exact ⟨by decide,
      fun h ↦ absurd (hB (-1) h) (by decide)⟩),
    Finset.sum_insert (fun h ↦ absurd (hB 1 h) (by decide)),
    Finset.sum_biUnion fun m hm n hn hmn ↦ Finset.disjoint_left.2 fun k hk1 hk2 ↦ by
      have := (Finset.mem_filter.1 hm).2; have := (Finset.mem_filter.1 hn).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk1 hk2; omega]
  have ht0 : term 0 - (ω : ℂ) * τ = (kelvinModeZero ω jCoeff τ : ℂ) := by
    simp [term, kelvinModeZero_def, ← hconj.apply_zero_eq_re]
  have ht1 : term (-1) + term 1 = kelvinModeMinusOne jCoeff * Complex.exp (-Complex.I * ξ) -
      star (kelvinModeMinusOne jCoeff) * Complex.exp (Complex.I * ξ) := by
    simp [term, kelvinModeMinusOne_def, hconj.apply_one, sub_eq_add_neg]
  have htn : ∑ n ∈ Nset, ∑ k ∈ ({-(n : ℤ), (n : ℤ)} : Finset ℤ), term k =
      ∑ n ∈ Nset, (kelvinHelicalMode β₁ jCoeff n τ * Complex.exp (-Complex.I * (n : ℂ) * ξ) +
        (kelvinConjFactor (-(n : ℤ)) : ℂ) * star (kelvinHelicalMode β₁ jCoeff n τ) *
          Complex.exp (Complex.I * (n : ℂ) * ξ)) := Finset.sum_congr rfl fun n hn ↦ by
    have := (Finset.mem_filter.1 hn).2
    rw [Finset.sum_pair (by omega), show term (-(n : ℤ)) =
        kelvinHelicalMode β₁ jCoeff n τ * Complex.exp (-Complex.I * (n : ℂ) * ξ) by
      simp only [term, kelvinHelicalMode_def, mul_assoc, ← Complex.exp_add]
      congr 2; push_cast; ring, show term (n : ℤ) =
        (kelvinConjFactor (-(n : ℤ)) : ℂ) * star (kelvinHelicalMode β₁ jCoeff n τ) *
          Complex.exp (Complex.I * (n : ℂ) * ξ) by
      simp only [term, kelvinHelicalMode_def]
      rw [hconj.apply_eq_conjFactor_mul_star (n : ℤ), star_mul',
        show star (Complex.exp (Complex.I * ((kelvinFreqCoeff (-(n : ℤ)) * β₁ : ℝ) * τ))) =
          Complex.exp (Complex.I * ((kelvinFreqCoeff (n : ℤ) * β₁ : ℝ) * τ)) by
          simpa [kelvinExp] using star_kelvinExp β₁ (-(n : ℤ)) τ 0,
        show Complex.exp (Complex.I * (((n : ℤ) : ℂ) * ξ +
            (kelvinFreqCoeff (n : ℤ) * β₁ : ℝ) * τ)) =
          Complex.exp (Complex.I * ((kelvinFreqCoeff (n : ℤ) * β₁ : ℝ) * τ)) *
            Complex.exp (Complex.I * (n : ℂ) * ξ) by
          rw [← Complex.exp_add]; congr 1; push_cast; ring]; ring]
  rw [htn]; linear_combination ht0 + ht1

/-- Literal helical mode variable `j_{-n}^{paper}(τ) = 𝔧_{-n} exp(+i n √(n² - 1) β₁ τ)`
(`Talalov_oct24.tex`, line 323), carrying `+kelvinFreqCoeff (n : ℤ)` instead of
`kelvinFreqCoeff (-(n : ℤ)) = -kelvinFreqCoeff (n : ℤ)` (**Erratum 2**). -/
noncomputable def paperKelvinHelicalMode (β₁ : ℝ) (jCoeff : ℤ →₀ ℂ) (n : ℕ) (τ : ℝ) : ℂ :=
  jCoeff (-(n : ℤ)) * Complex.exp (Complex.I * ((kelvinFreqCoeff (n : ℤ) * β₁ : ℝ) * τ))

theorem paperKelvinHelicalMode_def (β₁ : ℝ) (jCoeff : ℤ →₀ ℂ) (n : ℕ) (τ : ℝ) :
    paperKelvinHelicalMode β₁ jCoeff n τ =
      jCoeff (-(n : ℤ)) * Complex.exp (Complex.I * ((kelvinFreqCoeff (n : ℤ) * β₁ : ℝ) * τ)) := rfl

theorem paperKelvinHelicalMode_eq_neg (β₁ : ℝ) (jCoeff : ℤ →₀ ℂ) (n : ℕ) (τ : ℝ) :
    paperKelvinHelicalMode β₁ jCoeff n τ = kelvinHelicalMode (-β₁) jCoeff n τ := by
  simp [paperKelvinHelicalMode_def, kelvinHelicalMode_def]

/-- Literal mode-sum field substituting `paperKelvinHelicalMode` (`Talalov_oct24.tex`, line 323)
into the dynamical mode decomposition (`lines 318–324`). -/
noncomputable def paperKelvinComplexSol (β₁ ω : ℝ) (jCoeff : ℤ →₀ ℂ) (τ ξ : ℝ) : ℂ :=
  (kelvinModeZero ω jCoeff τ : ℂ) +
    (kelvinModeMinusOne jCoeff * Complex.exp (-Complex.I * ξ) -
      star (kelvinModeMinusOne jCoeff) * Complex.exp (Complex.I * ξ)) +
    ∑ n ∈ (jCoeff.support.image Int.natAbs).filter (2 ≤ ·),
      (paperKelvinHelicalMode β₁ jCoeff n τ * Complex.exp (-Complex.I * (n : ℂ) * ξ) +
        (kelvinConjFactor (-(n : ℤ)) : ℂ) * star (paperKelvinHelicalMode β₁ jCoeff n τ) *
          Complex.exp (Complex.I * (n : ℂ) * ξ))

theorem paperKelvinComplexSol_eq_kelvinComplexSol_neg {jCoeff : ℤ →₀ ℂ}
    (hconj : SatisfiesKelvinConjRelation jCoeff) (β₁ ω τ ξ : ℝ) :
    paperKelvinComplexSol β₁ ω jCoeff τ ξ = kelvinComplexSol (-β₁) ω jCoeff τ ξ := by
  rw [kelvinComplexSol_eq_mode_sum hconj (-β₁) ω τ ξ, paperKelvinComplexSol]
  simp_rw [← paperKelvinHelicalMode_eq_neg]

/-- **Erratum 2 disproof (`Talalov_oct24.tex`, line 323 vs `\label{sol_1}` line 287 &
`\label{lin_eq_com}` line 279)**: for any `jCoeff` satisfying `SatisfiesKelvinConjRelation jCoeff`
with a non-zero helical mode `jCoeff (-(n : ℤ)) ≠ 0` (`2 ≤ n`) and `β₁ ≠ 0`, the literal `+` phase
`paperKelvinComplexSol β₁ 0 jCoeff` fails `SatisfiesComplexKelvin β₁ 0`. -/
theorem not_satisfiesComplexKelvin_paperKelvinComplexSol {jCoeff : ℤ →₀ ℂ}
    (hconj : SatisfiesKelvinConjRelation jCoeff) {n : ℕ} (hn : 2 ≤ n) {β₁ : ℝ} (hβ : β₁ ≠ 0)
    (hc : jCoeff (-(n : ℤ)) ≠ 0) :
    ¬ SatisfiesComplexKelvin β₁ 0 (paperKelvinComplexSol β₁ 0 jCoeff) := fun hpde ↦ by
  have heq : paperKelvinComplexSol β₁ 0 jCoeff = kelvinComplexSol (-β₁) 0 jCoeff :=
    funext fun τ ↦ funext fun ξ ↦ paperKelvinComplexSol_eq_kelvinComplexSol_neg hconj β₁ 0 τ ξ
  rw [heq] at hpde
  have hpde_neg := satisfiesComplexKelvin_kelvinComplexSol hconj (-β₁) 0
  have hd0 : ∀ ξ : ℝ, deriv (fun u ↦ kelvinComplexSol (-β₁) 0 jCoeff u ξ) 0 = 0 := fun ξ ↦ by
    have h1 := hpde.2.2.2 0 ξ; have h2 := hpde_neg.2.2.2 0 ξ
    simp only [Complex.ofReal_zero, sub_zero, Complex.ofReal_neg] at h1 h2
    have hsum : (2 : ℂ) * deriv (fun u ↦ kelvinComplexSol (-β₁) 0 jCoeff u ξ) 0 = 0 := by
      linear_combination h1 + h2
    exact (mul_eq_zero.mp hsum).resolve_left two_ne_zero
  have hd_val : ∀ ξ : ℝ, deriv (fun u ↦ kelvinComplexSol (-β₁) 0 jCoeff u ξ) 0 =
      ∑ k ∈ jCoeff.support,
        (jCoeff k * (Complex.I * ((kelvinFreqCoeff k * (-β₁) : ℝ) : ℂ))) *
          Complex.exp (Complex.I * (k : ℂ) * ξ) := fun ξ ↦ by
    have hd : HasDerivAt (fun u ↦ kelvinComplexSol (-β₁) 0 jCoeff u ξ)
        ((∑ k ∈ jCoeff.support, jCoeff k *
          (Complex.I * (kelvinFreqCoeff k * (-β₁) : ℝ) * kelvinExp (-β₁) k 0 ξ)) - (0 : ℂ)) 0 :=
      ((HasDerivAt.fun_sum fun k (_ : k ∈ jCoeff.support) ↦
        (hasDerivAt_kelvinExp_tau (-β₁) k 0 ξ).const_mul (jCoeff k)).fun_sub
        (by simpa using
          ((hasDerivAt_id (0 : ℝ)).ofReal_comp).const_mul (0 : ℂ))).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun u ↦ by simp [kelvinComplexSol_def, kelvinExp])
    rw [hd.deriv, sub_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [kelvinExp, Complex.ofReal_zero, mul_zero, add_zero, ← mul_assoc]
  let d : ℤ → ℂ := fun k ↦ jCoeff k * (Complex.I * ((kelvinFreqCoeff k * (-β₁) : ℝ) : ℂ))
  have hint0 : ∫ ξ in (0 : ℝ)..(2 * Real.pi),
      (∑ k ∈ jCoeff.support, d k * Complex.exp (Complex.I * ((k + (n : ℤ) : ℤ) : ℂ) * ξ)) = 0 := by
    have hzero : ∀ ξ : ℝ,
        (∑ k ∈ jCoeff.support, d k * Complex.exp (Complex.I * ((k + (n : ℤ) : ℤ) : ℂ) * ξ)) = 0 :=
      fun ξ ↦ by
        have hm := congrArg (· * Complex.exp (Complex.I * (n : ℂ) * ξ))
          ((hd0 ξ).symm.trans (hd_val ξ))
        rw [zero_mul, Finset.sum_mul] at hm
        refine (Finset.sum_congr rfl fun k _ ↦ ?_).trans hm.symm
        rw [show Complex.I * ((k + (n : ℤ) : ℤ) : ℂ) * ξ =
            Complex.I * (k : ℂ) * ξ + Complex.I * (n : ℂ) * ξ by push_cast; ring,
          Complex.exp_add]
        dsimp only [d]; ring
    simp_rw [hzero, intervalIntegral.integral_zero]
  rw [intervalIntegral.integral_finsetSum fun k _ ↦
      (by fun_prop : Continuous _).intervalIntegrable 0 (2 * Real.pi),
    Finset.sum_eq_single (-(n : ℤ))
      (fun k _ hkn ↦ by
        rw [intervalIntegral.integral_const_mul, integral_exp_int_mul_I (by omega), mul_zero])
      (fun hnot ↦ absurd (Finsupp.mem_support_iff.mpr hc) hnot)] at hint0
  simp only [neg_add_cancel, Int.cast_zero, mul_zero, zero_mul, Complex.exp_zero, mul_one,
    intervalIntegral.integral_const, sub_zero, Complex.real_smul, d, kelvinFreqCoeff_neg] at hint0
  have hfreq_pos : 0 < kelvinFreqCoeff (n : ℤ) := by
    rw [kelvinFreqCoeff_def]
    exact mul_pos (by exact_mod_cast (by omega : 0 < n))
      (Real.sqrt_pos.mpr (sub_one_sq_pos_of_two_le_natAbs (n := (n : ℤ)) (by simp [hn])))
  have hne : ((2 * Real.pi : ℝ) : ℂ) *
      (jCoeff (-(n : ℤ)) * (Complex.I * ((-kelvinFreqCoeff (n : ℤ) * -β₁ : ℝ) : ℂ))) ≠ 0 :=
    mul_ne_zero (Complex.ofReal_ne_zero.mpr Real.two_pi_pos.ne')
      (mul_ne_zero hc (mul_ne_zero Complex.I_ne_zero
        (Complex.ofReal_ne_zero.mpr (by simp [hfreq_pos.ne', hβ]))))
  exact hne hint0

/-- Physical one-dimensional Kelvin wavenumber `k_n = n / R` (`line 298`). -/
noncomputable def kelvinWaveNumber (R : ℝ) (n : ℕ) : ℝ := (n : ℝ) / R
theorem kelvinWaveNumber_def (R : ℝ) (n : ℕ) : kelvinWaveNumber R n = (n : ℝ) / R := rfl
@[simp, grind =] theorem kelvinWaveNumber_zero (R : ℝ) : kelvinWaveNumber R 0 = 0 := by
  simp [kelvinWaveNumber]

/-- Physical Kelvin wave dispersion relation
`ω(k) = (β₁ Γ / (4π R)) k √(R² k² - 1)`. -/
noncomputable def kelvinDispersion (R β₁ Γ k : ℝ) : ℝ :=
  (β₁ * Γ / (4 * Real.pi * R)) * k * Real.sqrt (R ^ 2 * k ^ 2 - 1)
theorem kelvinDispersion_def (R β₁ Γ k : ℝ) : kelvinDispersion R β₁ Γ k =
    (β₁ * Γ / (4 * Real.pi * R)) * k * Real.sqrt (R ^ 2 * k ^ 2 - 1) := rfl

/-- Physical Kelvin wave phase `Φ(S, t) = k S + ω(k) t` (`line 299`). -/
noncomputable def kelvinPhase (R β₁ Γ k S t : ℝ) : ℝ := k * S + kelvinDispersion R β₁ Γ k * t
theorem kelvinPhase_def (R β₁ Γ k S t : ℝ) :
    kelvinPhase R β₁ Γ k S t = k * S + kelvinDispersion R β₁ Γ k * t := rfl

/-- Strict positivity of `R² k_n² - 1 = n² - 1` for `0 < R` and `2 ≤ n`. -/
theorem kelvinDispersion_radicand_pos {R : ℝ} (hR : 0 < R) {n : ℕ} (hn : 2 ≤ n) :
    0 < R ^ 2 * (kelvinWaveNumber R n) ^ 2 - 1 := by
  have hR0 : R ≠ 0 := hR.ne'
  rw [show R ^ 2 * (kelvinWaveNumber R n) ^ 2 = (n : ℝ) ^ 2 by
    rw [kelvinWaveNumber_def]; field_simp]
  have hnR : (2 : ℝ) ≤ (n : ℝ) := Nat.ofNat_le_cast.2 hn; nlinarith

/-- Evaluation of `kelvinDispersion` at `kelvinWaveNumber R n` for `0 < R`. -/
theorem kelvinDispersion_waveNumber {R : ℝ} (hR : 0 < R) (β₁ Γ : ℝ) (n : ℕ) :
    kelvinDispersion R β₁ Γ (kelvinWaveNumber R n) =
      (β₁ * Γ / (4 * Real.pi * R ^ 2)) * kelvinFreqCoeff (n : ℤ) := by
  have hR0 : R ≠ 0 := hR.ne'
  rw [kelvinDispersion_def, show R ^ 2 * (kelvinWaveNumber R n) ^ 2 = (n : ℝ) ^ 2 by
      rw [kelvinWaveNumber_def]; field_simp, kelvinWaveNumber_def, kelvinFreqCoeff_def,
    Int.cast_natCast]; field_simp

/-- Agreement between `kelvinPhase` (`line 299`) and dimensionless phase in `\label{sol_1}`. -/
theorem kelvinPhase_waveNumber_eq_dimless {R : ℝ} (hR : 0 < R) (β₁ Γ : ℝ) (n : ℕ) (S t : ℝ) :
    kelvinPhase R β₁ Γ (kelvinWaveNumber R n) S t =
      (n : ℝ) * dimlessXi R S + kelvinFreqCoeff (n : ℤ) * β₁ * dimlessTau Γ R t := by
  rw [kelvinPhase_def, kelvinDispersion_waveNumber hR, kelvinWaveNumber_def, dimlessXi_def,
    dimlessTau_def]; ring

/-- Quadratic high-wavenumber asymptotic dispersion (`line 306`): for `0 < R`,
`kelvinDispersion R β₁ Γ (kelvinWaveNumber R n) / (kelvinWaveNumber R n) ^ 2 → β₁ * Γ / (4π)`. -/
theorem tendsto_kelvinDispersion_div_waveNumber_sq {R : ℝ} (hR : 0 < R) (β₁ Γ : ℝ) :
    Tendsto
      (fun n : ℕ ↦ kelvinDispersion R β₁ Γ (kelvinWaveNumber R n) / (kelvinWaveNumber R n) ^ 2)
      atTop (𝓝 (β₁ * Γ / (4 * Real.pi))) := by
  have hR0 : R ≠ 0 := hR.ne'
  have heq : ∀ᶠ n : ℕ in atTop,
      (β₁ * Γ / (4 * Real.pi)) * Real.sqrt (1 - 1 / (n : ℝ) ^ 2) =
        kelvinDispersion R β₁ Γ (kelvinWaveNumber R n) / (kelvinWaveNumber R n) ^ 2 := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 hn
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
    have hsqrt : Real.sqrt ((n : ℝ) ^ 2 - 1) / (n : ℝ) = Real.sqrt (1 - 1 / (n : ℝ) ^ 2) := by
      conv_lhs => arg 2; rw [← Real.sqrt_sq hn_pos.le]
      rw [← Real.sqrt_div (by nlinarith : 0 ≤ (n : ℝ) ^ 2 - 1)]
      congr 1; field_simp
    rw [kelvinDispersion_waveNumber hR, kelvinFreqCoeff_def, Int.cast_natCast,
      kelvinWaveNumber_def, ← hsqrt]; field_simp
  have hinv : Tendsto (fun n : ℕ ↦ 1 / (n : ℝ) ^ 2) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
      ((tendsto_pow_atTop (by decide : 2 ≠ 0)).comp tendsto_natCast_atTop_atTop)
  have hrad : Tendsto (fun n : ℕ ↦ 1 - 1 / (n : ℝ) ^ 2) atTop (𝓝 (1 : ℝ)) := by
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv
  exact ((by simpa using (tendsto_const_nhds (x := β₁ * Γ / (4 * Real.pi))).mul hrad.sqrt :
    Tendsto _ atTop (𝓝 (β₁ * Γ / (4 * Real.pi))))).congr' heq

/-- Excess vortex-ring radius variable `ΔR = √(R² - Rf²)` (`\label{Delta_R}`, `R ≥ Rf`). -/
noncomputable def excessRadius (R Rf : ℝ) : ℝ := Real.sqrt (R ^ 2 - Rf ^ 2)
theorem excessRadius_def (R Rf : ℝ) : excessRadius R Rf = Real.sqrt (R ^ 2 - Rf ^ 2) := rfl
@[simp, grind =] theorem excessRadius_self (R : ℝ) : excessRadius R R = 0 := by
  simp [excessRadius]
theorem excessRadius_nonneg (R Rf : ℝ) : 0 ≤ excessRadius R Rf := Real.sqrt_nonneg _
theorem excessRadius_pos {R Rf : ℝ} (hRf : 0 ≤ Rf) (hR : Rf < R) : 0 < excessRadius R Rf :=
  Real.sqrt_pos.2 (by nlinarith)

/-- Exact Pythagorean recovery `excessRadius R Rf ^ 2 + Rf ^ 2 = R ^ 2` under `0 ≤ Rf ≤ R`. -/
theorem excessRadius_sq_add_sq {R Rf : ℝ} (hRf : 0 ≤ Rf) (hR : Rf ≤ R) :
    excessRadius R Rf ^ 2 + Rf ^ 2 = R ^ 2 := by
  rw [excessRadius_def, Real.sq_sqrt (by nlinarith), sub_add_cancel]

/-- Dimensionless radius-ratio identity `1 + (ΔR / Rf)² = (R / Rf)²` for `0 < Rf ≤ R`. -/
theorem one_add_excessRadius_div_sq {R Rf : ℝ} (hRf : 0 < Rf) (hR : Rf ≤ R) :
    1 + (excessRadius R Rf / Rf) ^ 2 = (R / Rf) ^ 2 := by
  have hRf0 : Rf ≠ 0 := hRf.ne'; have hsq := excessRadius_sq_add_sq hRf.le hR
  field_simp; linarith

end KelvinModes

end Papers.arxiv_2309_01085
