/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giannis Daras, Kulin Shah, Yuval Dagan,
   Aravind Gollakota, Alexandros G. Dimakis, Adam Klivans, "Ambient Diffusion: Learning Clean
   Distributions from Corrupted Data", arXiv:2305.19256 (v1), https://arxiv.org/abs/2305.19256.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19256.Objectives
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic
public import Mathlib.MeasureTheory.Function.FactorsThrough

import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Integral.Bochner.VitaliCaratheodory
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Unique Minimizer of the Ambient Diffusion Objective (Theorem 4.1)

This module formalizes Theorem 4.1 (Eq. (4.1)) and its complete proof from Appendix A of
*Ambient Diffusion: Learning Clean Distributions from Corrupted Data* (`arXiv:2305.19256v1`):

- Construction of the canonical measurable conditional expectation restorer
  `optimalRestorer P₀ₜ : Matrix (Fin k) (Fin n) ℝ → EuclideanSpace ℝ (Fin k) →
  EuclideanSpace ℝ (Fin n)` satisfying
  `optimalRestorer P₀ₜ Ã (Ã xₜ) = 𝔼[x₀ | Ã xₜ]` via Doob–Dynkin factorization.
- Orthogonal bias-variance / Pythagorean decomposition of `ambientCorruptedObjective`
  (`ambientCorruptedObjective_eq_add_excess`):
  `J^{corr}(h) = J^{corr}(h*) + (1 / 2) * 𝔼[‖A (h(Ã, Ã xₜ) - h*(Ã, Ã xₜ))‖ ^ 2]`,
  proving that the cross-term vanishes via the tower law of conditional expectation.
- Conditional Gram matrix `condGram P_AÃ Ã = 𝔼[Aᵀ A | Ã]` (`expected_norm_mulVec_sq_eq_condGram`).
- Main Theorem 4.1 (`ambientCorruptedObjective_le_of_optimalRestorer` and
  `ambientCorruptedObjective_unique_minimizer`): whenever `𝔼[Aᵀ A | Ã]` is full-rank
  (equivalently invertible / positive definite) almost surely, `h*(Ã, yₜ) = 𝔼[x₀ | Ã xₜ = yₜ, Ã]`
  is the unique minimizer of `J^{corr}` up to almost-sure equality on the support of `(Ã, Ã xₜ)`.

## Main declarations

- `Papers.arxiv_2305_19256.optimalRestorer`: measurable conditional expectation estimator
  `Ã ↦ (yₜ ↦ 𝔼[x₀ | Ã xₜ = yₜ])`.
- `Papers.arxiv_2305_19256.condGram`: conditional second-moment Gram matrix `𝔼[Aᵀ A | Ã]`.
- `Papers.arxiv_2305_19256.ambientCorruptedObjective_eq_add_excess`: Pythagorean decomposition
  of `ambientCorruptedObjective`.
- `Papers.arxiv_2305_19256.expected_norm_mulVec_sq_eq_condGram`: conditioning the quadratic
  excess risk on `Ã`.
- `Papers.arxiv_2305_19256.ambientCorruptedObjective_unique_minimizer`: Theorem 4.1 (Eq. (4.1)).

## Source correspondence

- `main.tex` (`arXiv:2305.19256v1`):
  - Section 4, Theorem 4.1 (Eq. (4.1)):
    `optimalRestorer`, `ambientCorruptedObjective_le_of_optimalRestorer`,
    `ambientCorruptedObjective_unique_minimizer`.
  - Appendix A, Proof of Theorem 4.1 (lines 469–490):
    `ambientCorruptedObjective_eq_add_excess`, `condGram`,
    `expected_norm_mulVec_sq_eq_condGram`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_19256

open MeasureTheory Real
open scoped Matrix RealInnerProductSpace

section OptimalRestorer

/-- Measurable conditional expectation predictor `h*(Ã, yₜ) = 𝔼[x₀ | Ã xₜ = yₜ]` under data law
`P₀ₜ`, extracted via Doob–Dynkin factorization of `P₀ₜ[Prod.fst | m_Ã]`. -/
def optimalRestorer {k n : ℕ}
    (P₀ₜ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (Ã : Matrix (Fin k) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) :=
  Classical.choose
    ((stronglyMeasurable_condExp (μ := P₀ₜ)
      (m := MeasurableSpace.comap (fun p : EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) ↦ mulVecEuclid Ã p.2) inferInstance)
      (f := Prod.fst)).exists_eq_measurable_comp)

/-- For every fixed `Ã`, `optimalRestorer P₀ₜ Ã` is Borel-measurable. -/
@[fun_prop]
theorem measurable_optimalRestorer {k n : ℕ}
    (P₀ₜ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (Ã : Matrix (Fin k) (Fin n) ℝ) :
    Measurable (optimalRestorer P₀ₜ Ã) :=
  (Classical.choose_spec
    ((stronglyMeasurable_condExp (μ := P₀ₜ)
      (m := MeasurableSpace.comap (fun p : EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) ↦ mulVecEuclid Ã p.2) inferInstance)
      (f := Prod.fst)).exists_eq_measurable_comp)).1.measurable

/-- Pointwise identity linking `optimalRestorer P₀ₜ Ã (Ã xₜ)` with the conditional expectation
`P₀ₜ[Prod.fst | m_Ã]`. -/
theorem optimalRestorer_apply_mulVecEuclid {k n : ℕ}
    (P₀ₜ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (Ã : Matrix (Fin k) (Fin n) ℝ)
    (p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    optimalRestorer P₀ₜ Ã (mulVecEuclid Ã p.2) =
      P₀ₜ[Prod.fst | MeasurableSpace.comap (fun q : EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) ↦ mulVecEuclid Ã q.2) inferInstance] p := by
  have hspec := (Classical.choose_spec
    ((stronglyMeasurable_condExp (μ := P₀ₜ)
      (m := MeasurableSpace.comap (fun q : EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) ↦ mulVecEuclid Ã q.2) inferInstance)
      (f := Prod.fst)).exists_eq_measurable_comp)).2
  exact (congrFun hspec p).symm

/-- Coordinatewise conditional expectation projection property of `optimalRestorer`: for any
measurable `g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)` with integrable product
terms, `𝔼_{P₀ₜ}[⟪x₀ - h*(Ã, Ã xₜ), g(Ã xₜ)⟫] = 0`. -/
theorem integral_inner_sub_optimalRestorer_eq_zero {k n : ℕ}
    (P₀ₜ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    [IsProbabilityMeasure P₀ₜ]
    (Ã : Matrix (Fin k) (Fin n) ℝ)
    (g : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (hg : Measurable g)
    (hint₁ : ∀ i : Fin n, Integrable (fun p ↦ p.1 i * g (mulVecEuclid Ã p.2) i) P₀ₜ)
    (hint₂ : ∀ i : Fin n, Integrable (fun p ↦
      optimalRestorer P₀ₜ Ã (mulVecEuclid Ã p.2) i * g (mulVecEuclid Ã p.2) i) P₀ₜ)
    (hintX : Integrable (Prod.fst : EuclideanSpace ℝ (Fin n) ×
      EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) P₀ₜ) :
    ∫ p, ⟪p.1 - optimalRestorer P₀ₜ Ã (mulVecEuclid Ã p.2),
      g (mulVecEuclid Ã p.2)⟫ ∂P₀ₜ = 0 := by
  let obs : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin k) :=
    fun p ↦ mulVecEuclid Ã p.2
  have hobs_meas : Measurable obs := (measurable_mulVecEuclid Ã).comp measurable_snd
  let m : MeasurableSpace (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
    MeasurableSpace.comap obs inferInstance
  have hm : m ≤ Prod.instMeasurableSpace := hobs_meas.comap_le
  have hcoord : ∀ i : Fin n,
      ∫ p, (p.1 i - optimalRestorer P₀ₜ Ã (obs p) i) * g (obs p) i ∂P₀ₜ = 0 := by
    intro i
    have hgi_sm : StronglyMeasurable[m] (fun p ↦ g (obs p) i) := by
      have h1 : Measurable (fun y : EuclideanSpace ℝ (Fin k) ↦ g y i) :=
        (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) i).measurable.comp hg
      have hobs_m : Measurable[m] obs :=
        @Measurable.of_comap_le _ _ m inferInstance obs le_rfl
      exact (h1.comp hobs_m).stronglyMeasurable
    let hproj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i
    have hproj_apply : ∀ x : EuclideanSpace ℝ (Fin n), hproj x = x i := fun x ↦ by
      simp [hproj]
    have hxi_int : Integrable (fun p : EuclideanSpace ℝ (Fin n) ×
        EuclideanSpace ℝ (Fin n) ↦ p.1 i) P₀ₜ := by
      simpa [hproj_apply] using hproj.integrable_comp hintX
    have hce_coord :
        (fun p ↦ (P₀ₜ[Prod.fst | m] p) i) =ᵐ[P₀ₜ] P₀ₜ[fun p ↦ p.1 i | m] := by
      have hcomm := ContinuousLinearMap.comp_condExp_comm (m := m) hintX hproj
      refine hcomm.symm.mono fun p hp ↦ ?_
      simpa [Function.comp_def, hproj_apply] using hp.symm
    have hpull : P₀ₜ[(fun p ↦ p.1 i) * (fun p ↦ g (obs p) i) | m] =ᵐ[P₀ₜ]
        P₀ₜ[fun p ↦ p.1 i | m] * (fun p ↦ g (obs p) i) :=
      condExp_mul_of_stronglyMeasurable_right hgi_sm (hint₁ i) hxi_int
    have hint_eq : ∫ p, p.1 i * g (obs p) i ∂P₀ₜ =
        ∫ p, optimalRestorer P₀ₜ Ã (obs p) i * g (obs p) i ∂P₀ₜ := by
      calc
        ∫ p, p.1 i * g (obs p) i ∂P₀ₜ
          = ∫ p, ((fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦ q.1 i) *
              (fun q : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
                g (obs q) i)) p ∂P₀ₜ := rfl
        _ = ∫ p, P₀ₜ[(fun q ↦ q.1 i) * (fun q ↦ g (obs q) i) | m] p ∂P₀ₜ :=
              (integral_condExp hm).symm
        _ = ∫ p, (P₀ₜ[fun q ↦ q.1 i | m] * (fun q ↦ g (obs q) i)) p ∂P₀ₜ :=
              integral_congr_ae hpull
        _ = ∫ p, optimalRestorer P₀ₜ Ã (obs p) i * g (obs p) i ∂P₀ₜ := by
              refine integral_congr_ae ?_
              filter_upwards [hce_coord] with p hp
              simp only [Pi.mul_apply]
              rw [← hp, ← optimalRestorer_apply_mulVecEuclid P₀ₜ Ã p]
    have hsub_eq : (fun p ↦ (p.1 i - optimalRestorer P₀ₜ Ã (obs p) i) * g (obs p) i) =
        fun p ↦ p.1 i * g (obs p) i - optimalRestorer P₀ₜ Ã (obs p) i * g (obs p) i := by
      ext p; ring
    rw [hsub_eq, integral_sub (hint₁ i) (hint₂ i), hint_eq, sub_self]
  have hsum : (fun p ↦ ⟪p.1 - optimalRestorer P₀ₜ Ã (obs p), g (obs p)⟫) =
      fun p ↦ ∑ i : Fin n,
        (p.1 i * g (obs p) i - optimalRestorer P₀ₜ Ã (obs p) i * g (obs p) i) := by
    ext p
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, PiLp.sub_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [hsum, integral_finsetSum Finset.univ
    (f := fun i p ↦ p.1 i * g (obs p) i - optimalRestorer P₀ₜ Ã (obs p) i * g (obs p) i)
    (fun i _ ↦ (hint₁ i).sub (hint₂ i))]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hsub_eq : (fun p ↦ (p.1 i - optimalRestorer P₀ₜ Ã (obs p) i) * g (obs p) i) =
      fun p ↦ p.1 i * g (obs p) i - optimalRestorer P₀ₜ Ã (obs p) i * g (obs p) i := by
    ext p; ring
  simpa [← hsub_eq] using hcoord i

end OptimalRestorer

section PythagoreanDecomposition

/-- Admissibility bundle of integrability conditions for evaluating `ambientCorruptedObjective`
along a candidate estimator `h` and `optimalRestorer P₀ₜ`. -/
def IsAdmissiblePredictor {m k n : ℕ}
    (P₀ₜ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (P_AÃ : Measure (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ))
    (h : Matrix (Fin k) (Fin n) ℝ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n)) :
    Prop :=
  (∀ Ã, Measurable (h Ã)) ∧
  Integrable (Prod.fst : EuclideanSpace ℝ (Fin n) ×
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) P₀ₜ ∧
  Integrable (fun ω : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ) ↦
    ‖mulVecEuclid ω.2.1
      (optimalRestorer P₀ₜ ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) - ω.1.1)‖ ^ 2)
    (P₀ₜ.prod P_AÃ) ∧
  Integrable (fun ω : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ) ↦
    ‖mulVecEuclid ω.2.1
      (h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) -
        optimalRestorer P₀ₜ ω.2.2 (mulVecEuclid ω.2.2 ω.1.2))‖ ^ 2)
    (P₀ₜ.prod P_AÃ) ∧
  Integrable (fun ω : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ) ↦
    ⟪mulVecEuclid ω.2.1
        (ω.1.1 - optimalRestorer P₀ₜ ω.2.2 (mulVecEuclid ω.2.2 ω.1.2)),
      mulVecEuclid ω.2.1
        (h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) -
          optimalRestorer P₀ₜ ω.2.2 (mulVecEuclid ω.2.2 ω.1.2))⟫)
    (P₀ₜ.prod P_AÃ) ∧
  (∀ (A : Matrix (Fin m) (Fin n) ℝ) (Ã : Matrix (Fin k) (Fin n) ℝ), ∀ i : Fin n,
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      p.1 i * mulVecEuclid (Aᵀ * A)
        (h Ã (mulVecEuclid Ã p.2) - optimalRestorer P₀ₜ Ã (mulVecEuclid Ã p.2)) i) P₀ₜ) ∧
  (∀ (A : Matrix (Fin m) (Fin n) ℝ) (Ã : Matrix (Fin k) (Fin n) ℝ), ∀ i : Fin n,
    Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      optimalRestorer P₀ₜ Ã (mulVecEuclid Ã p.2) i * mulVecEuclid (Aᵀ * A)
        (h Ã (mulVecEuclid Ã p.2) - optimalRestorer P₀ₜ Ã (mulVecEuclid Ã p.2)) i) P₀ₜ)

/-- Orthogonal / Pythagorean decomposition of `ambientCorruptedObjective` (Appendix A,
lines 472–481):
`J^{corr}(h) = J^{corr}(h*) + (1 / 2) * 𝔼[‖A (h(Ã, Ã xₜ) - h*(Ã, Ã xₜ))‖ ^ 2]`. -/
theorem ambientCorruptedObjective_eq_add_excess {m k n : ℕ}
    (P₀ₜ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (P_AÃ : Measure (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ))
    [IsProbabilityMeasure P₀ₜ] [IsProbabilityMeasure P_AÃ]
    (h : Matrix (Fin k) (Fin n) ℝ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (hadm : IsAdmissiblePredictor P₀ₜ P_AÃ h) :
    ambientCorruptedObjective (P₀ₜ.prod P_AÃ) h =
      ambientCorruptedObjective (P₀ₜ.prod P_AÃ) (optimalRestorer P₀ₜ) +
        (1 / 2 : ℝ) *
          ∫ ω, ‖mulVecEuclid ω.2.1
            (h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) -
              optimalRestorer P₀ₜ ω.2.2 (mulVecEuclid ω.2.2 ω.1.2))‖ ^ 2
            ∂(P₀ₜ.prod P_AÃ) := by
  rcases hadm with ⟨hh_meas, hintX, hint_opt, hint_diff, hint_cross, hint_c1, hint_c2⟩
  let hStar : Matrix (Fin k) (Fin n) ℝ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) :=
    optimalRestorer P₀ₜ
  have hpt : ∀ ω : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
      (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ),
      ‖mulVecEuclid ω.2.1 (h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) - ω.1.1)‖ ^ 2 =
        ‖mulVecEuclid ω.2.1
            (hStar ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) - ω.1.1)‖ ^ 2 +
          ‖mulVecEuclid ω.2.1
            (h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) -
              hStar ω.2.2 (mulVecEuclid ω.2.2 ω.1.2))‖ ^ 2 -
          2 * ⟪mulVecEuclid ω.2.1
              (ω.1.1 - hStar ω.2.2 (mulVecEuclid ω.2.2 ω.1.2)),
            mulVecEuclid ω.2.1
              (h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) -
                hStar ω.2.2 (mulVecEuclid ω.2.2 ω.1.2))⟫ := by
    intro ω
    have hvec : mulVecEuclid ω.2.1 (h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) - ω.1.1) =
        mulVecEuclid ω.2.1
          (hStar ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) - ω.1.1) +
        mulVecEuclid ω.2.1
          (h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) -
            hStar ω.2.2 (mulVecEuclid ω.2.2 ω.1.2)) := by
      ext i
      simp only [mulVecEuclid_sub, PiLp.add_apply, PiLp.sub_apply]
      ring
    have hneg : mulVecEuclid ω.2.1 (hStar ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) - ω.1.1) =
        -mulVecEuclid ω.2.1 (ω.1.1 - hStar ω.2.2 (mulVecEuclid ω.2.2 ω.1.2)) := by
      ext i
      simp only [mulVecEuclid_sub, PiLp.neg_apply, PiLp.sub_apply]
      ring
    rw [hvec, norm_add_sq_real, hneg, inner_neg_left]
    ring
  have hcross_zero :
      ∫ ω, ⟪mulVecEuclid ω.2.1
          (ω.1.1 - hStar ω.2.2 (mulVecEuclid ω.2.2 ω.1.2)),
        mulVecEuclid ω.2.1
          (h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) -
            hStar ω.2.2 (mulVecEuclid ω.2.2 ω.1.2))⟫ ∂(P₀ₜ.prod P_AÃ) = 0 := by
    rw [integral_prod_symm (f := fun ω : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ) ↦
        ⟪mulVecEuclid ω.2.1
            (ω.1.1 - hStar ω.2.2 (mulVecEuclid ω.2.2 ω.1.2)),
          mulVecEuclid ω.2.1
            (h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) -
              hStar ω.2.2 (mulVecEuclid ω.2.2 ω.1.2))⟫) hint_cross]
    refine integral_eq_zero_of_ae (ae_of_all _ fun ⟨A, Ã⟩ ↦ ?_)
    dsimp only
    have hinner : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
        ⟪mulVecEuclid A (p.1 - hStar Ã (mulVecEuclid Ã p.2)),
          mulVecEuclid A (h Ã (mulVecEuclid Ã p.2) - hStar Ã (mulVecEuclid Ã p.2))⟫ =
        ⟪p.1 - hStar Ã (mulVecEuclid Ã p.2),
          mulVecEuclid (Aᵀ * A)
            (h Ã (mulVecEuclid Ã p.2) - hStar Ã (mulVecEuclid Ã p.2))⟫ := fun p ↦
      inner_mulVecEuclid_self A _ _
    simp_rw [hinner]
    refine integral_inner_sub_optimalRestorer_eq_zero P₀ₜ Ã
      (fun y ↦ mulVecEuclid (Aᵀ * A) (h Ã y - hStar Ã y)) ?_ (hint_c1 A Ã) (hint_c2 A Ã) hintX
    exact (measurable_mulVecEuclid (Aᵀ * A)).comp
      ((hh_meas Ã).sub (measurable_optimalRestorer P₀ₜ Ã))
  simp only [ambientCorruptedObjective_def]
  have hint_expand :
      ∫ ω, ‖mulVecEuclid ω.2.1 (h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) - ω.1.1)‖ ^ 2
          ∂(P₀ₜ.prod P_AÃ) =
        ∫ ω, ‖mulVecEuclid ω.2.1
            (optimalRestorer P₀ₜ ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) - ω.1.1)‖ ^ 2
            ∂(P₀ₜ.prod P_AÃ) +
          ∫ ω, ‖mulVecEuclid ω.2.1
            (h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) -
              optimalRestorer P₀ₜ ω.2.2 (mulVecEuclid ω.2.2 ω.1.2))‖ ^ 2
            ∂(P₀ₜ.prod P_AÃ) := by
    calc
      ∫ ω, ‖mulVecEuclid ω.2.1 (h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) - ω.1.1)‖ ^ 2
          ∂(P₀ₜ.prod P_AÃ)
        = ∫ ω, (‖mulVecEuclid ω.2.1
              (optimalRestorer P₀ₜ ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) - ω.1.1)‖ ^ 2 +
            ‖mulVecEuclid ω.2.1
              (h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) -
                optimalRestorer P₀ₜ ω.2.2 (mulVecEuclid ω.2.2 ω.1.2))‖ ^ 2) -
            2 * ⟪mulVecEuclid ω.2.1
                (ω.1.1 - optimalRestorer P₀ₜ ω.2.2 (mulVecEuclid ω.2.2 ω.1.2)),
              mulVecEuclid ω.2.1
                (h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) -
                  optimalRestorer P₀ₜ ω.2.2 (mulVecEuclid ω.2.2 ω.1.2))⟫
          ∂(P₀ₜ.prod P_AÃ) := by
            refine integral_congr_ae (ae_of_all _ fun ω ↦ hpt ω)
      _ = ∫ ω, (‖mulVecEuclid ω.2.1
              (optimalRestorer P₀ₜ ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) - ω.1.1)‖ ^ 2 +
            ‖mulVecEuclid ω.2.1
              (h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) -
                optimalRestorer P₀ₜ ω.2.2 (mulVecEuclid ω.2.2 ω.1.2))‖ ^ 2)
          ∂(P₀ₜ.prod P_AÃ) -
          ∫ ω, 2 * ⟪mulVecEuclid ω.2.1
              (ω.1.1 - optimalRestorer P₀ₜ ω.2.2 (mulVecEuclid ω.2.2 ω.1.2)),
            mulVecEuclid ω.2.1
              (h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) -
                optimalRestorer P₀ₜ ω.2.2 (mulVecEuclid ω.2.2 ω.1.2))⟫
          ∂(P₀ₜ.prod P_AÃ) :=
            integral_sub (hint_opt.add hint_diff) (hint_cross.const_mul 2)
      _ = (∫ ω, ‖mulVecEuclid ω.2.1
              (optimalRestorer P₀ₜ ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) - ω.1.1)‖ ^ 2
            ∂(P₀ₜ.prod P_AÃ) +
          ∫ ω, ‖mulVecEuclid ω.2.1
              (h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) -
                optimalRestorer P₀ₜ ω.2.2 (mulVecEuclid ω.2.2 ω.1.2))‖ ^ 2
            ∂(P₀ₜ.prod P_AÃ)) -
          2 * ∫ ω, ⟪mulVecEuclid ω.2.1
              (ω.1.1 - optimalRestorer P₀ₜ ω.2.2 (mulVecEuclid ω.2.2 ω.1.2)),
            mulVecEuclid ω.2.1
              (h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) -
                optimalRestorer P₀ₜ ω.2.2 (mulVecEuclid ω.2.2 ω.1.2))⟫
            ∂(P₀ₜ.prod P_AÃ) := by
              rw [integral_add hint_opt hint_diff, integral_const_mul]
      _ = ∫ ω, ‖mulVecEuclid ω.2.1
              (optimalRestorer P₀ₜ ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) - ω.1.1)‖ ^ 2
            ∂(P₀ₜ.prod P_AÃ) +
          ∫ ω, ‖mulVecEuclid ω.2.1
              (h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) -
                optimalRestorer P₀ₜ ω.2.2 (mulVecEuclid ω.2.2 ω.1.2))‖ ^ 2
            ∂(P₀ₜ.prod P_AÃ) := by
              dsimp only [hStar] at hcross_zero
              rw [hcross_zero]
              ring
  rw [hint_expand]
  ring

end PythagoreanDecomposition

section ConditionalGram

/-- Conditional second-moment Gram matrix `𝔼_{(A, Ã') ~ P_AÃ}[Aᵀ A | Ã' = Ã]` extracted entrywise
via Doob–Dynkin factorization on `P_AÃ`. -/
def condGram {m k n : ℕ}
    (P_AÃ : Measure (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ))
    (Ã : Matrix (Fin k) (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j : Fin n ↦
    Classical.choose
      ((stronglyMeasurable_condExp (μ := P_AÃ)
        (m := MeasurableSpace.comap (Prod.snd : Matrix (Fin m) (Fin n) ℝ ×
          Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin n) ℝ) inferInstance)
        (f := fun q : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ ↦
          (q.1ᵀ * q.1) i j)).exists_eq_measurable_comp) Ã

/-- Entrywise measurable factorization of `condGram P_AÃ`. -/
theorem condGram_apply_eq_condExp {m k n : ℕ}
    (P_AÃ : Measure (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ))
    (q : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ) (i j : Fin n) :
    condGram P_AÃ q.2 i j =
      P_AÃ[(fun r : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ ↦
        (r.1ᵀ * r.1) i j) | MeasurableSpace.comap Prod.snd inferInstance] q := by
  simp only [condGram, Matrix.of_apply]
  have hspec := (Classical.choose_spec
    ((stronglyMeasurable_condExp (μ := P_AÃ)
      (m := MeasurableSpace.comap (Prod.snd : Matrix (Fin m) (Fin n) ℝ ×
        Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin n) ℝ) inferInstance)
      (f := fun r : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ ↦
        (r.1ᵀ * r.1) i j)).exists_eq_measurable_comp)).2
  exact (congrFun hspec q).symm

/-- Each entry of `condGram P_AÃ` is Borel-measurable in `Ã`. -/
@[fun_prop]
theorem measurable_condGram_entry {m k n : ℕ}
    (P_AÃ : Measure (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ))
    (i j : Fin n) :
    Measurable (fun Ã ↦ condGram P_AÃ Ã i j) :=
  (Classical.choose_spec
    ((stronglyMeasurable_condExp (μ := P_AÃ)
      (m := MeasurableSpace.comap (Prod.snd : Matrix (Fin m) (Fin n) ℝ ×
        Matrix (Fin k) (Fin n) ℝ → Matrix (Fin k) (Fin n) ℝ) inferInstance)
      (f := fun r : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ ↦
        (r.1ᵀ * r.1) i j)).exists_eq_measurable_comp)).1.measurable

/-- Conditioning the quadratic excess risk on `Ã` (Appendix A, lines 485–488):
`𝔼[‖A f(Ã, Ã xₜ)‖ ^ 2] = 𝔼[⟪f(Ã, Ã xₜ), condGram(Ã) f(Ã, Ã xₜ)⟫]`. -/
theorem expected_norm_mulVec_sq_eq_condGram {m k n : ℕ}
    (P₀ₜ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (P_AÃ : Measure (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ))
    [IsProbabilityMeasure P₀ₜ] [IsProbabilityMeasure P_AÃ]
    (f : Matrix (Fin k) (Fin n) ℝ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (hf_meas : Measurable (Function.uncurry f))
    (hint_lhs : Integrable (fun ω : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ) ↦
      ‖mulVecEuclid ω.2.1 (f ω.2.2 (mulVecEuclid ω.2.2 ω.1.2))‖ ^ 2)
      (P₀ₜ.prod P_AÃ))
    (hint_rhs : Integrable (fun ω : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ) ↦
      ⟪f ω.2.2 (mulVecEuclid ω.2.2 ω.1.2),
        mulVecEuclid (condGram P_AÃ ω.2.2)
          (f ω.2.2 (mulVecEuclid ω.2.2 ω.1.2))⟫)
      (P₀ₜ.prod P_AÃ))
    (hint_gram : ∀ i j : Fin n, Integrable (fun q : Matrix (Fin m) (Fin n) ℝ ×
      Matrix (Fin k) (Fin n) ℝ ↦ (q.1ᵀ * q.1) i j) P_AÃ)
    (hint_f_gram : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ∀ i j : Fin n, Integrable (fun q : Matrix (Fin m) (Fin n) ℝ ×
        Matrix (Fin k) (Fin n) ℝ ↦
        (f q.2 (mulVecEuclid q.2 p.2) i * f q.2 (mulVecEuclid q.2 p.2) j) *
          (q.1ᵀ * q.1) i j) P_AÃ) :
    ∫ ω, ‖mulVecEuclid ω.2.1 (f ω.2.2 (mulVecEuclid ω.2.2 ω.1.2))‖ ^ 2
        ∂(P₀ₜ.prod P_AÃ) =
      ∫ ω, ⟪f ω.2.2 (mulVecEuclid ω.2.2 ω.1.2),
        mulVecEuclid (condGram P_AÃ ω.2.2)
          (f ω.2.2 (mulVecEuclid ω.2.2 ω.1.2))⟫ ∂(P₀ₜ.prod P_AÃ) := by
  rw [integral_prod _ hint_lhs, integral_prod _ hint_rhs]
  refine integral_congr_ae (ae_of_all _ fun p ↦ ?_)
  dsimp only
  let mÃ : MeasurableSpace (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ) :=
    MeasurableSpace.comap Prod.snd inferInstance
  have hmÃ : mÃ ≤ Prod.instMeasurableSpace := measurable_snd.comap_le
  have hf_slice_meas : ∀ l : Fin n, Measurable (fun Ã : Matrix (Fin k) (Fin n) ℝ ↦
      f Ã (mulVecEuclid Ã p.2) l) := by
    intro l
    have hpair : Measurable (fun Ã : Matrix (Fin k) (Fin n) ℝ ↦
        (Ã, mulVecEuclid Ã p.2)) :=
      measurable_id.prodMk
        (measurable_mulVecEuclid_uncurry.comp (measurable_id.prodMk measurable_const))
    exact (PiLp.continuous_apply 2 (fun _ : Fin n ↦ ℝ) l).measurable.comp (hf_meas.comp hpair)
  have hf_sm : ∀ i j : Fin n, StronglyMeasurable[mÃ] (fun q : Matrix (Fin m) (Fin n) ℝ ×
      Matrix (Fin k) (Fin n) ℝ ↦
      f q.2 (mulVecEuclid q.2 p.2) i * f q.2 (mulVecEuclid q.2 p.2) j) := fun i j ↦ by
    have hsnd : Measurable[mÃ]
        (Prod.snd : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ →
          Matrix (Fin k) (Fin n) ℝ) :=
      @Measurable.of_comap_le _ _ mÃ inferInstance Prod.snd le_rfl
    exact (((hf_slice_meas i).mul (hf_slice_meas j)).comp hsnd).stronglyMeasurable
  have hexp_lhs : ∀ q : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ,
      ‖mulVecEuclid q.1 (f q.2 (mulVecEuclid q.2 p.2))‖ ^ 2 =
        ∑ i : Fin n, ∑ j : Fin n,
          (f q.2 (mulVecEuclid q.2 p.2) i * f q.2 (mulVecEuclid q.2 p.2) j) *
            (q.1ᵀ * q.1) i j := by
    intro q
    rw [norm_mulVecEuclid_sq_eq_inner_transpose_mul]
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mulVecEuclid_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hexp_rhs : ∀ q : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ,
      ⟪f q.2 (mulVecEuclid q.2 p.2),
        mulVecEuclid (condGram P_AÃ q.2) (f q.2 (mulVecEuclid q.2 p.2))⟫ =
        ∑ i : Fin n, ∑ j : Fin n,
          (f q.2 (mulVecEuclid q.2 p.2) i * f q.2 (mulVecEuclid q.2 p.2) j) *
            condGram P_AÃ q.2 i j := by
    intro q
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mulVecEuclid_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  simp_rw [hexp_lhs, hexp_rhs]
  have hint_term_rhs : ∀ i j : Fin n, Integrable (fun q : Matrix (Fin m) (Fin n) ℝ ×
      Matrix (Fin k) (Fin n) ℝ ↦
      (f q.2 (mulVecEuclid q.2 p.2) i * f q.2 (mulVecEuclid q.2 p.2) j) *
        condGram P_AÃ q.2 i j) P_AÃ := by
    intro i j
    have hpull := condExp_mul_of_stronglyMeasurable_left (hf_sm i j) (hint_f_gram p i j)
      (hint_gram i j)
    refine (integrable_condExp (μ := P_AÃ) (m := mÃ)
      (f := (fun q : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ ↦
        f q.2 (mulVecEuclid q.2 p.2) i * f q.2 (mulVecEuclid q.2 p.2) j) *
        (fun q ↦ (q.1ᵀ * q.1) i j))).congr ?_
    filter_upwards [hpull] with q hq
    change P_AÃ[(fun r : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ ↦
        f r.2 (mulVecEuclid r.2 p.2) i * f r.2 (mulVecEuclid r.2 p.2) j) *
        (fun r ↦ (r.1ᵀ * r.1) i j) | mÃ] q =
      (f q.2 (mulVecEuclid q.2 p.2) i * f q.2 (mulVecEuclid q.2 p.2) j) *
        P_AÃ[(fun r : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ ↦
          (r.1ᵀ * r.1) i j) | mÃ] q at hq
    rw [← condGram_apply_eq_condExp P_AÃ q i j] at hq
    exact hq
  have hint_inner_sum : ∀ i : Fin n, Integrable (fun q : Matrix (Fin m) (Fin n) ℝ ×
      Matrix (Fin k) (Fin n) ℝ ↦ ∑ j : Fin n,
      (f q.2 (mulVecEuclid q.2 p.2) i * f q.2 (mulVecEuclid q.2 p.2) j) *
        (q.1ᵀ * q.1) i j) P_AÃ :=
    fun i ↦ by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hint_f_gram p i a).add ih
  have hint_inner_sum_rhs : ∀ i : Fin n, Integrable (fun q : Matrix (Fin m) (Fin n) ℝ ×
      Matrix (Fin k) (Fin n) ℝ ↦ ∑ j : Fin n,
      (f q.2 (mulVecEuclid q.2 p.2) i * f q.2 (mulVecEuclid q.2 p.2) j) *
        condGram P_AÃ q.2 i j) P_AÃ :=
    fun i ↦ by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        simp only [Finset.sum_insert ha]
        exact (hint_term_rhs i a).add ih
  rw [integral_finsetSum Finset.univ (fun i _ ↦ hint_inner_sum i),
    integral_finsetSum Finset.univ (fun i _ ↦ hint_inner_sum_rhs i)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [integral_finsetSum Finset.univ (fun j _ ↦ hint_f_gram p i j),
    integral_finsetSum Finset.univ (fun j _ ↦ hint_term_rhs i j)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  calc
    ∫ q, (f q.2 (mulVecEuclid q.2 p.2) i * f q.2 (mulVecEuclid q.2 p.2) j) *
        (q.1ᵀ * q.1) i j ∂P_AÃ
      = ∫ q, ((fun r : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ ↦
            f r.2 (mulVecEuclid r.2 p.2) i * f r.2 (mulVecEuclid r.2 p.2) j) *
          (fun r : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ ↦
            (r.1ᵀ * r.1) i j)) q ∂P_AÃ := rfl
    _ = ∫ q, P_AÃ[(fun r : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ ↦
            f r.2 (mulVecEuclid r.2 p.2) i * f r.2 (mulVecEuclid r.2 p.2) j) *
          (fun r : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ ↦
            (r.1ᵀ * r.1) i j) | mÃ] q ∂P_AÃ := (integral_condExp hmÃ).symm
    _ = ∫ q, (f q.2 (mulVecEuclid q.2 p.2) i * f q.2 (mulVecEuclid q.2 p.2) j) *
          condGram P_AÃ q.2 i j ∂P_AÃ := by
        refine integral_congr_ae ?_
        filter_upwards [condExp_mul_of_stronglyMeasurable_left (hf_sm i j)
          (hint_f_gram p i j) (hint_gram i j)] with q hq
        change P_AÃ[(fun r : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ ↦
            f r.2 (mulVecEuclid r.2 p.2) i * f r.2 (mulVecEuclid r.2 p.2) j) *
            (fun r ↦ (r.1ᵀ * r.1) i j) | mÃ] q =
          (f q.2 (mulVecEuclid q.2 p.2) i * f q.2 (mulVecEuclid q.2 p.2) j) *
            P_AÃ[(fun r : Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ ↦
              (r.1ᵀ * r.1) i j) | mÃ] q at hq
        rw [← condGram_apply_eq_condExp P_AÃ q i j] at hq
        exact hq

end ConditionalGram

section MainTheorem

/-- If a matrix `G : Matrix (Fin n) (Fin n) ℝ` is positive definite, then its quadratic form
`⟪v, G v⟫` is nonnegative everywhere and vanishes if and only if `v = 0`. -/
theorem inner_mulVecEuclid_posDef_eq_zero_iff {n : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (v : EuclideanSpace ℝ (Fin n)) :
    ⟪v, mulVecEuclid G v⟫ = 0 ↔ v = 0 := by
  constructor
  · intro h0
    have hdot : star v.ofLp ⬝ᵥ (G *ᵥ v.ofLp) = 0 := by
      rw [← h0, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      simp [RCLike.inner_apply, conj_trivial, mulVecEuclid_apply, Matrix.mulVec, dotProduct]
      ring
    have hmul0 : G *ᵥ v.ofLp = 0 := hG.posSemidef.dotProduct_mulVec_zero_iff.mp hdot
    have hv0 : v.ofLp = 0 := hG.mulVec_injective (hmul0.trans (Matrix.mulVec_zero G).symm)
    ext i
    exact congrFun hv0 i
  · rintro rfl
    simp

/-- If `G : Matrix (Fin n) (Fin n) ℝ` is positive definite, then `0 ≤ ⟪v, G v⟫` for all `v`. -/
theorem inner_mulVecEuclid_posDef_nonneg {n : ℕ}
    {G : Matrix (Fin n) (Fin n) ℝ} (hG : G.PosDef) (v : EuclideanSpace ℝ (Fin n)) :
    0 ≤ ⟪v, mulVecEuclid G v⟫ := by
  have hnonneg := hG.posSemidef.dotProduct_mulVec_nonneg v.ofLp
  convert hnonneg using 1
  rw [PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [RCLike.inner_apply, conj_trivial, mulVecEuclid_apply, Matrix.mulVec, dotProduct]
  ring

/-- **Theorem 4.1 (Optimality of `optimalRestorer`)**: under the Ambient Diffusion objective
`ambientCorruptedObjective`, the conditional expectation predictor
`h*(Ã, yₜ) = 𝔼[x₀ | Ã xₜ = yₜ, Ã]` achieves objective value at most that of any admissible
predictor `h`. -/
theorem ambientCorruptedObjective_le_of_optimalRestorer {m k n : ℕ}
    (P₀ₜ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (P_AÃ : Measure (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ))
    [IsProbabilityMeasure P₀ₜ] [IsProbabilityMeasure P_AÃ]
    (h : Matrix (Fin k) (Fin n) ℝ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (hadm : IsAdmissiblePredictor P₀ₜ P_AÃ h) :
    ambientCorruptedObjective (P₀ₜ.prod P_AÃ) (optimalRestorer P₀ₜ) ≤
      ambientCorruptedObjective (P₀ₜ.prod P_AÃ) h := by
  rw [ambientCorruptedObjective_eq_add_excess P₀ₜ P_AÃ h hadm]
  have hexcess : 0 ≤ (1 / 2 : ℝ) *
      ∫ ω, ‖mulVecEuclid ω.2.1
        (h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) -
          optimalRestorer P₀ₜ ω.2.2 (mulVecEuclid ω.2.2 ω.1.2))‖ ^ 2
        ∂(P₀ₜ.prod P_AÃ) :=
    mul_nonneg (by positivity) (integral_nonneg fun _ ↦ sq_nonneg _)
  linarith

/-- **Theorem 4.1 (Eq. (4.1) — Unique Minimizer)**:
Assume a joint distribution `P₀ₜ.prod P_AÃ` of clean/noisy data `(x₀, xₜ)` and corruption matrices
`(A, Ã)`. If for almost every `Ã` the conditional second-moment matrix `𝔼_{A | Ã}[Aᵀ A]` is
positive semidefinite and full-rank (equivalently invertible `IsUnit`, hence positive definite),
then an admissible predictor `h` minimizes `ambientCorruptedObjective` if and only if
`h(Ã, Ã xₜ) = 𝔼[x₀ | Ã xₜ, Ã]` almost surely. -/
theorem ambientCorruptedObjective_unique_minimizer {m k n : ℕ}
    (P₀ₜ : Measure (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)))
    (P_AÃ : Measure (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ))
    [IsProbabilityMeasure P₀ₜ] [IsProbabilityMeasure P_AÃ]
    (h : Matrix (Fin k) (Fin n) ℝ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n))
    (hadm : IsAdmissiblePredictor P₀ₜ P_AÃ h)
    (hdiff_meas : Measurable (Function.uncurry
      (fun Ã y ↦ h Ã y - optimalRestorer P₀ₜ Ã y)))
    (hgram_posDef : ∀ᵐ q ∂P_AÃ, (condGram P_AÃ q.2).PosDef)
    (hint_rhs : Integrable (fun ω : (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) ×
        (Matrix (Fin m) (Fin n) ℝ × Matrix (Fin k) (Fin n) ℝ) ↦
      ⟪h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) -
          optimalRestorer P₀ₜ ω.2.2 (mulVecEuclid ω.2.2 ω.1.2),
        mulVecEuclid (condGram P_AÃ ω.2.2)
          (h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) -
            optimalRestorer P₀ₜ ω.2.2 (mulVecEuclid ω.2.2 ω.1.2))⟫)
      (P₀ₜ.prod P_AÃ))
    (hint_gram : ∀ i j : Fin n, Integrable (fun q : Matrix (Fin m) (Fin n) ℝ ×
      Matrix (Fin k) (Fin n) ℝ ↦ (q.1ᵀ * q.1) i j) P_AÃ)
    (hint_f_gram : ∀ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n),
      ∀ i j : Fin n, Integrable (fun q : Matrix (Fin m) (Fin n) ℝ ×
        Matrix (Fin k) (Fin n) ℝ ↦
        ((h q.2 (mulVecEuclid q.2 p.2) - optimalRestorer P₀ₜ q.2 (mulVecEuclid q.2 p.2)) i *
          (h q.2 (mulVecEuclid q.2 p.2) - optimalRestorer P₀ₜ q.2 (mulVecEuclid q.2 p.2)) j) *
          (q.1ᵀ * q.1) i j) P_AÃ) :
    ambientCorruptedObjective (P₀ₜ.prod P_AÃ) h ≤
        ambientCorruptedObjective (P₀ₜ.prod P_AÃ) (optimalRestorer P₀ₜ) ↔
      ∀ᵐ ω ∂(P₀ₜ.prod P_AÃ),
        h ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) =
          optimalRestorer P₀ₜ ω.2.2 (mulVecEuclid ω.2.2 ω.1.2) := by
  let f : Matrix (Fin k) (Fin n) ℝ → EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin n) :=
    fun Ã y ↦ h Ã y - optimalRestorer P₀ₜ Ã y
  have heq_excess := ambientCorruptedObjective_eq_add_excess P₀ₜ P_AÃ h hadm
  have hquad := expected_norm_mulVec_sq_eq_condGram P₀ₜ P_AÃ f hdiff_meas hadm.2.2.2.1 hint_rhs
    hint_gram hint_f_gram
  have hae_nonneg : ∀ᵐ ω ∂(P₀ₜ.prod P_AÃ),
      0 ≤ ⟪f ω.2.2 (mulVecEuclid ω.2.2 ω.1.2),
        mulVecEuclid (condGram P_AÃ ω.2.2)
          (f ω.2.2 (mulVecEuclid ω.2.2 ω.1.2))⟫ := by
    have hprod_ae : ∀ᵐ ω ∂(P₀ₜ.prod P_AÃ), (condGram P_AÃ ω.2.2).PosDef :=
      QuasiMeasurePreserving.ae
        (Measure.quasiMeasurePreserving_snd (μ := P₀ₜ) (ν := P_AÃ)) hgram_posDef
    filter_upwards [hprod_ae] with ω hG
    exact inner_mulVecEuclid_posDef_nonneg hG _
  constructor
  · intro hle
    have hint_le_zero :
        ∫ ω, ⟪f ω.2.2 (mulVecEuclid ω.2.2 ω.1.2),
          mulVecEuclid (condGram P_AÃ ω.2.2)
            (f ω.2.2 (mulVecEuclid ω.2.2 ω.1.2))⟫ ∂(P₀ₜ.prod P_AÃ) ≤ 0 := by
      linarith
    have hint_eq_zero :
        ∫ ω, ⟪f ω.2.2 (mulVecEuclid ω.2.2 ω.1.2),
          mulVecEuclid (condGram P_AÃ ω.2.2)
            (f ω.2.2 (mulVecEuclid ω.2.2 ω.1.2))⟫ ∂(P₀ₜ.prod P_AÃ) = 0 :=
      le_antisymm hint_le_zero (integral_nonneg_of_ae hae_nonneg)
    have hae_zero := (integral_eq_zero_iff_of_nonneg_ae hae_nonneg hint_rhs).mp hint_eq_zero
    have hprod_ae : ∀ᵐ ω ∂(P₀ₜ.prod P_AÃ), (condGram P_AÃ ω.2.2).PosDef :=
      QuasiMeasurePreserving.ae
        (Measure.quasiMeasurePreserving_snd (μ := P₀ₜ) (ν := P_AÃ)) hgram_posDef
    filter_upwards [hae_zero, hprod_ae] with ω h0 hG
    have hf0 := (inner_mulVecEuclid_posDef_eq_zero_iff hG _).mp h0
    exact sub_eq_zero.mp hf0
  · intro hae
    have heq := ambientCorruptedObjective_eq_of_ae_eq (h := optimalRestorer P₀ₜ) (h' := h) hae
    exact heq.le

end MainTheorem

end Papers.arxiv_2305_19256
