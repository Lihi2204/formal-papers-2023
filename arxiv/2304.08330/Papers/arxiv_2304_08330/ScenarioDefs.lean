module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ying Liu, Andrea Turrini, Moritz Hahn, Bai
   Xue, Lijun Zhang, "Scenario Approach for Parametric Markov Models", arXiv:2304.08330,
   https://arxiv.org/abs/2304.08330. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.MeasureTheory.Measure.MeasureSpaceDef

import Mathlib.Analysis.Convex.Radon
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Scenario Optimization Definitions and Radon Support-Cardinality Bound

This module defines the exact robust convex optimization problem (Eq. (1), `main.tex:453-459`),
the scenario design problem (Definition 6, Eq. (2), `main.tex:465-476`), constraint violation
probability (`main.tex:487`), and proves the Radon-partition support-cardinality bound
`card_strict_support_le`: any minimizer of a convex objective over finitely many convex
constraints in `ℝ^d` admits at most `d` strict-value support constraints.

## Main definitions

* `Papers.arxiv_2304_08330.linObj`: linear objective `aᵀ θ`.
* `Papers.arxiv_2304_08330.IsExactFeasible`, `Papers.arxiv_2304_08330.IsExactOpt`:
  exact robust convex optimization problem (Eq. (1)).
* `Papers.arxiv_2304_08330.IsScenarioFeasible`, `Papers.arxiv_2304_08330.IsScenarioOpt`,
  `Papers.arxiv_2304_08330.IsUniqueScenarioOpt`: scenario design problem (Definition 6, Eq. (2)).
* `Papers.arxiv_2304_08330.violationProb`: constraint violation probability `P(f_ω(θ) > 0)`.

## Main results

* `Papers.arxiv_2304_08330.card_strict_support_le`: Radon-partition bound of at most `d`
  strict-value support constraints in `ℝ^d`.
-/

public section

open scoped BigOperators ENNReal
open MeasureTheory

namespace Papers.arxiv_2304_08330

/-! ### Public Definitions: Exact and Scenario Convex Optimization Problems -/

/-- Linear objective function `aᵀ θ = ∑_j a_j θ_j` (`main.tex:456, 472`). -/
@[expose] def linObj {m : ℕ} (a θ : Fin m → ℝ) : ℝ :=
  ∑ j : Fin m, a j * θ j

/-- Formula expanding `linObj a θ` as `∑ j, a j * θ j`. -/
theorem linObj_eq_sum {m : ℕ} (a θ : Fin m → ℝ) :
    linObj a θ = ∑ j : Fin m, a j * θ j := rfl

/-- Specialization of `linObj` to 1-dimensional vectors `Fin 1 → ℝ`. -/
theorem linObj_one_eq_apply (a θ : Fin 1 → ℝ) :
    linObj a θ = a 0 * θ 0 := by
  simp [linObj]

@[fun_prop]
theorem continuous_linObj {m : ℕ} (a : Fin m → ℝ) : Continuous (linObj a) := by
  unfold linObj
  fun_prop

theorem linObj_smul_add {m : ℕ} (a θ₁ θ₂ : Fin m → ℝ) (c d : ℝ) :
    linObj a (c • θ₁ + d • θ₂) = c * linObj a θ₁ + d * linObj a θ₂ := by
  simp only [linObj, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mul_add, Finset.sum_add_distrib,
    Finset.mul_sum]
  congr 1 <;> refine Finset.sum_congr rfl fun j _ => by ring

/-- Feasibility for the exact robust convex optimization problem (Eq. (1), `main.tex:453-459`):
`θ ∈ Θ` and `f_ω(θ) ≤ 0` for every `ω ∈ Ω`. -/
@[expose] def IsExactFeasible {m : ℕ} {Ω : Type*} (Θ : Set (Fin m → ℝ)) (f : Ω → (Fin m → ℝ) → ℝ)
    (θ : Fin m → ℝ) : Prop :=
  θ ∈ Θ ∧ ∀ ω : Ω, f ω θ ≤ 0

/-- Optimality for the exact robust convex optimization problem (Eq. (1), `main.tex:453-459`). -/
@[expose] def IsExactOpt {m : ℕ} {Ω : Type*} (Θ : Set (Fin m → ℝ)) (a : Fin m → ℝ)
    (f : Ω → (Fin m → ℝ) → ℝ) (θ : Fin m → ℝ) : Prop :=
  IsExactFeasible Θ f θ ∧ ∀ θ', IsExactFeasible Θ f θ' → linObj a θ ≤ linObj a θ'

/-- Feasibility for the scenario design problem (Definition 6, Eq. (2), `main.tex:465-476`):
`θ ∈ Θ` and `f_{ω_i}(θ) ≤ 0` for all `i ∈ Fin l`. -/
@[expose] def IsScenarioFeasible {m l : ℕ} {Ω : Type*} (Θ : Set (Fin m → ℝ))
    (f : Ω → (Fin m → ℝ) → ℝ) (ωs : Fin l → Ω) (θ : Fin m → ℝ) : Prop :=
  θ ∈ Θ ∧ ∀ i : Fin l, f (ωs i) θ ≤ 0

/-- Optimality for the scenario design problem (Definition 6, Eq. (2), `main.tex:465-476`). -/
@[expose] def IsScenarioOpt {m l : ℕ} {Ω : Type*} (Θ : Set (Fin m → ℝ)) (a : Fin m → ℝ)
    (f : Ω → (Fin m → ℝ) → ℝ) (ωs : Fin l → Ω) (θ : Fin m → ℝ) : Prop :=
  IsScenarioFeasible Θ f ωs θ ∧ ∀ θ', IsScenarioFeasible Θ f ωs θ' → linObj a θ ≤ linObj a θ'

/-- Unique optimality for the scenario design problem (`main.tex:487`). -/
@[expose] def IsUniqueScenarioOpt {m l : ℕ} {Ω : Type*} (Θ : Set (Fin m → ℝ)) (a : Fin m → ℝ)
    (f : Ω → (Fin m → ℝ) → ℝ) (ωs : Fin l → Ω) (θ : Fin m → ℝ) : Prop :=
  IsScenarioOpt Θ a f ωs θ ∧ ∀ θ', IsScenarioOpt Θ a f ωs θ' → θ' = θ

/-- Violation probability `P({ω | f_ω(θ) > 0})` of a candidate solution `θ` (`main.tex:487`). -/
@[expose] noncomputable def violationProb {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → (Fin m → ℝ) → ℝ) (θ : Fin m → ℝ) : ℝ≥0∞ :=
  P {ω : Ω | 0 < f ω θ}

/-- Characterization of `violationProb P f θ` as `P {ω | 0 < f ω θ}`. -/
theorem violationProb_eq_measure {m : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (f : Ω → (Fin m → ℝ) → ℝ) (θ : Fin m → ℝ) :
    violationProb P f θ = P {ω : Ω | 0 < f ω θ} := rfl

/-! ### Private Proof Engine: Radon Support Bound and Perturbed Slack Problem -/

/-- Radon-partition support-cardinality bound: any minimizer `xStar` of a convex objective `φ`
over finitely many convex constraints `g_i(x) ≤ 0` on a convex domain `C ⊆ ℝ^d` has at most `d`
strict-value support constraints. -/
theorem card_strict_support_le {d N : ℕ} {C : Set (Fin d → ℝ)}
    {φ : (Fin d → ℝ) → ℝ} (hφ : ConvexOn ℝ C φ)
    {g : Fin N → (Fin d → ℝ) → ℝ} (hg : ∀ i, ConvexOn ℝ C (g i))
    {xStar : Fin d → ℝ} (hxStar : xStar ∈ C) (hfeas : ∀ i, g i xStar ≤ 0)
    (hopt : ∀ x ∈ C, (∀ i, g i x ≤ 0) → φ xStar ≤ φ x)
    (S : Finset (Fin N))
    (hS : ∀ i ∈ S, ∃ x ∈ C, (∀ j, j ≠ i → g j x ≤ 0) ∧ φ x < φ xStar) :
    S.card ≤ d := by
  by_contra hgt
  have hle : d + 1 ≤ S.card := Nat.lt_of_not_ge hgt
  -- Pick `d + 1` distinct indices from `S` together with their witnesses.
  let e : Fin (d + 1) ↪ Fin N :=
    (Fin.castLEOrderEmb hle).toEmbedding.trans (S.orderEmbOfFin rfl).toEmbedding
  have he_mem : ∀ r : Fin (d + 1), e r ∈ S := fun r =>
    Finset.orderEmbOfFin_mem S rfl _
  have hwit : ∀ r : Fin (d + 1),
      ∃ x ∈ C, (∀ j, j ≠ e r → g j x ≤ 0) ∧ φ x < φ xStar := fun r =>
    hS (e r) (he_mem r)
  choose x hxC hxfeas hxlt using hwit
  -- Form the `d + 2` points `y 0 = xStar`, `y (r.succ) = x r` in `ℝ^d`.
  let y : Fin (d + 2) → (Fin d → ℝ) := Fin.cons xStar x
  have hnot_aff : ¬ AffineIndependent ℝ y := by
    intro haff
    have hcard := haff.card_le_finrank_succ
    have hfin : Module.finrank ℝ (vectorSpan ℝ (Set.range y)) ≤ d := by
      calc
        Module.finrank ℝ (vectorSpan ℝ (Set.range y))
          ≤ Module.finrank ℝ (Fin d → ℝ) := Submodule.finrank_le _
        _ = d := Module.finrank_fin_fun ℝ
    simp only [Fintype.card_fin] at hcard
    omega
  obtain ⟨A, z, hzA, hzAc⟩ := Convex.radon_partition hnot_aff
  -- Swap `A` and `Aᶜ` if necessary so that `0 ∉ A`.
  have hswap : ∃ B : Set (Fin (d + 2)),
      (0 : Fin (d + 2)) ∉ B ∧ z ∈ convexHull ℝ (y '' B) ∧ z ∈ convexHull ℝ (y '' Bᶜ) := by
    by_cases h0 : (0 : Fin (d + 2)) ∈ A
    · refine ⟨Aᶜ, ?_, hzAc, by simpa using hzA⟩
      simp [h0]
    · exact ⟨A, h0, hzA, hzAc⟩
  obtain ⟨B, h0B, hzB, hzBc⟩ := hswap
  -- Show `z ∈ {w ∈ C | φ w < φ xStar}`.
  have hB_lt : y '' B ⊆ {w ∈ C | φ w < φ xStar} := by
    rintro _ ⟨i, hiB, rfl⟩
    revert hiB
    refine Fin.cases ?_ (fun r => ?_) i
    · intro h0; exact False.elim (h0B h0)
    · intro _; exact ⟨hxC r, hxlt r⟩
  have hz_lt : z ∈ {w ∈ C | φ w < φ xStar} :=
    convexHull_min hB_lt (hφ.convex_lt (φ xStar)) hzB
  -- Show `g j z ≤ 0` for every `j : Fin N`.
  have hz_feas : ∀ j : Fin N, g j z ≤ 0 := by
    intro j
    have hmem_all : ∀ i : Fin (d + 2), (∀ r : Fin (d + 1), i = r.succ → j ≠ e r) →
        y i ∈ {w ∈ C | g j w ≤ 0} := by
      intro i
      refine Fin.cases ?_ (fun r => ?_) i
      · intro _; exact ⟨hxStar, hfeas j⟩
      · intro hi; exact ⟨hxC r, hxfeas r j (hi r rfl)⟩
    by_cases hex : ∃ r : Fin (d + 1), j = e r
    · obtain ⟨r, rfl⟩ := hex
      by_cases hrB : r.succ ∈ B
      · have hsub : y '' Bᶜ ⊆ {w ∈ C | g (e r) w ≤ 0} := by
          rintro _ ⟨i, hiBc, rfl⟩
          refine hmem_all i fun r' hr' hEq => ?_
          have hrr : r = r' := e.injective hEq
          subst hrr
          exact hiBc (hr' ▸ hrB)
        exact (convexHull_min hsub ((hg (e r)).convex_le 0) hzBc).2
      · have hsub : y '' B ⊆ {w ∈ C | g (e r) w ≤ 0} := by
          rintro _ ⟨i, hiB, rfl⟩
          refine hmem_all i fun r' hr' hEq => ?_
          have hrr : r = r' := e.injective hEq
          subst hrr
          exact hrB (hr' ▸ hiB)
        exact (convexHull_min hsub ((hg (e r)).convex_le 0) hzB).2
    · push Not at hex
      have hsub : y '' B ⊆ {w ∈ C | g j w ≤ 0} := by
        rintro _ ⟨i, _, rfl⟩
        exact hmem_all i fun r _ => hex r
      exact (convexHull_min hsub ((hg j).convex_le 0) hzB).2
  exact not_lt_of_ge (hopt z hz_lt.1 hz_feas) hz_lt.2


end Papers.arxiv_2304_08330
