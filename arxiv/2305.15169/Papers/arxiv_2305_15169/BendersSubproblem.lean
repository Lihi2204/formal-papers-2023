/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Concepción Domínguez, Ricardo Gázquez, Juan
   Miguel Morales, Salvador Pineda, "The Cooperative Maximal Covering Location Problem with
   ordered partial attractions", arXiv:2305.15169, https://arxiv.org/abs/2305.15169, DOI:
   https://doi.org/10.1016/j.cor.2024.106782. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Papers.arxiv_2305_15169.Bilevel

import Mathlib.Tactic.Linarith

/-!
# Benders Assignment Subproblem, Dual, and Closed-Form Algorithms for OCMCLP

Linearized per-`(i, t, s)` assignment subproblem `\eqref{SUB}` and its dual `\eqref{SUBDUAL}`
for the Cooperative Maximal Covering Location Problem with ordered partial attractions (OCMCLP),
together with the closed-form primal and dual algorithms (Algorithms 1 and 2,
`\label{alg:BendersPrimal}` and `\label{alg:BendersDual}`) and Theorem 10.

## Main declarations

- **Subproblem `\eqref{SUB}` and dual `\eqref{SUBDUAL}`**:
  `Papers.arxiv_2305_15169.SubPrimalFeasible`,
  `Papers.arxiv_2305_15169.subPrimalObj`,
  `Papers.arxiv_2305_15169.SubDualFeasible`,
  `Papers.arxiv_2305_15169.subDualObj`,
  `Papers.arxiv_2305_15169.sub_weak_duality`,
  `Papers.arxiv_2305_15169.sub_optimality_of_eq`,
  `Papers.arxiv_2305_15169.subPrimalObj_eq_assignmentWeightedSum`,
  `Papers.arxiv_2305_15169.subPrimalObj_le_orderedMedian_of_subPrimalFeasible`,
  `Papers.arxiv_2305_15169.sSup_subPrimalObj_eq_orderedMedian`.
- **Algorithms 1 and 2**:
  `Papers.arxiv_2305_15169.bendersPrimalOpt`,
  `Papers.arxiv_2305_15169.bendersGammaOpt`,
  `Papers.arxiv_2305_15169.bendersDeltaOpt`,
  `Papers.arxiv_2305_15169.bendersRStar`,
  `Papers.arxiv_2305_15169.bendersEtaOpt`.
- **Theorem 10**:
  `Papers.arxiv_2305_15169.subPrimalFeasible_bendersPrimalOpt`,
  `Papers.arxiv_2305_15169.subPrimalObj_bendersPrimalOpt`,
  `Papers.arxiv_2305_15169.bendersGammaOpt_add_bendersDeltaOpt`,
  `Papers.arxiv_2305_15169.subDualFeasible_bendersDualOpt`,
  `Papers.arxiv_2305_15169.subDualObj_bendersDualOpt`,
  `Papers.arxiv_2305_15169.subPrimalObj_eq_subDualObj_bendersOpt`,
  `Papers.arxiv_2305_15169.isGreatest_subPrimalObj_bendersPrimalOpt`,
  `Papers.arxiv_2305_15169.isLeast_subDualObj_bendersDualOpt`.

## Source correspondence

Section 5 and Appendix B of
`04_arxiv.tex` (`arXiv:2305.15169`):
- Subproblem `(SUB)` `\eqref{SUB}` and dual `(SUBDUAL)` `\eqref{SUBDUAL}`:
  `Papers.arxiv_2305_15169.SubPrimalFeasible`,
  `Papers.arxiv_2305_15169.SubDualFeasible`,
  `Papers.arxiv_2305_15169.sub_weak_duality`,
  `Papers.arxiv_2305_15169.sSup_subPrimalObj_eq_orderedMedian`.
- Algorithm 1 and Algorithm 2:
  `Papers.arxiv_2305_15169.bendersPrimalOpt`,
  `Papers.arxiv_2305_15169.bendersGammaOpt`,
  `Papers.arxiv_2305_15169.bendersDeltaOpt`,
  `Papers.arxiv_2305_15169.bendersRStar`,
  `Papers.arxiv_2305_15169.bendersEtaOpt`.
- Theorem 10:
  `Papers.arxiv_2305_15169.isGreatest_subPrimalObj_bendersPrimalOpt`,
  `Papers.arxiv_2305_15169.isLeast_subDualObj_bendersDualOpt`.
-/

@[expose] public section

namespace Papers.arxiv_2305_15169

open Optimization

/-! ### 1. Subproblem `\eqref{SUB}`, dual `\eqref{SUBDUAL}`, and weak duality -/

section SubproblemAndDual

/-- Feasibility for the linearized rank-assignment primal subproblem at fixed `x`. -/
def SubPrimalFeasible {n : ℕ} (m : Fin n → ℕ) (x : ∀ j : Fin n, Fin (m j) → ℝ)
    (σ : ∀ j : Fin n, Fin (m j) → Fin n → ℝ) : Prop :=
  (∀ r : Fin n, ∑ j : Fin n, ∑ k : Fin (m j), σ j k r ≤ 1) ∧
  (∀ j : Fin n, ∑ r : Fin n, ∑ k : Fin (m j), σ j k r ≤ 1) ∧
  (∀ j : Fin n, ∀ k : Fin (m j), ∑ r : Fin n, σ j k r ≤ x j k) ∧
  (∀ j : Fin n, ∀ k : Fin (m j), ∀ r : Fin n, 0 ≤ σ j k r)

theorem subPrimalFeasible_def {n : ℕ} (m : Fin n → ℕ) (x : ∀ j : Fin n, Fin (m j) → ℝ)
    (σ : ∀ j : Fin n, Fin (m j) → Fin n → ℝ) :
    SubPrimalFeasible m x σ =
      ((∀ r, ∑ j, ∑ k, σ j k r ≤ 1) ∧
       (∀ j, ∑ r, ∑ k, σ j k r ≤ 1) ∧
       (∀ j k, ∑ r, σ j k r ≤ x j k) ∧
       (∀ j k r, 0 ≤ σ j k r)) := rfl

@[simp, grind =]
theorem subPrimalFeasible_iff {n : ℕ} (m : Fin n → ℕ) (x : ∀ j : Fin n, Fin (m j) → ℝ)
    (σ : ∀ j : Fin n, Fin (m j) → Fin n → ℝ) :
    SubPrimalFeasible m x σ ↔
      (∀ r, ∑ j, ∑ k, σ j k r ≤ 1) ∧
      (∀ j, ∑ r, ∑ k, σ j k r ≤ 1) ∧
      (∀ j k, ∑ r, σ j k r ≤ x j k) ∧
      (∀ j k r, 0 ≤ σ j k r) := Iff.rfl

/-- Objective function `∑ j r k, lam r * a j k * σ j k r` of the primal subproblem. -/
def subPrimalObj {n : ℕ} {m : Fin n → ℕ} (lam : Fin n → ℝ)
    (a : ∀ j : Fin n, Fin (m j) → ℝ)
    (σ : ∀ j : Fin n, Fin (m j) → Fin n → ℝ) : ℝ :=
  ∑ j : Fin n, ∑ r : Fin n, ∑ k : Fin (m j), lam r * a j k * σ j k r

theorem subPrimalObj_def {n : ℕ} {m : Fin n → ℕ} (lam : Fin n → ℝ)
    (a : ∀ j : Fin n, Fin (m j) → ℝ)
    (σ : ∀ j : Fin n, Fin (m j) → Fin n → ℝ) :
    subPrimalObj lam a σ = ∑ j, ∑ r, ∑ k, lam r * a j k * σ j k r := rfl

@[simp, grind =]
theorem subPrimalObj_apply {n : ℕ} {m : Fin n → ℕ} (lam : Fin n → ℝ)
    (a : ∀ j : Fin n, Fin (m j) → ℝ)
    (σ : ∀ j : Fin n, Fin (m j) → Fin n → ℝ) :
    subPrimalObj lam a σ = ∑ j, ∑ r, ∑ k, lam r * a j k * σ j k r := rfl

/-- Dual assignment subproblem feasibility with nonnegative multipliers `(γ, δ, η)`. -/
def SubDualFeasible {n : ℕ} {m : Fin n → ℕ} (a : ∀ j : Fin n, Fin (m j) → ℝ)
    (lam : Fin n → ℝ) (γ : Fin n → ℝ) (δ : Fin n → ℝ)
    (η : ∀ j : Fin n, Fin (m j) → ℝ) : Prop :=
  (∀ r : Fin n, 0 ≤ γ r) ∧
  (∀ j : Fin n, 0 ≤ δ j) ∧
  (∀ j : Fin n, ∀ k : Fin (m j), 0 ≤ η j k) ∧
  (∀ j : Fin n, ∀ r : Fin n, ∀ k : Fin (m j), lam r * a j k ≤ γ r + δ j + η j k)

theorem subDualFeasible_def {n : ℕ} {m : Fin n → ℕ} (a : ∀ j : Fin n, Fin (m j) → ℝ)
    (lam : Fin n → ℝ) (γ : Fin n → ℝ) (δ : Fin n → ℝ)
    (η : ∀ j : Fin n, Fin (m j) → ℝ) :
    SubDualFeasible a lam γ δ η =
      ((∀ r, 0 ≤ γ r) ∧ (∀ j, 0 ≤ δ j) ∧ (∀ j k, 0 ≤ η j k) ∧
        (∀ j r k, lam r * a j k ≤ γ r + δ j + η j k)) := rfl

@[simp, grind =]
theorem subDualFeasible_iff {n : ℕ} {m : Fin n → ℕ} (a : ∀ j : Fin n, Fin (m j) → ℝ)
    (lam : Fin n → ℝ) (γ : Fin n → ℝ) (δ : Fin n → ℝ)
    (η : ∀ j : Fin n, Fin (m j) → ℝ) :
    SubDualFeasible a lam γ δ η ↔
      (∀ r, 0 ≤ γ r) ∧ (∀ j, 0 ≤ δ j) ∧ (∀ j k, 0 ≤ η j k) ∧
        (∀ j r k, lam r * a j k ≤ γ r + δ j + η j k) := Iff.rfl

/-- Dual objective `∑ r, γ r + ∑ j, δ j + ∑ j k, x j k * η j k` at `(x, γ, δ, η)`. -/
def subDualObj {n : ℕ} {m : Fin n → ℕ} (x : ∀ j : Fin n, Fin (m j) → ℝ)
    (γ δ : Fin n → ℝ) (η : ∀ j : Fin n, Fin (m j) → ℝ) : ℝ :=
  ∑ r : Fin n, γ r + ∑ j : Fin n, δ j + ∑ j : Fin n, ∑ k : Fin (m j), x j k * η j k

theorem subDualObj_def {n : ℕ} {m : Fin n → ℕ} (x : ∀ j : Fin n, Fin (m j) → ℝ)
    (γ δ : Fin n → ℝ) (η : ∀ j : Fin n, Fin (m j) → ℝ) :
    subDualObj x γ δ η = ∑ r, γ r + ∑ j, δ j + ∑ j, ∑ k, x j k * η j k := rfl

@[simp, grind =]
theorem subDualObj_apply {n : ℕ} {m : Fin n → ℕ} (x : ∀ j : Fin n, Fin (m j) → ℝ)
    (γ δ : Fin n → ℝ) (η : ∀ j : Fin n, Fin (m j) → ℝ) :
    subDualObj x γ δ η = ∑ r, γ r + ∑ j, δ j + ∑ j, ∑ k, x j k * η j k := rfl

/-- Weak duality: every `SubPrimalFeasible` objective is at most every dual objective. -/
theorem sub_weak_duality {n : ℕ} {m : Fin n → ℕ} {lam : Fin n → ℝ}
    {a x : ∀ j : Fin n, Fin (m j) → ℝ} {σ : ∀ j : Fin n, Fin (m j) → Fin n → ℝ}
    {γ δ : Fin n → ℝ} {η : ∀ j : Fin n, Fin (m j) → ℝ}
    (hp : SubPrimalFeasible m x σ) (hd : SubDualFeasible a lam γ δ η) :
    subPrimalObj lam a σ ≤ subDualObj x γ δ η := by
  rw [subPrimalObj_apply, subDualObj_apply]
  have h1 : (∑ j : Fin n, ∑ r : Fin n, ∑ k : Fin (m j), lam r * a j k * σ j k r) ≤
      ∑ j : Fin n, ∑ r : Fin n, ∑ k : Fin (m j), (γ r + δ j + η j k) * σ j k r :=
    Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun k _ ↦
      mul_le_mul_of_nonneg_right (hd.2.2.2 j r k) (hp.2.2.2 j k r)
  have hsplit : (∑ j : Fin n, ∑ r : Fin n, ∑ k : Fin (m j), (γ r + δ j + η j k) * σ j k r) =
      (∑ r : Fin n, γ r * ∑ j : Fin n, ∑ k : Fin (m j), σ j k r) +
      (∑ j : Fin n, δ j * ∑ r : Fin n, ∑ k : Fin (m j), σ j k r) +
      (∑ j : Fin n, ∑ k : Fin (m j), (∑ r : Fin n, σ j k r) * η j k) := by
    simp only [add_mul, Finset.sum_add_distrib]
    congr 1
    · congr 1
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
      · refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [Finset.mul_sum]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [← Finset.mul_sum, mul_comm]
  have hbound : (∑ r : Fin n, γ r * ∑ j : Fin n, ∑ k : Fin (m j), σ j k r) +
      (∑ j : Fin n, δ j * ∑ r : Fin n, ∑ k : Fin (m j), σ j k r) +
      (∑ j : Fin n, ∑ k : Fin (m j), (∑ r : Fin n, σ j k r) * η j k) ≤
      ∑ r : Fin n, γ r + ∑ j : Fin n, δ j + ∑ j : Fin n, ∑ k : Fin (m j), x j k * η j k := by
    refine add_le_add (add_le_add ?_ ?_) ?_
    · refine Finset.sum_le_sum fun r _ ↦ ?_
      exact mul_le_of_le_one_right (hd.1 r) (hp.1 r)
    · refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_of_le_one_right (hd.2.1 j) (hp.2.1 j)
    · refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (hp.2.2.1 j k) (hd.2.2.1 j k)
  exact h1.trans (hsplit.symm ▸ hbound)

/-- Equal primal–dual feasible objectives imply `IsGreatest` and `IsLeast` optimality. -/
theorem sub_optimality_of_eq {n : ℕ} {m : Fin n → ℕ} {lam : Fin n → ℝ}
    {a x : ∀ j : Fin n, Fin (m j) → ℝ} {σ : ∀ j : Fin n, Fin (m j) → Fin n → ℝ}
    {γ δ : Fin n → ℝ} {η : ∀ j : Fin n, Fin (m j) → ℝ}
    (hp : SubPrimalFeasible m x σ) (hd : SubDualFeasible a lam γ δ η)
    (heq : subPrimalObj lam a σ = subDualObj x γ δ η) :
    IsGreatest (subPrimalObj lam a '' {σ' | SubPrimalFeasible m x σ'}) (subPrimalObj lam a σ) ∧
    IsLeast ((fun p : (Fin n → ℝ) × (Fin n → ℝ) × (∀ j, Fin (m j) → ℝ) ↦
      subDualObj x p.1 p.2.1 p.2.2) '' {p | SubDualFeasible a lam p.1 p.2.1 p.2.2})
      (subDualObj x γ δ η) := by
  refine ⟨⟨⟨σ, hp, rfl⟩, ?_⟩, ⟨⟨(γ, δ, η), hd, rfl⟩, ?_⟩⟩
  · rintro _ ⟨σ', hp', rfl⟩
    exact (sub_weak_duality hp' hd).trans_eq heq.symm
  · rintro _ ⟨⟨γ', δ', η'⟩, hd', rfl⟩
    exact heq.symm.trans_le (sub_weak_duality hp hd')

/-- For binary `x` summing to `≤ 1` per site, `subPrimalObj` aggregates to row sums. -/
theorem subPrimalObj_eq_assignmentWeightedSum {n : ℕ} {m : Fin n → ℕ} {lam : Fin n → ℝ}
    {a x : ∀ j : Fin n, Fin (m j) → ℝ}
    (hxbin : ∀ j k, IsBinary (x j k)) (hxsum : ∀ j, ∑ k : Fin (m j), x j k ≤ 1)
    {σ : ∀ j : Fin n, Fin (m j) → Fin n → ℝ} (hp : SubPrimalFeasible m x σ) :
    subPrimalObj lam a σ =
      assignmentWeightedSum lam (fun j ↦ ∑ k : Fin (m j), a j k * x j k)
        (fun j r ↦ ∑ k : Fin (m j), σ j k r) := by
  rw [subPrimalObj_apply, assignmentWeightedSum_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rcases binary_sum_le_one_cases (fun k ↦ hxbin j k) (hxsum j) with hxz | ⟨k₀, hx1, hx0⟩
  · have hσ0 : ∀ k r, σ j k r = 0 := fun k r ↦ by
      have hle : σ j k r ≤ ∑ r' : Fin n, σ j k r' :=
        Finset.single_le_sum (fun r' _ ↦ hp.2.2.2 j k r') (Finset.mem_univ r)
      exact le_antisymm (hle.trans ((hp.2.2.1 j k).trans_eq (hxz k))) (hp.2.2.2 j k r)
    simp [hxz, hσ0]
  · have hσ0 : ∀ k ≠ k₀, ∀ r, σ j k r = 0 := fun k hne r ↦ by
      have hle : σ j k r ≤ ∑ r' : Fin n, σ j k r' :=
        Finset.single_le_sum (fun r' _ ↦ hp.2.2.2 j k r') (Finset.mem_univ r)
      exact le_antisymm (hle.trans ((hp.2.2.1 j k).trans_eq (hx0 k hne))) (hp.2.2.2 j k r)
    have hu : (∑ k : Fin (m j), a j k * x j k) = a j k₀ := by
      rw [Finset.sum_eq_single k₀]
      · simp [hx1]
      · intro k _ hne; simp [hx0 k hne]
      · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
    rw [hu]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    have hsig : (∑ k : Fin (m j), σ j k r) = σ j k₀ r := by
      rw [Finset.sum_eq_single k₀]
      · intro k _ hne; exact hσ0 k hne r
      · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
    have hsum : (∑ k : Fin (m j), lam r * a j k * σ j k r) = lam r * a j k₀ * σ j k₀ r := by
      rw [Finset.sum_eq_single k₀]
      · intro k _ hne; simp [hσ0 k hne r]
      · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
    rw [hsig, hsum]

/-- For `a ≥ 0`, antitone `lam ≥ 0`, and binary `x` summing to `≤ 1`, primal values are
bounded above by `orderedMedian`. -/
theorem subPrimalObj_le_orderedMedian_of_subPrimalFeasible {n : ℕ} {m : Fin n → ℕ}
    {lam : Fin n → ℝ} {a x : ∀ j : Fin n, Fin (m j) → ℝ}
    (ha : ∀ j k, 0 ≤ a j k) (hlam0 : ∀ r, 0 ≤ lam r) (hanti : Antitone lam)
    (hxbin : ∀ j k, IsBinary (x j k)) (hxsum : ∀ j, ∑ k : Fin (m j), x j k ≤ 1)
    {σ : ∀ j : Fin n, Fin (m j) → Fin n → ℝ} (hp : SubPrimalFeasible m x σ) :
    subPrimalObj lam a σ ≤ orderedMedian lam (fun j ↦ ∑ k : Fin (m j), a j k * x j k) := by
  let σAgg : Fin n → Fin n → ℝ := fun j r ↦ ∑ k : Fin (m j), σ j k r
  have hAgg : IsSubstochasticAssignment σAgg := by
    refine ⟨fun r ↦ ?_, fun j ↦ ?_, fun j r ↦ ⟨?_, ?_⟩⟩
    · dsimp [σAgg]; exact hp.1 r
    · dsimp [σAgg]; exact hp.2.1 j
    · exact Finset.sum_nonneg fun k _ ↦ hp.2.2.2 j k r
    · have hle : σAgg j r ≤ ∑ j' : Fin n, σAgg j' r :=
        Finset.single_le_sum (f := fun j' ↦ σAgg j' r)
          (fun j' _ ↦ Finset.sum_nonneg fun k _ ↦ hp.2.2.2 j' k r) (Finset.mem_univ j)
      exact hle.trans (by dsimp [σAgg]; exact hp.1 r)
  have hu0 : ∀ j : Fin n, 0 ≤ ∑ k : Fin (m j), a j k * x j k := fun j ↦
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha j k) (hxbin j k).nonneg
  rw [subPrimalObj_eq_assignmentWeightedSum hxbin hxsum hp]
  exact assignmentWeightedSum_le_orderedMedian_of_isSubstochasticAssignment
    hlam0 hanti hu0 hAgg

end SubproblemAndDual

/-! ### 2. Algorithms 1 and 2 and Theorem 10 -/

section AlgorithmsAndTheorem10

/-- Closed-form primal assignment placing weight `1` at `(τ r, k, r)` whenever
`k.val + 1 = barTypeIndex (x (τ r))` and `0` elsewhere. -/
noncomputable def bendersPrimalOpt {n : ℕ} (m : Fin n → ℕ)
    (x : ∀ j : Fin n, Fin (m j) → ℝ) (τ : Equiv.Perm (Fin n))
    (j : Fin n) (k : Fin (m j)) (r : Fin n) : ℝ :=
  if j = τ r ∧ k.val + 1 = barTypeIndex (x j) then 1 else 0

theorem bendersPrimalOpt_def {n : ℕ} (m : Fin n → ℕ)
    (x : ∀ j : Fin n, Fin (m j) → ℝ) (τ : Equiv.Perm (Fin n))
    (j : Fin n) (k : Fin (m j)) (r : Fin n) :
    bendersPrimalOpt m x τ j k r =
      if j = τ r ∧ k.val + 1 = barTypeIndex (x j) then 1 else 0 := rfl

@[simp, grind =]
theorem bendersPrimalOpt_apply {n : ℕ} (m : Fin n → ℕ)
    (x : ∀ j : Fin n, Fin (m j) → ℝ) (τ : Equiv.Perm (Fin n))
    (j : Fin n) (k : Fin (m j)) (r : Fin n) :
    bendersPrimalOpt m x τ j k r =
      if j = τ r ∧ k.val + 1 = barTypeIndex (x j) then 1 else 0 := rfl

/-- Rank-capacity dual multiplier `γ*` in the closed-form dual solution. -/
def bendersGammaOpt {n : ℕ} (lam uBar : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) (r : Fin n) : ℝ :=
  ∑ r' : Fin n with r ≤ r',
    if h : r'.val + 1 < n then (lam r' - lam ⟨r'.val + 1, h⟩) * uBar (τ r')
    else lam r' * uBar (τ r')

theorem bendersGammaOpt_def {n : ℕ} (lam uBar : Fin n → ℝ) (τ : Equiv.Perm (Fin n))
    (r : Fin n) :
    bendersGammaOpt lam uBar τ r =
      ∑ r' : Fin n with r ≤ r',
        if h : r'.val + 1 < n then (lam r' - lam ⟨r'.val + 1, h⟩) * uBar (τ r')
        else lam r' * uBar (τ r') := rfl

/-- Site-capacity dual multiplier `δ*` in the closed-form dual solution. -/
def bendersDeltaOpt {n : ℕ} (lam uBar : Fin n → ℝ) (τ : Equiv.Perm (Fin n)) (j : Fin n) : ℝ :=
  ∑ r' : Fin n with τ.symm j ≤ r',
    if h : r'.val + 1 < n then
      lam ⟨r'.val + 1, h⟩ * (uBar (τ r') - uBar (τ ⟨r'.val + 1, h⟩))
    else 0

theorem bendersDeltaOpt_def {n : ℕ} (lam uBar : Fin n → ℝ) (τ : Equiv.Perm (Fin n))
    (j : Fin n) :
    bendersDeltaOpt lam uBar τ j =
      ∑ r' : Fin n with τ.symm j ≤ r',
        if h : r'.val + 1 < n then
          lam ⟨r'.val + 1, h⟩ * (uBar (τ r') - uBar (τ ⟨r'.val + 1, h⟩))
        else 0 := rfl

/-- Smallest rank `r` with `uBar (τ r) < a_jk`, defaulting to `n - 1` when empty. -/
noncomputable def bendersRStar {n : ℕ} (uBar : Fin n → ℝ) (τ : Equiv.Perm (Fin n))
    (a_jk : ℝ) (hn : 0 < n) : Fin n :=
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  let S : Finset (Fin n) := insert last (Finset.univ.filter fun r : Fin n ↦ uBar (τ r) < a_jk)
  S.min' (Finset.insert_nonempty _ _)

theorem bendersRStar_def {n : ℕ} (uBar : Fin n → ℝ) (τ : Equiv.Perm (Fin n))
    (a_jk : ℝ) (hn : 0 < n) :
    bendersRStar uBar τ a_jk hn =
      (insert ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
        (Finset.univ.filter fun r : Fin n ↦ uBar (τ r) < a_jk)).min'
        (Finset.insert_nonempty _ _) := rfl

/-- Linking-constraint dual multiplier `η*_{jk}` in the closed-form dual solution. -/
noncomputable def bendersEtaOpt {n : ℕ} {m : Fin n → ℕ} (lam uBar : Fin n → ℝ)
    (τ : Equiv.Perm (Fin n)) (a x : ∀ j : Fin n, Fin (m j) → ℝ)
    (j : Fin n) (k : Fin (m j)) : ℝ :=
  if k.val + 1 ≤ barTypeIndex (x j) then 0
  else
    let rStar : Fin n := bendersRStar uBar τ (a j k) (Fin.pos j)
    lam rStar * a j k - bendersGammaOpt lam uBar τ rStar - bendersDeltaOpt lam uBar τ j

theorem bendersEtaOpt_def {n : ℕ} {m : Fin n → ℕ} (lam uBar : Fin n → ℝ)
    (τ : Equiv.Perm (Fin n)) (a x : ∀ j : Fin n, Fin (m j) → ℝ)
    (j : Fin n) (k : Fin (m j)) :
    bendersEtaOpt lam uBar τ a x j k =
      if k.val + 1 ≤ barTypeIndex (x j) then 0
      else
        let rStar : Fin n := bendersRStar uBar τ (a j k) (Fin.pos j)
        lam rStar * a j k - bendersGammaOpt lam uBar τ rStar - bendersDeltaOpt lam uBar τ j := rfl

/-- `bendersPrimalOpt m x τ` is primal-feasible for binary `x` summing to `≤ 1` per site. -/
theorem subPrimalFeasible_bendersPrimalOpt {n : ℕ} {m : Fin n → ℕ}
    {x : ∀ j : Fin n, Fin (m j) → ℝ} (hxbin : ∀ j k, IsBinary (x j k))
    (hxsum : ∀ j, ∑ k : Fin (m j), x j k ≤ 1) (τ : Equiv.Perm (Fin n)) :
    SubPrimalFeasible m x (bendersPrimalOpt m x τ) := by
  refine ⟨fun r ↦ ?_, fun j ↦ ?_, fun j k ↦ ?_, fun j k r ↦ ?_⟩
  · rw [Finset.sum_eq_single (τ r)]
    · rcases binary_sum_le_one_cases (fun k ↦ hxbin (τ r) k) (hxsum (τ r)) with
        hz | ⟨k₀, h1, h0⟩
      · simp [barTypeIndex_eq_zero_of_forall_zero hz]
      · have hbar := barTypeIndex_eq_succ_of_unique_one h1 h0
        rw [Finset.sum_eq_single k₀]
        · simp [hbar]
        · intro k _ hne
          have hkv : k.val + 1 ≠ barTypeIndex (x (τ r)) := by
            rw [hbar]; exact fun h ↦ hne (Fin.ext (by omega))
          simp [hkv]
        · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
    · intro j _ hne
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [hne]
    · intro hmem; exact absurd (Finset.mem_univ (τ r)) hmem
  · rw [Finset.sum_eq_single (τ.symm j)]
    · rcases binary_sum_le_one_cases (fun k ↦ hxbin j k) (hxsum j) with
        hz | ⟨k₀, h1, h0⟩
      · simp [barTypeIndex_eq_zero_of_forall_zero hz]
      · have hbar := barTypeIndex_eq_succ_of_unique_one h1 h0
        rw [Finset.sum_eq_single k₀]
        · simp [hbar]
        · intro k _ hne
          have hkv : k.val + 1 ≠ barTypeIndex (x j) := by
            rw [hbar]; exact fun h ↦ hne (Fin.ext (by omega))
          simp [hkv]
        · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
    · intro r _ hne
      have hne' : j ≠ τ r := fun h ↦ hne (τ.symm_apply_eq.mpr h).symm
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      simp [hne']
    · intro hmem; exact absurd (Finset.mem_univ (τ.symm j)) hmem
  · rw [Finset.sum_eq_single (τ.symm j)]
    · simp only [bendersPrimalOpt_apply, Equiv.apply_symm_apply, true_and]
      rcases binary_sum_le_one_cases (fun k' ↦ hxbin j k') (hxsum j) with
        hz | ⟨k₀, h1, h0⟩
      · simp [barTypeIndex_eq_zero_of_forall_zero hz, hz k]
      · have hbar := barTypeIndex_eq_succ_of_unique_one h1 h0
        by_cases hk : k = k₀
        · subst hk; simp [hbar, h1]
        · have hkv : k.val + 1 ≠ barTypeIndex (x j) := by
            rw [hbar]; exact fun h ↦ hk (Fin.ext (by omega))
          simp [hkv, (hxbin j k).nonneg]
    · intro r _ hne
      have hne' : j ≠ τ r := fun h ↦ hne (τ.symm_apply_eq.mpr h).symm
      simp [hne']
    · intro hmem; exact absurd (Finset.mem_univ (τ.symm j)) hmem
  · dsimp only [bendersPrimalOpt]
    split_ifs <;> norm_num

/-- Primal objective of `bendersPrimalOpt` equals `∑ r, lam r * uBar (τ r)` when `uBar` matches. -/
theorem subPrimalObj_bendersPrimalOpt {n : ℕ} {m : Fin n → ℕ} (lam uBar : Fin n → ℝ)
    {a x : ∀ j : Fin n, Fin (m j) → ℝ} (hxbin : ∀ j k, IsBinary (x j k))
    (hxsum : ∀ j, ∑ k : Fin (m j), x j k ≤ 1)
    (huBar : ∀ j, uBar j = ∑ k : Fin (m j), a j k * x j k) (τ : Equiv.Perm (Fin n)) :
    subPrimalObj lam a (bendersPrimalOpt m x τ) = ∑ r : Fin n, lam r * uBar (τ r) := by
  rw [subPrimalObj_apply, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.sum_eq_single (τ r)]
  · rcases binary_sum_le_one_cases (fun k ↦ hxbin (τ r) k) (hxsum (τ r)) with
      hz | ⟨k₀, h1, h0⟩
    · simp [barTypeIndex_eq_zero_of_forall_zero hz, huBar (τ r), hz]
    · have hbar := barTypeIndex_eq_succ_of_unique_one h1 h0
      have hu : uBar (τ r) = a (τ r) k₀ := by
        rw [huBar (τ r), Finset.sum_eq_single k₀]
        · simp [h1]
        · intro k _ hne; simp [h0 k hne]
        · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
      rw [hu, Finset.sum_eq_single k₀]
      · simp [hbar]
      · intro k _ hne
        have hkv : k.val + 1 ≠ barTypeIndex (x (τ r)) := by
          rw [hbar]; exact fun h ↦ hne (Fin.ext (by omega))
        simp [hkv]
      · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
  · intro j _ hne
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ (τ r)) hmem

/-- Optimal primal subproblem `sSup` equals `orderedMedian` for binary `x` summing to `≤ 1`
(`a ≥ 0`, `lam ≥ 0` antitone). -/
theorem sSup_subPrimalObj_eq_orderedMedian {n : ℕ} {m : Fin n → ℕ} {lam : Fin n → ℝ}
    {a x : ∀ j : Fin n, Fin (m j) → ℝ} (ha : ∀ j k, 0 ≤ a j k)
    (hlam0 : ∀ r, 0 ≤ lam r) (hanti : Antitone lam)
    (hxbin : ∀ j k, IsBinary (x j k)) (hxsum : ∀ j, ∑ k : Fin (m j), x j k ≤ 1) :
    sSup (subPrimalObj lam a '' {σ | SubPrimalFeasible m x σ}) =
      orderedMedian lam (fun j ↦ ∑ k : Fin (m j), a j k * x j k) := by
  let uBar : Fin n → ℝ := fun j ↦ ∑ k : Fin (m j), a j k * x j k
  let τ : Equiv.Perm (Fin n) := Tuple.sortDesc uBar
  let σOpt := bendersPrimalOpt m x τ
  have hpOpt : SubPrimalFeasible m x σOpt := subPrimalFeasible_bendersPrimalOpt hxbin hxsum τ
  have hobjOpt : subPrimalObj lam a σOpt = orderedMedian lam uBar := by
    rw [subPrimalObj_bendersPrimalOpt lam uBar hxbin hxsum (fun _ ↦ rfl) τ]
    exact (orderedMedian_eq_sum_comp_perm (fun r₁ r₂ hr ↦ by
      simpa [TauCeti.decSort_eq_comp_sortDesc] using TauCeti.decSort_antitone uBar hr)).symm
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨subPrimalObj lam a σOpt, ⟨σOpt, hpOpt, rfl⟩⟩ ?_
    rintro _ ⟨σ, hσ, rfl⟩
    exact subPrimalObj_le_orderedMedian_of_subPrimalFeasible ha hlam0 hanti hxbin hxsum hσ
  · rw [← hobjOpt]
    refine le_csSup ⟨orderedMedian lam uBar, ?_⟩ ⟨σOpt, hpOpt, rfl⟩
    rintro _ ⟨σ, hσ, rfl⟩
    exact subPrimalObj_le_orderedMedian_of_subPrimalFeasible ha hlam0 hanti hxbin hxsum hσ

private lemma sum_filter_ge_split {n : ℕ} (q : Fin n) (hq : q.val + 1 < n) (f : Fin n → ℝ) :
    (∑ r' : Fin n with q ≤ r', f r') =
      f q + ∑ r' : Fin n with (⟨q.val + 1, hq⟩ : Fin n) ≤ r', f r' := by
  let q1 : Fin n := ⟨q.val + 1, hq⟩
  have hins : (Finset.univ.filter fun r' : Fin n ↦ q ≤ r') =
      insert q (Finset.univ.filter fun r' : Fin n ↦ q1 ≤ r') := by
    ext r'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.le_def, q1]
    omega
  have hnot : q ∉ (Finset.univ.filter fun r' : Fin n ↦ q1 ≤ r') := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def, q1]
    omega
  rw [hins, Finset.sum_insert hnot]

/-- Single-rank recurrence for `bendersGammaOpt`. -/
theorem bendersGammaOpt_step {n : ℕ} (lam uBar : Fin n → ℝ) (τ : Equiv.Perm (Fin n))
    (q : Fin n) (hq : q.val + 1 < n) :
    bendersGammaOpt lam uBar τ q - bendersGammaOpt lam uBar τ ⟨q.val + 1, hq⟩ =
      (lam q - lam ⟨q.val + 1, hq⟩) * uBar (τ q) := by
  rw [bendersGammaOpt_def, bendersGammaOpt_def, sum_filter_ge_split q hq]
  simp [hq]

/-- Single-rank recurrence for `bendersDeltaOpt`. -/
theorem bendersDeltaOpt_step {n : ℕ} (lam uBar : Fin n → ℝ) (τ : Equiv.Perm (Fin n))
    (q : Fin n) (hq : q.val + 1 < n) :
    bendersDeltaOpt lam uBar τ (τ q) - bendersDeltaOpt lam uBar τ (τ ⟨q.val + 1, hq⟩) =
      lam ⟨q.val + 1, hq⟩ * (uBar (τ q) - uBar (τ ⟨q.val + 1, hq⟩)) := by
  rw [bendersDeltaOpt_def, bendersDeltaOpt_def]
  simp only [Equiv.symm_apply_apply]
  rw [sum_filter_ge_split q hq]
  simp [hq]

/-- Nonnegativity of `bendersGammaOpt` under nonnegative antitone `lam` and nonnegative `uBar`. -/
theorem bendersGammaOpt_nonneg {n : ℕ} {lam uBar : Fin n → ℝ}
    (hlam0 : ∀ r, 0 ≤ lam r) (hanti : Antitone lam) (hu0 : ∀ j, 0 ≤ uBar j)
    (τ : Equiv.Perm (Fin n)) (r : Fin n) :
    0 ≤ bendersGammaOpt lam uBar τ r := by
  rw [bendersGammaOpt_def]
  refine Finset.sum_nonneg fun r' _ ↦ ?_
  split_ifs with h
  · exact mul_nonneg (sub_nonneg.mpr (hanti (Fin.mk_le_mk.mpr (Nat.le_succ _)))) (hu0 (τ r'))
  · exact mul_nonneg (hlam0 r') (hu0 (τ r'))

/-- Antitonicity of `bendersGammaOpt` in rank `r` under antitone `lam` and nonnegative `uBar`. -/
theorem bendersGammaOpt_antitone {n : ℕ} {lam uBar : Fin n → ℝ}
    (hanti : Antitone lam) (hu0 : ∀ j, 0 ≤ uBar j)
    (τ : Equiv.Perm (Fin n)) :
    Antitone (bendersGammaOpt lam uBar τ) := by
  intro r₁ r₂ hr
  have hdiff : ∀ d (a b : Fin n), b.val = a.val + d →
      bendersGammaOpt lam uBar τ b ≤ bendersGammaOpt lam uBar τ a := by
    intro d
    induction d with
    | zero => intro a b heq; obtain rfl := Fin.ext heq; exact le_rfl
    | succ d ih =>
      intro a b heq
      have ha_lt : a.val + 1 < n := by omega
      let a1 : Fin n := ⟨a.val + 1, ha_lt⟩
      have h1 : bendersGammaOpt lam uBar τ b ≤ bendersGammaOpt lam uBar τ a1 :=
        ih a1 b (by dsimp [a1]; omega)
      have hstep : 0 ≤ bendersGammaOpt lam uBar τ a - bendersGammaOpt lam uBar τ a1 := by
        rw [bendersGammaOpt_step lam uBar τ a ha_lt]
        exact mul_nonneg (sub_nonneg.mpr (hanti (Fin.mk_le_mk.mpr (Nat.le_succ _)))) (hu0 (τ a))
      linarith
  exact hdiff (r₂.val - r₁.val) r₁ r₂ (Nat.add_sub_cancel' (Fin.le_def.mp hr)).symm

/-- Nonnegativity of `bendersDeltaOpt` under nonnegative `lam` and antitone `uBar ∘ τ`. -/
theorem bendersDeltaOpt_nonneg {n : ℕ} {lam uBar : Fin n → ℝ}
    (hlam0 : ∀ r, 0 ≤ lam r) {τ : Equiv.Perm (Fin n)} (huAnti : Antitone (uBar ∘ τ))
    (j : Fin n) :
    0 ≤ bendersDeltaOpt lam uBar τ j := by
  rw [bendersDeltaOpt_def]
  refine Finset.sum_nonneg fun r' _ ↦ ?_
  split_ifs with h
  · exact mul_nonneg (hlam0 ⟨r'.val + 1, h⟩)
      (sub_nonneg.mpr (huAnti (Fin.mk_le_mk.mpr (Nat.le_succ _))))
  · exact le_rfl

/-- Diagonal telescoping identity `bendersGammaOpt lam uBar τ q + bendersDeltaOpt lam uBar τ
(τ q) = lam q * uBar (τ q)` for arbitrary `lam`, `uBar`, `τ`, and `q`. -/
theorem bendersGammaOpt_add_bendersDeltaOpt {n : ℕ} (lam uBar : Fin n → ℝ)
    (τ : Equiv.Perm (Fin n)) (q : Fin n) :
    bendersGammaOpt lam uBar τ q + bendersDeltaOpt lam uBar τ (τ q) = lam q * uBar (τ q) := by
  have hind : ∀ d (s : Fin n), s.val + 1 + d = n →
      bendersGammaOpt lam uBar τ s + bendersDeltaOpt lam uBar τ (τ s) = lam s * uBar (τ s) := by
    intro d
    induction d with
    | zero =>
      intro s hs
      have hnot : ¬ s.val + 1 < n := by omega
      have huniq : (Finset.univ.filter fun r' : Fin n ↦ s ≤ r') = {s} := by
        ext r'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff,
          Fin.le_def]
        omega
      rw [bendersGammaOpt_def, bendersDeltaOpt_def]
      simp only [Equiv.symm_apply_apply, huniq, Finset.sum_singleton, hnot, ↓reduceDIte, add_zero]
    | succ d ih =>
      intro s hs
      have hs1 : s.val + 1 < n := by omega
      let s1 : Fin n := ⟨s.val + 1, hs1⟩
      have hnext := ih s1 (by dsimp [s1]; omega)
      have hg := bendersGammaOpt_step lam uBar τ s hs1
      have hd := bendersDeltaOpt_step lam uBar τ s hs1
      linarith
  exact hind (n - (q.val + 1)) q (Nat.add_sub_cancel' q.isLt)

/-- Inequality `lam r * uBar j ≤ γ*_r + δ*_j` whenever `lam` and `uBar ∘ τ` are antitone. -/
theorem lam_mul_le_bendersGammaOpt_add_bendersDeltaOpt {n : ℕ} {lam uBar : Fin n → ℝ}
    (hanti : Antitone lam) {τ : Equiv.Perm (Fin n)} (huAnti : Antitone (uBar ∘ τ))
    (j r : Fin n) :
    lam r * uBar j ≤ bendersGammaOpt lam uBar τ r + bendersDeltaOpt lam uBar τ j := by
  let q : Fin n := τ.symm j
  let Φ : Fin n → ℝ := fun s ↦
    bendersGammaOpt lam uBar τ s + bendersDeltaOpt lam uBar τ j - lam s * uBar j
  have hΦq : Φ q = 0 := by
    dsimp [Φ, q]
    have hdiag := bendersGammaOpt_add_bendersDeltaOpt lam uBar τ q
    simp only [Equiv.apply_symm_apply, q] at hdiag
    linarith
  have hstep : ∀ (s : Fin n) (hs : s.val + 1 < n),
      Φ s - Φ ⟨s.val + 1, hs⟩ = (lam s - lam ⟨s.val + 1, hs⟩) * (uBar (τ s) - uBar j) := by
    intro s hs
    dsimp [Φ]
    have hg := bendersGammaOpt_step lam uBar τ s hs
    linarith
  have hΦ_nonneg : 0 ≤ Φ r := by
    rcases le_or_gt r q with hrq | hqr
    · have hdown : ∀ d (s : Fin n), s.val + d = q.val → 0 ≤ Φ s := by
        intro d
        induction d with
        | zero =>
          intro s heq
          obtain rfl := Fin.ext heq
          linarith [hΦq]
        | succ d ih =>
          intro s hs
          have hs1 : s.val + 1 < n := by omega
          let s1 : Fin n := ⟨s.val + 1, hs1⟩
          have hih := ih s1 (by dsimp [s1]; omega)
          have hsq : s ≤ q := Fin.le_def.mpr (by omega)
          have hlam_nn : 0 ≤ lam s - lam s1 :=
            sub_nonneg.mpr (hanti (Fin.mk_le_mk.mpr (Nat.le_succ _)))
          have hu_nn : 0 ≤ uBar (τ s) - uBar j := by
            have := huAnti hsq
            simpa [q] using sub_nonneg.mpr this
          have hst := hstep s hs1
          nlinarith
      exact hdown (q.val - r.val) r (Nat.add_sub_cancel' (Fin.le_def.mp hrq))
    · have hup : ∀ d (s : Fin n), q.val + d = s.val → 0 ≤ Φ s := by
        intro d
        induction d with
        | zero =>
          intro s heq
          obtain rfl := Fin.ext heq.symm
          linarith [hΦq]
        | succ d ih =>
          intro s hs
          have hspos : 0 < s.val := by omega
          let p : Fin n := ⟨s.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩
          have hp_lt : p.val + 1 < n := by dsimp [p]; omega
          have hp1_eq : (⟨p.val + 1, hp_lt⟩ : Fin n) = s := by
            apply Fin.ext; dsimp [p]; omega
          have hih := ih p (by dsimp [p]; omega)
          have hqp : q ≤ p := Fin.le_def.mpr (by change q.val ≤ s.val - 1; omega)
          have hlam_nn : 0 ≤ lam p - lam s :=
            sub_nonneg.mpr (hanti (Fin.le_def.mpr (Nat.sub_le s.val 1)))
          have hu_le : uBar (τ p) - uBar j ≤ 0 := by
            have := huAnti hqp
            simpa [q] using sub_nonpos.mpr this
          have hst := hstep p hp_lt
          rw [hp1_eq] at hst
          nlinarith
      exact hup (r.val - q.val) r (Nat.add_sub_cancel' (Fin.le_def.mp hqr.le))
  dsimp [Φ] at hΦ_nonneg
  linarith

private lemma bendersW_le_bendersRStar {n : ℕ} {lam uBar : Fin n → ℝ}
    (hanti : Antitone lam) {τ : Equiv.Perm (Fin n)} (huAnti : Antitone (uBar ∘ τ))
    (c : ℝ) (hn : 0 < n) (r : Fin n) :
    lam r * c - bendersGammaOpt lam uBar τ r ≤
      lam (bendersRStar uBar τ c hn) * c -
        bendersGammaOpt lam uBar τ (bendersRStar uBar τ c hn) := by
  let rStar := bendersRStar uBar τ c hn
  let last : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩
  let S : Finset (Fin n) := insert last (Finset.univ.filter fun q : Fin n ↦ uBar (τ q) < c)
  change _ ≤ lam rStar * c - bendersGammaOpt lam uBar τ rStar
  let W : Fin n → ℝ := fun s ↦ lam s * c - bendersGammaOpt lam uBar τ s
  have hstep : ∀ (s : Fin n) (hs : s.val + 1 < n),
      W ⟨s.val + 1, hs⟩ - W s = (lam s - lam ⟨s.val + 1, hs⟩) * (uBar (τ s) - c) := by
    intro s hs
    dsimp [W]
    have hg := bendersGammaOpt_step lam uBar τ s hs
    linarith
  have hmem_lt : ∀ s : Fin n, s < rStar → c ≤ uBar (τ s) := by
    intro s hs
    by_contra hlt
    push Not at hlt
    have hsin : s ∈ S := Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
    have hmin : rStar ≤ s := Finset.min'_le S s hsin
    exact absurd hmin (not_le_of_gt hs)
  have hlt_last : rStar < last → uBar (τ rStar) < c := by
    intro hlt
    have hmem : rStar ∈ S := Finset.min'_mem S (Finset.insert_nonempty _ _)
    rcases Finset.mem_insert.mp hmem with heq | hflt
    · exact absurd heq hlt.ne
    · exact (Finset.mem_filter.mp hflt).2
  change W r ≤ W rStar
  rcases le_or_gt r rStar with hle | hlt
  · have hup : ∀ d (s : Fin n), s.val + d = rStar.val → W s ≤ W rStar := by
      intro d
      induction d with
      | zero => intro s heq; obtain rfl := Fin.ext heq; exact le_rfl
      | succ d ih =>
        intro s hs
        have hs1 : s.val + 1 < n := by omega
        let s1 : Fin n := ⟨s.val + 1, hs1⟩
        have hih := ih s1 (by dsimp [s1]; omega)
        have hsr : s < rStar := Fin.lt_def.mpr (by omega)
        have hlam_nn : 0 ≤ lam s - lam s1 :=
          sub_nonneg.mpr (hanti (Fin.mk_le_mk.mpr (Nat.le_succ _)))
        have hu_nn : 0 ≤ uBar (τ s) - c := sub_nonneg.mpr (hmem_lt s hsr)
        have hst := hstep s hs1
        nlinarith
    exact hup (rStar.val - r.val) r (Nat.add_sub_cancel' (Fin.le_def.mp hle))
  · have hdown : ∀ d (s : Fin n), rStar.val + d = s.val → W s ≤ W rStar := by
      intro d
      induction d with
      | zero => intro s heq; obtain rfl := Fin.ext heq.symm; exact le_rfl
      | succ d ih =>
        intro s hs
        have hspos : 0 < s.val := by omega
        let p : Fin n := ⟨s.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.isLt⟩
        have hp_lt : p.val + 1 < n := by dsimp [p]; omega
        have hp1_eq : (⟨p.val + 1, hp_lt⟩ : Fin n) = s := by
          apply Fin.ext; dsimp [p]; omega
        have hih := ih p (by dsimp [p]; omega)
        have hrp : rStar ≤ p := Fin.le_def.mpr (by change rStar.val ≤ s.val - 1; omega)
        have hpl : p < last :=
          Fin.lt_def.mpr (by change s.val - 1 < n - 1; have := s.isLt; omega)
        have hrl : rStar < last := lt_of_le_of_lt hrp hpl
        have hu_lt : uBar (τ p) < c := lt_of_le_of_lt (huAnti hrp) (hlt_last hrl)
        have hlam_nn : 0 ≤ lam p - lam s :=
          sub_nonneg.mpr (hanti (Fin.le_def.mpr (Nat.sub_le s.val 1)))
        have hu_le : uBar (τ p) - c ≤ 0 := (sub_lt_zero.mpr hu_lt).le
        have hst := hstep p hp_lt
        rw [hp1_eq] at hst
        nlinarith
    exact hdown (r.val - rStar.val) r (Nat.add_sub_cancel' (Fin.le_def.mp hlt.le))

/-- `0 ≤ bendersEtaOpt` for `a ≥ 0` monotone, antitone `lam ≥ 0`, binary `x` (`∑ ≤ 1`), matching
`uBar`, and antitone `uBar ∘ τ`. -/
theorem bendersEtaOpt_nonneg {n : ℕ} {m : Fin n → ℕ} {lam uBar : Fin n → ℝ}
    {a x : ∀ j : Fin n, Fin (m j) → ℝ} (ha : ∀ j k, 0 ≤ a j k)
    (hamono : ∀ j, Monotone (a j)) (hlam0 : ∀ r, 0 ≤ lam r) (hanti : Antitone lam)
    (hxbin : ∀ j k, IsBinary (x j k)) (hxsum : ∀ j, ∑ k : Fin (m j), x j k ≤ 1)
    (huBar : ∀ j, uBar j = ∑ k : Fin (m j), a j k * x j k)
    {τ : Equiv.Perm (Fin n)} (huAnti : Antitone (uBar ∘ τ))
    (j : Fin n) (k : Fin (m j)) :
    0 ≤ bendersEtaOpt lam uBar τ a x j k := by
  rw [bendersEtaOpt_def]
  split_ifs with hk
  · exact le_rfl
  · have hu_le : uBar j ≤ a j k := by
      rcases binary_sum_le_one_cases (fun k' ↦ hxbin j k') (hxsum j) with
        hxz | ⟨k₀, h1, h0⟩
      · have : uBar j = 0 := by simp [huBar j, hxz]
        simpa [this] using ha j k
      · have hbar := barTypeIndex_eq_succ_of_unique_one h1 h0
        have hk₀k : k₀ ≤ k := Fin.mk_le_mk.mpr (by rw [hbar] at hk; omega)
        have hu_eq : uBar j = a j k₀ := by
          rw [huBar j, Finset.sum_eq_single k₀]
          · simp [h1]
          · intro k' _ hne; simp [h0 k' hne]
          · intro hmem; exact absurd (Finset.mem_univ k₀) hmem
        rw [hu_eq]
        exact hamono j hk₀k
    let q : Fin n := τ.symm j
    have hq_diag : bendersGammaOpt lam uBar τ q + bendersDeltaOpt lam uBar τ j =
        lam q * uBar j := by
      simpa [q] using bendersGammaOpt_add_bendersDeltaOpt lam uBar τ q
    have hW := bendersW_le_bendersRStar hanti huAnti (a j k) (Fin.pos j) q
    have hpos : 0 ≤ lam q * (a j k - uBar j) := mul_nonneg (hlam0 q) (sub_nonneg.mpr hu_le)
    linarith

/-- Closed-form dual feasibility under `a ≥ 0` monotone, antitone `lam ≥ 0`, binary `x`
(`∑ ≤ 1`), matching `uBar`, and antitone `uBar ∘ τ`. -/
theorem subDualFeasible_bendersDualOpt {n : ℕ} {m : Fin n → ℕ} {lam uBar : Fin n → ℝ}
    {a x : ∀ j : Fin n, Fin (m j) → ℝ} (ha : ∀ j k, 0 ≤ a j k)
    (hamono : ∀ j, Monotone (a j)) (hlam0 : ∀ r, 0 ≤ lam r) (hanti : Antitone lam)
    (hxbin : ∀ j k, IsBinary (x j k)) (hxsum : ∀ j, ∑ k : Fin (m j), x j k ≤ 1)
    (huBar : ∀ j, uBar j = ∑ k : Fin (m j), a j k * x j k)
    {τ : Equiv.Perm (Fin n)} (huAnti : Antitone (uBar ∘ τ)) :
    SubDualFeasible a lam (bendersGammaOpt lam uBar τ) (bendersDeltaOpt lam uBar τ)
      (bendersEtaOpt lam uBar τ a x) := by
  have hu0 : ∀ j, 0 ≤ uBar j := fun j ↦ by
    rw [huBar j]
    exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (ha j k) (hxbin j k).nonneg
  refine ⟨fun r ↦ bendersGammaOpt_nonneg hlam0 hanti hu0 τ r,
    fun j ↦ bendersDeltaOpt_nonneg hlam0 huAnti j,
    fun j k ↦ bendersEtaOpt_nonneg ha hamono hlam0 hanti hxbin hxsum huBar huAnti j k,
    fun j r k ↦ ?_⟩
  rw [bendersEtaOpt_def]
  split_ifs with hk
  · obtain ⟨k', hk', hx1'⟩ :=
      (succ_le_barTypeIndex_iff (fun k₀ ↦ hxbin j k₀) (hxsum j) k).mp hk
    have ha_le : a j k ≤ uBar j := by
      rcases binary_sum_le_one_cases (fun k₀ ↦ hxbin j k₀) (hxsum j) with
        hxz | ⟨k₀, h1, h0⟩
      · have hzero := hxz k'
        linarith
      · have heq : k' = k₀ := by
          by_contra hne
          have hzero := h0 k' hne
          linarith
        subst heq
        have hu_eq : uBar j = a j k' := by
          rw [huBar j, Finset.sum_eq_single k']
          · simp [h1]
          · intro k₀ _ hne; simp [h0 k₀ hne]
          · intro hmem; exact absurd (Finset.mem_univ k') hmem
        rw [hu_eq]
        exact hamono j hk'
    have hmul : lam r * a j k ≤ lam r * uBar j := mul_le_mul_of_nonneg_left ha_le (hlam0 r)
    have hgd := lam_mul_le_bendersGammaOpt_add_bendersDeltaOpt hanti huAnti j r
    linarith
  · have hW := bendersW_le_bendersRStar hanti huAnti (a j k) (Fin.pos j) r
    linarith

/-- Closed-form dual objective equals `∑ r, lam r * uBar (τ r)` for arbitrary `lam`, `uBar`,
`a`, `τ`, and binary `x` summing to `≤ 1` per site. -/
theorem subDualObj_bendersDualOpt {n : ℕ} {m : Fin n → ℕ} (lam uBar : Fin n → ℝ)
    {a x : ∀ j : Fin n, Fin (m j) → ℝ} (hxbin : ∀ j k, IsBinary (x j k))
    (hxsum : ∀ j, ∑ k : Fin (m j), x j k ≤ 1) (τ : Equiv.Perm (Fin n)) :
    subDualObj x (bendersGammaOpt lam uBar τ) (bendersDeltaOpt lam uBar τ)
        (bendersEtaOpt lam uBar τ a x) =
      ∑ r : Fin n, lam r * uBar (τ r) := by
  rw [subDualObj_apply]
  have heta0 : (∑ j : Fin n, ∑ k : Fin (m j),
      x j k * bendersEtaOpt lam uBar τ a x j k) = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ Finset.sum_eq_zero fun k _ ↦ ?_
    rcases hxbin j k with hx0 | hx1
    · simp [hx0]
    · have hle : k.val + 1 ≤ barTypeIndex (x j) :=
        (succ_le_barTypeIndex_iff (fun k₀ ↦ hxbin j k₀) (hxsum j) k).mpr ⟨k, le_rfl, hx1⟩
      simp [bendersEtaOpt_def, hle]
  rw [heta0, add_zero]
  have hdelta : ∑ j : Fin n, bendersDeltaOpt lam uBar τ j =
      ∑ r : Fin n, bendersDeltaOpt lam uBar τ (τ r) :=
    (Equiv.sum_comp τ (fun j ↦ bendersDeltaOpt lam uBar τ j)).symm
  rw [hdelta, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r _ ↦ bendersGammaOpt_add_bendersDeltaOpt lam uBar τ r

/-- Strong duality equality between `bendersPrimalOpt` and `(bendersGammaOpt, bendersDeltaOpt,
bendersEtaOpt)` for binary `x` summing to at most `1` per site and matching `uBar`. -/
theorem subPrimalObj_eq_subDualObj_bendersOpt {n : ℕ} {m : Fin n → ℕ} (lam uBar : Fin n → ℝ)
    {a x : ∀ j : Fin n, Fin (m j) → ℝ} (hxbin : ∀ j k, IsBinary (x j k))
    (hxsum : ∀ j, ∑ k : Fin (m j), x j k ≤ 1)
    (huBar : ∀ j, uBar j = ∑ k : Fin (m j), a j k * x j k) (τ : Equiv.Perm (Fin n)) :
    subPrimalObj lam a (bendersPrimalOpt m x τ) =
      subDualObj x (bendersGammaOpt lam uBar τ) (bendersDeltaOpt lam uBar τ)
        (bendersEtaOpt lam uBar τ a x) := by
  rw [subPrimalObj_bendersPrimalOpt lam uBar hxbin hxsum huBar τ,
    subDualObj_bendersDualOpt lam uBar hxbin hxsum τ]

/-- Primal `IsGreatest` optimality of `bendersPrimalOpt` under `a ≥ 0` monotone, antitone
`lam ≥ 0`, binary `x` (`∑ ≤ 1`), matching `uBar`, and antitone `uBar ∘ τ`. -/
theorem isGreatest_subPrimalObj_bendersPrimalOpt {n : ℕ} {m : Fin n → ℕ} {lam uBar : Fin n → ℝ}
    {a x : ∀ j : Fin n, Fin (m j) → ℝ} (ha : ∀ j k, 0 ≤ a j k)
    (hamono : ∀ j, Monotone (a j)) (hlam0 : ∀ r, 0 ≤ lam r) (hanti : Antitone lam)
    (hxbin : ∀ j k, IsBinary (x j k)) (hxsum : ∀ j, ∑ k : Fin (m j), x j k ≤ 1)
    (huBar : ∀ j, uBar j = ∑ k : Fin (m j), a j k * x j k)
    {τ : Equiv.Perm (Fin n)} (huAnti : Antitone (uBar ∘ τ)) :
    IsGreatest (subPrimalObj lam a '' {σ | SubPrimalFeasible m x σ})
      (subPrimalObj lam a (bendersPrimalOpt m x τ)) :=
  (sub_optimality_of_eq
    (subPrimalFeasible_bendersPrimalOpt hxbin hxsum τ)
    (subDualFeasible_bendersDualOpt ha hamono hlam0 hanti hxbin hxsum huBar huAnti)
    (subPrimalObj_eq_subDualObj_bendersOpt lam uBar hxbin hxsum huBar τ)).1

/-- Dual `IsLeast` optimality of `(γ*, δ*, η*)` under `a ≥ 0` monotone, antitone `lam ≥ 0`,
binary `x` (`∑ ≤ 1`), matching `uBar`, and antitone `uBar ∘ τ`. -/
theorem isLeast_subDualObj_bendersDualOpt {n : ℕ} {m : Fin n → ℕ} {lam uBar : Fin n → ℝ}
    {a x : ∀ j : Fin n, Fin (m j) → ℝ} (ha : ∀ j k, 0 ≤ a j k)
    (hamono : ∀ j, Monotone (a j)) (hlam0 : ∀ r, 0 ≤ lam r) (hanti : Antitone lam)
    (hxbin : ∀ j k, IsBinary (x j k)) (hxsum : ∀ j, ∑ k : Fin (m j), x j k ≤ 1)
    (huBar : ∀ j, uBar j = ∑ k : Fin (m j), a j k * x j k)
    {τ : Equiv.Perm (Fin n)} (huAnti : Antitone (uBar ∘ τ)) :
    IsLeast ((fun p : (Fin n → ℝ) × (Fin n → ℝ) × (∀ j, Fin (m j) → ℝ) ↦
        subDualObj x p.1 p.2.1 p.2.2) '' {p | SubDualFeasible a lam p.1 p.2.1 p.2.2})
      (subDualObj x (bendersGammaOpt lam uBar τ) (bendersDeltaOpt lam uBar τ)
        (bendersEtaOpt lam uBar τ a x)) :=
  (sub_optimality_of_eq
    (subPrimalFeasible_bendersPrimalOpt hxbin hxsum τ)
    (subDualFeasible_bendersDualOpt ha hamono hlam0 hanti hxbin hxsum huBar huAnti)
    (subPrimalObj_eq_subDualObj_bendersOpt lam uBar hxbin hxsum huBar τ)).2

end AlgorithmsAndTheorem10

end Papers.arxiv_2305_15169
