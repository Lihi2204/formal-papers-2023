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
public import Mathlib.Analysis.Convex.Hull

import PaperLib.Optimization.IntegerProgramming.BilinearDiscretization.BinaryExpansion
import Mathlib.Analysis.Convex.Segment
import Mathlib.Data.Nat.Cast.Order.Field
import Mathlib.Order.Filter.Tendsto
import Mathlib.Topology.Algebra.Module.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Basic

/-!
# MILP Linearization and Perspective Transformation for OCMCLP

Mixed-integer linear programming (MILP) reformulation `\eqref{SL}` of the single-level MINLP
`\eqref{SingleLevelNoLineal}`, together with the perspective convex hull and McCormick
linearization theory of Appendix A and Proposition 2.

## Main declarations

- **Perspective hull and McCormick exactness (Appendix A)**:
  `Papers.arxiv_2305_15169.perspW`, `Papers.arxiv_2305_15169.perspW0`,
  `Papers.arxiv_2305_15169.perspW1`, `Papers.arxiv_2305_15169.perspWMinus`,
  `Papers.arxiv_2305_15169.perspWBar`,
  `Papers.arxiv_2305_15169.perspW0_union_perspW1_subset_perspW`,
  `Papers.arxiv_2305_15169.perspWBar_eq_perspW0_union_perspWMinus`,
  `Papers.arxiv_2305_15169.convexHull_perspW0_union_perspW1_eq_perspWBar`,
  `Papers.arxiv_2305_15169.convexHull_perspW0_union_perspW1_eq_perspW0_union_closure_perspWMinus`,
  `Papers.arxiv_2305_15169.closure_perspWMinus_eq_convexHull_iff`,
  `Papers.arxiv_2305_15169.mccormick_binary_eq_iff`,
  `Papers.arxiv_2305_15169.mccormick_upper_binary_iff`.
- **MILP model `\eqref{SL}` and Proposition 2**:
  `Papers.arxiv_2305_15169.MilpPlan`, `Papers.arxiv_2305_15169.MilpPlan.toLocationPlan`,
  `Papers.arxiv_2305_15169.IsMilpFeasible`, `Papers.arxiv_2305_15169.IsMilpOptimal`,
  `Papers.arxiv_2305_15169.IsBilevelFeasible.exists_isMilpFeasible`,
  `Papers.arxiv_2305_15169.IsMilpFeasible.exists_isSingleLevelFeasible`,
  `Papers.arxiv_2305_15169.sSup_isMilpFeasible_eq_sSup_isSingleLevelFeasible`,
  `Papers.arxiv_2305_15169.isMilpOptimal_iff_isSingleLevelOptimal_location`,
  `Papers.arxiv_2305_15169.isMilpOptimal_iff_isBilevelOptimal_location`.

## Source correspondence

Section 4 and Appendix A of
`04_arxiv.tex` (`arXiv:2305.15169`):
- Appendix A perspective & McCormick proofs: `Papers.arxiv_2305_15169.perspW`,
  `Papers.arxiv_2305_15169.perspW0`, `Papers.arxiv_2305_15169.perspW1`,
  `Papers.arxiv_2305_15169.perspWMinus`, `Papers.arxiv_2305_15169.perspWBar`,
  `Papers.arxiv_2305_15169.closure_perspWMinus_eq_convexHull_iff`,
  `Papers.arxiv_2305_15169.mccormick_binary_eq_iff`.
- Proposition 2 (`\label{prop_linearizacion}`, `\eqref{SL}`):
  `Papers.arxiv_2305_15169.MilpPlan`, `Papers.arxiv_2305_15169.IsMilpFeasible`,
  `Papers.arxiv_2305_15169.isMilpOptimal_iff_isSingleLevelOptimal_location`.

## Formalization notes

Appendix A asserts unconditionally that `conv(W^0 ∪ W^1) = closure(W^-)`. When
`W^1(i, t, s) = ∅` (which happens whenever `Φ_{λ_i}(u_i^{ts}) < T_i^{ts}`), we have
`W^-(i, t, s) = ∅` so `closure(W^-) = ∅`, whereas `(0, 0) ∈ W^0 ⊆ conv(W^0 ∪ W^1)`. The
exact unconditional identity is `conv(W^0 ∪ W^1) = perspWBar = W^0 ∪ closure(W^-)`
(`Papers.arxiv_2305_15169.convexHull_perspW0_union_perspW1_eq_perspW0_union_closure_perspWMinus`),
and `closure(W^-) = conv(W^0 ∪ W^1)` holds if and only if `(perspW1 lam u T).Nonempty`
(`Papers.arxiv_2305_15169.closure_perspWMinus_eq_convexHull_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2305_15169

open Optimization

/-! ### 1. Perspective convex hull and McCormick linearizations (Appendix A) -/

section AppendixAPerspective

/-- Nonlinear feasible set `W(i, t, s)` in `(σ, z)` space before perspective transformation. -/
def perspW {n : ℕ} (lam u : Fin n → ℝ) (T : ℝ) : Set ((Fin n → Fin n → ℝ) × ℝ) :=
  {p | (T - assignmentWeightedSum lam u p.1) * p.2 ≤ 0 ∧
    (∀ r : Fin n, ∑ j : Fin n, p.1 j r ≤ 1) ∧
    (∀ j : Fin n, ∑ r : Fin n, p.1 j r ≤ 1) ∧
    (∀ j r : Fin n, 0 ≤ p.1 j r) ∧
    p.2 ∈ Set.Icc (0 : ℝ) 1}

/-- Zero-indicator singleton `W^0 = {(0, 0)}` in `(σ, z)` space. -/
def perspW0 (n : ℕ) : Set ((Fin n → Fin n → ℝ) × ℝ) :=
  {p | (∀ j r : Fin n, p.1 j r = 0) ∧ p.2 = 0}

/-- Active-indicator polytope `W^1` where `z = 1` and `T ≤ ∑ λ u σ`. -/
def perspW1 {n : ℕ} (lam u : Fin n → ℝ) (T : ℝ) : Set ((Fin n → Fin n → ℝ) × ℝ) :=
  {p | T ≤ assignmentWeightedSum lam u p.1 ∧
    (∀ r : Fin n, ∑ j : Fin n, p.1 j r ≤ 1) ∧
    (∀ j : Fin n, ∑ r : Fin n, p.1 j r ≤ 1) ∧
    (∀ j r : Fin n, 0 ≤ p.1 j r) ∧
    p.2 = 1}

/-- Strict-interior perspective set `W^-` with `0 < z ≤ 1`. -/
def perspWMinus {n : ℕ} (lam u : Fin n → ℝ) (T : ℝ) : Set ((Fin n → Fin n → ℝ) × ℝ) :=
  {p | T * p.2 ≤ assignmentWeightedSum lam u p.1 ∧
    (∀ r : Fin n, ∑ j : Fin n, p.1 j r ≤ p.2) ∧
    (∀ j : Fin n, ∑ r : Fin n, p.1 j r ≤ p.2) ∧
    (∀ j r : Fin n, 0 ≤ p.1 j r) ∧
    0 < p.2 ∧ p.2 ≤ 1}

/-- Closed perspective relaxation `perspWBar` allowing `0 ≤ z ≤ 1`. -/
def perspWBar {n : ℕ} (lam u : Fin n → ℝ) (T : ℝ) : Set ((Fin n → Fin n → ℝ) × ℝ) :=
  {p | T * p.2 ≤ assignmentWeightedSum lam u p.1 ∧
    (∀ r : Fin n, ∑ j : Fin n, p.1 j r ≤ p.2) ∧
    (∀ j : Fin n, ∑ r : Fin n, p.1 j r ≤ p.2) ∧
    (∀ j r : Fin n, 0 ≤ p.1 j r) ∧
    0 ≤ p.2 ∧ p.2 ≤ 1}

@[simp, grind =]
theorem mem_perspW_iff {n : ℕ} {lam u : Fin n → ℝ} {T : ℝ}
    {p : (Fin n → Fin n → ℝ) × ℝ} :
    p ∈ perspW lam u T ↔
      (T - assignmentWeightedSum lam u p.1) * p.2 ≤ 0 ∧
      (∀ r : Fin n, ∑ j : Fin n, p.1 j r ≤ 1) ∧
      (∀ j : Fin n, ∑ r : Fin n, p.1 j r ≤ 1) ∧
      (∀ j r : Fin n, 0 ≤ p.1 j r) ∧
      p.2 ∈ Set.Icc (0 : ℝ) 1 := Iff.rfl

@[simp, grind =]
theorem mem_perspW0_iff {n : ℕ} {p : (Fin n → Fin n → ℝ) × ℝ} :
    p ∈ perspW0 n ↔ (∀ j r : Fin n, p.1 j r = 0) ∧ p.2 = 0 := Iff.rfl

@[simp, grind =]
theorem mem_perspW1_iff {n : ℕ} {lam u : Fin n → ℝ} {T : ℝ}
    {p : (Fin n → Fin n → ℝ) × ℝ} :
    p ∈ perspW1 lam u T ↔
      T ≤ assignmentWeightedSum lam u p.1 ∧
      (∀ r : Fin n, ∑ j : Fin n, p.1 j r ≤ 1) ∧
      (∀ j : Fin n, ∑ r : Fin n, p.1 j r ≤ 1) ∧
      (∀ j r : Fin n, 0 ≤ p.1 j r) ∧
      p.2 = 1 := Iff.rfl

@[simp, grind =]
theorem mem_perspWMinus_iff {n : ℕ} {lam u : Fin n → ℝ} {T : ℝ}
    {p : (Fin n → Fin n → ℝ) × ℝ} :
    p ∈ perspWMinus lam u T ↔
      T * p.2 ≤ assignmentWeightedSum lam u p.1 ∧
      (∀ r : Fin n, ∑ j : Fin n, p.1 j r ≤ p.2) ∧
      (∀ j : Fin n, ∑ r : Fin n, p.1 j r ≤ p.2) ∧
      (∀ j r : Fin n, 0 ≤ p.1 j r) ∧
      0 < p.2 ∧ p.2 ≤ 1 := Iff.rfl

@[simp, grind =]
theorem mem_perspWBar_iff {n : ℕ} {lam u : Fin n → ℝ} {T : ℝ}
    {p : (Fin n → Fin n → ℝ) × ℝ} :
    p ∈ perspWBar lam u T ↔
      T * p.2 ≤ assignmentWeightedSum lam u p.1 ∧
      (∀ r : Fin n, ∑ j : Fin n, p.1 j r ≤ p.2) ∧
      (∀ j : Fin n, ∑ r : Fin n, p.1 j r ≤ p.2) ∧
      (∀ j r : Fin n, 0 ≤ p.1 j r) ∧
      0 ≤ p.2 ∧ p.2 ≤ 1 := Iff.rfl

/-- Linearity of `assignmentWeightedSum lam u` in the assignment matrix `σ`. -/
theorem assignmentWeightedSum_add {n : ℕ} (lam u : Fin n → ℝ) (σ₁ σ₂ : Fin n → Fin n → ℝ) :
    assignmentWeightedSum lam u (σ₁ + σ₂) =
      assignmentWeightedSum lam u σ₁ + assignmentWeightedSum lam u σ₂ := by
  simp only [assignmentWeightedSum_apply, Pi.add_apply, mul_add, Finset.sum_add_distrib]

/-- Scalar homogeneity of `assignmentWeightedSum lam u` in the assignment matrix `σ`. -/
theorem assignmentWeightedSum_smul {n : ℕ} (lam u : Fin n → ℝ) (c : ℝ) (σ : Fin n → Fin n → ℝ) :
    assignmentWeightedSum lam u (c • σ) = c * assignmentWeightedSum lam u σ := by
  simp only [assignmentWeightedSum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ by ring

/-- Both `perspW0 n` and `perspW1 lam u T` lie in `perspW lam u T`. -/
theorem perspW0_union_perspW1_subset_perspW {n : ℕ} (lam u : Fin n → ℝ) (T : ℝ) :
    perspW0 n ∪ perspW1 lam u T ⊆ perspW lam u T := by
  rintro ⟨σ, z⟩ (h0 | h1)
  · rw [mem_perspW0_iff] at h0
    dsimp only at h0
    rw [mem_perspW_iff]
    dsimp only
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · simp [h0.2]
    · intro r; simp [h0.1]
    · intro j; simp [h0.1]
    · intro j r; simp [h0.1 j r]
    · rw [h0.2]; exact ⟨le_rfl, zero_le_one⟩
  · rw [mem_perspW1_iff] at h1
    dsimp only at h1
    rw [mem_perspW_iff]
    dsimp only
    refine ⟨?_, h1.2.1, h1.2.2.1, h1.2.2.2.1, ?_⟩
    · rw [h1.2.2.2.2, mul_one]; linarith [h1.1]
    · rw [h1.2.2.2.2]; exact ⟨zero_le_one, le_rfl⟩

/-- Every element of `perspWBar lam u T` is either `(0, 0) ∈ perspW0 n` or lies in
`perspWMinus lam u T`. -/
theorem perspWBar_eq_perspW0_union_perspWMinus {n : ℕ} (lam u : Fin n → ℝ) (T : ℝ) :
    perspWBar lam u T = perspW0 n ∪ perspWMinus lam u T := by
  ext ⟨σ, z⟩
  constructor
  · intro hp
    rw [mem_perspWBar_iff] at hp
    dsimp only at hp
    rcases hp with ⟨hT, hcol, hrow, hnn, hz0, hz1⟩
    rcases eq_or_lt_of_le hz0 with hzeq | hzpos
    · left
      rw [mem_perspW0_iff]
      dsimp only
      refine ⟨fun j r ↦ ?_, hzeq.symm⟩
      have hsum : ∑ r' : Fin n, σ j r' = 0 :=
        le_antisymm (by simpa [← hzeq] using hrow j) (Finset.sum_nonneg fun r' _ ↦ hnn j r')
      exact (Finset.sum_eq_zero_iff_of_nonneg fun r' _ ↦ hnn j r').mp hsum r (Finset.mem_univ r)
    · right
      exact ⟨hT, hcol, hrow, hnn, hzpos, hz1⟩
  · rintro (h0 | hm)
    · rw [mem_perspW0_iff] at h0
      dsimp only at h0
      rw [mem_perspWBar_iff]
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [assignmentWeightedSum_apply, h0.1, h0.2]
      · intro r; simp [h0.1, h0.2]
      · intro j; simp [h0.1, h0.2]
      · intro j r; simp [h0.1 j r]
      · simp [h0.2]
      · simp [h0.2]
    · exact ⟨hm.1, hm.2.1, hm.2.2.1, hm.2.2.2.1, hm.2.2.2.2.1.le, hm.2.2.2.2.2⟩

/-- Convexity of the active-indicator polytope `perspW1 lam u T`. -/
theorem convex_perspW1 {n : ℕ} (lam u : Fin n → ℝ) (T : ℝ) :
    Convex ℝ (perspW1 lam u T) := by
  rintro ⟨σ₁, z₁⟩ h1 ⟨σ₂, z₂⟩ h2 a b ha hb hab
  rw [mem_perspW1_iff] at h1 h2 ⊢
  dsimp only at h1 h2 ⊢
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, assignmentWeightedSum_add,
    assignmentWeightedSum_smul, Pi.add_apply, Pi.smul_apply]
  refine ⟨?_, fun r ↦ ?_, fun j ↦ ?_, fun j r ↦ ?_, by nlinarith [h1.2.2.2.2, h2.2.2.2.2]⟩
  · calc T = a * T + b * T := by rw [← add_mul, hab, one_mul]
      _ ≤ a * assignmentWeightedSum lam u σ₁ + b * assignmentWeightedSum lam u σ₂ :=
        add_le_add (mul_le_mul_of_nonneg_left h1.1 ha) (mul_le_mul_of_nonneg_left h2.1 hb)
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    calc a * ∑ j : Fin n, σ₁ j r + b * ∑ j : Fin n, σ₂ j r
        ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (h1.2.1 r) ha)
          (mul_le_mul_of_nonneg_left (h2.2.1 r) hb)
      _ = 1 := by linarith
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    calc a * ∑ r : Fin n, σ₁ j r + b * ∑ r : Fin n, σ₂ j r
        ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left (h1.2.2.1 j) ha)
          (mul_le_mul_of_nonneg_left (h2.2.2.1 j) hb)
      _ = 1 := by linarith
  · exact add_nonneg (mul_nonneg ha (h1.2.2.2.1 j r)) (mul_nonneg hb (h2.2.2.2.1 j r))

/-- Convexity of the closed perspective relaxation `perspWBar lam u T`. -/
theorem convex_perspWBar {n : ℕ} (lam u : Fin n → ℝ) (T : ℝ) :
    Convex ℝ (perspWBar lam u T) := by
  rintro ⟨σ₁, z₁⟩ h1 ⟨σ₂, z₂⟩ h2 a b ha hb hab
  rw [mem_perspWBar_iff] at h1 h2 ⊢
  dsimp only at h1 h2 ⊢
  simp only [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, assignmentWeightedSum_add,
    assignmentWeightedSum_smul, Pi.add_apply, Pi.smul_apply]
  refine ⟨?_, fun r ↦ ?_, fun j ↦ ?_, fun j r ↦ ?_,
    add_nonneg (mul_nonneg ha h1.2.2.2.2.1) (mul_nonneg hb h2.2.2.2.2.1), ?_⟩
  · calc T * (a * z₁ + b * z₂) = a * (T * z₁) + b * (T * z₂) := by ring
      _ ≤ a * assignmentWeightedSum lam u σ₁ + b * assignmentWeightedSum lam u σ₂ :=
        add_le_add (mul_le_mul_of_nonneg_left h1.1 ha) (mul_le_mul_of_nonneg_left h2.1 hb)
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (h1.2.1 r) ha)
      (mul_le_mul_of_nonneg_left (h2.2.1 r) hb)
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (h1.2.2.1 j) ha)
      (mul_le_mul_of_nonneg_left (h2.2.2.1 j) hb)
  · exact add_nonneg (mul_nonneg ha (h1.2.2.2.1 j r)) (mul_nonneg hb (h2.2.2.2.1 j r))
  · calc a * z₁ + b * z₂ ≤ a * 1 + b * 1 :=
        add_le_add (mul_le_mul_of_nonneg_left h1.2.2.2.2.2 ha)
          (mul_le_mul_of_nonneg_left h2.2.2.2.2.2 hb)
      _ = 1 := by linarith

/-- Closedness of the perspective relaxation `perspWBar lam u T`. -/
theorem isClosed_perspWBar {n : ℕ} (lam u : Fin n → ℝ) (T : ℝ) :
    IsClosed (perspWBar lam u T) := by
  have hobj : Continuous fun p : (Fin n → Fin n → ℝ) × ℝ ↦
      assignmentWeightedSum lam u p.1 := by
    simp only [assignmentWeightedSum_apply]
    refine continuous_finsetSum _ fun j _ ↦ continuous_finsetSum _ fun r _ ↦ ?_
    exact continuous_const.mul
      ((continuous_apply r).comp ((continuous_apply j).comp continuous_fst))
  have hc1 : IsClosed {p : (Fin n → Fin n → ℝ) × ℝ |
      T * p.2 ≤ assignmentWeightedSum lam u p.1} :=
    isClosed_le (continuous_const.mul continuous_snd) hobj
  have hc2 : IsClosed {p : (Fin n → Fin n → ℝ) × ℝ |
      ∀ r : Fin n, ∑ j : Fin n, p.1 j r ≤ p.2} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun r ↦ isClosed_le
      (continuous_finsetSum Finset.univ fun j _ ↦
        (continuous_apply r).comp ((continuous_apply j).comp continuous_fst))
      continuous_snd
  have hc3 : IsClosed {p : (Fin n → Fin n → ℝ) × ℝ |
      ∀ j : Fin n, ∑ r : Fin n, p.1 j r ≤ p.2} := by
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_le
      (continuous_finsetSum Finset.univ fun r _ ↦
        (continuous_apply r).comp ((continuous_apply j).comp continuous_fst))
      continuous_snd
  have hc4 : IsClosed {p : (Fin n → Fin n → ℝ) × ℝ | ∀ j r : Fin n, 0 ≤ p.1 j r} := by
    simp only [Set.ofPred_forall]
    exact isClosed_iInter fun j ↦ isClosed_iInter fun r ↦
      isClosed_le continuous_const
        ((continuous_apply r).comp ((continuous_apply j).comp continuous_fst))
  have hc5 : IsClosed {p : (Fin n → Fin n → ℝ) × ℝ | 0 ≤ p.2} :=
    isClosed_le continuous_const continuous_snd
  have hc6 : IsClosed {p : (Fin n → Fin n → ℝ) × ℝ | p.2 ≤ 1} :=
    isClosed_le continuous_snd continuous_const
  simpa only [perspWBar, Set.ofPred_and] using
    hc1.inter (hc2.inter (hc3.inter (hc4.inter (hc5.inter hc6))))

private lemma inv_smul_mem_perspW1_of_mem_perspWMinus {n : ℕ} {lam u : Fin n → ℝ} {T : ℝ}
    {σ : Fin n → Fin n → ℝ} {z : ℝ} (hm : (σ, z) ∈ perspWMinus lam u T) :
    (z⁻¹ • σ, 1) ∈ perspW1 lam u T := by
  rw [mem_perspWMinus_iff] at hm
  dsimp only at hm
  rcases hm with ⟨hT, hcol, hrow, hnn, hzpos, _⟩
  rw [mem_perspW1_iff]
  dsimp only
  refine ⟨?_, fun r ↦ ?_, fun j ↦ ?_, fun j r ↦ ?_, rfl⟩
  · rw [assignmentWeightedSum_smul, le_inv_mul_iff₀ hzpos]
    simpa [mul_comm] using hT
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact (inv_mul_le_one₀ hzpos).mpr (hcol r)
  · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    exact (inv_mul_le_one₀ hzpos).mpr (hrow j)
  · exact mul_nonneg (inv_nonneg.mpr hzpos.le) (hnn j r)

/-- If `perspW1 lam u T = ∅`, then `perspWMinus lam u T = ∅`. -/
theorem perspWMinus_empty_of_perspW1_empty {n : ℕ} {lam u : Fin n → ℝ} {T : ℝ}
    (he : perspW1 lam u T = ∅) :
    perspWMinus lam u T = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem] at he ⊢
  intro ⟨σ, z⟩ hm
  exact he (z⁻¹ • σ, 1) (inv_smul_mem_perspW1_of_mem_perspWMinus hm)

/-- Exact convex hull identity for the binary-indicator disjunctive union:
`convexHull ℝ (perspW0 n ∪ perspW1 lam u T) = perspWBar lam u T` unconditionally. -/
theorem convexHull_perspW0_union_perspW1_eq_perspWBar {n : ℕ} (lam u : Fin n → ℝ) (T : ℝ) :
    convexHull ℝ (perspW0 n ∪ perspW1 lam u T) = perspWBar lam u T := by
  refine le_antisymm ?_ ?_
  · refine convexHull_min ?_ (convex_perspWBar lam u T)
    rintro ⟨σ, z⟩ (h0 | h1)
    · rw [mem_perspW0_iff] at h0
      dsimp only at h0
      rw [mem_perspWBar_iff]
      dsimp only
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
      · simp [assignmentWeightedSum_apply, h0.1, h0.2]
      · intro r; simp [h0.1, h0.2]
      · intro j; simp [h0.1, h0.2]
      · intro j r; simp [h0.1 j r]
      · simp [h0.2]
      · simp [h0.2]
    · rw [mem_perspW1_iff] at h1
      dsimp only at h1
      rw [mem_perspWBar_iff]
      dsimp only
      rw [h1.2.2.2.2, mul_one]
      exact ⟨h1.1, h1.2.1, h1.2.2.1, h1.2.2.2.1, zero_le_one, le_rfl⟩
  · intro ⟨σ, z⟩ hmem
    rw [perspWBar_eq_perspW0_union_perspWMinus] at hmem
    rcases hmem with h0 | hm
    · exact subset_convexHull ℝ _ (Or.inl h0)
    · have h1 : (z⁻¹ • σ, (1 : ℝ)) ∈ perspW1 lam u T := inv_smul_mem_perspW1_of_mem_perspWMinus hm
      rw [mem_perspWMinus_iff] at hm
      dsimp only at hm
      rcases hm with ⟨_, _, _, _, hzpos, hz1⟩
      have h0 : ((0 : Fin n → Fin n → ℝ), (0 : ℝ)) ∈ perspW0 n := ⟨fun _ _ ↦ rfl, rfl⟩
      have hseg : ((σ, z) : (Fin n → Fin n → ℝ) × ℝ) ∈
          segment ℝ ((0 : Fin n → Fin n → ℝ), (0 : ℝ)) (z⁻¹ • σ, 1) := by
        refine ⟨1 - z, z, sub_nonneg.mpr hz1, hzpos.le, sub_add_cancel 1 z, ?_⟩
        ext <;> simp [smul_smul, mul_inv_cancel₀ hzpos.ne']
      exact segment_subset_convexHull (Or.inl h0) (Or.inr h1) hseg

/-- Exact unconditional topological characterization of the perspective convex hull:
`convexHull ℝ (perspW0 n ∪ perspW1 lam u T) = perspW0 n ∪ closure (perspWMinus lam u T)`. -/
theorem convexHull_perspW0_union_perspW1_eq_perspW0_union_closure_perspWMinus
    {n : ℕ} (lam u : Fin n → ℝ) (T : ℝ) :
    convexHull ℝ (perspW0 n ∪ perspW1 lam u T) = perspW0 n ∪ closure (perspWMinus lam u T) := by
  rw [convexHull_perspW0_union_perspW1_eq_perspWBar]
  refine le_antisymm ?_ ?_
  · rw [perspWBar_eq_perspW0_union_perspWMinus]
    exact Set.union_subset_union_right _ subset_closure
  · refine Set.union_subset ?_ ?_
    · rw [perspWBar_eq_perspW0_union_perspWMinus]; exact Set.subset_union_left
    · refine (isClosed_perspWBar lam u T).closure_subset_iff.mpr ?_
      rw [perspWBar_eq_perspW0_union_perspWMinus]; exact Set.subset_union_right

/-- Criterion for `closure (perspWMinus lam u T) = convexHull ℝ (perspW0 n ∪ perspW1 lam u T)`:
the closure of `W^-` equals the convex hull iff `W^1` is nonempty. -/
theorem closure_perspWMinus_eq_convexHull_iff {n : ℕ} (lam u : Fin n → ℝ) (T : ℝ) :
    closure (perspWMinus lam u T) = convexHull ℝ (perspW0 n ∪ perspW1 lam u T) ↔
      (perspW1 lam u T).Nonempty := by
  constructor
  · intro heq
    by_contra hne
    have he1 : perspW1 lam u T = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    have hem : perspWMinus lam u T = ∅ := perspWMinus_empty_of_perspW1_empty he1
    have h0mem : ((0 : Fin n → Fin n → ℝ), (0 : ℝ)) ∈
        convexHull ℝ (perspW0 n ∪ perspW1 lam u T) :=
      subset_convexHull ℝ _ (Or.inl ⟨fun _ _ ↦ rfl, rfl⟩)
    rw [← heq, hem, closure_empty] at h0mem
    exact h0mem
  · rintro ⟨⟨σ₁, z₁⟩, h1⟩
    rw [mem_perspW1_iff] at h1
    dsimp only at h1
    rw [convexHull_perspW0_union_perspW1_eq_perspW0_union_closure_perspWMinus]
    refine le_antisymm Set.subset_union_right (Set.union_subset ?_ le_rfl)
    intro ⟨σ, z⟩ ⟨hσ0, hz0⟩
    dsimp only at hσ0 hz0
    have hpt : (σ, z) = (0, 0) := by
      ext j r <;> [exact hσ0 j r; exact hz0]
    rw [hpt]
    let seq : ℕ → (Fin n → Fin n → ℝ) × ℝ :=
      fun k ↦ (((k : ℝ) + 1)⁻¹ • σ₁, ((k : ℝ) + 1)⁻¹)
    have hmem : ∀ k : ℕ, seq k ∈ perspWMinus lam u T := fun k ↦ by
      have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
      have hk1 : ((k : ℝ) + 1)⁻¹ ≤ 1 := by
        rw [inv_le_one₀ hpos]
        exact le_add_of_nonneg_left (Nat.cast_nonneg k)
      rw [mem_perspWMinus_iff]
      dsimp only [seq]
      refine ⟨?_, fun r ↦ ?_, fun j ↦ ?_, fun j r ↦ ?_, inv_pos.mpr hpos, hk1⟩
      · rw [assignmentWeightedSum_smul, mul_comm T]
        exact mul_le_mul_of_nonneg_left h1.1 (inv_nonneg.mpr hpos.le)
      · calc ∑ j : Fin n, (((k : ℝ) + 1)⁻¹ • σ₁) j r
            = ((k : ℝ) + 1)⁻¹ * ∑ j : Fin n, σ₁ j r := (Finset.mul_sum _ _ _).symm
          _ ≤ ((k : ℝ) + 1)⁻¹ * 1 := mul_le_mul_of_nonneg_left (h1.2.1 r) (inv_nonneg.mpr hpos.le)
          _ = ((k : ℝ) + 1)⁻¹ := mul_one _
      · calc ∑ r : Fin n, (((k : ℝ) + 1)⁻¹ • σ₁) j r
            = ((k : ℝ) + 1)⁻¹ * ∑ r : Fin n, σ₁ j r := (Finset.mul_sum _ _ _).symm
          _ ≤ ((k : ℝ) + 1)⁻¹ * 1 := mul_le_mul_of_nonneg_left (h1.2.2.1 j) (inv_nonneg.mpr hpos.le)
          _ = ((k : ℝ) + 1)⁻¹ := mul_one _
      · exact mul_nonneg (inv_nonneg.mpr hpos.le) (h1.2.2.2.1 j r)
    have htend : Filter.Tendsto seq Filter.atTop (nhds (0, 0)) := by
      have hinv : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp
          (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
      have hfst : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹ • σ₁) Filter.atTop (nhds 0) := by
        simpa using hinv.smul_const σ₁
      exact hfst.prodMk_nhds hinv
    exact mem_closure_of_tendsto htend (Filter.Eventually.of_forall hmem)

/-- Standard four-inequality McCormick linearization of `w = u * σ` for `u ∈ [0, M]` and binary
`σ ∈ {0, 1}`. -/
theorem mccormick_binary_eq_iff {u M σ w : ℝ} (hu0 : 0 ≤ u) (huM : u ≤ M) (hσ : IsBinary σ) :
    (w ≤ M * σ ∧ w ≤ u ∧ u - M * (1 - σ) ≤ w ∧ 0 ≤ w) ↔ w = u * σ := by
  have hmcc : (w ≤ M * σ ∧ w ≤ u ∧ u - M * (1 - σ) ≤ w ∧ 0 ≤ w) ↔
      PaperLib.Optimization.IsMcCormickBinaryProduct M u σ w := by
    rw [PaperLib.Optimization.isMcCormickBinaryProduct_iff]
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h4, h1, h2, by linarith⟩,
      fun ⟨h4, h1, h2, h3⟩ ↦ ⟨h1, h2, by linarith, h4⟩⟩
  exact hmcc.trans (PaperLib.Optimization.isMcCormickBinaryProduct_iff_eq_mul hu0 huM hσ)

/-- One-sided upper McCormick linearization characterizing `0 ≤ w ∧ w ≤ u * σ` for `u ∈ [0, M]`
and binary `σ ∈ {0, 1}`. -/
theorem mccormick_upper_binary_iff {u M σ w : ℝ} (huM : u ≤ M) (hu0 : 0 ≤ u) (hσ : IsBinary σ) :
    (w ≤ M * σ ∧ w ≤ u ∧ 0 ≤ w) ↔ 0 ≤ w ∧ w ≤ u * σ := by
  rcases hσ with rfl | rfl
  · simp only [mul_zero]
    exact ⟨fun ⟨h1, _, h3⟩ ↦ ⟨h3, h1⟩, fun ⟨h1, h2⟩ ↦ ⟨h2, h2.trans hu0, h1⟩⟩
  · simp only [mul_one]
    exact ⟨fun ⟨_, h2, h3⟩ ↦ ⟨h3, h2⟩, fun ⟨h1, h2⟩ ↦ ⟨h2.trans huM, h2, h1⟩⟩

end AppendixAPerspective

/-! ### 2. MILP model `\eqref{SL}` and Proposition 2 -/

section MilpModel

/-- Decision variables `(x, z, u, w, σ)` of the linearized MILP OCMCLP formulation. -/
@[ext]
structure MilpPlan {I S : Type*} (inst : OcmclpInstance I S) where
  /-- Binary facility location/type variables `x_{jk}^t`. -/
  x : ∀ j : Fin inst.numLocations, Fin (inst.numTypes j) → Fin inst.numPeriods → ℝ
  /-- Customer coverage variables `z_i^{ts}`. -/
  z : I → Fin inst.numPeriods → S → ℝ
  /-- Partial attraction variables `u_{ij}^{ts}`. -/
  u : I → Fin inst.numLocations → Fin inst.numPeriods → S → ℝ
  /-- Linearized product variables `w_{ijr}^{ts}` representing `u_{ij}^{ts} σ_{ijr}^{ts}`. -/
  w : I → Fin inst.numPeriods → S → Fin inst.numLocations → Fin inst.numLocations → ℝ
  /-- Binary rank-assignment variables `σ_{ijr}^{ts}`. -/
  σ : I → Fin inst.numPeriods → S → Fin inst.numLocations → Fin inst.numLocations → ℝ

/-- Forget auxiliary variables `(u, w, σ)` to recover the first-level `(x, z)` pair. -/
def MilpPlan.toLocationPlan {I S : Type*} {inst : OcmclpInstance I S}
    (m : MilpPlan inst) : LocationPlan inst :=
  ⟨m.x, m.z⟩

theorem MilpPlan.toLocationPlan_def {I S : Type*} {inst : OcmclpInstance I S}
    (m : MilpPlan inst) : m.toLocationPlan = ⟨m.x, m.z⟩ := rfl

@[simp, grind =]
theorem MilpPlan.toLocationPlan_x {I S : Type*} {inst : OcmclpInstance I S}
    (m : MilpPlan inst) : m.toLocationPlan.x = m.x := rfl

@[simp, grind =]
theorem MilpPlan.toLocationPlan_z {I S : Type*} {inst : OcmclpInstance I S}
    (m : MilpPlan inst) : m.toLocationPlan.z = m.z := rfl

/-- Feasibility for the linearized MILP formulation using upper McCormick bounds on
`w_{ijr}^{ts}`, rank-capacity bounds `≤ z_i^{ts}`, continuous `z_i^{ts} ∈ [0, 1]`, and binary
`σ_{ijr}^{ts}`. -/
def IsMilpFeasible {I S : Type*} (inst : OcmclpInstance I S) (m : MilpPlan inst) : Prop :=
  IsLocationFeasible inst m.x ∧
  (∀ i j t s, m.u i j t s = partialAttraction inst m.x i j t s) ∧
  (∀ i t s, inst.threshold i t s * m.z i t s ≤
    ∑ j : Fin inst.numLocations, ∑ r : Fin inst.numLocations, inst.omfWeight i r * m.w i t s j r) ∧
  (∀ i t s r, ∑ j : Fin inst.numLocations, m.σ i t s j r ≤ m.z i t s) ∧
  (∀ i t s j, ∑ r : Fin inst.numLocations, m.σ i t s j r ≤ m.z i t s) ∧
  (∀ i t s j r, m.w i t s j r ≤ maxTypeAttraction inst i j t s * m.σ i t s j r) ∧
  (∀ i t s j r, m.w i t s j r ≤ m.u i j t s) ∧
  (∀ i t s, m.z i t s ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ i t s j r, 0 ≤ m.w i t s j r) ∧
  (∀ i t s j r, IsBinary (m.σ i t s j r))

theorem isMilpFeasible_def {I S : Type*} (inst : OcmclpInstance I S) (m : MilpPlan inst) :
    IsMilpFeasible inst m =
      (IsLocationFeasible inst m.x ∧
       (∀ i j t s, m.u i j t s = partialAttraction inst m.x i j t s) ∧
       (∀ i t s, inst.threshold i t s * m.z i t s ≤
         ∑ j : Fin inst.numLocations, ∑ r : Fin inst.numLocations,
           inst.omfWeight i r * m.w i t s j r) ∧
       (∀ i t s r, ∑ j : Fin inst.numLocations, m.σ i t s j r ≤ m.z i t s) ∧
       (∀ i t s j, ∑ r : Fin inst.numLocations, m.σ i t s j r ≤ m.z i t s) ∧
       (∀ i t s j r, m.w i t s j r ≤ maxTypeAttraction inst i j t s * m.σ i t s j r) ∧
       (∀ i t s j r, m.w i t s j r ≤ m.u i j t s) ∧
       (∀ i t s, m.z i t s ∈ Set.Icc (0 : ℝ) 1) ∧
       (∀ i t s j r, 0 ≤ m.w i t s j r) ∧
       (∀ i t s j r, IsBinary (m.σ i t s j r))) := rfl

@[simp, grind =]
theorem isMilpFeasible_iff {I S : Type*} (inst : OcmclpInstance I S) (m : MilpPlan inst) :
    IsMilpFeasible inst m ↔
      IsLocationFeasible inst m.x ∧
      (∀ i j t s, m.u i j t s = partialAttraction inst m.x i j t s) ∧
      (∀ i t s, inst.threshold i t s * m.z i t s ≤
        ∑ j : Fin inst.numLocations, ∑ r : Fin inst.numLocations,
          inst.omfWeight i r * m.w i t s j r) ∧
      (∀ i t s r, ∑ j : Fin inst.numLocations, m.σ i t s j r ≤ m.z i t s) ∧
      (∀ i t s j, ∑ r : Fin inst.numLocations, m.σ i t s j r ≤ m.z i t s) ∧
      (∀ i t s j r, m.w i t s j r ≤ maxTypeAttraction inst i j t s * m.σ i t s j r) ∧
      (∀ i t s j r, m.w i t s j r ≤ m.u i j t s) ∧
      (∀ i t s, m.z i t s ∈ Set.Icc (0 : ℝ) 1) ∧
      (∀ i t s j r, 0 ≤ m.w i t s j r) ∧
      (∀ i t s j r, IsBinary (m.σ i t s j r)) := Iff.rfl

section MilpFeasibleAPI

variable {I S : Type*} {inst : OcmclpInstance I S} {m : MilpPlan inst}

theorem IsMilpFeasible.locationFeasible (hm : IsMilpFeasible inst m) :
    IsLocationFeasible inst m.x := hm.1

theorem IsMilpFeasible.u_eq (hm : IsMilpFeasible inst m) (i : I) (j : Fin inst.numLocations)
    (t : Fin inst.numPeriods) (s : S) :
    m.u i j t s = partialAttraction inst m.x i j t s := hm.2.1 i j t s

theorem IsMilpFeasible.covering_le (hm : IsMilpFeasible inst m) (i : I)
    (t : Fin inst.numPeriods) (s : S) :
    inst.threshold i t s * m.z i t s ≤
      ∑ j : Fin inst.numLocations, ∑ r : Fin inst.numLocations,
        inst.omfWeight i r * m.w i t s j r := hm.2.2.1 i t s

theorem IsMilpFeasible.sum_sigma_col_le (hm : IsMilpFeasible inst m) (i : I)
    (t : Fin inst.numPeriods) (s : S) (r : Fin inst.numLocations) :
    ∑ j : Fin inst.numLocations, m.σ i t s j r ≤ m.z i t s := hm.2.2.2.1 i t s r

theorem IsMilpFeasible.sum_sigma_row_le (hm : IsMilpFeasible inst m) (i : I)
    (t : Fin inst.numPeriods) (s : S) (j : Fin inst.numLocations) :
    ∑ r : Fin inst.numLocations, m.σ i t s j r ≤ m.z i t s := hm.2.2.2.2.1 i t s j

theorem IsMilpFeasible.w_le_max_mul_sigma (hm : IsMilpFeasible inst m) (i : I)
    (t : Fin inst.numPeriods) (s : S) (j r : Fin inst.numLocations) :
    m.w i t s j r ≤ maxTypeAttraction inst i j t s * m.σ i t s j r := hm.2.2.2.2.2.1 i t s j r

theorem IsMilpFeasible.w_le_u (hm : IsMilpFeasible inst m) (i : I)
    (t : Fin inst.numPeriods) (s : S) (j r : Fin inst.numLocations) :
    m.w i t s j r ≤ m.u i j t s := hm.2.2.2.2.2.2.1 i t s j r

theorem IsMilpFeasible.z_mem_Icc (hm : IsMilpFeasible inst m) (i : I)
    (t : Fin inst.numPeriods) (s : S) :
    m.z i t s ∈ Set.Icc (0 : ℝ) 1 := hm.2.2.2.2.2.2.2.1 i t s

theorem IsMilpFeasible.w_nonneg (hm : IsMilpFeasible inst m) (i : I)
    (t : Fin inst.numPeriods) (s : S) (j r : Fin inst.numLocations) :
    0 ≤ m.w i t s j r := hm.2.2.2.2.2.2.2.2.1 i t s j r

theorem IsMilpFeasible.sigma_binary (hm : IsMilpFeasible inst m) (i : I)
    (t : Fin inst.numPeriods) (s : S) (j r : Fin inst.numLocations) :
    IsBinary (m.σ i t s j r) := hm.2.2.2.2.2.2.2.2.2 i t s j r

end MilpFeasibleAPI

/-- Optimality for the linearized MILP formulation maximizing `coveringObjective` over
`IsMilpFeasible`. -/
def IsMilpOptimal {I S : Type*} [Fintype I] [Fintype S] (inst : OcmclpInstance I S)
    (m : MilpPlan inst) : Prop :=
  IsMilpFeasible inst m ∧
    ∀ m' : MilpPlan inst, IsMilpFeasible inst m' →
      coveringObjective inst m'.z ≤ coveringObjective inst m.z

theorem isMilpOptimal_def {I S : Type*} [Fintype I] [Fintype S] (inst : OcmclpInstance I S)
    (m : MilpPlan inst) :
    IsMilpOptimal inst m =
      (IsMilpFeasible inst m ∧
        ∀ m' : MilpPlan inst, IsMilpFeasible inst m' →
          coveringObjective inst m'.z ≤ coveringObjective inst m.z) := rfl

@[simp, grind =]
theorem isMilpOptimal_iff {I S : Type*} [Fintype I] [Fintype S] (inst : OcmclpInstance I S)
    (m : MilpPlan inst) :
    IsMilpOptimal inst m ↔
      IsMilpFeasible inst m ∧
        ∀ m' : MilpPlan inst, IsMilpFeasible inst m' →
          coveringObjective inst m'.z ≤ coveringObjective inst m.z := Iff.rfl

/-- Under nonnegative monotone attractions, every bilevel-feasible plan extends to an
MILP-feasible plan with the same `(x, z)` decision pair. -/
theorem IsBilevelFeasible.exists_isMilpFeasible {I S : Type*} {inst : OcmclpInstance I S}
    (ha : HasNonnegAttraction inst) (hmono : HasMonotoneAttraction inst)
    {p : BilevelPlan inst} (hp : IsBilevelFeasible inst p) :
    ∃ m : MilpPlan inst, IsMilpFeasible inst m ∧ m.toLocationPlan = p.toLocationPlan := by
  classical
  have hex : ∀ i t s, ∃ σ₀, IsBinaryAssignment σ₀ ∧
      assignmentWeightedSum (inst.omfWeight i) (fun j ↦ p.u i j t s) σ₀ = p.U i t s := by
    intro i t s
    obtain ⟨σ₀, hσ₀, hEq⟩ := (hp.U_isGreatest i t s).1
    exact ⟨σ₀, hσ₀, hEq⟩
  let σ : I → Fin inst.numPeriods → S → Fin inst.numLocations → Fin inst.numLocations → ℝ :=
    fun i t s j r ↦ if p.z i t s = 1 then Classical.choose (hex i t s) j r else 0
  let w : I → Fin inst.numPeriods → S → Fin inst.numLocations → Fin inst.numLocations → ℝ :=
    fun i t s j r ↦ p.u i j t s * σ i t s j r
  have hu0 : ∀ i j t s, 0 ≤ p.u i j t s := fun i j t s ↦ by
    rw [hp.u_eq i j t s]
    exact partialAttraction_nonneg ha hp.locationFeasible.x_nonneg i j t s
  have huM : ∀ i j t s, p.u i j t s ≤ maxTypeAttraction inst i j t s := fun i j t s ↦ by
    rw [hp.u_eq i j t s]
    exact partialAttraction_le_maxTypeAttraction ha hmono hp.locationFeasible.x_nonneg
      hp.locationFeasible.sum_type_le i j t s
  have hσbin : ∀ i t s j r, IsBinary (σ i t s j r) := fun i t s j r ↦ by
    dsimp [σ]
    split_ifs
    · exact (Classical.choose_spec (hex i t s)).1.2.2 j r
    · exact isBinary_zero
  refine ⟨⟨p.x, p.z, p.u, w, σ⟩, ⟨hp.locationFeasible, hp.u_eq, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    hσbin⟩, rfl⟩
  · intro i t s
    rcases hp.z_binary i t s with hz0 | hz1
    · have hw0 : ∀ j r, w i t s j r = 0 := fun j r ↦ by
        have hne : p.z i t s ≠ 1 := by linarith
        simp [w, σ, hne]
      simp [hz0, hw0]
    · have hsum : (∑ j : Fin inst.numLocations, ∑ r : Fin inst.numLocations,
          inst.omfWeight i r * w i t s j r) = p.U i t s := by
        have hEq : assignmentWeightedSum (inst.omfWeight i) (fun j ↦ p.u i j t s)
            (Classical.choose (hex i t s)) = p.U i t s :=
          (Classical.choose_spec (hex i t s)).2
        rw [assignmentWeightedSum_apply] at hEq
        refine (Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_).trans hEq
        dsimp only [w, σ]
        simp only [hz1, ↓reduceIte]
        ring
      rw [hsum]
      simpa [hz1] using hp.covering_le i t s
  · intro i t s r
    rcases hp.z_binary i t s with hz0 | hz1
    · simp [σ, hz0]
    · simp only [σ, hz1, ↓reduceIte]
      exact ((Classical.choose_spec (hex i t s)).1.1 r).le
  · intro i t s j
    rcases hp.z_binary i t s with hz0 | hz1
    · simp [σ, hz0]
    · simp only [σ, hz1, ↓reduceIte]
      exact ((Classical.choose_spec (hex i t s)).1.2.1 j).le
  · intro i t s j r
    exact ((mccormick_upper_binary_iff (huM i j t s) (hu0 i j t s) (hσbin i t s j r)).mpr
      ⟨mul_nonneg (hu0 i j t s) (hσbin i t s j r).nonneg, le_rfl⟩).1
  · intro i t s j r
    exact ((mccormick_upper_binary_iff (huM i j t s) (hu0 i j t s) (hσbin i t s j r)).mpr
      ⟨mul_nonneg (hu0 i j t s) (hσbin i t s j r).nonneg, le_rfl⟩).2.1
  · intro i t s
    exact (hp.z_binary i t s).mem_Icc
  · intro i t s j r
    exact mul_nonneg (hu0 i j t s) (hσbin i t s j r).nonneg

/-- Under nonnegative OMf weights, every MILP-feasible plan `m` induces a feasible single-level
MINLP plan `q` with `q.toLocationPlan = m.toLocationPlan`. -/
theorem IsMilpFeasible.exists_isSingleLevelFeasible {I S : Type*} {inst : OcmclpInstance I S}
    (hlam0 : HasNonnegOmfWeight inst) {m : MilpPlan inst} (hm : IsMilpFeasible inst m) :
    ∃ q : SingleLevelPlan inst,
      IsSingleLevelFeasible inst q ∧ q.toLocationPlan = m.toLocationPlan := by
  classical
  let σ : I → Fin inst.numPeriods → S → Fin inst.numLocations → Fin inst.numLocations → ℝ :=
    fun i t s ↦ if m.z i t s = 1 then m.σ i t s else 0
  let U : I → Fin inst.numPeriods → S → ℝ := fun i t s ↦
    assignmentWeightedSum (inst.omfWeight i) (fun j ↦ m.u i j t s) (σ i t s)
  refine ⟨⟨m.x, m.z, m.u, U, σ⟩, ⟨hm.locationFeasible, hm.u_eq, ?_, fun _ _ _ ↦ rfl, ?_,
    hm.z_mem_Icc⟩, rfl⟩
  · intro i t s
    dsimp only
    rcases lt_or_eq_of_le (hm.z_mem_Icc i t s).2 with hzlt | hz1
    · have hσ0 : ∀ j r : Fin inst.numLocations, m.σ i t s j r = 0 := fun j r ↦ by
        refine (hm.sigma_binary i t s j r).eq_zero_of_ne_one fun h1 ↦ ?_
        have hle : m.σ i t s j r ≤ ∑ j' : Fin inst.numLocations, m.σ i t s j' r :=
          Finset.single_le_sum (fun j' _ ↦ (hm.sigma_binary i t s j' r).nonneg)
            (Finset.mem_univ j)
        linarith [hm.sum_sigma_col_le i t s r]
      have hw0 : ∀ j r : Fin inst.numLocations, m.w i t s j r = 0 := fun j r ↦
        le_antisymm (by simpa [hσ0 j r] using hm.w_le_max_mul_sigma i t s j r)
          (hm.w_nonneg i t s j r)
      have hcov := hm.covering_le i t s
      simp only [hw0, mul_zero, Finset.sum_const_zero] at hcov
      have hU0 : U i t s = 0 := by
        have hne : m.z i t s ≠ 1 := hzlt.ne
        simp [U, σ, hne, assignmentWeightedSum_apply]
      rw [hU0, zero_mul]
      exact hcov
    · have hwle : ∀ j r : Fin inst.numLocations,
          m.w i t s j r ≤ m.u i j t s * m.σ i t s j r := fun j r ↦ by
        rcases hm.sigma_binary i t s j r with h0 | h1
        · have hw0 : m.w i t s j r = 0 :=
            le_antisymm (by simpa [h0] using hm.w_le_max_mul_sigma i t s j r)
              (hm.w_nonneg i t s j r)
          simp [h0, hw0]
        · simpa [h1] using hm.w_le_u i t s j r
      have hsum : (∑ j : Fin inst.numLocations, ∑ r : Fin inst.numLocations,
          inst.omfWeight i r * m.w i t s j r) ≤ U i t s := by
        simp only [U, σ, hz1, ↓reduceIte, assignmentWeightedSum_apply]
        refine Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun r _ ↦ ?_
        calc inst.omfWeight i r * m.w i t s j r
            ≤ inst.omfWeight i r * (m.u i j t s * m.σ i t s j r) :=
              mul_le_mul_of_nonneg_left (hwle j r) (hlam0 i r)
          _ = inst.omfWeight i r * m.u i j t s * m.σ i t s j r := by ring
      calc inst.threshold i t s * m.z i t s
          ≤ ∑ j : Fin inst.numLocations, ∑ r : Fin inst.numLocations,
              inst.omfWeight i r * m.w i t s j r := hm.covering_le i t s
        _ ≤ U i t s := hsum
        _ = U i t s * m.z i t s := by rw [hz1, mul_one]
  · intro i t s
    dsimp [σ]
    split_ifs with hz1
    · refine ⟨fun r ↦ ?_, fun j ↦ ?_, fun j r ↦ (hm.sigma_binary i t s j r).mem_Icc⟩
      · simpa [hz1] using hm.sum_sigma_col_le i t s r
      · simpa [hz1] using hm.sum_sigma_row_le i t s j
    · refine ⟨fun r ↦ ?_, fun j ↦ ?_, fun j r ↦ ?_⟩ <;> simp

/-- Under nonnegative monotone attractions, nonnegative antitone OMf weights, and nonnegative
customer weights, the linearized MILP and single-level MINLP share the same optimal objective
supremum. -/
theorem sSup_isMilpFeasible_eq_sSup_isSingleLevelFeasible {I S : Type*} [Fintype I] [Fintype S]
    {inst : OcmclpInstance I S} (ha : HasNonnegAttraction inst)
    (hmono : HasMonotoneAttraction inst) (hlam0 : HasNonnegOmfWeight inst)
    (hanti : HasAntitoneOmfWeight inst) (hw : HasNonnegWeight inst) :
    sSup ((fun m : MilpPlan inst ↦ coveringObjective inst m.z) ''
        {m | IsMilpFeasible inst m}) =
      sSup ((fun q : SingleLevelPlan inst ↦ coveringObjective inst q.z) ''
        {q | IsSingleLevelFeasible inst q}) := by
  by_cases hneM : {m : MilpPlan inst | IsMilpFeasible inst m}.Nonempty
  · have hneS : {q : SingleLevelPlan inst | IsSingleLevelFeasible inst q}.Nonempty := by
      obtain ⟨m, hm⟩ := hneM
      obtain ⟨q, hq, -⟩ := hm.exists_isSingleLevelFeasible hlam0
      exact ⟨q, hq⟩
    have hbddM : BddAbove ((fun m : MilpPlan inst ↦ coveringObjective inst m.z) ''
        {m | IsMilpFeasible inst m}) := by
      refine ⟨∑ t : Fin inst.numPeriods, ∑ i : I, inst.weight i t, ?_⟩
      rintro _ ⟨m, hm, rfl⟩
      exact coveringObjective_le_of_le_one hw fun i t s ↦ (hm.z_mem_Icc i t s).2
    have hbddS : BddAbove ((fun q : SingleLevelPlan inst ↦ coveringObjective inst q.z) ''
        {q | IsSingleLevelFeasible inst q}) := by
      refine ⟨∑ t : Fin inst.numPeriods, ∑ i : I, inst.weight i t, ?_⟩
      rintro _ ⟨q, hq, rfl⟩
      exact coveringObjective_le_of_le_one hw fun i t s ↦ (hq.z_mem_Icc i t s).2
    refine le_antisymm ?_ ?_
    · refine csSup_le (hneM.image _) ?_
      rintro _ ⟨m, hm, rfl⟩
      obtain ⟨q, hq, hloc⟩ := hm.exists_isSingleLevelFeasible hlam0
      have hz : q.z = m.z := congrArg LocationPlan.z hloc
      dsimp only
      rw [← hz]
      exact le_csSup hbddS ⟨q, hq, rfl⟩
    · refine csSup_le (hneS.image _) ?_
      rintro _ ⟨q, hq, rfl⟩
      obtain ⟨p, hp, -, hle⟩ :=
        exists_isBilevelFeasible_ge_of_isSingleLevelFeasible ha hlam0 hanti hq
      obtain ⟨m, hm, hmloc⟩ := hp.exists_isMilpFeasible ha hmono
      have hmz : m.z = p.z := congrArg LocationPlan.z hmloc
      dsimp only
      exact (coveringObjective_mono hw hle).trans (hmz ▸ le_csSup hbddM ⟨m, hm, rfl⟩)
  · have hneS : ¬ {q : SingleLevelPlan inst | IsSingleLevelFeasible inst q}.Nonempty := by
      rintro ⟨q, hq⟩
      obtain ⟨p, hp, -⟩ := exists_isBilevelFeasible_ge_of_isSingleLevelFeasible ha hlam0 hanti hq
      obtain ⟨m, hm, -⟩ := hp.exists_isMilpFeasible ha hmono
      exact hneM ⟨m, hm⟩
    have hEM : {m : MilpPlan inst | IsMilpFeasible inst m} = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hneM
    have hES : {q : SingleLevelPlan inst | IsSingleLevelFeasible inst q} = ∅ :=
      Set.not_nonempty_iff_eq_empty.mp hneS
    rw [hEM, hES, Set.image_empty, Set.image_empty]

/-- Under nonnegative monotone attractions, nonnegative antitone OMf weights, positive customer
weights, and nonempty scenarios, a location-coverage pair `lp = (x, z)` extends to an optimal
MILP plan iff it extends to an optimal single-level MINLP plan. -/
theorem isMilpOptimal_iff_isSingleLevelOptimal_location {I S : Type*} [Fintype I] [Fintype S]
    [Nonempty S] {inst : OcmclpInstance I S} (ha : HasNonnegAttraction inst)
    (hmono : HasMonotoneAttraction inst) (hlam0 : HasNonnegOmfWeight inst)
    (hanti : HasAntitoneOmfWeight inst) (hwpos : HasPosWeight inst) (lp : LocationPlan inst) :
    (∃ m : MilpPlan inst, IsMilpOptimal inst m ∧ m.toLocationPlan = lp) ↔
      (∃ q : SingleLevelPlan inst, IsSingleLevelOptimal inst q ∧ q.toLocationPlan = lp) := by
  constructor
  · rintro ⟨m, ⟨hm, hmmax⟩, hloc⟩
    obtain ⟨q, hq, hqloc⟩ := hm.exists_isSingleLevelFeasible hlam0
    refine ⟨q, ⟨hq, fun q' hq' ↦ ?_⟩, hqloc.trans hloc⟩
    obtain ⟨p', hp', -, hle⟩ :=
      exists_isBilevelFeasible_ge_of_isSingleLevelFeasible ha hlam0 hanti hq'
    obtain ⟨m', hm', hm'loc⟩ := hp'.exists_isMilpFeasible ha hmono
    have hqz : q.z = m.z := congrArg LocationPlan.z hqloc
    have hm'z : m'.z = p'.z := congrArg LocationPlan.z hm'loc
    rw [hqz]
    exact (coveringObjective_mono hwpos.hasNonnegWeight hle).trans
      (hm'z ▸ hmmax m' hm')
  · rintro ⟨q, hq, hloc⟩
    have hbl : ∃ q₀ : SingleLevelPlan inst, IsSingleLevelOptimal inst q₀ ∧
        q₀.toLocationPlan = lp := ⟨q, hq, hloc⟩
    obtain ⟨p, hp, hploc⟩ :=
      (isBilevelOptimal_iff_isSingleLevelOptimal_location ha hlam0 hanti hwpos lp).mpr hbl
    obtain ⟨m, hm, hmloc⟩ := hp.1.exists_isMilpFeasible ha hmono
    refine ⟨m, ⟨hm, fun m' hm' ↦ ?_⟩, hmloc.trans hploc⟩
    obtain ⟨q', hq', hq'loc⟩ := hm'.exists_isSingleLevelFeasible hlam0
    have hmz : m.z = p.z := congrArg LocationPlan.z hmloc
    have hpz : p.z = q.z := congrArg LocationPlan.z (hploc.trans hloc.symm)
    have hq'z : q'.z = m'.z := congrArg LocationPlan.z hq'loc
    rw [hmz, hpz, ← hq'z]
    exact hq.2 q' hq'

/-- Under nonnegative monotone attractions, nonnegative antitone OMf weights, positive customer
weights, and nonempty scenarios, a location-coverage pair `lp = (x, z)` extends to an optimal
MILP plan iff it extends to an optimal bilevel plan. -/
theorem isMilpOptimal_iff_isBilevelOptimal_location {I S : Type*} [Fintype I] [Fintype S]
    [Nonempty S] {inst : OcmclpInstance I S} (ha : HasNonnegAttraction inst)
    (hmono : HasMonotoneAttraction inst) (hlam0 : HasNonnegOmfWeight inst)
    (hanti : HasAntitoneOmfWeight inst) (hwpos : HasPosWeight inst) (lp : LocationPlan inst) :
    (∃ m : MilpPlan inst, IsMilpOptimal inst m ∧ m.toLocationPlan = lp) ↔
      (∃ p : BilevelPlan inst, IsBilevelOptimal inst p ∧ p.toLocationPlan = lp) :=
  (isMilpOptimal_iff_isSingleLevelOptimal_location ha hmono hlam0 hanti hwpos lp).trans
    (isBilevelOptimal_iff_isSingleLevelOptimal_location ha hlam0 hanti hwpos lp).symm

end MilpModel

end Papers.arxiv_2305_15169
