module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nicolas Resch, Chen Yuan, Yihan Zhang,
   "Tight Bounds on List-Decodable and List-Recoverable Zero-Rate Codes", arXiv:2309.01800 (v1),
   https://arxiv.org/abs/2309.01800. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.LinearProgramming.StandardForm

import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.StdBasis

/-!
# Basic Feasible Solutions for Standard-Form Linear Programs

This module formalizes Appendix A of `arXiv:2309.01800v1` on
`LinearProgramming.IsPrimalFeasible` (`PaperLib.Optimization.LinearProgramming.StandardForm`):
every feasible standard-form LP `A x = b, x ≥ 0` admits a basic feasible solution `x*` with
linearly independent active columns and at most `m` nonzero entries (determined solely by `(A, b)`),
and if an optimal solution exists maximizing `c ⬝ᵥ x`, there exists an optimal basic feasible
solution.

## Main declarations

- `activeSupport`, `IsBasicFeasibleSol`, `IsBasicFeasibleSol.card_support_le`: active nonzero
  support and basic feasible solutions (linearly independent columns of `A` on `activeSupport x`).
- `exists_basic_feasible_sol`: any feasible standard-form LP `A *ᵥ x = b, 0 ≤ x` has a basic
  feasible solution `x*` (hence at most `Fintype.card m` nonzero coordinates), depending only on
  `(A, b)`.
- `exists_optimal_basic_feasible_sol`: any standard-form maximization LP admitting an optimal
  solution admits an optimal basic feasible solution.

## Source correspondence

- `main.tex`, Appendix A: `\label{prop:basic_feasible_sol}`.

## Formalization Notes

None.
-/

@[expose] public section

open Finset Function
open scoped Matrix

namespace Papers.arxiv_2309_01800

section BasicFeasibleSolution

/-- Active nonzero-coordinate support of `x : ι → ℝ`. -/
noncomputable def activeSupport {ι : Type*} [Fintype ι] (x : ι → ℝ) : Finset ι := by
  classical exact Finset.univ.filter fun j ↦ x j ≠ 0

@[simp, grind =]
theorem mem_activeSupport {ι : Type*} [Fintype ι] {x : ι → ℝ} {j : ι} :
    j ∈ activeSupport x ↔ x j ≠ 0 := by
  classical simp [activeSupport]

/-- A vector `x : n → ℝ` is a basic feasible solution for `(A, b)` if it is primal feasible
(`A *ᵥ x = b`, `0 ≤ x`) and the columns of `A` indexed by `activeSupport x` are linearly
independent over `ℝ`. -/
def IsBasicFeasibleSol {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (x : n → ℝ) : Prop :=
  LinearProgramming.IsPrimalFeasible A b x ∧
    LinearIndependent ℝ (fun j : activeSupport x ↦ fun i : m ↦ A i j.1)

theorem isBasicFeasibleSol_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ)
    (x : n → ℝ) :
    IsBasicFeasibleSol A b x =
      (LinearProgramming.IsPrimalFeasible A b x ∧
        LinearIndependent ℝ (fun j : activeSupport x ↦ fun i : m ↦ A i j.1)) := rfl

theorem IsBasicFeasibleSol.isPrimalFeasible {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {x : n → ℝ} (hx : IsBasicFeasibleSol A b x) :
    LinearProgramming.IsPrimalFeasible A b x := hx.1

theorem IsBasicFeasibleSol.card_support_le {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {x : n → ℝ} (hx : IsBasicFeasibleSol A b x) :
    (activeSupport x).card ≤ Fintype.card m := by
  have hle := hx.2.fintype_card_le_finrank
  simpa only [Fintype.card_coe, Module.finrank_pi] using hle

private lemma mulVec_eq_zero_of_linear_dep {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    {S : Finset n} (hdep : ¬ LinearIndependent ℝ (fun j : S ↦ fun i : m ↦ A i j.1)) :
    ∃ d : n → ℝ, d ≠ 0 ∧ (∀ j, j ∉ S → d j = 0) ∧ A *ᵥ d = 0 := by
  classical
  rw [Fintype.linearIndependent_iff] at hdep
  push Not at hdep
  obtain ⟨g, hg_sum, j₀, hj₀⟩ := hdep
  let d : n → ℝ := fun j ↦ if hj : j ∈ S then g ⟨j, hj⟩ else 0
  refine ⟨d, ?_, fun j hj ↦ by simp [d, hj], ?_⟩
  · intro hd0
    have hdj₀ : d j₀.1 = g j₀ := by
      dsimp only [d]
      split_ifs with h
      · rfl
      · exact absurd j₀.2 h
    have h0 := congrFun hd0 j₀.1
    rw [hdj₀] at h0
    exact hj₀ h0
  · ext i
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    have hsum : ∑ j : n, A i j * d j = ∑ j : S, g j • A i j.1 := by
      rw [← Finset.sum_subset (Finset.subset_univ S) (fun j _ hj ↦ by simp [d, hj])]
      rw [← Finset.sum_coe_sort S]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [d, j.2, smul_eq_mul, mul_comm]
    rw [hsum]
    have := congrFun hg_sum i
    simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this

private lemma step_shrink_support {m n : Type*} [Fintype n] {A : Matrix m n ℝ}
    {b : m → ℝ} {x d : n → ℝ} (hx : LinearProgramming.IsPrimalFeasible A b x)
    (hAd : A *ᵥ d = 0) (hd_supp : ∀ j, x j = 0 → d j = 0)
    (hd_neg : ∃ j, d j < 0) :
    ∃ (t : ℝ), 0 < t ∧
      LinearProgramming.IsPrimalFeasible A b (x + t • d) ∧
      (activeSupport (x + t • d)).card < (activeSupport x).card := by
  classical
  let N : Finset n := Finset.univ.filter fun j ↦ d j < 0
  obtain ⟨jneg, hjneg⟩ := hd_neg
  have hN_ne : N.Nonempty := ⟨jneg, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjneg⟩⟩
  obtain ⟨jStar, hjStar_mem, hjStar_min⟩ :=
    Finset.exists_min_image N (fun j ↦ x j / (-d j)) hN_ne
  have hjStar_neg : d jStar < 0 := (Finset.mem_filter.mp hjStar_mem).2
  have hjStar_xne : x jStar ≠ 0 := fun h0 ↦ absurd (hd_supp jStar h0) hjStar_neg.ne
  have hjStar_xpos : 0 < x jStar := lt_of_le_of_ne (hx.nonneg jStar) hjStar_xne.symm
  let t : ℝ := x jStar / (-d jStar)
  have ht_pos : 0 < t := div_pos hjStar_xpos (neg_pos.mpr hjStar_neg)
  let x' : n → ℝ := x + t • d
  have hx'_mul : A *ᵥ x' = b := by
    simp only [x', Matrix.mulVec_add, Matrix.mulVec_smul, hx.mulVec_eq, hAd, smul_zero, add_zero]
  have hx'_nn : ∀ j, 0 ≤ x' j := fun j ↦ by
    by_cases hjN : j ∈ N
    · have hdj : d j < 0 := (Finset.mem_filter.mp hjN).2
      have hndj : 0 < -d j := neg_pos.mpr hdj
      have hmin : t ≤ x j / (-d j) := hjStar_min j hjN
      have hmul : t * (-d j) ≤ x j := (le_div_iff₀ hndj).mp hmin
      dsimp only [x', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      linarith
    · have hdj : 0 ≤ d j := by
        simpa [N, Finset.mem_filter] using hjN
      dsimp only [x', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact add_nonneg (hx.nonneg j) (mul_nonneg ht_pos.le hdj)
  have hx'_zero : x' jStar = 0 := by
    dsimp only [x', t, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hne : d jStar ≠ 0 := hjStar_neg.ne
    field_simp [hne]
    ring
  have hssub : activeSupport x' ⊂ activeSupport x := by
    rw [Finset.ssubset_iff_of_subset]
    · refine ⟨jStar, mem_activeSupport.mpr hjStar_xne, ?_⟩
      simp [mem_activeSupport, hx'_zero]
    · intro j hj
      rw [mem_activeSupport] at hj ⊢
      intro hx0
      exact hj (by simp [x', hx0, hd_supp j hx0])
  exact ⟨t, ht_pos, ⟨hx'_mul, hx'_nn⟩, Finset.card_lt_card hssub⟩

/-- **Existence of a basic feasible solution** (`main.tex`, Appendix A): if `(A, b)` is primal
feasible, there exists a basic feasible solution `x*` depending solely on `(A, b)` (whose active
support has at most `Fintype.card m` nonzero coordinates). -/
theorem exists_basic_feasible_sol {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ)
    (hfeas : ∃ x₀ : n → ℝ, LinearProgramming.IsPrimalFeasible A b x₀) :
    ∃ xStar : n → ℝ, IsBasicFeasibleSol A b xStar ∧
      (activeSupport xStar).card ≤ Fintype.card m := by
  classical
  suffices h : ∀ (k : ℕ) (x : n → ℝ), LinearProgramming.IsPrimalFeasible A b x →
      (activeSupport x).card ≤ k →
      ∃ xStar : n → ℝ, IsBasicFeasibleSol A b xStar by
    obtain ⟨x₀, hx₀⟩ := hfeas
    obtain ⟨xStar, hxStar⟩ := h (activeSupport x₀).card x₀ hx₀ le_rfl
    exact ⟨xStar, hxStar, hxStar.card_support_le⟩
  intro k
  induction k with
  | zero =>
    intro x hx hk
    have hsupp0 : activeSupport x = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    refine ⟨x, hx, ?_⟩
    rw [Fintype.linearIndependent_iff]
    intro g _ j
    have : j.1 ∈ (∅ : Finset n) := hsupp0 ▸ j.2
    simp at this
  | succ k ih =>
    intro x hx hk
    by_cases hind : LinearIndependent ℝ (fun j : activeSupport x ↦ fun i : m ↦ A i j.1)
    · exact ⟨x, hx, hind⟩
    · obtain ⟨d, hd_ne, hd_supp, hAd⟩ := mulVec_eq_zero_of_linear_dep hind
      have hds : ∀ j, x j = 0 → d j = 0 := fun j hx0 ↦
        hd_supp j (by simpa [mem_activeSupport] using hx0)
      have hex_neg : ∃ d' : n → ℝ, (d' = d ∨ d' = -d) ∧ ∃ j, d' j < 0 := by
        by_contra! hall
        have h1 : ∀ j, 0 ≤ d j := fun j ↦ hall d (Or.inl rfl) j
        have h2 : ∀ j, 0 ≤ -d j := fun j ↦ hall (-d) (Or.inr rfl) j
        exact hd_ne (funext fun j ↦ le_antisymm (neg_nonneg.mp (h2 j)) (h1 j))
      obtain ⟨d', hd'_eq, hd'_neg⟩ := hex_neg
      have hAd' : A *ᵥ d' = 0 := by
        rcases hd'_eq with rfl | rfl
        · exact hAd
        · simp [Matrix.mulVec_neg, hAd]
      have hds' : ∀ j, x j = 0 → d' j = 0 := fun j hj ↦ by
        rcases hd'_eq with rfl | rfl <;> simp [hds j hj]
      obtain ⟨t, _, hx', hcard⟩ := step_shrink_support hx hAd' hds' hd'_neg
      exact ih _ hx' (by omega)

/-- **Existence of an optimal basic feasible solution** (`main.tex`, Appendix A): if a
standard-form LP `max c ⬝ᵥ x` subject to `A *ᵥ x = b, 0 ≤ x` has an optimal solution, then it has
an optimal basic feasible solution (with at most `Fintype.card m` nonzero coordinates). -/
theorem exists_optimal_basic_feasible_sol {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c : n → ℝ)
    (hopt : ∃ x₀ : n → ℝ, LinearProgramming.IsPrimalFeasible A b x₀ ∧
      ∀ y : n → ℝ, LinearProgramming.IsPrimalFeasible A b y → c ⬝ᵥ y ≤ c ⬝ᵥ x₀) :
    ∃ xStar : n → ℝ, IsBasicFeasibleSol A b xStar ∧
      (activeSupport xStar).card ≤ Fintype.card m ∧
      ∀ y : n → ℝ, LinearProgramming.IsPrimalFeasible A b y → c ⬝ᵥ y ≤ c ⬝ᵥ xStar := by
  classical
  suffices h : ∀ (k : ℕ) (x : n → ℝ), LinearProgramming.IsPrimalFeasible A b x →
      (∀ y : n → ℝ, LinearProgramming.IsPrimalFeasible A b y → c ⬝ᵥ y ≤ c ⬝ᵥ x) →
      (activeSupport x).card ≤ k →
      ∃ xStar : n → ℝ, IsBasicFeasibleSol A b xStar ∧
        ∀ y : n → ℝ, LinearProgramming.IsPrimalFeasible A b y → c ⬝ᵥ y ≤ c ⬝ᵥ xStar by
    obtain ⟨x₀, hx₀, hx₀max⟩ := hopt
    obtain ⟨xStar, hxStar, hmax⟩ := h (activeSupport x₀).card x₀ hx₀ hx₀max le_rfl
    exact ⟨xStar, hxStar, hxStar.card_support_le, hmax⟩
  intro k
  induction k with
  | zero =>
    intro x hx hmax hk
    have hsupp0 : activeSupport x = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hk)
    refine ⟨x, ⟨hx, ?_⟩, hmax⟩
    rw [Fintype.linearIndependent_iff]
    intro g _ j
    have : j.1 ∈ (∅ : Finset n) := hsupp0 ▸ j.2
    simp at this
  | succ k ih =>
    intro x hx hmax hk
    by_cases hind : LinearIndependent ℝ (fun j : activeSupport x ↦ fun i : m ↦ A i j.1)
    · exact ⟨x, ⟨hx, hind⟩, hmax⟩
    · obtain ⟨d, hd_ne, hd_supp, hAd⟩ := mulVec_eq_zero_of_linear_dep hind
      have hds : ∀ j, x j = 0 → d j = 0 := fun j hx0 ↦
        hd_supp j (by simpa [mem_activeSupport] using hx0)
      have hdir : ∃ d' : n → ℝ, (d' = d ∨ d' = -d) ∧ 0 ≤ c ⬝ᵥ d' ∧ ∃ j, d' j < 0 := by
        obtain ⟨d₀, hd₀_eq, hd₀_dot⟩ : ∃ d₀ : n → ℝ, (d₀ = d ∨ d₀ = -d) ∧ 0 ≤ c ⬝ᵥ d₀ := by
          rcases le_total 0 (c ⬝ᵥ d) with hpos | hneg
          · exact ⟨d, Or.inl rfl, hpos⟩
          · exact ⟨-d, Or.inr rfl, by simpa [dotProduct_neg] using neg_nonneg.mpr hneg⟩
        by_cases hex : ∃ j, d₀ j < 0
        · exact ⟨d₀, hd₀_eq, hd₀_dot, hex⟩
        · push Not at hex
          have hd₀_mul : A *ᵥ d₀ = 0 := by
            rcases hd₀_eq with rfl | rfl <;> simp [Matrix.mulVec_neg, hAd]
          have hx1_feas : LinearProgramming.IsPrimalFeasible A b (x + d₀) :=
            ⟨by simp [Matrix.mulVec_add, hx.mulVec_eq, hd₀_mul],
              fun j ↦ add_nonneg (hx.nonneg j) (hex j)⟩
          have hdot_le : c ⬝ᵥ (x + d₀) ≤ c ⬝ᵥ x := hmax (x + d₀) hx1_feas
          rw [dotProduct_add] at hdot_le
          have hd₀_dot0 : c ⬝ᵥ d₀ = 0 := le_antisymm (by linarith) hd₀_dot
          have hd₀_ne : d₀ ≠ 0 := by rcases hd₀_eq with rfl | rfl <;> simpa using hd_ne
          have hneg_ex : ∃ j, (-d₀) j < 0 := by
            by_contra! hall
            have h0 : ∀ j, d₀ j ≤ 0 := fun j ↦ neg_nonneg.mp (hall j)
            exact hd₀_ne (funext fun j ↦ le_antisymm (h0 j) (hex j))
          refine ⟨-d₀, ?_, by simp [dotProduct_neg, hd₀_dot0], hneg_ex⟩
          rcases hd₀_eq with rfl | rfl
          · exact Or.inr rfl
          · exact Or.inl (neg_neg d)
      obtain ⟨d', hd'_eq, hd'_dot, hd'_neg⟩ := hdir
      have hAd' : A *ᵥ d' = 0 := by
        rcases hd'_eq with rfl | rfl <;> simp [Matrix.mulVec_neg, hAd]
      have hds' : ∀ j, x j = 0 → d' j = 0 := fun j hj ↦ by
        rcases hd'_eq with rfl | rfl <;> simp [hds j hj]
      obtain ⟨t, ht_pos, hx', hcard⟩ := step_shrink_support hx hAd' hds' hd'_neg
      have hmax' : ∀ y : n → ℝ, LinearProgramming.IsPrimalFeasible A b y →
          c ⬝ᵥ y ≤ c ⬝ᵥ (x + t • d') := fun y hy ↦ by
        rw [dotProduct_add, dotProduct_smul, smul_eq_mul]
        have := hmax y hy
        nlinarith [mul_nonneg ht_pos.le hd'_dot]
      exact ih _ hx' hmax' (by omega)

end BasicFeasibleSolution

end Papers.arxiv_2309_01800
