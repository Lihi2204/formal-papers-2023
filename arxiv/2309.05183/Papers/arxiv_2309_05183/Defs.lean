module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaojie Tang, "Data Summarization beyond
   Monotonicity: Non-monotone Two-Stage Submodular Maximization", arXiv:2309.05183,
   https://arxiv.org/abs/2309.05183. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Cslib.Probability.PMF
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Powerset
public import TauCeti.Order.Lattice.Submodular

import CslibFrontier.Probability.PMF.Expect
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Core Definitions for Non-monotone Two-Stage Submodular Maximization

This module formalizes the problem formulation and local-search primitives from Section 2 and
Section 3 of Shaojie Tang, *Data Summarization beyond Monotonicity: Non-monotone Two-Stage
Submodular Maximization* (`arXiv:2309.05183`, `main.tex`), reusing `TauCeti.IsSubmodular` and
`Cslib.Probability.PMF` under standard Lean axioms.

## Main definitions

- `marginalGain`: marginal gain `Δ(x, A) = f ({x} ∪ A) - f A` (Section 2, `main.tex:116`).
- `feasibleSubsets`, `bestValue`, `twoStageObj`: the two-stage objective
  `F(S) = ∑ i, max_{A ⊆ S, |A| ≤ k} f_i(A)` (`main.tex:121`).
- `twoStageOpt`, `IsOptimalSolution`: optimal value and optimal size-`l` solution
  (`main.tex:125`).
- `swapGain`, `localGain`, `repSet`: replacement gain `∇(x, y, A)`, local-search gain `∇(x, A)`,
  and maximizing replacement `Rep(x, A)` (`main.tex:131-152`).
- `realItems`, `embedReal`, `extendDummy`: extended ground set `Ω ⊕ Fin l` with `l` dummy items
  having identically zero marginal gain (`main.tex:154`).
- `pmfExpect`: finite real-valued expectation over a `PMF`.

## Main results

- `isSubmodular_iff_diminishingReturns`: equivalence of `TauCeti.IsSubmodular` with the
  diminishing-returns characterization of `main.tex:116`.
- `submodular_sum_marginalGain_ge`, `submodular_sum_reverse_marginal_le`: submodular sum bounds
  corresponding to Equations (4) and (5) (`main.tex:280,285`).
- `not_isSubmodular_twoStageObj`: concrete counterexample confirming that `twoStageObj` is not
  submodular in general (`main.tex:128`).
- `repSet_gain_eq`, `repSet_card_update_le`: exact gain and cardinality preservation of local
  replacement updates.
- `isSubmodular_extendDummy`, `localGain_extendDummy_dummy`: submodularity and dummy-item
  vanishing on the extended ground set (`main.tex:154,232`).
-/

public section

namespace Papers.arxiv_2309_05183

open Finset
open scoped BigOperators ENNReal

/-! ### 1. Marginal Gain and Submodularity -/

section Submodular

variable {α : Type*}

/-- Marginal gain `Δ(x, A) = f ({x} ∪ A) - f A` of adding `x` to `A` (`main.tex:116`). -/
def marginalGain [DecidableEq α] (f : Finset α → ℝ) (x : α) (A : Finset α) : ℝ :=
  f (insert x A) - f A

/-- Evaluating `marginalGain f x A` as a difference of set-function values. -/
theorem marginalGain_eq_sub [DecidableEq α] (f : Finset α → ℝ) (x : α) (A : Finset α) :
    marginalGain f x A = f (insert x A) - f A := by
  rfl

/-- Reverse marginal gain `Δ(x, A \ {x})` for an element `x ∈ A` equals `f A - f (A \ {x})`. -/
theorem marginalGain_erase_eq_sub [DecidableEq α] (f : Finset α → ℝ) {x : α} {A : Finset α}
    (hx : x ∈ A) : marginalGain f x (A.erase x) = f A - f (A.erase x) := by
  rw [marginalGain_eq_sub, insert_erase hx]

/-- Adding an element already present in `A` yields zero marginal gain. -/
@[simp]
theorem marginalGain_of_mem [DecidableEq α] (f : Finset α → ℝ) {x : α} {A : Finset α}
    (hx : x ∈ A) : marginalGain f x A = 0 := by
  simp only [marginalGain, insert_eq_of_mem hx, sub_self]

/-- Diminishing-returns inequality extracted from `TauCeti.IsSubmodular`. -/
theorem diminishingReturns_of_isSubmodular [DecidableEq α] {f : Finset α → ℝ}
    (hf : TauCeti.IsSubmodular f) {A A' : Finset α} {x : α}
    (hAA' : A ⊆ A') (hx : x ∉ A') :
    marginalGain f x A' ≤ marginalGain f x A := by
  have hsub := hf.apply (insert x A) A'
  have hunion : insert x A ∪ A' = insert x A' := by
    ext y
    simp only [mem_union, mem_insert]
    constructor
    · rintro ((rfl | hy) | hy)
      · exact Or.inl rfl
      · exact Or.inr (hAA' hy)
      · exact Or.inr hy
    · rintro (rfl | hy)
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr hy
  have hinter : insert x A ∩ A' = A := by
    ext y
    simp only [mem_inter, mem_insert]
    constructor
    · rintro ⟨rfl | hy, hy'⟩
      · exact (hx hy').elim
      · exact hy
    · intro hy
      exact ⟨Or.inr hy, hAA' hy⟩
  change f (insert x A ∪ A') + f (insert x A ∩ A') ≤ f (insert x A) + f A' at hsub
  rw [hunion, hinter] at hsub
  simp only [marginalGain]
  linarith

/-- Erasing an element from a larger set yields a smaller marginal contribution. -/
theorem marginalGain_erase_le [DecidableEq α] {f : Finset α → ℝ}
    (hf : TauCeti.IsSubmodular f) {A A' : Finset α} {x : α}
    (hAA' : A ⊆ A') (hx : x ∈ A) :
    f A' - f (A'.erase x) ≤ f A - f (A.erase x) := by
  have hsub : A.erase x ⊆ A'.erase x := erase_subset_erase x hAA'
  have hnot : x ∉ A'.erase x := notMem_erase x A'
  have h := diminishingReturns_of_isSubmodular hf hsub hnot
  simpa only [marginalGain, insert_erase hx, insert_erase (hAA' hx)] using h

private theorem submodular_union_diff_le [DecidableEq α] {f : Finset α → ℝ}
    (hdr : ∀ ⦃A A' : Finset α⦄ ⦃x : α⦄,
      A ⊆ A' → x ∉ A' → marginalGain f x A' ≤ marginalGain f x A)
    {B C : Finset α} (hCB : C ⊆ B) :
    ∀ S : Finset α, Disjoint S B → f (B ∪ S) - f B ≤ f (C ∪ S) - f C := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _
    simp only [union_empty, sub_self, le_rfl]
  | @insert x S hxS ih =>
    intro hdisj
    have hxB : x ∉ B := disjoint_left.mp hdisj (mem_insert_self x S)
    have hdisj' : Disjoint S B := hdisj.mono_left (subset_insert x S)
    have hsub : C ∪ S ⊆ B ∪ S := union_subset_union_left hCB
    have hxBS : x ∉ B ∪ S := by
      simp only [mem_union, not_or]
      exact ⟨hxB, hxS⟩
    have hstep := hdr hsub hxBS
    have hIH := ih hdisj'
    have h1 : B ∪ insert x S = insert x (B ∪ S) := by
      rw [union_comm, insert_union, union_comm]
    have h2 : C ∪ insert x S = insert x (C ∪ S) := by
      rw [union_comm, insert_union, union_comm]
    rw [h1, h2]
    simp only [marginalGain] at hstep
    linarith

/-- Equivalence between `TauCeti.IsSubmodular` and the diminishing-returns condition
of `main.tex:116`. -/
theorem isSubmodular_iff_diminishingReturns [DecidableEq α] (f : Finset α → ℝ) :
    TauCeti.IsSubmodular f ↔
      ∀ ⦃A A' : Finset α⦄ ⦃x : α⦄,
        A ⊆ A' → x ∉ A' → marginalGain f x A' ≤ marginalGain f x A := by
  constructor
  · intro hf A A' x hAA' hx
    exact diminishingReturns_of_isSubmodular hf hAA' hx
  · intro hdr
    rw [TauCeti.isSubmodular_def]
    intro A B
    have h := submodular_union_diff_le hdr (inter_subset_right (s₁ := A) (s₂ := B))
      (A \ B) sdiff_disjoint
    have h1 : B ∪ (A \ B) = A ∪ B := by
      rw [union_sdiff_self_eq_union, union_comm]
    have h2 : (A ∩ B) ∪ (A \ B) = A := by
      rw [union_comm, sdiff_union_inter]
    rw [h1, h2] at h
    change f (A ∪ B) + f (A ∩ B) ≤ f A + f B
    linarith

/-- Submodular upper bound on union increment: `f (O ∪ T) - f T ≤ ∑ x ∈ O, Δ(x, T)`
(`main.tex:280`, Equation (4)). -/
theorem submodular_sum_marginalGain_ge [DecidableEq α] {f : Finset α → ℝ}
    (hf : TauCeti.IsSubmodular f) (O T : Finset α) :
    f (O ∪ T) - f T ≤ ∑ x ∈ O, marginalGain f x T := by
  have haux : ∀ S : Finset α, Disjoint S T →
      f (S ∪ T) - f T ≤ ∑ x ∈ S, marginalGain f x T := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp only [empty_union, sub_self, sum_empty, le_rfl]
    | @insert x S hxS ih =>
      intro hdisj
      have hxT : x ∉ T := disjoint_left.mp hdisj (mem_insert_self x S)
      have hdisj' : Disjoint S T := hdisj.mono_left (subset_insert x S)
      have hxST : x ∉ S ∪ T := by
        simp only [mem_union, not_or]
        exact ⟨hxS, hxT⟩
      have hstep := diminishingReturns_of_isSubmodular hf subset_union_right hxST
      have hIH := ih hdisj'
      rw [insert_union, sum_insert hxS]
      simp only [marginalGain] at hstep hIH ⊢
      linarith
  have h1 := haux (O \ T) sdiff_disjoint
  rw [sdiff_union_self_eq_union] at h1
  have hsum : ∑ x ∈ O, marginalGain f x T = ∑ x ∈ O \ T, marginalGain f x T := by
    symm
    refine sum_subset sdiff_subset ?_
    intro x hxO hxnot
    have hxT : x ∈ T := by
      by_contra h
      exact hxnot (mem_sdiff.mpr ⟨hxO, h⟩)
    exact marginalGain_of_mem f hxT
  rw [hsum]
  exact h1

/-- Submodular bound on reverse marginal gains:
`∑ y ∈ T, Δ(y, T \ {y}) ≤ f T - f ∅` (`main.tex:285`, Equation (5)). -/
theorem submodular_sum_reverse_marginal_le [DecidableEq α] {f : Finset α → ℝ}
    (hf : TauCeti.IsSubmodular f) (T : Finset α) :
    ∑ y ∈ T, marginalGain f y (T.erase y) ≤ f T - f ∅ := by
  have haux : ∀ S : Finset α, S ⊆ T →
      ∑ y ∈ S, marginalGain f y (T.erase y) ≤ f S - f ∅ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      simp only [sum_empty, sub_self, le_rfl]
    | @insert y S hyS ih =>
      intro hsub
      have hSsub : S ⊆ T := (subset_insert y S).trans hsub
      have hSerase : S ⊆ T.erase y := by
        intro z hz
        refine mem_erase.mpr ⟨?_, hSsub hz⟩
        rintro rfl
        exact hyS hz
      have hstep := diminishingReturns_of_isSubmodular hf hSerase (notMem_erase y T)
      have hIH := ih hSsub
      rw [sum_insert hyS]
      simp only [marginalGain] at hstep hIH ⊢
      linarith
  exact haux T Subset.rfl

/-- Fixing a left union `R ↦ f (O ∪ R)` preserves submodularity (`main.tex:304`). -/
theorem isSubmodular_union_left [DecidableEq α] {f : Finset α → ℝ}
    (hf : TauCeti.IsSubmodular f) (O : Finset α) :
    TauCeti.IsSubmodular (fun R : Finset α ↦ f (O ∪ R)) := by
  let hom : LatticeHom (Finset α) (Finset α) :=
    { toFun := fun R ↦ O ∪ R
      map_sup' := fun A B ↦ by
        ext x
        simp only [mem_union]
        tauto
      map_inf' := fun A B ↦ by
        ext x
        simp only [mem_union, mem_inter]
        tauto }
  exact hf.comp_latticeHom hom

end Submodular

/-! ### 2. Two-Stage Objective Function and Optimal Solution -/

section TwoStage

variable {α ι : Type*}

/-- Feasible subsets of `S` of cardinality at most `k`. -/
def feasibleSubsets (k : ℕ) (S : Finset α) : Finset (Finset α) :=
  S.powerset.filter (fun A ↦ A.card ≤ k)

/-- Membership characterization for `feasibleSubsets`. -/
theorem mem_feasibleSubsets {k : ℕ} {S A : Finset α} :
    A ∈ feasibleSubsets k S ↔ A ⊆ S ∧ A.card ≤ k := by
  simp only [feasibleSubsets, mem_filter, mem_powerset]

/-- The empty set is always feasible. -/
@[simp]
theorem empty_mem_feasibleSubsets (k : ℕ) (S : Finset α) :
    (∅ : Finset α) ∈ feasibleSubsets k S :=
  mem_feasibleSubsets.mpr ⟨empty_subset S, Nat.zero_le k⟩

/-- The family of feasible subsets is always nonempty. -/
theorem feasibleSubsets_nonempty (k : ℕ) (S : Finset α) :
    (feasibleSubsets k S).Nonempty :=
  ⟨∅, empty_mem_feasibleSubsets k S⟩

/-- Monotonicity of `feasibleSubsets` in the ambient set `S`. -/
theorem feasibleSubsets_mono (k : ℕ) {S₁ S₂ : Finset α} (h : S₁ ⊆ S₂) :
    feasibleSubsets k S₁ ⊆ feasibleSubsets k S₂ := by
  intro A hA
  rw [mem_feasibleSubsets] at hA ⊢
  exact ⟨hA.1.trans h, hA.2⟩

/-- Best value `max_{A ⊆ S, |A| ≤ k} f(A)` for a single function `f`. -/
def bestValue (f : Finset α → ℝ) (k : ℕ) (S : Finset α) : ℝ :=
  (feasibleSubsets k S).sup' (feasibleSubsets_nonempty k S) f

/-- Every feasible subset `A ⊆ S` with `|A| ≤ k` is bounded above by `bestValue f k S`. -/
theorem le_bestValue (f : Finset α → ℝ) {k : ℕ} {S A : Finset α}
    (hAS : A ⊆ S) (hcard : A.card ≤ k) :
    f A ≤ bestValue f k S :=
  le_sup' f (mem_feasibleSubsets.mpr ⟨hAS, hcard⟩)

/-- There exists a feasible subset `A ⊆ S` with `|A| ≤ k` attaining `bestValue f k S`. -/
theorem exists_eq_bestValue (f : Finset α → ℝ) (k : ℕ) (S : Finset α) :
    ∃ A : Finset α, A ⊆ S ∧ A.card ≤ k ∧ f A = bestValue f k S := by
  obtain ⟨A, hA, hmax⟩ := exists_mem_eq_sup' (feasibleSubsets_nonempty k S) f
  rw [mem_feasibleSubsets] at hA
  exact ⟨A, hA.1, hA.2, hmax.symm⟩

/-- `bestValue f k` is monotone in `S`. -/
@[gcongr]
theorem bestValue_mono (f : Finset α → ℝ) (k : ℕ)
    {S₁ S₂ : Finset α} (h : S₁ ⊆ S₂) :
    bestValue f k S₁ ≤ bestValue f k S₂ := by
  refine sup'_le (feasibleSubsets_nonempty k S₁) f ?_
  intro A hA
  exact le_sup' f (feasibleSubsets_mono k h hA)

/-- Nonnegativity of `bestValue` for a nonnegative set function. -/
theorem bestValue_nonneg {f : Finset α → ℝ} (hf : ∀ A, 0 ≤ f A)
    (k : ℕ) (S : Finset α) : 0 ≤ bestValue f k S :=
  (hf ∅).trans (le_bestValue f (empty_subset S) (Nat.zero_le k))

/-- At `k = 0`, `bestValue f 0 S = f ∅`. -/
@[simp]
theorem bestValue_zero (f : Finset α → ℝ) (S : Finset α) :
    bestValue f 0 S = f ∅ := by
  apply le_antisymm
  · refine sup'_le (feasibleSubsets_nonempty 0 S) f ?_
    intro A hA
    rw [mem_feasibleSubsets] at hA
    have hAe : A = ∅ := card_eq_zero.mp (Nat.eq_zero_of_le_zero hA.2)
    rw [hAe]
  · exact le_bestValue f (empty_subset S) (le_refl 0)

/-- At `S = ∅`, `bestValue f k ∅ = f ∅`. -/
@[simp]
theorem bestValue_empty (f : Finset α → ℝ) (k : ℕ) :
    bestValue f k ∅ = f ∅ := by
  apply le_antisymm
  · refine sup'_le (feasibleSubsets_nonempty k ∅) f ?_
    intro A hA
    rw [mem_feasibleSubsets] at hA
    rw [subset_empty.mp hA.1]
  · exact le_bestValue f (Subset.rfl) (Nat.zero_le k)

/-- The two-stage submodular objective `F(S) = ∑ i, max_{A ⊆ S, |A| ≤ k} f_i(A)`
(`main.tex:121`, Equation (1)). -/
def twoStageObj [Fintype ι] (f : ι → Finset α → ℝ) (k : ℕ) (S : Finset α) : ℝ :=
  ∑ i : ι, bestValue (f i) k S

/-- Sum formula for `twoStageObj`. -/
theorem twoStageObj_eq_sum [Fintype ι] (f : ι → Finset α → ℝ) (k : ℕ)
    (S : Finset α) : twoStageObj f k S = ∑ i : ι, bestValue (f i) k S := by
  rfl

/-- Any family of feasible subsets `T i ⊆ S` with `|T i| ≤ k` yields a lower bound on
`twoStageObj f k S`. -/
theorem sum_le_twoStageObj [Fintype ι] (f : ι → Finset α → ℝ) {k : ℕ}
    {S : Finset α} (T : ι → Finset α) (hsub : ∀ i, T i ⊆ S) (hcard : ∀ i, (T i).card ≤ k) :
    ∑ i : ι, f i (T i) ≤ twoStageObj f k S :=
  sum_le_sum fun i _ ↦ le_bestValue (f i) (hsub i) (hcard i)

/-- The two-stage objective `F` is monotone (`main.tex:220`). -/
@[gcongr]
theorem twoStageObj_mono [Fintype ι] (f : ι → Finset α → ℝ) (k : ℕ)
    {S₁ S₂ : Finset α} (h : S₁ ⊆ S₂) :
    twoStageObj f k S₁ ≤ twoStageObj f k S₂ :=
  sum_le_sum fun i _ ↦ bestValue_mono (f i) k h

/-- Nonnegativity of `twoStageObj` when every `f i` is nonnegative. -/
theorem twoStageObj_nonneg [Fintype ι] {f : ι → Finset α → ℝ}
    (hf : ∀ i A, 0 ≤ f i A) (k : ℕ) (S : Finset α) :
    0 ≤ twoStageObj f k S :=
  sum_nonneg fun i _ ↦ bestValue_nonneg (hf i) k S

/-- At `S = ∅`, `twoStageObj f k ∅ = ∑ i, f i ∅`. -/
@[simp]
theorem twoStageObj_empty [Fintype ι] (f : ι → Finset α → ℝ) (k : ℕ) :
    twoStageObj f k ∅ = ∑ i : ι, f i ∅ := by
  simp only [twoStageObj, bestValue_empty]

/-- Optimal two-stage objective value `max_{S ⊆ Ω, |S| ≤ l} F(S)` (`main.tex:125`, Equation (2)). -/
def twoStageOpt [Fintype α] [Fintype ι]
    (f : ι → Finset α → ℝ) (k l : ℕ) : ℝ :=
  (feasibleSubsets l (Finset.univ : Finset α)).sup'
    (feasibleSubsets_nonempty l Finset.univ) (twoStageObj f k)

/-- Every feasible reduced ground set `O` with `|O| ≤ l` satisfies `F(O) ≤ twoStageOpt f k l`. -/
theorem twoStageObj_le_twoStageOpt [Fintype α] [Fintype ι]
    (f : ι → Finset α → ℝ) {k l : ℕ} {O : Finset α} (hO : O.card ≤ l) :
    twoStageObj f k O ≤ twoStageOpt f k l :=
  le_sup' (twoStageObj f k) (mem_feasibleSubsets.mpr ⟨subset_univ O, hO⟩)

/-- Attainment of `twoStageOpt f k l` by some feasible subset `O` of size at most `l`. -/
theorem exists_eq_twoStageOpt [Fintype α] [Fintype ι]
    (f : ι → Finset α → ℝ) (k l : ℕ) :
    ∃ O : Finset α, O.card ≤ l ∧ twoStageObj f k O = twoStageOpt f k l := by
  obtain ⟨O, hO, hmax⟩ :=
    exists_mem_eq_sup' (feasibleSubsets_nonempty l (Finset.univ : Finset α)) (twoStageObj f k)
  rw [mem_feasibleSubsets] at hO
  exact ⟨O, hO.2, hmax.symm⟩

/-- Predicate for an optimal solution `O ∈ argmax_{S ⊆ Ω, |S| ≤ l} F(S)` (`main.tex:125`). -/
def IsOptimalSolution [Fintype ι]
    (f : ι → Finset α → ℝ) (k l : ℕ) (O : Finset α) : Prop :=
  O.card ≤ l ∧ ∀ S : Finset α, S.card ≤ l → twoStageObj f k S ≤ twoStageObj f k O

/-- An optimal solution satisfies the cardinality constraint `|O| ≤ l`. -/
theorem IsOptimalSolution.card_le [Fintype ι]
    {f : ι → Finset α → ℝ} {k l : ℕ} {O : Finset α}
    (hO : IsOptimalSolution f k l O) : O.card ≤ l :=
  hO.1

/-- An optimal solution maximizes `twoStageObj f k` over all subsets of size at most `l`. -/
theorem IsOptimalSolution.le_of_card_le [Fintype ι]
    {f : ι → Finset α → ℝ} {k l : ℕ} {O : Finset α}
    (hO : IsOptimalSolution f k l O) (S : Finset α) (hS : S.card ≤ l) :
    twoStageObj f k S ≤ twoStageObj f k O :=
  hO.2 S hS

/-- Characterization of `IsOptimalSolution` via `twoStageOpt`. -/
theorem isOptimalSolution_iff_eq_twoStageOpt [Fintype α] [Fintype ι]
    (f : ι → Finset α → ℝ) (k l : ℕ) (O : Finset α) :
    IsOptimalSolution f k l O ↔ O.card ≤ l ∧ twoStageObj f k O = twoStageOpt f k l := by
  constructor
  · rintro ⟨hcard, hmax⟩
    refine ⟨hcard, le_antisymm (twoStageObj_le_twoStageOpt f hcard) ?_⟩
    obtain ⟨S, hScard, hSval⟩ := exists_eq_twoStageOpt f k l
    rw [← hSval]
    exact hmax S hScard
  · rintro ⟨hcard, heq⟩
    refine ⟨hcard, fun S hS ↦ ?_⟩
    rw [heq]
    exact twoStageObj_le_twoStageOpt f hS

/-- Existence of an optimal solution `O` for the two-stage problem. -/
theorem exists_isOptimalSolution [Finite α] [Fintype ι]
    (f : ι → Finset α → ℝ) (k l : ℕ) :
    ∃ O : Finset α, IsOptimalSolution f k l O := by
  let _ := Fintype.ofFinite α
  obtain ⟨O, hcard, heq⟩ := exists_eq_twoStageOpt f k l
  exact ⟨O, (isOptimalSolution_iff_eq_twoStageOpt f k l O).mpr ⟨hcard, heq⟩⟩

/-- Coverage-function helper on a finite universe: `S ↦ |(⋃ x ∈ S, cover x)|` is nonnegative,
monotone, and submodular. -/
private def coverageObj {α β : Type*} [DecidableEq β] (cover : α → Finset β)
    (S : Finset α) : ℝ :=
  ((S.biUnion cover).card : ℝ)

private theorem isSubmodular_coverageObj {α β : Type*} [DecidableEq α] [DecidableEq β]
    (cover : α → Finset β) : TauCeti.IsSubmodular (coverageObj cover) := by
  rw [TauCeti.isSubmodular_def]
  intro A B
  change coverageObj cover (A ∪ B) + coverageObj cover (A ∩ B) ≤
    coverageObj cover A + coverageObj cover B
  simp only [coverageObj]
  have h1 : (A ∪ B).biUnion cover = A.biUnion cover ∪ B.biUnion cover := union_biUnion
  have h2 : (A ∩ B).biUnion cover ⊆ A.biUnion cover ∩ B.biUnion cover := by
    intro u hu
    rw [mem_biUnion] at hu
    obtain ⟨x, hx, hux⟩ := hu
    rw [mem_inter] at hx ⊢
    exact ⟨mem_biUnion.mpr ⟨x, hx.1, hux⟩, mem_biUnion.mpr ⟨x, hx.2, hux⟩⟩
  have hcard : ((A ∪ B).biUnion cover).card + ((A ∩ B).biUnion cover).card ≤
      (A.biUnion cover).card + (B.biUnion cover).card := by
    rw [h1]
    calc
      (A.biUnion cover ∪ B.biUnion cover).card + ((A ∩ B).biUnion cover).card
          ≤ (A.biUnion cover ∪ B.biUnion cover).card +
              (A.biUnion cover ∩ B.biUnion cover).card := Nat.add_le_add_left (card_le_card h2) _
      _ = (A.biUnion cover).card + (B.biUnion cover).card := card_union_add_card_inter _ _
  exact_mod_cast hcard

/-- The two-stage objective `twoStageObj` is not submodular in general, even when every `f i`
is nonnegative, monotone, and submodular (`main.tex:128`). -/
theorem not_isSubmodular_twoStageObj :
    ∃ (f : Fin 1 → Finset (Fin 4) → ℝ),
      (∀ i, TauCeti.IsSubmodular (f i)) ∧
      (∀ i A, 0 ≤ f i A) ∧
      (∀ i, Monotone (f i)) ∧
      ¬ TauCeti.IsSubmodular (twoStageObj f 2) := by
  let cov : Fin 4 → Finset (Fin 10)
    | 0 => {0, 1, 2}
    | 1 => {3, 4, 5}
    | 2 => {0, 3, 6, 7}
    | 3 => {1, 4, 8, 9}
  let f : Fin 1 → Finset (Fin 4) → ℝ := fun _ ↦ coverageObj cov
  refine ⟨f, fun _ ↦ isSubmodular_coverageObj cov, fun _ _ ↦ Nat.cast_nonneg _, ?_, ?_⟩
  · intro _ A B hAB
    simp only [f, coverageObj]
    exact_mod_cast card_le_card (biUnion_subset_biUnion_of_subset_left cov hAB)
  · intro hsub
    let S₁ : Finset (Fin 4) := {0, 1, 2}
    let S₂ : Finset (Fin 4) := {0, 1, 3}
    have h := hsub.apply S₁ S₂
    have hsup : S₁ ⊔ S₂ = ({0, 1, 2, 3} : Finset (Fin 4)) := by decide
    have hinf : S₁ ⊓ S₂ = ({0, 1} : Finset (Fin 4)) := by decide
    rw [hsup, hinf] at h
    have hval1 : twoStageObj f 2 ({0, 1, 2, 3} : Finset (Fin 4)) ≥ 8 := by
      have hle := le_bestValue (f 0) (k := 2) (S := {0, 1, 2, 3}) (A := {2, 3})
        (by decide) (by decide)
      have h8 : f 0 {2, 3} = 8 := by
        simp only [f, coverageObj]
        norm_cast
      simpa only [twoStageObj, Fin.sum_univ_one, h8] using hle
    have hval2 : twoStageObj f 2 ({0, 1} : Finset (Fin 4)) ≥ 6 := by
      have hle := le_bestValue (f 0) (k := 2) (S := {0, 1}) (A := {0, 1})
        (by decide) (by decide)
      have h6 : f 0 {0, 1} = 6 := by
        simp only [f, coverageObj]
        norm_cast
      simpa only [twoStageObj, Fin.sum_univ_one, h6] using hle
    have hle_S1 : twoStageObj f 2 S₁ ≤ 6 := by
      simp only [twoStageObj, Fin.sum_univ_one, bestValue]
      refine sup'_le (feasibleSubsets_nonempty 2 S₁) (f 0) ?_
      intro A hA
      have hcard6 : (A.biUnion cov).card ≤ 6 := by
        revert A hA
        decide
      simp only [f, coverageObj]
      exact_mod_cast hcard6
    have hle_S2 : twoStageObj f 2 S₂ ≤ 6 := by
      simp only [twoStageObj, Fin.sum_univ_one, bestValue]
      refine sup'_le (feasibleSubsets_nonempty 2 S₂) (f 0) ?_
      intro A hA
      have hcard6 : (A.biUnion cov).card ≤ 6 := by
        revert A hA
        decide
      simp only [f, coverageObj]
      exact_mod_cast hcard6
    linarith

end TwoStage

/-! ### 3. Local-Search Gain and Replacement Operator -/

section LocalSearch

variable {α : Type*} [DecidableEq α]

/-- Replacement gain `∇(x, y, A) = f ({x} ∪ A \ {y}) - f A` (`main.tex:131`). -/
def swapGain (f : Finset α → ℝ) (x y : α) (A : Finset α) : ℝ :=
  f (insert x (A.erase y)) - f A

/-- Evaluating `swapGain f x y A` as a difference of set-function values. -/
theorem swapGain_eq_sub (f : Finset α → ℝ) (x y : α) (A : Finset α) :
    swapGain f x y A = f (insert x (A.erase y)) - f A := by
  rfl

/-- Largest possible local-search gain `∇(x, A)` brought by `x` with respect to `A` under
cardinality constraint `k` (`main.tex:133-139`, Equation (3)). -/
def localGain (f : Finset α → ℝ) (k : ℕ) (x : α) (A : Finset α) : ℝ :=
  if x ∈ A then 0
  else if hA : A.Nonempty then
    let bestSwap := A.sup' hA (fun y ↦ swapGain f x y A)
    if A.card < k then max 0 (max bestSwap (marginalGain f x A))
    else if A.card = k then max 0 bestSwap
    else 0
  else
    if A.card < k then max 0 (marginalGain f x A)
    else 0

/-- Replacement set `Rep(x, A) ⊆ A` (either `∅` or a singleton `{y*}`) realizing `localGain`
(`main.tex:143-152`, Equation (4)). -/
noncomputable def repSet (f : Finset α → ℝ) (k : ℕ) (x : α) (A : Finset α) : Finset α :=
  if 0 < localGain f k x A then
    if hA : A.Nonempty then
      let bestSwap := A.sup' hA (fun y ↦ swapGain f x y A)
      if A.card < k ∧ bestSwap < marginalGain f x A then ∅
      else {Classical.choose (exists_mem_eq_sup' hA (fun y ↦ swapGain f x y A))}
    else ∅
  else ∅

/-- `localGain` is always nonnegative. -/
theorem localGain_nonneg (f : Finset α → ℝ) (k : ℕ) (x : α) (A : Finset α) :
    0 ≤ localGain f k x A := by
  unfold localGain
  split_ifs
  · exact le_rfl
  · exact le_max_left _ _
  · exact le_max_left _ _
  · exact le_rfl
  · exact le_max_left _ _
  · exact le_rfl

/-- If `x ∈ A`, then `localGain f k x A = 0`. -/
@[simp]
theorem localGain_of_mem (f : Finset α → ℝ) (k : ℕ) {x : α} {A : Finset α} (hx : x ∈ A) :
    localGain f k x A = 0 := by
  simp only [localGain, hx, ↓reduceIte]

/-- If `0 < localGain f k x A`, then `x ∉ A`. -/
theorem notMem_of_localGain_pos {f : Finset α → ℝ} {k : ℕ} {x : α} {A : Finset α}
    (hpos : 0 < localGain f k x A) : x ∉ A := by
  intro hx
  rw [localGain_of_mem f k hx] at hpos
  exact lt_irrefl 0 hpos

/-- For `x ∉ A`, `|A| ≤ k`, and `y ∈ A`, `swapGain f x y A ≤ localGain f k x A`. -/
theorem swapGain_le_localGain (f : Finset α → ℝ) {k : ℕ} {x y : α} {A : Finset α}
    (hx : x ∉ A) (hcard : A.card ≤ k) (hy : y ∈ A) :
    swapGain f x y A ≤ localGain f k x A := by
  have hA : A.Nonempty := ⟨y, hy⟩
  have hle : swapGain f x y A ≤ A.sup' hA (fun z ↦ swapGain f x z A) :=
    le_sup' (fun z ↦ swapGain f x z A) hy
  unfold localGain
  simp only [hx, ↓reduceIte, hA, ↓reduceDIte]
  rcases lt_or_eq_of_le hcard with hlt | heq
  · simp only [hlt, ↓reduceIte]
    exact hle.trans ((le_max_left _ _).trans (le_max_right _ _))
  · simp only [heq, lt_irrefl, ↓reduceIte]
    exact hle.trans (le_max_right _ _)

/-- For `x ∉ A` and `|A| < k`, `marginalGain f x A ≤ localGain f k x A`. -/
theorem marginalGain_le_localGain (f : Finset α → ℝ) {k : ℕ} {x : α} {A : Finset α}
    (hx : x ∉ A) (hlt : A.card < k) :
    marginalGain f x A ≤ localGain f k x A := by
  unfold localGain
  simp only [hx, ↓reduceIte]
  by_cases hA : A.Nonempty
  · simp only [hA, ↓reduceDIte, hlt, ↓reduceIte]
    exact (le_max_right _ _).trans (le_max_right _ _)
  · simp only [hA, ↓reduceDIte, hlt, ↓reduceIte]
    exact le_max_right _ _

/-- `repSet f k x A` is always a subset of `A`. -/
theorem repSet_subset (f : Finset α → ℝ) (k : ℕ) (x : α) (A : Finset α) :
    repSet f k x A ⊆ A := by
  unfold repSet
  by_cases hpos : 0 < localGain f k x A
  · simp only [hpos, ↓reduceIte]
    by_cases hA : A.Nonempty
    · simp only [hA, ↓reduceDIte]
      split_ifs
      · exact empty_subset A
      · have hmem := (Classical.choose_spec (exists_mem_eq_sup' hA (fun y ↦ swapGain f x y A))).1
        exact singleton_subset_iff.mpr hmem
    · simp only [hA, ↓reduceDIte]
      exact empty_subset A
  · simp only [hpos, ↓reduceIte]
    exact empty_subset A

/-- Replacing `repSet f k x A` by `x` preserves the cardinality constraint `≤ k`
whenever `|A| ≤ k` and `0 < localGain f k x A`. -/
theorem repSet_card_update_le (f : Finset α → ℝ) {k : ℕ} {x : α} {A : Finset α}
    (hcard : A.card ≤ k) (hpos : 0 < localGain f k x A) :
    (insert x (A \ repSet f k x A)).card ≤ k := by
  have hx : x ∉ A := notMem_of_localGain_pos hpos
  unfold repSet
  simp only [hpos, ↓reduceIte]
  by_cases hA : A.Nonempty
  · simp only [hA, ↓reduceDIte]
    by_cases hcmp : A.card < k ∧ A.sup' hA (fun y ↦ swapGain f x y A) < marginalGain f x A
    · rw [ite_eq_left hcmp, sdiff_empty, card_insert_of_notMem hx]
      exact hcmp.1
    · rw [ite_eq_right hcmp]
      let y := Classical.choose (exists_mem_eq_sup' hA (fun y ↦ swapGain f x y A))
      have hy : y ∈ A :=
        (Classical.choose_spec (exists_mem_eq_sup' hA (fun y ↦ swapGain f x y A))).1
      have hx' : x ∉ A \ {y} := fun h ↦ hx (sdiff_subset h)
      rw [card_insert_of_notMem hx', sdiff_singleton_eq_erase, card_erase_of_mem hy]
      have hposA : 1 ≤ A.card := card_pos.mpr hA
      omega
  · simp only [hA, ↓reduceDIte, sdiff_empty]
    have hAe : A = ∅ := not_nonempty_iff_eq_empty.mp hA
    have hlt : A.card < k := by
      by_contra hge
      unfold localGain at hpos
      simp only [hx, hA, hge, ↓reduceIte, ↓reduceDIte] at hpos
      exact lt_irrefl 0 hpos
    rw [hAe] at hlt ⊢
    simp only [insert_empty_eq, card_singleton]
    exact hlt

/-- Replacing `repSet f k x A` by `x` achieves exact utility gain `localGain f k x A`
whenever `|A| ≤ k` and `0 < localGain f k x A`. -/
theorem repSet_gain_eq (f : Finset α → ℝ) {k : ℕ} {x : α} {A : Finset α}
    (hcard : A.card ≤ k) (hpos : 0 < localGain f k x A) :
    f (insert x (A \ repSet f k x A)) - f A = localGain f k x A := by
  have hx : x ∉ A := notMem_of_localGain_pos hpos
  unfold repSet
  simp only [hpos, ↓reduceIte]
  by_cases hA : A.Nonempty
  · simp only [hA, ↓reduceDIte]
    set bestSwap := A.sup' hA (fun y ↦ swapGain f x y A)
    by_cases hcmp : A.card < k ∧ bestSwap < marginalGain f x A
    · rw [ite_eq_left hcmp, sdiff_empty]
      have hlg : localGain f k x A = marginalGain f x A := by
        have hlg_eq : localGain f k x A = max 0 (max bestSwap (marginalGain f x A)) := by
          unfold localGain
          simp only [hx, hA, hcmp.1, ↓reduceIte, ↓reduceDIte, bestSwap]
        rw [max_eq_right (le_of_lt hcmp.2)] at hlg_eq
        rw [hlg_eq] at hpos ⊢
        exact max_eq_right (le_of_lt (by simpa only [lt_max_iff, lt_irrefl, false_or] using hpos))
      rw [hlg, marginalGain_eq_sub]
    · rw [ite_eq_right hcmp]
      let hspec := Classical.choose_spec (exists_mem_eq_sup' hA (fun y ↦ swapGain f x y A))
      let y := Classical.choose (exists_mem_eq_sup' hA (fun y ↦ swapGain f x y A))
      have hyeq : swapGain f x y A = bestSwap := hspec.2.symm
      rw [sdiff_singleton_eq_erase]
      change swapGain f x y A = localGain f k x A
      rw [hyeq]
      rcases lt_or_eq_of_le hcard with hlt | heq
      · have hge : marginalGain f x A ≤ bestSwap := by
          by_contra hlt'
          exact hcmp ⟨hlt, lt_of_not_ge hlt'⟩
        have hlg_eq : localGain f k x A = max 0 (max bestSwap (marginalGain f x A)) := by
          unfold localGain
          simp only [hx, hA, hlt, ↓reduceIte, ↓reduceDIte, bestSwap]
        rw [max_eq_left hge] at hlg_eq
        rw [hlg_eq] at hpos ⊢
        exact (max_eq_right
          (le_of_lt (by simpa only [lt_max_iff, lt_irrefl, false_or] using hpos))).symm
      · have hlg_eq : localGain f k x A = max 0 bestSwap := by
          unfold localGain
          simp only [hx, hA, heq, lt_irrefl, ↓reduceIte, ↓reduceDIte, bestSwap]
        rw [hlg_eq] at hpos ⊢
        exact (max_eq_right
          (le_of_lt (by simpa only [lt_max_iff, lt_irrefl, false_or] using hpos))).symm
  · simp only [hA, ↓reduceDIte, sdiff_empty]
    have hlt : A.card < k := by
      by_contra hge
      unfold localGain at hpos
      simp only [hx, hA, hge, ↓reduceIte, ↓reduceDIte] at hpos
      exact lt_irrefl 0 hpos
    have hlg_eq : localGain f k x A = max 0 (marginalGain f x A) := by
      unfold localGain
      simp only [hx, hA, hlt, ↓reduceIte, ↓reduceDIte]
    rw [hlg_eq] at hpos ⊢
    rw [← marginalGain_eq_sub]
    exact (max_eq_right
      (le_of_lt (by simpa only [lt_max_iff, lt_irrefl, false_or] using hpos))).symm

end LocalSearch

/-! ### 4. Extended Ground Set with Dummy Items -/

section DummyExtension

variable {Ω : Type*} {l : ℕ}

/-- Extract the real items of `Ω` from a subset of the extended ground set `Ω ⊕ Fin l`. -/
noncomputable def realItems (A : Finset (Ω ⊕ Fin l)) : Finset Ω :=
  A.preimage Sum.inl (Set.injOn_of_injective Sum.inl_injective)

/-- Embed a subset of `Ω` into the extended ground set `Ω ⊕ Fin l`. -/
def embedReal (A : Finset Ω) : Finset (Ω ⊕ Fin l) :=
  A.map ⟨Sum.inl, Sum.inl_injective⟩

/-- Membership characterization for `realItems`. -/
@[simp]
theorem mem_realItems {A : Finset (Ω ⊕ Fin l)} {x : Ω} :
    x ∈ realItems A ↔ Sum.inl x ∈ A :=
  mem_preimage

/-- Membership characterization for `embedReal`. -/
@[simp]
theorem mem_embedReal {A : Finset Ω} {z : Ω ⊕ Fin l} :
    z ∈ embedReal (l := l) A ↔ ∃ x ∈ A, Sum.inl x = z :=
  mem_map

/-- `realItems` is left inverse to `embedReal`. -/
@[simp]
theorem realItems_embedReal (A : Finset Ω) :
    realItems (embedReal (l := l) A) = A := by
  ext x
  simp only [mem_realItems, mem_embedReal, Sum.inl.injEq, exists_eq_right]

/-- `embedReal` preserves cardinality. -/
@[simp]
theorem card_embedReal (A : Finset Ω) : (embedReal (l := l) A).card = A.card :=
  card_map _

/-- `embedReal` is monotone under set inclusion. -/
theorem embedReal_mono {A B : Finset Ω} (h : A ⊆ B) :
    embedReal (l := l) A ⊆ embedReal (l := l) B :=
  map_subset_map.mpr h

/-- `realItems` does not increase cardinality. -/
theorem card_realItems_le (A : Finset (Ω ⊕ Fin l)) :
    (realItems A).card ≤ A.card := by
  have h : embedReal (l := l) (realItems A) ⊆ A := by
    intro z hz
    rw [mem_embedReal] at hz
    obtain ⟨x, hx, rfl⟩ := hz
    exact mem_realItems.mp hx
  rw [← card_embedReal (l := l) (realItems A)]
  exact card_le_card h

/-- `realItems` of the empty set is empty. -/
@[simp]
theorem realItems_empty :
    realItems (∅ : Finset (Ω ⊕ Fin l)) = ∅ := by
  ext x
  simp only [mem_realItems, notMem_empty]

/-- Inserting a dummy item leaves `realItems` unchanged. -/
@[simp]
theorem realItems_insert_inr [DecidableEq Ω] (d : Fin l) (A : Finset (Ω ⊕ Fin l)) :
    realItems (insert (Sum.inr d) A) = realItems A := by
  ext x
  simp only [mem_realItems, mem_insert, reduceCtorEq, false_or]

/-- Inserting a real item inserts it into `realItems`. -/
@[simp]
theorem realItems_insert_inl [DecidableEq Ω] (x : Ω) (A : Finset (Ω ⊕ Fin l)) :
    realItems (insert (Sum.inl x) A) = insert x (realItems A) := by
  ext y
  simp only [mem_realItems, mem_insert, Sum.inl.injEq]

/-- `realItems` is monotone under set inclusion. -/
theorem realItems_mono {A B : Finset (Ω ⊕ Fin l)} (h : A ⊆ B) :
    realItems A ⊆ realItems B := fun _ hx ↦ mem_realItems.mpr (h (mem_realItems.mp hx))

/-- `realItems` as a lattice homomorphism `Finset (Ω ⊕ Fin l) → Finset Ω`. -/
noncomputable def realItemsLatticeHom [DecidableEq Ω] :
    LatticeHom (Finset (Ω ⊕ Fin l)) (Finset Ω) where
  toFun := realItems
  map_sup' A B := by
    ext x
    simp only [mem_realItems, mem_union]
  map_inf' A B := by
    ext x
    simp only [mem_realItems, mem_inter]

/-- Extension of `f : Finset Ω → ℝ` to `Ω ⊕ Fin l` ignoring dummy items (`main.tex:154`). -/
noncomputable def extendDummy (f : Finset Ω → ℝ) (A : Finset (Ω ⊕ Fin l)) : ℝ :=
  f (realItems A)

/-- Evaluation of `extendDummy` on any extended subset via `realItems`. -/
theorem extendDummy_eq (f : Finset Ω → ℝ) (A : Finset (Ω ⊕ Fin l)) :
    extendDummy f A = f (realItems A) := by
  rfl

/-- On embedded real subsets, `extendDummy f` recovers `f`. -/
@[simp]
theorem extendDummy_embedReal (f : Finset Ω → ℝ) (A : Finset Ω) :
    extendDummy f (embedReal (l := l) A) = f A := by
  simp only [extendDummy, realItems_embedReal]

/-- Every dummy item has identically zero marginal gain (`main.tex:154`). -/
@[simp]
theorem marginalGain_extendDummy_dummy [DecidableEq Ω] (f : Finset Ω → ℝ)
    (d : Fin l) (A : Finset (Ω ⊕ Fin l)) :
    marginalGain (extendDummy f) (Sum.inr d) A = 0 := by
  simp only [marginalGain, extendDummy, realItems_insert_inr, sub_self]

/-- Extending `f` by dummy items preserves `TauCeti.IsSubmodular`. -/
theorem isSubmodular_extendDummy [DecidableEq Ω] {f : Finset Ω → ℝ}
    (hf : TauCeti.IsSubmodular f) :
    TauCeti.IsSubmodular (extendDummy (l := l) f) :=
  hf.comp_latticeHom realItemsLatticeHom

/-- Extending `f` by dummy items preserves nonnegativity. -/
theorem extendDummy_nonneg {f : Finset Ω → ℝ} (hf : ∀ A, 0 ≤ f A)
    (A : Finset (Ω ⊕ Fin l)) : 0 ≤ extendDummy f A :=
  hf (realItems A)

/-- Extending `f` by dummy items preserves monotonicity. -/
theorem extendDummy_monotone {f : Finset Ω → ℝ} (hf : Monotone f) :
    Monotone (extendDummy (l := l) f) :=
  fun _ _ h ↦ hf (realItems_mono h)

/-- If every item in `A` has nonnegative reverse marginal contribution, then every dummy item
has zero local-search gain `∇(d, A) = 0` (`main.tex:232`). -/
theorem localGain_extendDummy_dummy [DecidableEq Ω] (f : Finset Ω → ℝ) (k : ℕ)
    (d : Fin l) {A : Finset (Ω ⊕ Fin l)}
    (htrim : ∀ y ∈ A, 0 ≤ extendDummy f A - extendDummy f (A.erase y)) :
    localGain (extendDummy f) k (Sum.inr d) A = 0 := by
  apply le_antisymm _ (localGain_nonneg _ _ _ _)
  unfold localGain
  by_cases hmem : Sum.inr d ∈ A
  · simp only [hmem, ↓reduceIte, le_rfl]
  · simp only [hmem, ↓reduceIte]
    have hswap : ∀ y ∈ A, swapGain (extendDummy f) (Sum.inr d) y A ≤ 0 := by
      intro y hy
      simp only [swapGain, extendDummy, realItems_insert_inr]
      have h := htrim y hy
      simp only [extendDummy] at h
      linarith
    by_cases hA : A.Nonempty
    · simp only [hA, ↓reduceDIte]
      have hsup : A.sup' hA (fun y ↦ swapGain (extendDummy f) (Sum.inr d) y A) ≤ 0 :=
        sup'_le hA _ hswap
      split_ifs
      · simp only [marginalGain_extendDummy_dummy, max_le_iff, le_rfl, hsup, and_self]
      · simp only [max_le_iff, le_rfl, hsup, and_self]
      · exact le_rfl
    · simp only [hA, ↓reduceDIte]
      split_ifs
      · simp only [marginalGain_extendDummy_dummy, max_self, le_rfl]
      · exact le_rfl

/-- Removing dummy items from `S` leaves the two-stage objective value unchanged
(`main.tex:154`). -/
theorem twoStageObj_extendDummy {ι : Type*} [Fintype ι]
    (f : ι → Finset Ω → ℝ) (k : ℕ) (S : Finset (Ω ⊕ Fin l)) :
    twoStageObj (fun i ↦ extendDummy (f i)) k S = twoStageObj f k (realItems S) := by
  refine sum_congr rfl fun i _ ↦ le_antisymm ?_ ?_
  · refine sup'_le (feasibleSubsets_nonempty k S) (extendDummy (f i)) ?_
    intro A hA
    rw [mem_feasibleSubsets] at hA
    exact le_bestValue (f i) (realItems_mono hA.1) ((card_realItems_le A).trans hA.2)
  · refine sup'_le (feasibleSubsets_nonempty k (realItems S)) (f i) ?_
    intro A hA
    rw [mem_feasibleSubsets] at hA
    have hsub : embedReal (l := l) A ⊆ S := by
      intro z hz
      rw [mem_embedReal] at hz
      obtain ⟨x, hx, rfl⟩ := hz
      exact mem_realItems.mp (hA.1 hx)
    have hcard : (embedReal (l := l) A).card ≤ k := by
      simpa only [card_embedReal] using hA.2
    simpa only [extendDummy_embedReal] using le_bestValue (extendDummy (f i)) hsub hcard

end DummyExtension

/-! ### 5. Finite Real Expectation over `PMF` -/

section Expectation

variable {α β : Type*}

/-- Real-valued expectation `𝔼_{a ~ μ}[g a]` over a finite probability mass function `μ`. -/
noncomputable def pmfExpect [Fintype α] (μ : PMF α) (g : α → ℝ) : ℝ :=
  ∑ a : α, (μ a).toReal * g a

/-- Expectation under a point mass `PMF.pure a` evaluates `g a`. -/
@[simp]
theorem pmfExpect_pure [Fintype α] (a : α) (g : α → ℝ) :
    pmfExpect (PMF.pure a) g = g a := by
  classical
  simp only [pmfExpect, PMF.pure_apply]
  rw [sum_eq_single a]
  · simp only [↓reduceIte, ENNReal.toReal_one, one_mul]
  · intro b _ hb
    simp only [hb, ↓reduceIte, ENNReal.toReal_zero, zero_mul]
  · intro h
    exact (h (mem_univ a)).elim

/-- Expectation of a constant function equals that constant. -/
@[simp]
theorem pmfExpect_const [Fintype α] (μ : PMF α) (c : ℝ) :
    pmfExpect μ (fun _ ↦ c) = c := by
  simp only [pmfExpect, ← sum_mul, Cslib.Probability.PMF.sum_toReal, one_mul]

/-- Pushforward law for `pmfExpect` under `PMF.map`. -/
theorem pmfExpect_map [Fintype α] [Fintype β] (μ : PMF α) (h : α → β) (g : β → ℝ) :
    pmfExpect (μ.map h) g = pmfExpect μ (fun a ↦ g (h a)) :=
  Cslib.Probability.PMF.sum_map_mul μ h g

/-- Tower property for `pmfExpect` under `PMF.bind`. -/
theorem pmfExpect_bind [Fintype α] [Fintype β] (μ : PMF α) (k : α → PMF β) (g : β → ℝ) :
    pmfExpect (μ.bind k) g = pmfExpect μ (fun a ↦ pmfExpect (k a) g) :=
  Cslib.Probability.PMF.sum_bind_mul μ k g

/-- Additivity of `pmfExpect`. -/
theorem pmfExpect_add [Fintype α] (μ : PMF α) (g₁ g₂ : α → ℝ) :
    pmfExpect μ (fun a ↦ g₁ a + g₂ a) = pmfExpect μ g₁ + pmfExpect μ g₂ := by
  simp only [pmfExpect, mul_add, sum_add_distrib]

/-- Linearity of `pmfExpect` with respect to subtraction. -/
theorem pmfExpect_sub [Fintype α] (μ : PMF α) (g₁ g₂ : α → ℝ) :
    pmfExpect μ (fun a ↦ g₁ a - g₂ a) = pmfExpect μ g₁ - pmfExpect μ g₂ := by
  simp only [pmfExpect, mul_sub, sum_sub_distrib]

/-- Scalar homogeneity of `pmfExpect`. -/
theorem pmfExpect_const_mul [Fintype α] (μ : PMF α) (c : ℝ) (g : α → ℝ) :
    pmfExpect μ (fun a ↦ c * g a) = c * pmfExpect μ g := by
  simp only [pmfExpect, mul_left_comm _ c, ← mul_sum]

/-- Commutation of `pmfExpect` with finite sums. -/
theorem pmfExpect_sum [Fintype α] {ι : Type*} (μ : PMF α) (s : Finset ι) (g : ι → α → ℝ) :
    pmfExpect μ (fun a ↦ ∑ i ∈ s, g i a) = ∑ i ∈ s, pmfExpect μ (g i) := by
  simp only [pmfExpect, mul_sum]
  exact sum_comm

/-- Monotonicity of `pmfExpect` from pointwise comparison on the support of `μ`. -/
theorem pmfExpect_mono_of_support [Fintype α] {μ : PMF α} {g₁ g₂ : α → ℝ}
    (h : ∀ a ∈ μ.support, g₁ a ≤ g₂ a) :
    pmfExpect μ g₁ ≤ pmfExpect μ g₂ := by
  refine sum_le_sum fun a _ ↦ ?_
  by_cases ha : a ∈ μ.support
  · exact mul_le_mul_of_nonneg_left (h a ha) ENNReal.toReal_nonneg
  · have hzero : μ a = 0 := by simpa only [PMF.mem_support_iff, not_not] using ha
    simp only [hzero, ENNReal.toReal_zero, zero_mul, le_rfl]

/-- Pointwise monotonicity of `pmfExpect`. -/
theorem pmfExpect_mono [Fintype α] {μ : PMF α} {g₁ g₂ : α → ℝ} (h : ∀ a, g₁ a ≤ g₂ a) :
    pmfExpect μ g₁ ≤ pmfExpect μ g₂ :=
  pmfExpect_mono_of_support fun a _ ↦ h a

/-- Nonnegativity of `pmfExpect` for a nonnegative integrand. -/
theorem pmfExpect_nonneg [Fintype α] {μ : PMF α} {g : α → ℝ} (h : ∀ a, 0 ≤ g a) :
    0 ≤ pmfExpect μ g := by
  simpa only [pmfExpect_const] using pmfExpect_mono (μ := μ) h

/-- Expectation under `Cslib.Probability.PMF.uniformOfFinset` equals the uniform average
over the finset. -/
theorem pmfExpect_uniformOfFinset [Fintype α] (s : Finset α) (hs : s.Nonempty) (g : α → ℝ) :
    pmfExpect (Cslib.Probability.PMF.uniformOfFinset s hs) g =
      (1 / (s.card : ℝ)) * ∑ x ∈ s, g x := by
  classical
  simp only [pmfExpect, Cslib.Probability.PMF.uniformOfFinset_apply]
  rw [mul_sum]
  have h1 : ∑ a : α, (if a ∈ s then (s.card : ℝ≥0∞)⁻¹ else 0).toReal * g a =
      ∑ a ∈ s, (s.card : ℝ)⁻¹ * g a := by
    rw [← sum_subset (subset_univ s)]
    · refine sum_congr rfl fun a ha ↦ ?_
      simp only [ha, ↓reduceIte, ENNReal.toReal_inv, ENNReal.toReal_natCast]
    · intro a _ ha
      simp only [ha, ↓reduceIte, ENNReal.toReal_zero, zero_mul]
  rw [h1]
  refine sum_congr rfl fun x _ ↦ ?_
  rw [one_div]

end Expectation

end Papers.arxiv_2309_05183
