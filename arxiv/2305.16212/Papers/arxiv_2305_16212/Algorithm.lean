module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kenny Ballou, Elena Sherman, "Minimally
   Comparing Relational Abstract Domains", arXiv:2305.16212, https://arxiv.org/abs/2305.16212,
   DOI: https://doi.org/10.1007/978-3-031-45332-8_8. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Order.Closure
public import Mathlib.Order.FixedPoints
public import Papers.arxiv_2305_16212.Defs

import Cslib.Foundations.Order.FixedPoints
import CslibFrontier.Foundations.Order.FiniteFixedPoint
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.SDiff
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Set.Finite.Basic
import Mathlib.Tactic.Linarith

/-!
# Termination, Correctness, Fixed-Point Equivalence, and Counterexamples for Algorithm 1

This module analyzes Algorithm 1 (`CommonVarSet`,
`main.tex:466–589`) and Equation (1) (`\label{probDef}`, `main.tex:456–462`) from Kenny Ballou and
Elena Sherman, *"Minimally Comparing Relational Abstract Domains"* (`arXiv:2305.16212`).

## Main results

- **Counterexamples to literal hypotheses**:
  - `termination_counterexample_empty` and `termination_counterexample_nonempty`: show that the
    literal `Require` / proof assumptions (`V(I₁) = V(I₂)` finite and `V(Δ(Iᵢ, X)) ⊆ V(Iᵢ)`) do
    not imply termination of Algorithm 1 without a progress/extensivity assumption.
  - `fixedPoint_counterexample_non_idempotent` and `fixedPoint_counterexample_non_additive`: show
    that boundedness and extensivity alone do not ensure Algorithm 1's output solves Equation (1)
    without both idempotence and finite additivity.
- **Termination and `Ensure` postcondition (`main.tex:471, 572–589`)**:
  - `terminates_of_weaklyExtensive`, `commonVarSetState_eq_s1_s2`, and
    `terminates_in_card_of_extensive`.
- **Equation (1) correctness, minimality, and order-theoretic fixed points**:
  - `commonVarSet_isFixedPoint` and `commonVarSet_isMinimal`.
  - `toSub_commonVarSet_eq_nextFixed`, `toSub_commonVarSet_eq_lfp`, and
    `toSub_commonVarSet_eq_iterate_card`, connecting Algorithm 1 to `OrderHom.nextFixed`
    (`Cslib.Foundations.Order.FixedPoints`), `OrderHom.lfp` (`Mathlib.Order.FixedPoints`), and
    finite Kleene iteration (`CslibFrontier.Foundations.Order.FiniteFixedPoint`).
  - `commonVarSet_mono_operators`, `commonVarSet_worst_case_full`, `commonVarSet_best_case_empty`.
  - `fullSetCommonVarSet_isMinimal` for general (non-additive) `ClosureOperator`s.
-/

public section

namespace Papers.arxiv_2305_16212

/-! ### Part A: Counterexamples to the literal `Require` / proof hypotheses -/

/-- Counterexample 1 to the literal termination claim (`main.tex:470, 572–589`):
even when `U = {0, 1}` is finite and both `f₁, f₂` satisfy `BoundedBy U`, `AdditiveOn U`, and
`IdempotentOn U`, allowing `f₂ X = ∅` (the "best case" mentioned at `main.tex:447`) causes
Algorithm 1 to loop forever on `dv₁ = dv₂ = {0}`. -/
theorem termination_counterexample_empty :
    let U : Finset (Fin 2) := {0, 1}
    let f₁ : Finset (Fin 2) → Finset (Fin 2) := fun X ↦ X ∩ {0}
    let f₂ : Finset (Fin 2) → Finset (Fin 2) := fun _ ↦ ∅
    BoundedBy U f₁ ∧ BoundedBy U f₂ ∧
      AdditiveOn U f₁ ∧ IdempotentOn U f₁ ∧
      AdditiveOn U f₂ ∧ IdempotentOn U f₂ ∧
      ¬ Terminates f₁ f₂ {0} {0} := by
  intro U f₁ f₂
  have hmem : ∀ a : Fin 2, a ∈ U := by decide
  have hb₁ : BoundedBy U f₁ := boundedBy_iff.mpr fun _ a _ ↦ hmem a
  have hb₂ : BoundedBy U f₂ := boundedBy_iff.mpr fun _ ↦ Finset.empty_subset _
  have ha₁ : AdditiveOn U f₁ := additiveOn_iff.mpr fun X _ Y _ ↦ by
    simp [f₁, Finset.union_inter_distrib_right]
  have hi₁ : IdempotentOn U f₁ := idempotentOn_iff.mpr fun X _ ↦ by
    ext a
    simp [f₁]
  have ha₂ : AdditiveOn U f₂ := additiveOn_iff.mpr fun _ _ _ _ ↦ by
    simp [f₂]
  have hi₂ : IdempotentOn U f₂ := idempotentOn_iff.mpr fun _ _ ↦ by
    simp [f₂]
  refine ⟨hb₁, hb₂, ha₁, hi₁, ha₂, hi₂, ?_⟩
  have hinv : ∀ k, (runFuel f₁ f₂ {0} {0} k).s1 = {0} ∧ (runFuel f₁ f₂ {0} {0} k).s2 = ∅ := by
    intro k
    induction k with
    | zero =>
      simp [f₁, f₂]
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      have hss : (runFuel f₁ f₂ {0} {0} k).s2 ⊂ (runFuel f₁ f₂ {0} {0} k).s1 := by
        rw [h1, h2]
        exact Finset.empty_ssubset.mpr (Finset.singleton_nonempty 0)
      rw [runFuel_succ, step_of_ssubset_left hss]
      simp [h1, h2, f₂]
  rw [terminates_iff]
  rintro ⟨k, hk⟩
  obtain ⟨h1, h2⟩ := hinv k
  rw [h1, h2] at hk
  exact Finset.singleton_ne_empty (0 : Fin 2) hk

/-- Counterexample 2 to the literal termination claim (`main.tex:470, 572–589`):
even when BOTH `f₁` and `f₂` are bounded, additive, idempotent, and return nonempty subsets on
every nonempty input, Algorithm 1 can still diverge if `f₂` drops the queried variable `0`. -/
theorem termination_counterexample_nonempty :
    let U : Finset (Fin 2) := {0, 1}
    let f₁ : Finset (Fin 2) → Finset (Fin 2) := fun X ↦ if X.Nonempty then {0, 1} else ∅
    let f₂ : Finset (Fin 2) → Finset (Fin 2) := fun X ↦ if X.Nonempty then {1} else ∅
    BoundedBy U f₁ ∧ BoundedBy U f₂ ∧
      (∀ X, X.Nonempty → (f₁ X).Nonempty ∧ (f₂ X).Nonempty) ∧
      AdditiveOn U f₁ ∧ IdempotentOn U f₁ ∧
      AdditiveOn U f₂ ∧ IdempotentOn U f₂ ∧
      ¬ Terminates f₁ f₂ {0} {0} := by
  intro U f₁ f₂
  have hmem : ∀ a : Fin 2, a ∈ U := by decide
  have hb₁ : BoundedBy U f₁ := boundedBy_iff.mpr fun _ a _ ↦ hmem a
  have hb₂ : BoundedBy U f₂ := boundedBy_iff.mpr fun _ a _ ↦ hmem a
  have hne : ∀ X, X.Nonempty → (f₁ X).Nonempty ∧ (f₂ X).Nonempty := by
    intro X hX
    simp [f₁, f₂, hX]
  have ha₁ : AdditiveOn U f₁ := additiveOn_iff.mpr fun X _ Y _ ↦ by
    by_cases hX : X.Nonempty <;> by_cases hY : Y.Nonempty <;>
      simp [f₁, hX, hY, Finset.union_nonempty]
  have hi₁ : IdempotentOn U f₁ := idempotentOn_iff.mpr fun X _ ↦ by
    by_cases hX : X.Nonempty <;> simp [f₁, hX]
  have ha₂ : AdditiveOn U f₂ := additiveOn_iff.mpr fun X _ Y _ ↦ by
    by_cases hX : X.Nonempty <;> by_cases hY : Y.Nonempty <;>
      simp [f₂, hX, hY, Finset.union_nonempty]
  have hi₂ : IdempotentOn U f₂ := idempotentOn_iff.mpr fun X _ ↦ by
    by_cases hX : X.Nonempty <;> simp [f₂, hX]
  refine ⟨hb₁, hb₂, hne, ha₁, hi₁, ha₂, hi₂, ?_⟩
  have hinv : ∀ k,
      (runFuel f₁ f₂ {0} {0} k).s1 = {0, 1} ∧ (runFuel f₁ f₂ {0} {0} k).s2 = {1} := by
    intro k
    induction k with
    | zero =>
      simp [f₁, f₂]
    | succ k ih =>
      obtain ⟨h1, h2⟩ := ih
      have hss : (runFuel f₁ f₂ {0} {0} k).s2 ⊂ (runFuel f₁ f₂ {0} {0} k).s1 := by
        rw [h1, h2]
        decide
      rw [runFuel_succ, step_of_ssubset_left hss]
      have hdiff : ({0, 1} : Finset (Fin 2)) \ {1} = {0} := by decide
      simp [h1, h2, hdiff, f₂]
  rw [terminates_iff]
  rintro ⟨k, hk⟩
  obtain ⟨h1, h2⟩ := hinv k
  rw [h1, h2] at hk
  have h0 : (0 : Fin 2) ∈ ({0, 1} : Finset (Fin 2)) := by decide
  rw [hk] at h0
  revert h0
  decide

/-- Counterexample showing that without idempotence (`IdempotentOn`), Algorithm 1 terminates on
bounded, extensive, additive operators yet its output fails Equation (1) (`main.tex:456–458,
498–504`). -/
theorem fixedPoint_counterexample_non_idempotent :
    let U : Finset (Fin 3) := {0, 1, 2}
    let f₁ : Finset (Fin 3) → Finset (Fin 3) :=
      fun X ↦ X ∪ (if 0 ∈ X then {1} else ∅) ∪ (if 1 ∈ X then {2} else ∅)
    let f₂ : Finset (Fin 3) → Finset (Fin 3) := id
    BoundedBy U f₁ ∧ ExtensiveOn U f₁ ∧ AdditiveOn U f₁ ∧
      BoundedBy U f₂ ∧ ExtensiveOn U f₂ ∧ AdditiveOn U f₂ ∧ IdempotentOn U f₂ ∧
      commonVarSet U f₁ f₂ {0} {0} = {0, 1} ∧
      ¬ IsCommonVarFixedPoint f₁ f₂ (commonVarSet U f₁ f₂ {0} {0}) := by
  intro U f₁ f₂
  have hmem : ∀ a : Fin 3, a ∈ U := by decide
  have hUall : ∀ X : Finset (Fin 3), X ⊆ U := fun _ a _ ↦ hmem a
  have hb₁ : BoundedBy U f₁ := boundedBy_iff.mpr fun X ↦ hUall (f₁ X)
  have he₁ : ExtensiveOn U f₁ := extensiveOn_iff.mpr fun X _ x hx ↦ by
    simp [f₁, hx]
  have ha₁ : AdditiveOn U f₁ := additiveOn_iff.mpr fun X _ Y _ ↦ by
    ext a
    by_cases h0X : (0 : Fin 3) ∈ X <;> by_cases h0Y : (0 : Fin 3) ∈ Y <;>
      by_cases h1X : (1 : Fin 3) ∈ X <;> by_cases h1Y : (1 : Fin 3) ∈ Y <;>
      simp [f₁, h0X, h0Y, h1X, h1Y]
  have hb₂ : BoundedBy U f₂ := boundedBy_iff.mpr fun X ↦ hUall (f₂ X)
  have he₂ : ExtensiveOn U f₂ := extensiveOn_iff.mpr fun _ _ ↦ Finset.Subset.rfl
  have ha₂ : AdditiveOn U f₂ := additiveOn_iff.mpr fun _ _ _ _ ↦ rfl
  have hi₂ : IdempotentOn U f₂ := idempotentOn_iff.mpr fun _ _ ↦ rfl
  have hstep1 : runFuel f₁ f₂ {0} {0} 1 =
      { s1 := {0, 1}, s2 := {0, 1}, iterations := 1, calls1 := 1, calls2 := 2 } := by
    have h0 : initState f₁ f₂ {0} {0} =
        { s1 := {0, 1}, s2 := {0}, iterations := 0, calls1 := 1, calls2 := 1 } := by
      ext a <;> simp [f₁, f₂]
    have hss : ({0} : Finset (Fin 3)) ⊂ {0, 1} := by decide
    rw [runFuel_succ, runFuel_zero, h0, step_of_ssubset_left hss]
    ext a <;> simp [f₂]
  have hout : commonVarSet U f₁ f₂ {0} {0} = {0, 1} := by
    rw [commonVarSet_eq_s1, commonVarSetState_eq_runFuel]
    have h1eq : (runFuel f₁ f₂ {0} {0} 1).s1 = (runFuel f₁ f₂ {0} {0} 1).s2 := by
      rw [hstep1]
    have hle : 1 ≤ 2 * U.card := by decide
    rw [runFuel_eq_of_eq h1eq hle, hstep1]
  refine ⟨hb₁, he₁, ha₁, hb₂, he₂, ha₂, hi₂, hout, ?_⟩
  rw [hout, isCommonVarFixedPoint_iff]
  rintro ⟨hfp, _⟩
  have h2 : (2 : Fin 3) ∈ f₁ {0, 1} := by simp [f₁]
  rw [← hfp] at h2
  revert h2
  decide

/-- Counterexample showing that without additivity (`AdditiveOn`), Algorithm 1 terminates on
genuine closure operators (bounded, extensive, monotone, and idempotent) yet its output fails
Equation (1) (`main.tex:456–458, 498–504`). -/
theorem fixedPoint_counterexample_non_additive :
    let U : Finset (Fin 3) := {0, 1, 2}
    let f₁ : Finset (Fin 3) → Finset (Fin 3) :=
      fun X ↦ if ({0, 1} : Finset (Fin 3)) ⊆ X then {0, 1, 2} else X
    let f₂ : Finset (Fin 3) → Finset (Fin 3) := id
    BoundedBy U f₁ ∧ ExtensiveOn U f₁ ∧ MonotoneOnSubsets U f₁ ∧ IdempotentOn U f₁ ∧
      BoundedBy U f₂ ∧ ExtensiveOn U f₂ ∧ MonotoneOnSubsets U f₂ ∧ IdempotentOn U f₂ ∧
      commonVarSet U f₁ f₂ {0} {1} = {0, 1} ∧
      ¬ IsCommonVarFixedPoint f₁ f₂ (commonVarSet U f₁ f₂ {0} {1}) := by
  intro U f₁ f₂
  have hmem : ∀ a : Fin 3, a ∈ U := by decide
  have hUall : ∀ X : Finset (Fin 3), X ⊆ U := fun _ a _ ↦ hmem a
  have hb₁ : BoundedBy U f₁ := boundedBy_iff.mpr fun X ↦ hUall (f₁ X)
  have he₁ : ExtensiveOn U f₁ := extensiveOn_iff.mpr fun X _ ↦ by
    by_cases h : ({0, 1} : Finset (Fin 3)) ⊆ X
    · simp only [f₁, h, ↓reduceIte]
      exact hUall X
    · simp [f₁, h]
  have hm₁ : MonotoneOnSubsets U f₁ := monotoneOnSubsets_iff.mpr fun X _ Y _ hXY ↦ by
    by_cases hX : ({0, 1} : Finset (Fin 3)) ⊆ X
    · have hY : ({0, 1} : Finset (Fin 3)) ⊆ Y := hX.trans hXY
      simp [f₁, hX, hY]
    · by_cases hY : ({0, 1} : Finset (Fin 3)) ⊆ Y
      · simp only [f₁, hX, hY, ↓reduceIte]
        exact hUall X
      · simp [f₁, hX, hY, hXY]
  have hi₁ : IdempotentOn U f₁ := idempotentOn_iff.mpr fun X _ ↦ by
    by_cases hX : ({0, 1} : Finset (Fin 3)) ⊆ X <;> simp [f₁, hX]
  have hb₂ : BoundedBy U f₂ := boundedBy_iff.mpr fun X ↦ hUall (f₂ X)
  have he₂ : ExtensiveOn U f₂ := extensiveOn_iff.mpr fun _ _ ↦ Finset.Subset.rfl
  have hm₂ : MonotoneOnSubsets U f₂ := monotoneOnSubsets_iff.mpr fun _ _ _ _ hXY ↦ hXY
  have hi₂ : IdempotentOn U f₂ := idempotentOn_iff.mpr fun _ _ ↦ rfl
  have hstep1 : runFuel f₁ f₂ {0} {1} 1 =
      { s1 := {0, 1}, s2 := {0, 1}, iterations := 1, calls1 := 2, calls2 := 2 } := by
    have h0 : initState f₁ f₂ {0} {1} =
        { s1 := {0}, s2 := {1}, iterations := 0, calls1 := 1, calls2 := 1 } := by
      have hn : ¬ ({0, 1} : Finset (Fin 3)) ⊆ {0} := by decide
      ext a <;> simp [f₁, f₂, hn]
    have hne : ({0} : Finset (Fin 3)) ≠ {1} := by decide
    have h1 : ¬ ({1} : Finset (Fin 3)) ⊂ {0} := by decide
    have h2 : ¬ ({0} : Finset (Fin 3)) ⊂ {1} := by decide
    rw [runFuel_succ, runFuel_zero, h0, step_of_incomp hne h1 h2]
    have hd1 : ({1} : Finset (Fin 3)) \ {0} = {1} := by decide
    have hd2 : ({0} : Finset (Fin 3)) \ {1} = {0} := by decide
    have hn1 : ¬ ({0, 1} : Finset (Fin 3)) ⊆ {1} := by decide
    simp only [hd1, hd2, f₁, f₂, hn1, ↓reduceIte, id_eq]
    ext a <;> simp; tauto
  have hout : commonVarSet U f₁ f₂ {0} {1} = {0, 1} := by
    rw [commonVarSet_eq_s1, commonVarSetState_eq_runFuel]
    have h1eq : (runFuel f₁ f₂ {0} {1} 1).s1 = (runFuel f₁ f₂ {0} {1} 1).s2 := by
      rw [hstep1]
    have hle : 1 ≤ 2 * U.card := by decide
    rw [runFuel_eq_of_eq h1eq hle, hstep1]
  refine ⟨hb₁, he₁, hm₁, hi₁, hb₂, he₂, hm₂, hi₂, hout, ?_⟩
  rw [hout, isCommonVarFixedPoint_iff]
  rintro ⟨hfp, _⟩
  have h2 : (2 : Fin 3) ∈ f₁ {0, 1} := by simp [f₁]
  rw [← hfp] at h2
  revert h2
  decide

/-! ### Part B: Repaired termination and `Ensure` postcondition (`main.tex:471, 572–589`) -/

section Termination

variable {Var : Type*} [DecidableEq Var] {U : Finset Var} {f₁ f₂ : Finset Var → Finset Var}

/-- One iteration of Algorithm 1 preserves membership in `U` when `f₁, f₂` are bounded by `U`. -/
theorem step_subset_of_bounded (hb₁ : BoundedBy U f₁) (hb₂ : BoundedBy U f₂)
    {st : CommonVarState Var} (hs₁ : st.s1 ⊆ U) (hs₂ : st.s2 ⊆ U) :
    (step f₁ f₂ st).s1 ⊆ U ∧ (step f₁ f₂ st).s2 ⊆ U := by
  by_cases h0 : st.s1 = st.s2
  · rw [step_of_eq h0]
    exact ⟨hs₁, hs₂⟩
  · by_cases h1 : st.s2 ⊂ st.s1
    · rw [step_of_ssubset_left h1]
      exact ⟨hs₁, Finset.union_subset hs₂ (hb₂.subset _)⟩
    · by_cases h2 : st.s1 ⊂ st.s2
      · rw [step_of_ssubset_right h2]
        exact ⟨Finset.union_subset hs₁ (hb₁.subset _), hs₂⟩
      · rw [step_of_incomp h0 h1 h2]
        exact ⟨Finset.union_subset hs₁ (hb₁.subset _), Finset.union_subset hs₂ (hb₂.subset _)⟩

/-- Every step of Algorithm 1 remains inside `U = V(I₁) = V(I₂)`. -/
theorem runFuel_subset_of_bounded (hb₁ : BoundedBy U f₁) (hb₂ : BoundedBy U f₂)
    (dv₁ dv₂ : Finset Var) (k : ℕ) :
    (runFuel f₁ f₂ dv₁ dv₂ k).s1 ⊆ U ∧ (runFuel f₁ f₂ dv₁ dv₂ k).s2 ⊆ U := by
  induction k with
  | zero =>
    simp only [runFuel_zero, initState_s1, initState_s2]
    exact ⟨hb₁.subset dv₁, hb₂.subset dv₂⟩
  | succ k ih =>
    rw [runFuel_succ]
    exact step_subset_of_bounded hb₁ hb₂ ih.1 ih.2

private lemma card_lt_union_of_weaklyExtensive {A B : Finset Var} {f : Finset Var → Finset Var}
    (hf : WeaklyExtensiveOn U f) (hAU : A ⊆ U) (hnot : ¬ A ⊆ B) :
    B.card < (B ∪ f (A \ B)).card := by
  have hne : (A \ B).Nonempty := Finset.sdiff_nonempty.mpr hnot
  have hsubU : A \ B ⊆ U := Finset.sdiff_subset.trans hAU
  obtain ⟨v, hvf, hvAB⟩ := hf.exists_mem hsubU hne
  have hvB : v ∉ B := (Finset.mem_sdiff.mp hvAB).2
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset Finset.subset_union_left]
  exact ⟨v, Finset.mem_union_right B hvf, hvB⟩

/-- Sharp progress step corresponding to `main.tex:579–580`: under boundedness and weak
extensivity, every active iteration of Algorithm 1 strictly increases `|S₁| + |S₂|`. -/
theorem step_card_sum_gt_of_weaklyExtensive (hw₁ : WeaklyExtensiveOn U f₁)
    (hw₂ : WeaklyExtensiveOn U f₂) {st : CommonVarState Var}
    (hs₁ : st.s1 ⊆ U) (hs₂ : st.s2 ⊆ U) (hne : st.s1 ≠ st.s2) :
    st.s1.card + st.s2.card < (step f₁ f₂ st).s1.card + (step f₁ f₂ st).s2.card := by
  by_cases h1 : st.s2 ⊂ st.s1
  · rw [step_of_ssubset_left h1]
    have hnot : ¬ st.s1 ⊆ st.s2 := fun h ↦ h1.not_subset h
    have hlt := card_lt_union_of_weaklyExtensive hw₂ hs₁ hnot
    dsimp only
    omega
  · by_cases h2 : st.s1 ⊂ st.s2
    · rw [step_of_ssubset_right h2]
      have hnot : ¬ st.s2 ⊆ st.s1 := fun h ↦ h2.not_subset h
      have hlt := card_lt_union_of_weaklyExtensive hw₁ hs₂ hnot
      dsimp only
      omega
    · rw [step_of_incomp hne h1 h2]
      have hnot1 : ¬ st.s2 ⊆ st.s1 := fun h ↦ h1 (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne.symm⟩)
      have hnot2 : ¬ st.s1 ⊆ st.s2 := fun h ↦ h2 (Finset.ssubset_iff_subset_ne.mpr ⟨h, hne⟩)
      have hlt1 := card_lt_union_of_weaklyExtensive hw₁ hs₂ hnot1
      have hlt2 := card_lt_union_of_weaklyExtensive hw₂ hs₁ hnot2
      dsimp only
      omega

/-- Quantitative progress invariant under weak extensivity: after `k` steps, either the loop has
terminated (`S₁ = S₂`) or `|S₁| + |S₂|` has grown by at least `k`. -/
theorem runFuel_eq_or_card_sum_ge (hb₁ : BoundedBy U f₁) (hb₂ : BoundedBy U f₂)
    (hw₁ : WeaklyExtensiveOn U f₁) (hw₂ : WeaklyExtensiveOn U f₂)
    (dv₁ dv₂ : Finset Var) (k : ℕ) :
    (runFuel f₁ f₂ dv₁ dv₂ k).s1 = (runFuel f₁ f₂ dv₁ dv₂ k).s2 ∨
      (f₁ dv₁).card + (f₂ dv₂).card + k ≤
        (runFuel f₁ f₂ dv₁ dv₂ k).s1.card + (runFuel f₁ f₂ dv₁ dv₂ k).s2.card := by
  induction k with
  | zero =>
    right
    simp
  | succ k ih =>
    rcases ih with heq | hcard
    · left
      rw [runFuel_succ, step_of_eq heq]
      exact heq
    · by_cases hnow : (runFuel f₁ f₂ dv₁ dv₂ k).s1 = (runFuel f₁ f₂ dv₁ dv₂ k).s2
      · left
        rw [runFuel_succ, step_of_eq hnow]
        exact hnow
      · right
        obtain ⟨hs₁, hs₂⟩ := runFuel_subset_of_bounded hb₁ hb₂ dv₁ dv₂ k
        have hlt := step_card_sum_gt_of_weaklyExtensive hw₁ hw₂ hs₁ hs₂ hnow
        rw [runFuel_succ]
        omega

/-- Repaired termination theorem for Algorithm 1 (`main.tex:572–589`) under weak extensivity:
the loop terminates in at most `2 * |U| - |f₁ dv₁| - |f₂ dv₂|` iterations. -/
theorem runFuel_terminates_at_bound (hb₁ : BoundedBy U f₁) (hb₂ : BoundedBy U f₂)
    (hw₁ : WeaklyExtensiveOn U f₁) (hw₂ : WeaklyExtensiveOn U f₂)
    (dv₁ dv₂ : Finset Var) :
    let m := 2 * U.card - (f₁ dv₁).card - (f₂ dv₂).card
    (runFuel f₁ f₂ dv₁ dv₂ m).s1 = (runFuel f₁ f₂ dv₁ dv₂ m).s2 := by
  intro m
  rcases runFuel_eq_or_card_sum_ge hb₁ hb₂ hw₁ hw₂ dv₁ dv₂ m with heq | hcard
  · exact heq
  · obtain ⟨hs₁, hs₂⟩ := runFuel_subset_of_bounded hb₁ hb₂ dv₁ dv₂ m
    have hc₁ : (runFuel f₁ f₂ dv₁ dv₂ m).s1.card ≤ U.card := Finset.card_le_card hs₁
    have hc₂ : (runFuel f₁ f₂ dv₁ dv₂ m).s2.card ≤ U.card := Finset.card_le_card hs₂
    have h0₁ : (f₁ dv₁).card ≤ U.card := Finset.card_le_card (hb₁.subset dv₁)
    have h0₂ : (f₂ dv₂).card ≤ U.card := Finset.card_le_card (hb₂.subset dv₂)
    have hm : m = 2 * U.card - (f₁ dv₁).card - (f₂ dv₂).card := rfl
    have hge : 2 * U.card ≤
        (runFuel f₁ f₂ dv₁ dv₂ m).s1.card + (runFuel f₁ f₂ dv₁ dv₂ m).s2.card := by
      omega
    have heq1 : (runFuel f₁ f₂ dv₁ dv₂ m).s1 = U :=
      Finset.eq_of_subset_of_card_le hs₁ (by omega)
    have heq2 : (runFuel f₁ f₂ dv₁ dv₂ m).s2 = U :=
      Finset.eq_of_subset_of_card_le hs₂ (by omega)
    rw [heq1, heq2]

/-- Algorithm 1 terminates whenever `f₁, f₂` are bounded by `U` and weakly extensive on `U`. -/
theorem terminates_of_weaklyExtensive (hb₁ : BoundedBy U f₁) (hb₂ : BoundedBy U f₂)
    (hw₁ : WeaklyExtensiveOn U f₁) (hw₂ : WeaklyExtensiveOn U f₂)
    (dv₁ dv₂ : Finset Var) :
    Terminates f₁ f₂ dv₁ dv₂ :=
  terminates_iff.mpr ⟨2 * U.card - (f₁ dv₁).card - (f₂ dv₂).card,
    runFuel_terminates_at_bound hb₁ hb₂ hw₁ hw₂ dv₁ dv₂⟩

/-- `Ensure` postcondition (`main.tex:471`): `commonVarSetState` reaches `S₁ = S₂ ⊆ U`. -/
theorem commonVarSetState_eq_s1_s2 (hb₁ : BoundedBy U f₁) (hb₂ : BoundedBy U f₂)
    (hw₁ : WeaklyExtensiveOn U f₁) (hw₂ : WeaklyExtensiveOn U f₂)
    (dv₁ dv₂ : Finset Var) :
    (commonVarSetState U f₁ f₂ dv₁ dv₂).s1 = (commonVarSetState U f₁ f₂ dv₁ dv₂).s2 ∧
      commonVarSet U f₁ f₂ dv₁ dv₂ ⊆ U := by
  have hm := runFuel_terminates_at_bound hb₁ hb₂ hw₁ hw₂ dv₁ dv₂
  have hle : 2 * U.card - (f₁ dv₁).card - (f₂ dv₂).card ≤ 2 * U.card := by omega
  have heq := runFuel_eq_of_eq hm hle
  rw [commonVarSet_eq_s1, commonVarSetState_eq_runFuel, heq]
  exact ⟨hm, (runFuel_subset_of_bounded hb₁ hb₂ dv₁ dv₂ _).1⟩

/-- Under full extensivity, every active iteration of Algorithm 1 either equalizes `S₁ = S₂` or
strictly increases `|S₁ ∪ S₂|`. -/
theorem step_union_card_gt_or_eq_of_extensive (he₁ : ExtensiveOn U f₁) (he₂ : ExtensiveOn U f₂)
    {st : CommonVarState Var} (hs₁ : st.s1 ⊆ U) (hs₂ : st.s2 ⊆ U) (hne : st.s1 ≠ st.s2) :
    (step f₁ f₂ st).s1 = (step f₁ f₂ st).s2 ∨
      (st.s1 ∪ st.s2).card < ((step f₁ f₂ st).s1 ∪ (step f₁ f₂ st).s2).card := by
  by_cases h1 : st.s2 ⊂ st.s1
  · rw [step_of_ssubset_left h1]
    have hsub : st.s1 ⊆ st.s2 ∪ f₂ (st.s1 \ st.s2) := by
      intro x hx
      by_cases hx2 : x ∈ st.s2
      · exact Finset.mem_union_left _ hx2
      · exact Finset.mem_union_right _
          (he₂.subset (Finset.sdiff_subset.trans hs₁) (Finset.mem_sdiff.mpr ⟨hx, hx2⟩))
    by_cases heq : st.s1 = st.s2 ∪ f₂ (st.s1 \ st.s2)
    · exact Or.inl heq
    · right
      have hss : st.s1 ⊂ st.s2 ∪ f₂ (st.s1 \ st.s2) :=
        Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩
      have hu1 : st.s1 ∪ st.s2 = st.s1 := Finset.union_eq_left.mpr h1.subset
      have hu2 : st.s1 ∪ (st.s2 ∪ f₂ (st.s1 \ st.s2)) = st.s2 ∪ f₂ (st.s1 \ st.s2) :=
        Finset.union_eq_right.mpr hsub
      dsimp only
      rw [hu1, hu2]
      exact Finset.card_lt_card hss
  · by_cases h2 : st.s1 ⊂ st.s2
    · rw [step_of_ssubset_right h2]
      have hsub : st.s2 ⊆ st.s1 ∪ f₁ (st.s2 \ st.s1) := by
        intro x hx
        by_cases hx1 : x ∈ st.s1
        · exact Finset.mem_union_left _ hx1
        · exact Finset.mem_union_right _
            (he₁.subset (Finset.sdiff_subset.trans hs₂) (Finset.mem_sdiff.mpr ⟨hx, hx1⟩))
      by_cases heq : st.s1 ∪ f₁ (st.s2 \ st.s1) = st.s2
      · exact Or.inl heq
      · right
        have hss : st.s2 ⊂ st.s1 ∪ f₁ (st.s2 \ st.s1) :=
          Finset.ssubset_iff_subset_ne.mpr ⟨hsub, fun h ↦ heq h.symm⟩
        have hu1 : st.s1 ∪ st.s2 = st.s2 := Finset.union_eq_right.mpr h2.subset
        have hu2 : (st.s1 ∪ f₁ (st.s2 \ st.s1)) ∪ st.s2 = st.s1 ∪ f₁ (st.s2 \ st.s1) :=
          Finset.union_eq_left.mpr hsub
        dsimp only
        rw [hu1, hu2]
        exact Finset.card_lt_card hss
    · rw [step_of_incomp hne h1 h2]
      have hsub1 : st.s1 ∪ st.s2 ⊆ st.s1 ∪ f₁ (st.s2 \ st.s1) := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · exact Finset.mem_union_left _ hx1
        · by_cases hx1 : x ∈ st.s1
          · exact Finset.mem_union_left _ hx1
          · exact Finset.mem_union_right _
              (he₁.subset (Finset.sdiff_subset.trans hs₂) (Finset.mem_sdiff.mpr ⟨hx2, hx1⟩))
      have hsub2 : st.s1 ∪ st.s2 ⊆ st.s2 ∪ f₂ (st.s1 \ st.s2) := by
        intro x hx
        rcases Finset.mem_union.mp hx with hx1 | hx2
        · by_cases hx2 : x ∈ st.s2
          · exact Finset.mem_union_left _ hx2
          · exact Finset.mem_union_right _
              (he₂.subset (Finset.sdiff_subset.trans hs₁) (Finset.mem_sdiff.mpr ⟨hx1, hx2⟩))
        · exact Finset.mem_union_left _ hx2
      by_cases heq : st.s1 ∪ f₁ (st.s2 \ st.s1) = st.s2 ∪ f₂ (st.s1 \ st.s2)
      · exact Or.inl heq
      · right
        have hsubU : st.s1 ∪ st.s2 ⊆
            (st.s1 ∪ f₁ (st.s2 \ st.s1)) ∪ (st.s2 ∪ f₂ (st.s1 \ st.s2)) :=
          hsub1.trans Finset.subset_union_left
        have hneU : st.s1 ∪ st.s2 ≠
            (st.s1 ∪ f₁ (st.s2 \ st.s1)) ∪ (st.s2 ∪ f₂ (st.s1 \ st.s2)) := by
          intro hU
          have ha : st.s1 ∪ f₁ (st.s2 \ st.s1) = st.s1 ∪ st.s2 :=
            Finset.Subset.antisymm (hU ▸ Finset.subset_union_left) hsub1
          have hb : st.s2 ∪ f₂ (st.s1 \ st.s2) = st.s1 ∪ st.s2 :=
            Finset.Subset.antisymm (hU ▸ Finset.subset_union_right) hsub2
          exact heq (ha.trans hb.symm)
        dsimp only
        exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsubU, hneU⟩)

/-- Tighter union-cardinality invariant under full extensivity. -/
theorem runFuel_eq_or_union_card_ge (hb₁ : BoundedBy U f₁) (hb₂ : BoundedBy U f₂)
    (he₁ : ExtensiveOn U f₁) (he₂ : ExtensiveOn U f₂) (dv₁ dv₂ : Finset Var) (k : ℕ) :
    (runFuel f₁ f₂ dv₁ dv₂ k).s1 = (runFuel f₁ f₂ dv₁ dv₂ k).s2 ∨
      (f₁ dv₁ ∪ f₂ dv₂).card + k ≤
        ((runFuel f₁ f₂ dv₁ dv₂ k).s1 ∪ (runFuel f₁ f₂ dv₁ dv₂ k).s2).card := by
  induction k with
  | zero =>
    right
    simp
  | succ k ih =>
    rcases ih with heq | hcard
    · left
      rw [runFuel_succ, step_of_eq heq]
      exact heq
    · by_cases hnow : (runFuel f₁ f₂ dv₁ dv₂ k).s1 = (runFuel f₁ f₂ dv₁ dv₂ k).s2
      · left
        rw [runFuel_succ, step_of_eq hnow]
        exact hnow
      · obtain ⟨hs₁, hs₂⟩ := runFuel_subset_of_bounded hb₁ hb₂ dv₁ dv₂ k
        rcases step_union_card_gt_or_eq_of_extensive he₁ he₂ hs₁ hs₂ hnow with hterm | hlt
        · left
          rw [runFuel_succ]
          exact hterm
        · right
          rw [runFuel_succ]
          omega

/-- Under full extensivity, Algorithm 1 always terminates in at most `|U|` iterations. -/
theorem terminates_in_card_of_extensive (hb₁ : BoundedBy U f₁) (hb₂ : BoundedBy U f₂)
    (he₁ : ExtensiveOn U f₁) (he₂ : ExtensiveOn U f₂) (dv₁ dv₂ : Finset Var) :
    (runFuel f₁ f₂ dv₁ dv₂ U.card).s1 = (runFuel f₁ f₂ dv₁ dv₂ U.card).s2 ∧
      commonVarSetState U f₁ f₂ dv₁ dv₂ = runFuel f₁ f₂ dv₁ dv₂ U.card := by
  have hterm : (runFuel f₁ f₂ dv₁ dv₂ U.card).s1 = (runFuel f₁ f₂ dv₁ dv₂ U.card).s2 := by
    by_cases h0 : f₁ dv₁ = f₂ dv₂
    · have h0' : (runFuel f₁ f₂ dv₁ dv₂ 0).s1 = (runFuel f₁ f₂ dv₁ dv₂ 0).s2 := by
        simpa using h0
      rw [runFuel_eq_of_eq h0' (Nat.zero_le _)]
      exact h0'
    · have hne : (f₁ dv₁ ∪ f₂ dv₂).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hemp
        exact h0 (hemp.1.trans hemp.2.symm)
      have hpos : 1 ≤ (f₁ dv₁ ∪ f₂ dv₂).card := Finset.one_le_card.mpr hne
      rcases runFuel_eq_or_union_card_ge hb₁ hb₂ he₁ he₂ dv₁ dv₂ U.card with heq | hcard
      · exact heq
      · obtain ⟨hs₁, hs₂⟩ := runFuel_subset_of_bounded hb₁ hb₂ dv₁ dv₂ U.card
        have hle : ((runFuel f₁ f₂ dv₁ dv₂ U.card).s1 ∪ (runFuel f₁ f₂ dv₁ dv₂ U.card).s2).card ≤
            U.card :=
          Finset.card_le_card (Finset.union_subset hs₁ hs₂)
        omega
  refine ⟨hterm, ?_⟩
  rw [commonVarSetState_eq_runFuel]
  exact runFuel_eq_of_eq hterm (by omega)

end Termination

/-! ### Part C: Equation (1) correctness, minimality, and order-theoretic fixed points -/

section SubVarBridge

variable {Var : Type*} {U : Finset Var}

/-- Embed a `Finset Var` into `Set {v // v ∈ U}` by restricting membership to `U`. -/
def toSub (U : Finset Var) (X : Finset Var) : Set {v // v ∈ U} :=
  {x | x.1 ∈ X}

/-- Membership characterization for `toSub`. -/
theorem mem_toSub {X : Finset Var} {x : {v // v ∈ U}} :
    x ∈ toSub U X ↔ x.1 ∈ X := by
  rfl

/-- Monotonicity of `toSub` under finset inclusion. -/
theorem toSub_mono {X Y : Finset Var} (h : X ⊆ Y) : toSub U X ⊆ toSub U Y :=
  fun _ hx ↦ h hx

/-- Convert a subset of `{v // v ∈ U}` back to a `Finset Var` contained in `U`. -/
noncomputable def fromSub [DecidableEq Var] (U : Finset Var) (A : Set {v // v ∈ U}) : Finset Var :=
  (@Finset.filter _ (fun x ↦ x ∈ A) (Classical.decPred _) U.attach).image Subtype.val

/-- Every element of `fromSub U A` lies in `U`. -/
theorem fromSub_subset [DecidableEq Var] (U : Finset Var) (A : Set {v // v ∈ U}) :
    fromSub U A ⊆ U := by
  classical
  intro v hv
  simp only [fromSub, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and] at hv
  obtain ⟨x, _, rfl⟩ := hv
  exact x.2

/-- Membership characterization for `fromSub`. -/
theorem mem_fromSub [DecidableEq Var] {A : Set {v // v ∈ U}} {x : {v // v ∈ U}} :
    x.1 ∈ fromSub U A ↔ x ∈ A := by
  classical
  simp only [fromSub, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and]
  constructor
  · rintro ⟨y, hyA, hyx⟩
    have : y = x := Subtype.ext hyx
    exact this ▸ hyA
  · intro hxA
    exact ⟨x, hxA, rfl⟩

/-- `toSub` is a left inverse to `fromSub`. -/
theorem toSub_fromSub [DecidableEq Var] (U : Finset Var) (A : Set {v // v ∈ U}) :
    toSub U (fromSub U A) = A := by
  ext x
  exact mem_fromSub

/-- `fromSub` is a left inverse to `toSub` on subsets of `U`. -/
theorem fromSub_toSub [DecidableEq Var] {X : Finset Var} (hXU : X ⊆ U) :
    fromSub U (toSub U X) = X := by
  ext v
  by_cases hv : v ∈ U
  · exact mem_fromSub (x := ⟨v, hv⟩)
  · constructor
    · intro h
      exact absurd (fromSub_subset U _ h) hv
    · intro h
      exact absurd (hXU h) hv

/-- Monotonicity of `fromSub` under set inclusion. -/
theorem fromSub_mono [DecidableEq Var] {A B : Set {v // v ∈ U}} (h : A ⊆ B) :
    fromSub U A ⊆ fromSub U B := by
  intro v hv
  have hvU : v ∈ U := fromSub_subset U A hv
  exact (mem_fromSub (x := ⟨v, hvU⟩)).mpr (h ((mem_fromSub (x := ⟨v, hvU⟩)).mp hv))

end SubVarBridge

section Correctness

variable {Var : Type*} [DecidableEq Var] {U : Finset Var} {f₁ f₂ : Finset Var → Finset Var}

/-- Loop invariant for Equation (1): under boundedness, additivity, and idempotence, every
iteration preserves `f₁ S₁ = S₁` and `f₂ S₂ = S₂`. -/
theorem step_preserves_fixed (hb₁ : BoundedBy U f₁) (hb₂ : BoundedBy U f₂)
    (ha₁ : AdditiveOn U f₁) (ha₂ : AdditiveOn U f₂)
    (hi₁ : IdempotentOn U f₁) (hi₂ : IdempotentOn U f₂)
    {st : CommonVarState Var} (hs₁ : st.s1 ⊆ U) (hs₂ : st.s2 ⊆ U)
    (hf₁ : f₁ st.s1 = st.s1) (hf₂ : f₂ st.s2 = st.s2) :
    f₁ (step f₁ f₂ st).s1 = (step f₁ f₂ st).s1 ∧
      f₂ (step f₁ f₂ st).s2 = (step f₁ f₂ st).s2 := by
  have upd₁ : f₁ (st.s1 ∪ f₁ (st.s2 \ st.s1)) = st.s1 ∪ f₁ (st.s2 \ st.s1) := by
    rw [ha₁.union hs₁ (hb₁.subset _), hf₁, hi₁.apply (Finset.sdiff_subset.trans hs₂)]
  have upd₂ : f₂ (st.s2 ∪ f₂ (st.s1 \ st.s2)) = st.s2 ∪ f₂ (st.s1 \ st.s2) := by
    rw [ha₂.union hs₂ (hb₂.subset _), hf₂, hi₂.apply (Finset.sdiff_subset.trans hs₁)]
  by_cases h0 : st.s1 = st.s2
  · rw [step_of_eq h0]
    exact ⟨hf₁, hf₂⟩
  · by_cases h1 : st.s2 ⊂ st.s1
    · rw [step_of_ssubset_left h1]
      exact ⟨hf₁, upd₂⟩
    · by_cases h2 : st.s1 ⊂ st.s2
      · rw [step_of_ssubset_right h2]
        exact ⟨upd₁, hf₂⟩
      · rw [step_of_incomp h0 h1 h2]
        exact ⟨upd₁, upd₂⟩

/-- Every step preserves the fixed-point invariant `f₁ S₁ = S₁ ∧ f₂ S₂ = S₂`. -/
theorem runFuel_preserves_fixed (hb₁ : BoundedBy U f₁) (hb₂ : BoundedBy U f₂)
    (ha₁ : AdditiveOn U f₁) (ha₂ : AdditiveOn U f₂)
    (hi₁ : IdempotentOn U f₁) (hi₂ : IdempotentOn U f₂)
    {dv₁ dv₂ : Finset Var} (hdv₁ : dv₁ ⊆ U) (hdv₂ : dv₂ ⊆ U) (k : ℕ) :
    f₁ (runFuel f₁ f₂ dv₁ dv₂ k).s1 = (runFuel f₁ f₂ dv₁ dv₂ k).s1 ∧
      f₂ (runFuel f₁ f₂ dv₁ dv₂ k).s2 = (runFuel f₁ f₂ dv₁ dv₂ k).s2 := by
  induction k with
  | zero =>
    simp only [runFuel_zero, initState_s1, initState_s2]
    exact ⟨hi₁.apply hdv₁, hi₂.apply hdv₂⟩
  | succ k ih =>
    obtain ⟨hs₁, hs₂⟩ := runFuel_subset_of_bounded hb₁ hb₂ dv₁ dv₂ k
    rw [runFuel_succ]
    exact step_preserves_fixed hb₁ hb₂ ha₁ ha₂ hi₁ hi₂ hs₁ hs₂ ih.1 ih.2

/-- Loop invariant for minimality: any common pre-fixed point `T ⊆ U` containing `S₁, S₂` continues
to contain both sets after a step of Algorithm 1. -/
theorem step_preserves_subset_bound (hm₁ : MonotoneOnSubsets U f₁) (hm₂ : MonotoneOnSubsets U f₂)
    {T : Finset Var} (hTU : T ⊆ U) (hT₁ : f₁ T ⊆ T) (hT₂ : f₂ T ⊆ T)
    {st : CommonVarState Var} (hs₁ : st.s1 ⊆ T) (hs₂ : st.s2 ⊆ T) :
    (step f₁ f₂ st).s1 ⊆ T ∧ (step f₁ f₂ st).s2 ⊆ T := by
  have upd₁ : st.s1 ∪ f₁ (st.s2 \ st.s1) ⊆ T := by
    refine Finset.union_subset hs₁ ?_
    have hsub : st.s2 \ st.s1 ⊆ T := Finset.sdiff_subset.trans hs₂
    exact (hm₁.apply (hsub.trans hTU) hTU hsub).trans hT₁
  have upd₂ : st.s2 ∪ f₂ (st.s1 \ st.s2) ⊆ T := by
    refine Finset.union_subset hs₂ ?_
    have hsub : st.s1 \ st.s2 ⊆ T := Finset.sdiff_subset.trans hs₁
    exact (hm₂.apply (hsub.trans hTU) hTU hsub).trans hT₂
  by_cases h0 : st.s1 = st.s2
  · rw [step_of_eq h0]
    exact ⟨hs₁, hs₂⟩
  · by_cases h1 : st.s2 ⊂ st.s1
    · rw [step_of_ssubset_left h1]
      exact ⟨hs₁, upd₂⟩
    · by_cases h2 : st.s1 ⊂ st.s2
      · rw [step_of_ssubset_right h2]
        exact ⟨upd₁, hs₂⟩
      · rw [step_of_incomp h0 h1 h2]
        exact ⟨upd₁, upd₂⟩

/-- Every step remains below any common pre-fixed point `T ⊆ U` containing `dv₁ ∪ dv₂`. -/
theorem runFuel_subset_of_closed (hm₁ : MonotoneOnSubsets U f₁) (hm₂ : MonotoneOnSubsets U f₂)
    {dv₁ dv₂ T : Finset Var} (hTU : T ⊆ U) (hdv₁ : dv₁ ⊆ T) (hdv₂ : dv₂ ⊆ T)
    (hT₁ : f₁ T ⊆ T) (hT₂ : f₂ T ⊆ T) (k : ℕ) :
    (runFuel f₁ f₂ dv₁ dv₂ k).s1 ⊆ T ∧ (runFuel f₁ f₂ dv₁ dv₂ k).s2 ⊆ T := by
  induction k with
  | zero =>
    simp only [runFuel_zero, initState_s1, initState_s2]
    exact ⟨(hm₁.apply (hdv₁.trans hTU) hTU hdv₁).trans hT₁,
      (hm₂.apply (hdv₂.trans hTU) hTU hdv₂).trans hT₂⟩
  | succ k ih =>
    rw [runFuel_succ]
    exact step_preserves_subset_bound hm₁ hm₂ hTU hT₁ hT₂ ih.1 ih.2

/-- Monotonicity of `runFuel` in the step counter `k`. -/
theorem runFuel_mono_steps (dv₁ dv₂ : Finset Var) {m k : ℕ} (hmk : m ≤ k) :
    (runFuel f₁ f₂ dv₁ dv₂ m).s1 ⊆ (runFuel f₁ f₂ dv₁ dv₂ k).s1 ∧
      (runFuel f₁ f₂ dv₁ dv₂ m).s2 ⊆ (runFuel f₁ f₂ dv₁ dv₂ k).s2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmk
  clear hmk
  induction d with
  | zero =>
    exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
  | succ d ih =>
    rw [← Nat.add_assoc, runFuel_succ]
    exact ⟨ih.1.trans (step_s1_subset _ _ _), ih.2.trans (step_s2_subset _ _ _)⟩

/-- Equation (1) correctness (`main.tex:456–458, 498–504`): under boundedness, weak extensivity,
additivity, and idempotence, Algorithm 1 returns a common fixed point `S = f₁ S = f₂ S`. -/
theorem commonVarSet_isFixedPoint (hb₁ : BoundedBy U f₁) (hb₂ : BoundedBy U f₂)
    (hw₁ : WeaklyExtensiveOn U f₁) (hw₂ : WeaklyExtensiveOn U f₂)
    (ha₁ : AdditiveOn U f₁) (ha₂ : AdditiveOn U f₂)
    (hi₁ : IdempotentOn U f₁) (hi₂ : IdempotentOn U f₂)
    {dv₁ dv₂ : Finset Var} (hdv₁ : dv₁ ⊆ U) (hdv₂ : dv₂ ⊆ U) :
    IsCommonVarFixedPoint f₁ f₂ (commonVarSet U f₁ f₂ dv₁ dv₂) := by
  obtain ⟨heq, _⟩ := commonVarSetState_eq_s1_s2 hb₁ hb₂ hw₁ hw₂ dv₁ dv₂
  obtain ⟨hf₁, hf₂⟩ := runFuel_preserves_fixed hb₁ hb₂ ha₁ ha₂ hi₁ hi₂ hdv₁ hdv₂ (2 * U.card)
  rw [isCommonVarFixedPoint_iff, commonVarSet_eq_s1, commonVarSetState_eq_runFuel]
  rw [commonVarSetState_eq_runFuel] at heq
  exact ⟨hf₁.symm, heq.trans hf₂.symm |>.trans (congrArg f₂ heq.symm)⟩

/-- Upper-bound / minimality property against arbitrary common pre-fixed points `T ⊆ U`. -/
theorem commonVarSet_subset_of_closed (hm₁ : MonotoneOnSubsets U f₁)
    (hm₂ : MonotoneOnSubsets U f₂) {dv₁ dv₂ T : Finset Var} (hTU : T ⊆ U)
    (hS₀T : dv₁ ∪ dv₂ ⊆ T) (hT₁ : f₁ T ⊆ T) (hT₂ : f₂ T ⊆ T) :
    commonVarSet U f₁ f₂ dv₁ dv₂ ⊆ T := by
  rw [commonVarSet_eq_s1, commonVarSetState_eq_runFuel]
  exact (runFuel_subset_of_closed hm₁ hm₂ hTU
    (Finset.subset_union_left.trans hS₀T) (Finset.subset_union_right.trans hS₀T)
    hT₁ hT₂ (2 * U.card)).1

/-- Complete correctness and minimality of Algorithm 1 for Equation (1) (`main.tex:453–462,
498–504`): under boundedness, extensivity, additivity, and idempotence on `U`, Algorithm 1
returns the unique minimal solution `S` to `S = f₁ S = f₂ S` containing `S₀ = dv₁ ∪ dv₂`. -/
theorem commonVarSet_isMinimal (hb₁ : BoundedBy U f₁) (hb₂ : BoundedBy U f₂)
    (he₁ : ExtensiveOn U f₁) (he₂ : ExtensiveOn U f₂)
    (ha₁ : AdditiveOn U f₁) (ha₂ : AdditiveOn U f₂)
    (hi₁ : IdempotentOn U f₁) (hi₂ : IdempotentOn U f₂)
    {dv₁ dv₂ : Finset Var} (hdv₁ : dv₁ ⊆ U) (hdv₂ : dv₂ ⊆ U) :
    IsMinimalCommonVarFixedPoint f₁ f₂ (dv₁ ∪ dv₂) (commonVarSet U f₁ f₂ dv₁ dv₂) := by
  have hw₁ := he₁.weaklyExtensiveOn
  have hw₂ := he₂.weaklyExtensiveOn
  have hfp := commonVarSet_isFixedPoint hb₁ hb₂ hw₁ hw₂ ha₁ ha₂ hi₁ hi₂ hdv₁ hdv₂
  obtain ⟨heq, _⟩ := commonVarSetState_eq_s1_s2 hb₁ hb₂ hw₁ hw₂ dv₁ dv₂
  obtain ⟨hmono₁, hmono₂⟩ :=
    runFuel_mono_steps (f₁ := f₁) (f₂ := f₂) dv₁ dv₂ (Nat.zero_le (2 * U.card))
  simp only [runFuel_zero, initState_s1, initState_s2] at hmono₁ hmono₂
  have hS₀ : dv₁ ∪ dv₂ ⊆ commonVarSet U f₁ f₂ dv₁ dv₂ := by
    rw [commonVarSet_eq_s1, commonVarSetState_eq_runFuel]
    rw [commonVarSetState_eq_runFuel] at heq
    rw [← heq] at hmono₂
    exact Finset.union_subset ((he₁.subset hdv₁).trans hmono₁) ((he₂.subset hdv₂).trans hmono₂)
  rw [isMinimalCommonVarFixedPoint_iff]
  refine ⟨hS₀, hfp, ?_⟩
  intro T hS₀T hTfp
  obtain ⟨hT₁, hT₂⟩ := isCommonVarFixedPoint_iff.mp hTfp
  have hTU : T ⊆ U := hT₁ ▸ hb₁.subset T
  exact commonVarSet_subset_of_closed ha₁.monotoneOnSubsets ha₂.monotoneOnSubsets
    hTU hS₀T hT₁.symm.subset hT₂.symm.subset

/-- Domain-level specialization of `commonVarSet_isMinimal` directly matching Algorithm 1's
signature `CommonVarSet(dv₁, dv₂, I₁, I₂)` (`main.tex:470–490`). -/
theorem domainCommonVarSet_isMinimal {Val₁ Val₂ : Type*}
    (D₁ : RelationalDomain Var Val₁) (D₂ : RelationalDomain Var Val₂)
    (I₁ : D₁.State) (I₂ : D₂.State)
    (hvars : D₁.vars I₁ = D₂.vars I₂)
    (hb₁ : BoundedBy (D₁.vars I₁) (D₁.varDelta I₁))
    (hb₂ : BoundedBy (D₂.vars I₂) (D₂.varDelta I₂))
    (he₁ : ExtensiveOn (D₁.vars I₁) (D₁.varDelta I₁))
    (he₂ : ExtensiveOn (D₂.vars I₂) (D₂.varDelta I₂))
    (ha₁ : AdditiveOn (D₁.vars I₁) (D₁.varDelta I₁))
    (ha₂ : AdditiveOn (D₂.vars I₂) (D₂.varDelta I₂))
    (hi₁ : IdempotentOn (D₁.vars I₁) (D₁.varDelta I₁))
    (hi₂ : IdempotentOn (D₂.vars I₂) (D₂.varDelta I₂))
    {dv₁ dv₂ : Finset Var} (hdv₁ : dv₁ ⊆ D₁.vars I₁) (hdv₂ : dv₂ ⊆ D₂.vars I₂) :
    IsMinimalCommonVarFixedPoint (D₁.varDelta I₁) (D₂.varDelta I₂) (dv₁ ∪ dv₂)
      (domainCommonVarSet D₁ D₂ I₁ I₂ dv₁ dv₂) := by
  rw [domainCommonVarSet_eq]
  rw [← hvars] at hb₂ he₂ ha₂ hi₂ hdv₂
  exact commonVarSet_isMinimal hb₁ hb₂ he₁ he₂ ha₁ ha₂ hi₁ hi₂ hdv₁ hdv₂

/-! ### Order-theoretic fixed-point equivalence (`Mathlib`, `Cslib`, `CslibFrontier`) -/

/-- Joint monotone step operator `A ↦ f₁ A ∪ f₂ A` on the complete lattice `Set {v // v ∈ U}`. -/
noncomputable def jointStepHom (U : Finset Var) (f₁ f₂ : Finset Var → Finset Var)
    (hm₁ : MonotoneOnSubsets U f₁) (hm₂ : MonotoneOnSubsets U f₂) :
    Set {v // v ∈ U} →o Set {v // v ∈ U} where
  toFun A := toSub U (f₁ (fromSub U A)) ∪ toSub U (f₂ (fromSub U A))
  monotone' _ _ hAB :=
    Set.union_subset_union
      (toSub_mono (hm₁.apply (fromSub_subset U _) (fromSub_subset U _) (fromSub_mono hAB)))
      (toSub_mono (hm₂.apply (fromSub_subset U _) (fromSub_subset U _) (fromSub_mono hAB)))

/-- Seeded monotone step operator `A ↦ (dv₁ ∪ dv₂) ∪ f₁ A ∪ f₂ A` on `Set {v // v ∈ U}`. -/
noncomputable def seededStepHom (U : Finset Var) (f₁ f₂ : Finset Var → Finset Var)
    (dv₁ dv₂ : Finset Var) (hm₁ : MonotoneOnSubsets U f₁) (hm₂ : MonotoneOnSubsets U f₂) :
    Set {v // v ∈ U} →o Set {v // v ∈ U} where
  toFun A := toSub U (dv₁ ∪ dv₂) ∪ toSub U (f₁ (fromSub U A)) ∪ toSub U (f₂ (fromSub U A))
  monotone' _ _ hAB :=
    Set.union_subset_union
      (Set.union_subset_union Set.Subset.rfl
        (toSub_mono (hm₁.apply (fromSub_subset U _) (fromSub_subset U _) (fromSub_mono hAB))))
      (toSub_mono (hm₂.apply (fromSub_subset U _) (fromSub_subset U _) (fromSub_mono hAB)))

/-- Algorithm 1's output equals `OrderHom.nextFixed` of the joint operator `X ↦ f₁ X ∪ f₂ X`
above `S₀ = dv₁ ∪ dv₂` (using `Cslib.Foundations.Order.FixedPoints`). -/
theorem toSub_commonVarSet_eq_nextFixed (hb₁ : BoundedBy U f₁) (hb₂ : BoundedBy U f₂)
    (he₁ : ExtensiveOn U f₁) (he₂ : ExtensiveOn U f₂)
    (ha₁ : AdditiveOn U f₁) (ha₂ : AdditiveOn U f₂)
    (hi₁ : IdempotentOn U f₁) (hi₂ : IdempotentOn U f₂)
    {dv₁ dv₂ : Finset Var} (hdv₁ : dv₁ ⊆ U) (hdv₂ : dv₂ ⊆ U) :
    let F := jointStepHom U f₁ f₂ ha₁.monotoneOnSubsets ha₂.monotoneOnSubsets
    have hle : toSub U (dv₁ ∪ dv₂) ≤ F (toSub U (dv₁ ∪ dv₂)) := by
      intro x hx
      left
      change x.1 ∈ f₁ (fromSub U (toSub U (dv₁ ∪ dv₂)))
      rw [fromSub_toSub (Finset.union_subset hdv₁ hdv₂)]
      exact he₁.subset (Finset.union_subset hdv₁ hdv₂) hx
    toSub U (commonVarSet U f₁ f₂ dv₁ dv₂) = ↑(F.nextFixed (toSub U (dv₁ ∪ dv₂)) hle) := by
  intro F hle
  have hmin := isMinimalCommonVarFixedPoint_iff.mp
    (commonVarSet_isMinimal hb₁ hb₂ he₁ he₂ ha₁ ha₂ hi₁ hi₂ hdv₁ hdv₂)
  obtain ⟨hS₀, hfp, hleast⟩ := hmin
  obtain ⟨hfp₁, hfp₂⟩ := isCommonVarFixedPoint_iff.mp hfp
  have hSU : commonVarSet U f₁ f₂ dv₁ dv₂ ⊆ U := hfp₁ ▸ hb₁.subset _
  have hF_S : F (toSub U (commonVarSet U f₁ f₂ dv₁ dv₂)) ≤
      toSub U (commonVarSet U f₁ f₂ dv₁ dv₂) := by
    intro x hx
    change x.1 ∈ f₁ (fromSub U (toSub U (commonVarSet U f₁ f₂ dv₁ dv₂))) ∨
      x.1 ∈ f₂ (fromSub U (toSub U (commonVarSet U f₁ f₂ dv₁ dv₂))) at hx
    rw [fromSub_toSub hSU] at hx
    rcases hx with h1 | h2
    · exact hfp₁ ▸ h1
    · exact hfp₂ ▸ h2
  have hright : ↑(F.nextFixed (toSub U (dv₁ ∪ dv₂)) hle) ≤
      toSub U (commonVarSet U f₁ f₂ dv₁ dv₂) :=
    OrderHom.nextFixed_le_of_map_le F hle (toSub_mono hS₀) hF_S
  let T : Finset Var := fromSub U ↑(F.nextFixed (toSub U (dv₁ ∪ dv₂)) hle)
  have hTU : T ⊆ U := fromSub_subset U _
  have hT_fix : F (toSub U T) = toSub U T := by
    change F (toSub U (fromSub U ↑(F.nextFixed (toSub U (dv₁ ∪ dv₂)) hle))) =
      toSub U (fromSub U ↑(F.nextFixed (toSub U (dv₁ ∪ dv₂)) hle))
    rw [toSub_fromSub]
    exact (F.nextFixed (toSub U (dv₁ ∪ dv₂)) hle).2
  have hT₁ : f₁ T ⊆ T := by
    intro v hv
    have hvU : v ∈ U := hb₁.subset T hv
    have hmem : (⟨v, hvU⟩ : {w // w ∈ U}) ∈ F (toSub U T) := by
      left
      change v ∈ f₁ (fromSub U (toSub U T))
      rwa [fromSub_toSub hTU]
    rw [hT_fix] at hmem
    exact hmem
  have hT₂ : f₂ T ⊆ T := by
    intro v hv
    have hvU : v ∈ U := hb₂.subset T hv
    have hmem : (⟨v, hvU⟩ : {w // w ∈ U}) ∈ F (toSub U T) := by
      right
      change v ∈ f₂ (fromSub U (toSub U T))
      rwa [fromSub_toSub hTU]
    rw [hT_fix] at hmem
    exact hmem
  have hS₀T : dv₁ ∪ dv₂ ⊆ T := by
    intro v hv
    have hvU : v ∈ U := Finset.union_subset hdv₁ hdv₂ hv
    have hmem : (⟨v, hvU⟩ : {w // w ∈ U}) ∈ (↑(F.nextFixed (toSub U (dv₁ ∪ dv₂)) hle) : Set _) :=
      F.le_nextFixed hle hv
    exact (mem_fromSub (x := ⟨v, hvU⟩)).mpr hmem
  have hTfp : IsCommonVarFixedPoint f₁ f₂ T :=
    isCommonVarFixedPoint_iff.mpr ⟨Finset.Subset.antisymm (he₁.subset hTU) hT₁,
      Finset.Subset.antisymm (he₂.subset hTU) hT₂⟩
  have hS_le_T : commonVarSet U f₁ f₂ dv₁ dv₂ ⊆ T := hleast T hS₀T hTfp
  have hleft : toSub U (commonVarSet U f₁ f₂ dv₁ dv₂) ≤
      ↑(F.nextFixed (toSub U (dv₁ ∪ dv₂)) hle) := by
    calc toSub U (commonVarSet U f₁ f₂ dv₁ dv₂)
        ≤ toSub U T := toSub_mono hS_le_T
      _ = ↑(F.nextFixed (toSub U (dv₁ ∪ dv₂)) hle) := toSub_fromSub U _
  exact le_antisymm hleft hright

/-- Algorithm 1's output equals the Knaster–Tarski least fixed point `OrderHom.lfp` of
`X ↦ (dv₁ ∪ dv₂) ∪ f₁ X ∪ f₂ X` (`Mathlib.Order.FixedPoints`). -/
theorem toSub_commonVarSet_eq_lfp (hb₁ : BoundedBy U f₁) (hb₂ : BoundedBy U f₂)
    (he₁ : ExtensiveOn U f₁) (he₂ : ExtensiveOn U f₂)
    (ha₁ : AdditiveOn U f₁) (ha₂ : AdditiveOn U f₂)
    (hi₁ : IdempotentOn U f₁) (hi₂ : IdempotentOn U f₂)
    {dv₁ dv₂ : Finset Var} (hdv₁ : dv₁ ⊆ U) (hdv₂ : dv₂ ⊆ U) :
    toSub U (commonVarSet U f₁ f₂ dv₁ dv₂) =
      (seededStepHom U f₁ f₂ dv₁ dv₂ ha₁.monotoneOnSubsets ha₂.monotoneOnSubsets).lfp := by
  let G := seededStepHom U f₁ f₂ dv₁ dv₂ ha₁.monotoneOnSubsets ha₂.monotoneOnSubsets
  have hmin := isMinimalCommonVarFixedPoint_iff.mp
    (commonVarSet_isMinimal hb₁ hb₂ he₁ he₂ ha₁ ha₂ hi₁ hi₂ hdv₁ hdv₂)
  obtain ⟨hS₀, hfp, hleast⟩ := hmin
  obtain ⟨hfp₁, hfp₂⟩ := isCommonVarFixedPoint_iff.mp hfp
  have hSU : commonVarSet U f₁ f₂ dv₁ dv₂ ⊆ U := hfp₁ ▸ hb₁.subset _
  have hG_S : G (toSub U (commonVarSet U f₁ f₂ dv₁ dv₂)) ≤
      toSub U (commonVarSet U f₁ f₂ dv₁ dv₂) := by
    intro x hx
    rcases hx with (h0 | h1) | h2
    · exact hS₀ h0
    · change x.1 ∈ f₁ (fromSub U (toSub U (commonVarSet U f₁ f₂ dv₁ dv₂))) at h1
      rw [fromSub_toSub hSU] at h1
      exact hfp₁ ▸ h1
    · change x.1 ∈ f₂ (fromSub U (toSub U (commonVarSet U f₁ f₂ dv₁ dv₂))) at h2
      rw [fromSub_toSub hSU] at h2
      exact hfp₂ ▸ h2
  have hright : G.lfp ≤ toSub U (commonVarSet U f₁ f₂ dv₁ dv₂) := G.lfp_le hG_S
  let T : Finset Var := fromSub U G.lfp
  have hTU : T ⊆ U := fromSub_subset U _
  have hT_fix : G (toSub U T) = toSub U T := by
    change G (toSub U (fromSub U G.lfp)) = toSub U (fromSub U G.lfp)
    rw [toSub_fromSub]
    exact G.map_lfp
  have hS₀T : dv₁ ∪ dv₂ ⊆ T := by
    intro v hv
    have hvU : v ∈ U := Finset.union_subset hdv₁ hdv₂ hv
    have hmem : (⟨v, hvU⟩ : {w // w ∈ U}) ∈ G (toSub U T) := Or.inl (Or.inl hv)
    rw [hT_fix] at hmem
    exact hmem
  have hT₁ : f₁ T ⊆ T := by
    intro v hv
    have hvU : v ∈ U := hb₁.subset T hv
    have hmem : (⟨v, hvU⟩ : {w // w ∈ U}) ∈ G (toSub U T) := by
      left
      right
      change v ∈ f₁ (fromSub U (toSub U T))
      rwa [fromSub_toSub hTU]
    rw [hT_fix] at hmem
    exact hmem
  have hT₂ : f₂ T ⊆ T := by
    intro v hv
    have hvU : v ∈ U := hb₂.subset T hv
    have hmem : (⟨v, hvU⟩ : {w // w ∈ U}) ∈ G (toSub U T) := by
      right
      change v ∈ f₂ (fromSub U (toSub U T))
      rwa [fromSub_toSub hTU]
    rw [hT_fix] at hmem
    exact hmem
  have hTfp : IsCommonVarFixedPoint f₁ f₂ T :=
    isCommonVarFixedPoint_iff.mpr ⟨Finset.Subset.antisymm (he₁.subset hTU) hT₁,
      Finset.Subset.antisymm (he₂.subset hTU) hT₂⟩
  have hS_le_T : commonVarSet U f₁ f₂ dv₁ dv₂ ⊆ T := hleast T hS₀T hTfp
  have hleft : toSub U (commonVarSet U f₁ f₂ dv₁ dv₂) ≤ G.lfp := by
    calc toSub U (commonVarSet U f₁ f₂ dv₁ dv₂)
        ≤ toSub U T := toSub_mono hS_le_T
      _ = G.lfp := toSub_fromSub U _
  exact le_antisymm hleft hright

/-- Finite Kleene iteration equivalence (using `CslibFrontier.Foundations.Order.FiniteFixedPoint`):
Algorithm 1 produces the same set as `|U|` iterations of the seeded monotone operator from `⊥`. -/
theorem toSub_commonVarSet_eq_iterate_card (hb₁ : BoundedBy U f₁) (hb₂ : BoundedBy U f₂)
    (he₁ : ExtensiveOn U f₁) (he₂ : ExtensiveOn U f₂)
    (ha₁ : AdditiveOn U f₁) (ha₂ : AdditiveOn U f₂)
    (hi₁ : IdempotentOn U f₁) (hi₂ : IdempotentOn U f₂)
    {dv₁ dv₂ : Finset Var} (hdv₁ : dv₁ ⊆ U) (hdv₂ : dv₂ ⊆ U) :
    let G := seededStepHom U f₁ f₂ dv₁ dv₂ ha₁.monotoneOnSubsets ha₂.monotoneOnSubsets
    toSub U (commonVarSet U f₁ f₂ dv₁ dv₂) = (G^[U.card]) ⊥ := by
  intro G
  rw [toSub_commonVarSet_eq_lfp hb₁ hb₂ he₁ he₂ ha₁ ha₂ hi₁ hi₂ hdv₁ hdv₂]
  have hcard : Fintype.card {v // v ∈ U} = U.card := Fintype.card_coe U
  rw [← hcard]
  exact (OrderHom.iterate_card_bot_eq_lfp G).symm

/-! ### Monotonicity in `Δ` and best / worst cases (`main.tex:445–447, 559–567, 1064–1083`) -/

/-- Sharper (smaller) minimization operators `f₁ ≤ g₁`, `f₂ ≤ g₂` produce a smaller common
variable set (`main.tex:563–566, 1076–1083`). -/
theorem commonVarSet_mono_operators {g₁ g₂ : Finset Var → Finset Var}
    (hfg₁ : ∀ X ⊆ U, f₁ X ⊆ g₁ X) (hfg₂ : ∀ X ⊆ U, f₂ X ⊆ g₂ X)
    (hbg₁ : BoundedBy U g₁) (hbg₂ : BoundedBy U g₂)
    (heg₁ : ExtensiveOn U g₁) (heg₂ : ExtensiveOn U g₂)
    (haf₁ : AdditiveOn U f₁) (haf₂ : AdditiveOn U f₂)
    (hag₁ : AdditiveOn U g₁) (hag₂ : AdditiveOn U g₂)
    (hig₁ : IdempotentOn U g₁) (hig₂ : IdempotentOn U g₂)
    {dv₁ dv₂ : Finset Var} (hdv₁ : dv₁ ⊆ U) (hdv₂ : dv₂ ⊆ U) :
    commonVarSet U f₁ f₂ dv₁ dv₂ ⊆ commonVarSet U g₁ g₂ dv₁ dv₂ := by
  have hming := isMinimalCommonVarFixedPoint_iff.mp
    (commonVarSet_isMinimal hbg₁ hbg₂ heg₁ heg₂ hag₁ hag₂ hig₁ hig₂ hdv₁ hdv₂)
  obtain ⟨hS₀g, hfp, _⟩ := hming
  obtain ⟨hg₁, hg₂⟩ := isCommonVarFixedPoint_iff.mp hfp
  have hgU : commonVarSet U g₁ g₂ dv₁ dv₂ ⊆ U := hg₁ ▸ hbg₁.subset _
  have hcl₁ : f₁ (commonVarSet U g₁ g₂ dv₁ dv₂) ⊆ commonVarSet U g₁ g₂ dv₁ dv₂ :=
    (hfg₁ _ hgU).trans hg₁.symm.subset
  have hcl₂ : f₂ (commonVarSet U g₁ g₂ dv₁ dv₂) ⊆ commonVarSet U g₁ g₂ dv₁ dv₂ :=
    (hfg₂ _ hgU).trans hg₂.symm.subset
  exact commonVarSet_subset_of_closed haf₁.monotoneOnSubsets haf₂.monotoneOnSubsets
    hgU hS₀g hcl₁ hcl₂

/-- Worst case (`main.tex:445, 559–561`): if both domains return the full variable set `U`,
Algorithm 1 immediately returns `U` in `0` iterations, devolving to full invariant comparison. -/
theorem commonVarSet_worst_case_full (U dv₁ dv₂ : Finset Var) :
    commonVarSet U (fun _ ↦ U) (fun _ ↦ U) dv₁ dv₂ = U ∧
      (commonVarSetState U (fun _ ↦ U) (fun _ ↦ U) dv₁ dv₂).iterations = 0 := by
  have h0 : (runFuel (fun _ ↦ U) (fun _ ↦ U) dv₁ dv₂ 0).s1 =
      (runFuel (fun _ ↦ U) (fun _ ↦ U) dv₁ dv₂ 0).s2 := by
    simp
  rw [commonVarSet_eq_s1, commonVarSetState_eq_runFuel, runFuel_eq_of_eq h0 (Nat.zero_le _)]
  simp

/-- Best case (`main.tex:446–447, 1064–1068`): when no variables change (`dv₁ = dv₂ = ∅`) and
`f₁ ∅ = f₂ ∅ = ∅`, Algorithm 1 returns `∅` in `0` iterations, eliminating the comparison. -/
theorem commonVarSet_best_case_empty (h₁ : f₁ ∅ = ∅) (h₂ : f₂ ∅ = ∅) :
    commonVarSet U f₁ f₂ ∅ ∅ = ∅ ∧
      (commonVarSetState U f₁ f₂ ∅ ∅).iterations = 0 := by
  have h0 : (runFuel f₁ f₂ ∅ ∅ 0).s1 = (runFuel f₁ f₂ ∅ ∅ 0).s2 := by
    simp [h₁, h₂]
  rw [commonVarSet_eq_s1, commonVarSetState_eq_runFuel, runFuel_eq_of_eq h0 (Nat.zero_le _)]
  simp [h₁]

/-! ### Full-set variant for general (non-additive) `ClosureOperator`s -/

private lemma fullSetRunFuel_subset (hb₁ : BoundedBy U f₁) (hb₂ : BoundedBy U f₂)
    (dv₁ dv₂ : Finset Var) (k : ℕ) :
    (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s1 ⊆ U ∧ (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s2 ⊆ U := by
  induction k with
  | zero =>
    simp only [fullSetRunFuel_zero, initState_s1, initState_s2]
    exact ⟨hb₁.subset dv₁, hb₂.subset dv₂⟩
  | succ k ih =>
    rw [fullSetRunFuel_succ]
    by_cases h : (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s1 = (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s2
    · rw [fullSetStep_of_eq h]
      exact ih
    · rw [fullSetStep_of_ne h]
      exact ⟨hb₁.subset _, hb₂.subset _⟩

private lemma fullSetRunFuel_eq_or_union_card_ge (hb₁ : BoundedBy U f₁) (hb₂ : BoundedBy U f₂)
    (he₁ : ExtensiveOn U f₁) (he₂ : ExtensiveOn U f₂) (dv₁ dv₂ : Finset Var) (k : ℕ) :
    (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s1 = (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s2 ∨
      (f₁ dv₁ ∪ f₂ dv₂).card + k ≤
        ((fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s1 ∪ (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s2).card := by
  induction k with
  | zero =>
    right
    simp
  | succ k ih =>
    rcases ih with heq | hcard
    · left
      rw [fullSetRunFuel_succ, fullSetStep_of_eq heq]
      exact heq
    · by_cases hnow : (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s1 = (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s2
      · left
        rw [fullSetRunFuel_succ, fullSetStep_of_eq hnow]
        exact hnow
      · obtain ⟨hs₁, hs₂⟩ := fullSetRunFuel_subset hb₁ hb₂ dv₁ dv₂ k
        have hsubU : (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s1 ∪
            (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s2 ⊆ U :=
          Finset.union_subset hs₁ hs₂
        have h1 : (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s1 ∪ (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s2 ⊆
            f₁ ((fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s1 ∪ (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s2) :=
          he₁.subset hsubU
        have h2 : (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s1 ∪ (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s2 ⊆
            f₂ ((fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s1 ∪ (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s2) :=
          he₂.subset hsubU
        rw [fullSetRunFuel_succ, fullSetStep_of_ne hnow]
        by_cases heq' :
            f₁ ((fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s1 ∪ (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s2) =
            f₂ ((fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s1 ∪ (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s2)
        · exact Or.inl heq'
        · right
          have hsub' :
              (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s1 ∪ (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s2 ⊆
              f₁ ((fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s1 ∪ (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s2) ∪
              f₂ ((fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s1 ∪ (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s2) :=
            h1.trans Finset.subset_union_left
          have hne' :
              (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s1 ∪ (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s2 ≠
              f₁ ((fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s1 ∪ (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s2) ∪
              f₂ ((fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s1 ∪ (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s2) := by
            intro hU
            have ha := Finset.Subset.antisymm (Finset.subset_union_left.trans hU.symm.subset) h1
            have hb := Finset.Subset.antisymm (Finset.subset_union_right.trans hU.symm.subset) h2
            exact heq' (ha.trans hb.symm)
          have hlt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hsub', hne'⟩)
          dsimp only
          omega

/-- For general (not necessarily additive) closure operators (bounded, extensive, monotone,
idempotent), the full-set variant terminates in at most `|U|` steps and computes the exact
minimal solution to Equation (1) above `S₀ = dv₁ ∪ dv₂`. -/
theorem fullSetCommonVarSet_isMinimal (hb₁ : BoundedBy U f₁) (hb₂ : BoundedBy U f₂)
    (he₁ : ExtensiveOn U f₁) (he₂ : ExtensiveOn U f₂)
    (hm₁ : MonotoneOnSubsets U f₁) (hm₂ : MonotoneOnSubsets U f₂)
    (hi₁ : IdempotentOn U f₁) (hi₂ : IdempotentOn U f₂)
    {dv₁ dv₂ : Finset Var} (hdv₁ : dv₁ ⊆ U) (hdv₂ : dv₂ ⊆ U) :
    IsMinimalCommonVarFixedPoint f₁ f₂ (dv₁ ∪ dv₂) (fullSetCommonVarSet U f₁ f₂ dv₁ dv₂) := by
  have hterm : (fullSetRunFuel f₁ f₂ dv₁ dv₂ U.card).s1 =
      (fullSetRunFuel f₁ f₂ dv₁ dv₂ U.card).s2 := by
    by_cases h0 : f₁ dv₁ = f₂ dv₂
    · have hconst : ∀ k, fullSetRunFuel f₁ f₂ dv₁ dv₂ k = initState f₁ f₂ dv₁ dv₂ := by
        intro k
        induction k with
        | zero => simp
        | succ k ih => rw [fullSetRunFuel_succ, ih, fullSetStep_of_eq (by simpa using h0)]
      rw [hconst U.card]
      simpa using h0
    · have hne : (f₁ dv₁ ∪ f₂ dv₂).Nonempty := by
        by_contra hemp
        rw [Finset.not_nonempty_iff_eq_empty, Finset.union_eq_empty] at hemp
        exact h0 (hemp.1.trans hemp.2.symm)
      have hpos : 1 ≤ (f₁ dv₁ ∪ f₂ dv₂).card := Finset.one_le_card.mpr hne
      rcases fullSetRunFuel_eq_or_union_card_ge hb₁ hb₂ he₁ he₂ dv₁ dv₂ U.card with heq | hcard
      · exact heq
      · obtain ⟨hs₁, hs₂⟩ := fullSetRunFuel_subset hb₁ hb₂ dv₁ dv₂ U.card
        have hle := Finset.card_le_card (Finset.union_subset hs₁ hs₂)
        omega
  have hfix : ∀ k,
      f₁ (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s1 = (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s1 ∧
      f₂ (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s2 = (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s2 := by
    intro k
    induction k with
    | zero =>
      simp only [fullSetRunFuel_zero, initState_s1, initState_s2]
      exact ⟨hi₁.apply hdv₁, hi₂.apply hdv₂⟩
    | succ k ih =>
      rw [fullSetRunFuel_succ]
      by_cases h : (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s1 = (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s2
      · rw [fullSetStep_of_eq h]
        exact ih
      · rw [fullSetStep_of_ne h]
        obtain ⟨hs₁, hs₂⟩ := fullSetRunFuel_subset hb₁ hb₂ dv₁ dv₂ k
        exact ⟨hi₁.apply (Finset.union_subset hs₁ hs₂), hi₂.apply (Finset.union_subset hs₁ hs₂)⟩
  have hS₀_mono : ∀ k,
      dv₁ ⊆ (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s1 ∧ dv₂ ⊆ (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s2 := by
    intro k
    induction k with
    | zero =>
      simp only [fullSetRunFuel_zero, initState_s1, initState_s2]
      exact ⟨he₁.subset hdv₁, he₂.subset hdv₂⟩
    | succ k ih =>
      rw [fullSetRunFuel_succ]
      by_cases h : (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s1 = (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s2
      · rw [fullSetStep_of_eq h]
        exact ih
      · rw [fullSetStep_of_ne h]
        obtain ⟨hs₁, hs₂⟩ := fullSetRunFuel_subset hb₁ hb₂ dv₁ dv₂ k
        have hsubU := Finset.union_subset hs₁ hs₂
        exact ⟨(ih.1.trans Finset.subset_union_left).trans (he₁.subset hsubU),
          (ih.2.trans Finset.subset_union_right).trans (he₂.subset hsubU)⟩
  have hle_closed : ∀ T ⊆ U, dv₁ ∪ dv₂ ⊆ T → f₁ T ⊆ T → f₂ T ⊆ T → ∀ k,
      (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s1 ⊆ T ∧ (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s2 ⊆ T := by
    intro T hTU hS₀T hT₁ hT₂ k
    induction k with
    | zero =>
      simp only [fullSetRunFuel_zero, initState_s1, initState_s2]
      exact ⟨(hm₁.apply hdv₁ hTU (Finset.subset_union_left.trans hS₀T)).trans hT₁,
        (hm₂.apply hdv₂ hTU (Finset.subset_union_right.trans hS₀T)).trans hT₂⟩
    | succ k ih =>
      rw [fullSetRunFuel_succ]
      by_cases h : (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s1 = (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s2
      · rw [fullSetStep_of_eq h]
        exact ih
      · rw [fullSetStep_of_ne h]
        have huT : (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s1 ∪
            (fullSetRunFuel f₁ f₂ dv₁ dv₂ k).s2 ⊆ T := Finset.union_subset ih.1 ih.2
        exact ⟨(hm₁.apply (huT.trans hTU) hTU huT).trans hT₁,
          (hm₂.apply (huT.trans hTU) hTU huT).trans hT₂⟩
  rw [isMinimalCommonVarFixedPoint_iff, fullSetCommonVarSet_eq]
  obtain ⟨hf₁, hf₂⟩ := hfix U.card
  obtain ⟨h1, h2⟩ := hS₀_mono U.card
  refine ⟨Finset.union_subset h1 (hterm ▸ h2),
    isCommonVarFixedPoint_iff.mpr
      ⟨hf₁.symm, hterm.trans hf₂.symm |>.trans (congrArg f₂ hterm.symm)⟩, ?_⟩
  intro T hS₀T hTfp
  obtain ⟨hT₁, hT₂⟩ := isCommonVarFixedPoint_iff.mp hTfp
  exact (hle_closed T (hT₁ ▸ hb₁.subset T) hS₀T hT₁.symm.subset hT₂.symm.subset U.card).1

/-- Specialization of `fullSetCommonVarSet_isMinimal` directly to Mathlib's `ClosureOperator`. -/
theorem fullSetCommonVarSet_closureOperator (c₁ c₂ : ClosureOperator (Finset Var))
    (hb₁ : BoundedBy U c₁) (hb₂ : BoundedBy U c₂)
    {dv₁ dv₂ : Finset Var} (hdv₁ : dv₁ ⊆ U) (hdv₂ : dv₂ ⊆ U) :
    IsMinimalCommonVarFixedPoint c₁ c₂ (dv₁ ∪ dv₂) (fullSetCommonVarSet U c₁ c₂ dv₁ dv₂) :=
  fullSetCommonVarSet_isMinimal hb₁ hb₂
    (extensiveOn_iff.mpr fun X _ ↦ c₁.le_closure X)
    (extensiveOn_iff.mpr fun X _ ↦ c₂.le_closure X)
    (monotoneOnSubsets_iff.mpr fun _ _ _ _ h ↦ c₁.monotone h)
    (monotoneOnSubsets_iff.mpr fun _ _ _ _ h ↦ c₂.monotone h)
    (idempotentOn_iff.mpr fun X _ ↦ c₁.idempotent X)
    (idempotentOn_iff.mpr fun X _ ↦ c₂.idempotent X) hdv₁ hdv₂

end Correctness

end Papers.arxiv_2305_16212
