module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bishal Deb, Alan D. Sokal, "A Remark on
   Continued Fractions for Permutations and D-Permutations with a Weight -1 per Cycle",
   arXiv:2306.11500, https://arxiv.org/abs/2306.11500, DOI: https://doi.org/10.37236/12149.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11500.MotzkinHistory

import Mathlib.Data.List.InsertIdx

/-!
# D-Permutation History Weights and Prefix Automaton State Preservation

This module establishes:

1. `dpermWeight_historyOfPerm` and `isDPerm_historyOfPerm_iff`: `historyOfPerm` preserves the
   parity-refined 6-family D-permutation weights (`evenfixSet`, `oddfixSet`) and satisfies
   `(historyOfPerm σ).IsDPerm true ↔ IsDPerm σ`.
2. `PermPrefixState`, `stepPermState`, and `runHistory`: the prefix automaton that decodes a
   `MotzkinHistoryPath n 0 0` into a permutation `permOfHistory ω : Perm (Fin n)`, together with
   full invariant preservation (`isValid_stepPermState`, `isValid_runHistory`).
-/

@[expose] public section

namespace Papers.arxiv_2306_11500

open Combinatorics
open Equiv
open Equiv.Perm

/-! ### Parity-refined D-permutation weights and admissibility of `historyOfPerm` -/

section DPermHistory

attribute [local instance] instDecidablePredIsCyclePeakAt instDecidablePredIsCycleValleyAt
  instDecidablePredIsCycleDoubleRiseAt instDecidablePredIsCycleDoubleFallAt

private lemma not_decide_even_eq_decide_even_succ (m : ℕ) :
    (!decide (Even m)) = decide (Even (m + 1)) := by
  by_cases hm : Even m
  · have hsucc : ¬ Even (m + 1) := Nat.not_even_iff_odd.mpr hm.add_one
    simp [hm, hsucc]
  · have hsucc : Even (m + 1) := (Nat.not_even_iff_odd.mp hm).add_one
    simp [hm, hsucc]

private lemma dpermWeight_stepHistoryOfPerm {n p : ℕ} {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e f : ℕ → A) (σ : Perm (Fin (2 * n))) (i : Fin (2 * n))
    (tail : MotzkinHistoryPath p (permHeight σ ((i : ℕ) + 1)) 0) :
    (stepHistoryOfPerm σ i tail).dpermWeight a b c d e f (decide (Even (i : ℕ))) =
      (if σ.IsCycleValleyAt i then a (σ.upperCrossingsAt i) (σ.upperNestingsAt i)
        else if σ.IsCyclePeakAt i then b (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i)
        else if σ.IsCycleDoubleFallAt i then c (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i)
        else if σ.IsCycleDoubleRiseAt i then d (σ.upperCrossingsAt i) (σ.upperNestingsAt i)
        else if Even (i : ℕ) then f (σ.pseudoNestingsAt i)
        else e (σ.pseudoNestingsAt i)) *
        tail.dpermWeight a b c d e f (decide (Even ((i : ℕ) + 1))) := by
  rw [← not_decide_even_eq_decide_even_succ (i : ℕ)]
  by_cases hv : σ.IsCycleValleyAt i
  · have hsum := upperCrossingsAt_add_upperNestingsAt_of_cval hv
    have hsub : permHeight σ (i : ℕ) - σ.upperCrossingsAt i = σ.upperNestingsAt i := by omega
    rw [stepHistoryOfPerm_cval hv]
    simp only [hv, ↓reduceIte, MotzkinHistoryPath.dpermWeight_cons,
      MotzkinStepLabel.dpermWeight_up, hsub]
  · by_cases hp : σ.IsCyclePeakAt i
    · have hsum := lowerCrossingsAt_add_lowerNestingsAt_of_cpeak hp
      have hsub : permHeight σ (i : ℕ) - 1 - σ.lowerCrossingsAt i = σ.lowerNestingsAt i := by
        omega
      rw [stepHistoryOfPerm_cpeak hp]
      simp only [hv, hp, ↓reduceIte, MotzkinHistoryPath.dpermWeight_cons,
        MotzkinStepLabel.dpermWeight_down, hsub]
    · by_cases hr : σ.IsCycleDoubleRiseAt i
      · have hsum := upperCrossingsAt_add_upperNestingsAt_of_cdrise hr
        have hsub : permHeight σ (i : ℕ) - 1 - σ.upperCrossingsAt i = σ.upperNestingsAt i := by
          omega
        have hnf : ¬ σ.IsCycleDoubleFallAt i := fun h' ↦ lt_asymm hr.2 h'.1
        rw [stepHistoryOfPerm_cdrise hr]
        simp only [hv, hp, hr, hnf, ↓reduceIte, MotzkinHistoryPath.dpermWeight_cons,
          MotzkinStepLabel.dpermWeight_levelCdrise, hsub]
      · by_cases hf : σ.IsCycleDoubleFallAt i
        · have hsum := lowerCrossingsAt_add_lowerNestingsAt_of_cdfall hf
          have hsub : permHeight σ (i : ℕ) - 1 - σ.lowerCrossingsAt i =
              σ.lowerNestingsAt i := by omega
          rw [stepHistoryOfPerm_cdfall hf]
          simp only [hv, hp, hf, ↓reduceIte, MotzkinHistoryPath.dpermWeight_cons,
            MotzkinStepLabel.dpermWeight_levelCdfall, hsub]
        · have hfix : σ i = i := by
            rcases lt_trichotomy i (σ i) with hlt | heq | hgt
            · rcases lt_trichotomy i (σ⁻¹ i) with h1 | h2 | h3
              · exact absurd ⟨h1, hlt⟩ hv
              · exact absurd ((σ.inv_eq_iff_eq).mp h2.symm) hlt.ne
              · exact absurd ⟨h3, hlt⟩ hr
            · exact heq.symm
            · rcases lt_trichotomy (σ⁻¹ i) i with h1 | h2 | h3
              · exact absurd ⟨h1, hgt⟩ hp
              · exact absurd ((σ.inv_eq_iff_eq).mp h2) hgt.ne'
              · exact absurd ⟨hgt, h3⟩ hf
          rw [stepHistoryOfPerm_fix hfix]
          by_cases he : Even (i : ℕ)
          · simp only [hv, hp, hr, hf, he, ↓reduceIte, decide_true,
              MotzkinHistoryPath.dpermWeight_cons, MotzkinStepLabel.dpermWeight_levelFix,
              pseudoNestingsAt_eq_permHeight hfix]
          · simp only [hv, hp, hr, hf, he, ↓reduceIte, decide_false, Bool.false_eq_true,
              MotzkinHistoryPath.dpermWeight_cons, MotzkinStepLabel.dpermWeight_levelFix,
              pseudoNestingsAt_eq_permHeight hfix]

private theorem dpermWeight_historyOfPermAux {n : ℕ} {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e f : ℕ → A) (σ : Perm (Fin (2 * n))) :
    ∀ (p m : ℕ) (hmp : m + p = 2 * n),
      (historyOfPermAux σ p m hmp).dpermWeight a b c d e f (decide (Even m)) =
        ∏ i ∈ Finset.univ.filter (fun i : Fin (2 * n) ↦ m ≤ (i : ℕ)),
          if σ.IsCycleValleyAt i then a (σ.upperCrossingsAt i) (σ.upperNestingsAt i)
          else if σ.IsCyclePeakAt i then b (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i)
          else if σ.IsCycleDoubleFallAt i then c (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i)
          else if σ.IsCycleDoubleRiseAt i then d (σ.upperCrossingsAt i) (σ.upperNestingsAt i)
          else if Even (i : ℕ) then f (σ.pseudoNestingsAt i)
          else e (σ.pseudoNestingsAt i)
  | 0, m, hmp => by
    have hemp : Finset.univ.filter (fun i : Fin (2 * n) ↦ m ≤ (i : ℕ)) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
        iff_false, not_le]; omega
    rw [hemp, Finset.prod_empty, historyOfPermAux_zero, MotzkinHistoryPath.dpermWeight_castStart,
      MotzkinHistoryPath.dpermWeight_nil]
  | p + 1, m, hmp => by
    let i0 : Fin (2 * n) := ⟨m, by omega⟩
    have hsplit : Finset.univ.filter (fun i : Fin (2 * n) ↦ m ≤ (i : ℕ)) =
        insert i0 (Finset.univ.filter fun i : Fin (2 * n) ↦ m + 1 ≤ (i : ℕ)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; change (m ≤ (i : ℕ)) ↔ ((i : ℕ) = m ∨ m + 1 ≤ (i : ℕ)); omega
    have hnot : i0 ∉ Finset.univ.filter (fun i : Fin (2 * n) ↦ m + 1 ≤ (i : ℕ)) := by
      simp [i0]
    rw [hsplit, Finset.prod_insert hnot, historyOfPermAux_succ]
    have ih := dpermWeight_historyOfPermAux a b c d e f σ p (m + 1) (by omega)
    rw [← ih]
    exact dpermWeight_stepHistoryOfPerm a b c d e f σ i0 (historyOfPermAux σ p (m + 1) (by omega))

theorem dpermWeight_historyOfPerm {n : ℕ} {A : Type*} [CommRing A]
    (a b c d : ℕ → ℕ → A) (e f : ℕ → A) (σ : Perm (Fin (2 * n))) :
    (historyOfPerm σ).dpermWeight a b c d e f true =
      (∏ i ∈ σ.cycleValleySet, a (σ.upperCrossingsAt i) (σ.upperNestingsAt i)) *
        (∏ i ∈ σ.cyclePeakSet, b (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i)) *
        (∏ i ∈ σ.cycleDoubleFallSet, c (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i)) *
        (∏ i ∈ σ.cycleDoubleRiseSet, d (σ.upperCrossingsAt i) (σ.upperNestingsAt i)) *
        (∏ i ∈ evenfixSet σ, e (σ.pseudoNestingsAt i)) *
        (∏ i ∈ oddfixSet σ, f (σ.pseudoNestingsAt i)) := by
  have hw := dpermWeight_historyOfPermAux a b c d e f σ (2 * n) 0 (zero_add (2 * n))
  rw [show decide (Even 0) = true by rfl] at hw
  rw [historyOfPerm_def, MotzkinHistoryPath.dpermWeight_castStart, hw]
  have huniv : Finset.univ.filter (fun i : Fin (2 * n) ↦ 0 ≤ (i : ℕ)) = Finset.univ := by
    ext i; simp
  rw [huniv]
  let g : Fin (2 * n) → A := fun i ↦
    if σ.IsCycleValleyAt i then a (σ.upperCrossingsAt i) (σ.upperNestingsAt i)
    else if σ.IsCyclePeakAt i then b (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i)
    else if σ.IsCycleDoubleFallAt i then c (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i)
    else if σ.IsCycleDoubleRiseAt i then d (σ.upperCrossingsAt i) (σ.upperNestingsAt i)
    else if Even (i : ℕ) then f (σ.pseudoNestingsAt i)
    else e (σ.pseudoNestingsAt i)
  have hfixsplit : σ.fixedPointFinset = evenfixSet σ ∪ oddfixSet σ := by
    ext i
    simp only [Finset.mem_union, mem_evenfixSet_iff, mem_oddfixSet_iff, mem_fixedPointFinset_iff]
    exact ⟨fun h ↦ (Nat.even_or_odd i).elim (fun he ↦ Or.inr ⟨h, he⟩) (fun ho ↦ Or.inl ⟨h, ho⟩),
      by rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩
  have hfixdisj : Disjoint (evenfixSet σ) (oddfixSet σ) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    simp only [mem_evenfixSet_iff, mem_oddfixSet_iff] at h1 h2
    exact (Nat.not_odd_iff_even.mpr h2.2) h1.2
  have hpart : (Finset.univ : Finset (Fin (2 * n))) =
      σ.cycleValleySet ∪ σ.cyclePeakSet ∪ σ.cycleDoubleFallSet ∪ σ.cycleDoubleRiseSet ∪
        evenfixSet σ ∪ oddfixSet σ := by
    rw [Finset.union_assoc _ (evenfixSet σ) (oddfixSet σ), ← hfixsplit]
    ext i
    simp only [Finset.mem_univ, Finset.mem_union, mem_cycleValleySet_iff, mem_cyclePeakSet_iff,
      mem_cycleDoubleFallSet_iff, mem_cycleDoubleRiseSet_iff, mem_fixedPointFinset_iff, true_iff]
    rcases lt_trichotomy i (σ i) with hlt | heq | hgt <;>
      rcases lt_trichotomy i (σ⁻¹ i) with h1 | h2 | h3
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨h1, hlt⟩)))
    · exact absurd ((σ.inv_eq_iff_eq).mp h2.symm) hlt.ne
    · exact Or.inl (Or.inr ⟨h3, hlt⟩)
    · exact absurd ((σ.inv_eq_iff_eq).mpr heq) h1.ne'
    · exact Or.inr heq.symm
    · exact absurd ((σ.inv_eq_iff_eq).mpr heq) h3.ne
    · exact Or.inl (Or.inl (Or.inr ⟨hgt, h1⟩))
    · exact absurd ((σ.inv_eq_iff_eq).mp h2.symm) hgt.ne'
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨h3, hgt⟩)))
  change ∏ i : Fin (2 * n), g i = _
  conv_lhs => rw [hpart]
  rw [Finset.prod_union, Finset.prod_union, Finset.prod_union, Finset.prod_union, Finset.prod_union]
  · have h1 : ∏ i ∈ σ.cycleValleySet, g i =
        ∏ i ∈ σ.cycleValleySet, a (σ.upperCrossingsAt i) (σ.upperNestingsAt i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        have hv : σ.IsCycleValleyAt i := (mem_cycleValleySet_iff _ _).mp hi
        simp only [g, hv, ↓reduceIte]
    have h2 : ∏ i ∈ σ.cyclePeakSet, g i =
        ∏ i ∈ σ.cyclePeakSet, b (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        have hp : σ.IsCyclePeakAt i := (mem_cyclePeakSet_iff _ _).mp hi
        have hv : ¬ σ.IsCycleValleyAt i := fun h ↦ lt_asymm hp.2 h.2
        simp only [g, hv, hp, ↓reduceIte]
    have h3 : ∏ i ∈ σ.cycleDoubleFallSet, g i =
        ∏ i ∈ σ.cycleDoubleFallSet, c (σ.lowerCrossingsAt i) (σ.lowerNestingsAt i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        have hf : σ.IsCycleDoubleFallAt i := (mem_cycleDoubleFallSet_iff _ _).mp hi
        have hv : ¬ σ.IsCycleValleyAt i := fun h ↦ lt_asymm hf.1 h.2
        have hp : ¬ σ.IsCyclePeakAt i := fun h ↦ lt_asymm hf.2 h.1
        simp only [g, hv, hp, hf, ↓reduceIte]
    have h4 : ∏ i ∈ σ.cycleDoubleRiseSet, g i =
        ∏ i ∈ σ.cycleDoubleRiseSet, d (σ.upperCrossingsAt i) (σ.upperNestingsAt i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        have hr : σ.IsCycleDoubleRiseAt i := (mem_cycleDoubleRiseSet_iff _ _).mp hi
        have hv : ¬ σ.IsCycleValleyAt i := fun h ↦ lt_asymm hr.1 h.1
        have hp : ¬ σ.IsCyclePeakAt i := fun h ↦ lt_asymm hr.2 h.2
        have hf : ¬ σ.IsCycleDoubleFallAt i := fun h ↦ lt_asymm hr.2 h.1
        simp only [g, hv, hp, hf, hr, ↓reduceIte]
    have h5 : ∏ i ∈ evenfixSet σ, g i =
        ∏ i ∈ evenfixSet σ, e (σ.pseudoNestingsAt i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        simp only [mem_evenfixSet_iff] at hi
        have hv : ¬ σ.IsCycleValleyAt i := fun h ↦ h.2.ne' hi.1
        have hp : ¬ σ.IsCyclePeakAt i := fun h ↦ h.2.ne hi.1
        have hf : ¬ σ.IsCycleDoubleFallAt i := fun h ↦ h.1.ne hi.1
        have hr : ¬ σ.IsCycleDoubleRiseAt i := fun h ↦ h.2.ne' hi.1
        have hne : ¬ Even (i : ℕ) := Nat.not_even_iff_odd.mpr hi.2
        simp only [g, hv, hp, hf, hr, hne, ↓reduceIte]
    have h6 : ∏ i ∈ oddfixSet σ, g i =
        ∏ i ∈ oddfixSet σ, f (σ.pseudoNestingsAt i) :=
      Finset.prod_congr rfl fun i hi ↦ by
        simp only [mem_oddfixSet_iff] at hi
        have hv : ¬ σ.IsCycleValleyAt i := fun h ↦ h.2.ne' hi.1
        have hp : ¬ σ.IsCyclePeakAt i := fun h ↦ h.2.ne hi.1
        have hf : ¬ σ.IsCycleDoubleFallAt i := fun h ↦ h.1.ne hi.1
        have hr : ¬ σ.IsCycleDoubleRiseAt i := fun h ↦ h.2.ne' hi.1
        simp only [g, hv, hp, hf, hr, hi.2, ↓reduceIte]
    rw [h1, h2, h3, h4, h5, h6]
  · exact σ.disjoint_cyclePeakSet_cycleValleySet.symm
  · exact Finset.disjoint_union_left.mpr ⟨σ.disjoint_cycleValleySet_cycleDoubleFallSet,
      σ.disjoint_cyclePeakSet_cycleDoubleFallSet⟩
  · exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨σ.disjoint_cycleValleySet_cycleDoubleRiseSet,
        σ.disjoint_cyclePeakSet_cycleDoubleRiseSet⟩,
      σ.disjoint_cycleDoubleRiseSet_cycleDoubleFallSet.symm⟩
  · have he_sub : evenfixSet σ ⊆ σ.fixedPointFinset := by
      rw [evenfixSet_def]; exact Finset.filter_subset _ _
    exact Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_of_subset_right he_sub σ.disjoint_cycleValleySet_fixedPointFinset,
          Finset.disjoint_of_subset_right he_sub σ.disjoint_cyclePeakSet_fixedPointFinset⟩,
        Finset.disjoint_of_subset_right he_sub σ.disjoint_cycleDoubleFallSet_fixedPointFinset⟩,
      Finset.disjoint_of_subset_right he_sub σ.disjoint_cycleDoubleRiseSet_fixedPointFinset⟩
  · have ho_sub : oddfixSet σ ⊆ σ.fixedPointFinset := by
      rw [oddfixSet_def]; exact Finset.filter_subset _ _
    refine Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_of_subset_right ho_sub σ.disjoint_cycleValleySet_fixedPointFinset,
          Finset.disjoint_of_subset_right ho_sub σ.disjoint_cyclePeakSet_fixedPointFinset⟩,
        Finset.disjoint_of_subset_right ho_sub σ.disjoint_cycleDoubleFallSet_fixedPointFinset⟩,
      Finset.disjoint_of_subset_right ho_sub σ.disjoint_cycleDoubleRiseSet_fixedPointFinset⟩,
      hfixdisj⟩

private lemma isDPerm_stepHistoryOfPerm_iff {n p : ℕ} (σ : Perm (Fin (2 * n)))
    (i : Fin (2 * n)) (tail : MotzkinHistoryPath p (permHeight σ ((i : ℕ) + 1)) 0) :
    (stepHistoryOfPerm σ i tail).IsDPerm (decide (Even (i : ℕ))) ↔
      ((Even (i : ℕ) → i ≤ σ i) ∧ (Odd (i : ℕ) → σ i ≤ i)) ∧
        tail.IsDPerm (decide (Even ((i : ℕ) + 1))) := by
  rw [← not_decide_even_eq_decide_even_succ (i : ℕ)]
  by_cases hv : σ.IsCycleValleyAt i
  · rw [stepHistoryOfPerm_cval hv]
    simp only [MotzkinHistoryPath.isDPerm_cons, MotzkinStepLabel.isDPermStep_up,
      decide_eq_true_eq]
    constructor
    · rintro ⟨he, ht⟩
      exact ⟨⟨fun _ ↦ le_of_lt hv.2, fun ho ↦ absurd he (Nat.not_even_iff_odd.mpr ho)⟩, ht⟩
    · rintro ⟨⟨_, ho⟩, ht⟩
      refine ⟨?_, ht⟩
      by_contra hne
      exact hv.2.not_ge (ho (Nat.not_even_iff_odd.mp hne))
  · by_cases hp : σ.IsCyclePeakAt i
    · rw [stepHistoryOfPerm_cpeak hp]
      simp only [MotzkinHistoryPath.isDPerm_cons, MotzkinStepLabel.isDPermStep_down,
        decide_eq_false_iff_not, Nat.not_even_iff_odd]
      constructor
      · rintro ⟨ho, ht⟩
        exact ⟨⟨fun he ↦ absurd ho (Nat.not_odd_iff_even.mpr he), fun _ ↦ le_of_lt hp.2⟩, ht⟩
      · rintro ⟨⟨he, _⟩, ht⟩
        refine ⟨?_, ht⟩
        by_contra hno
        exact hp.2.not_ge (he (Nat.not_odd_iff_even.mp hno))
    · by_cases hr : σ.IsCycleDoubleRiseAt i
      · rw [stepHistoryOfPerm_cdrise hr]
        simp only [MotzkinHistoryPath.isDPerm_cons, MotzkinStepLabel.isDPermStep_levelCdrise,
          decide_eq_true_eq]
        constructor
        · rintro ⟨he, ht⟩
          exact ⟨⟨fun _ ↦ le_of_lt hr.2, fun ho ↦ absurd he (Nat.not_even_iff_odd.mpr ho)⟩, ht⟩
        · rintro ⟨⟨_, ho⟩, ht⟩
          refine ⟨?_, ht⟩
          by_contra hne
          exact hr.2.not_ge (ho (Nat.not_even_iff_odd.mp hne))
      · by_cases hf : σ.IsCycleDoubleFallAt i
        · rw [stepHistoryOfPerm_cdfall hf]
          simp only [MotzkinHistoryPath.isDPerm_cons, MotzkinStepLabel.isDPermStep_levelCdfall,
            decide_eq_false_iff_not, Nat.not_even_iff_odd]
          constructor
          · rintro ⟨ho, ht⟩
            exact ⟨⟨fun he ↦ absurd ho (Nat.not_odd_iff_even.mpr he), fun _ ↦ le_of_lt hf.1⟩, ht⟩
          · rintro ⟨⟨he, _⟩, ht⟩
            refine ⟨?_, ht⟩
            by_contra hno
            exact hf.1.not_ge (he (Nat.not_odd_iff_even.mp hno))
        · have hfix : σ i = i := by
            rcases lt_trichotomy i (σ i) with hlt | heq | hgt
            · rcases lt_trichotomy i (σ⁻¹ i) with h1 | h2 | h3
              · exact absurd ⟨h1, hlt⟩ hv
              · exact absurd ((σ.inv_eq_iff_eq).mp h2.symm) hlt.ne
              · exact absurd ⟨h3, hlt⟩ hr
            · exact heq.symm
            · rcases lt_trichotomy (σ⁻¹ i) i with h1 | h2 | h3
              · exact absurd ⟨h1, hgt⟩ hp
              · exact absurd ((σ.inv_eq_iff_eq).mp h2) hgt.ne'
              · exact absurd ⟨hgt, h3⟩ hf
          rw [stepHistoryOfPerm_fix hfix]
          simp only [MotzkinHistoryPath.isDPerm_cons, MotzkinStepLabel.isDPermStep_levelFix,
            hfix, le_refl, implies_true, and_self, true_and]

private theorem isDPerm_historyOfPermAux_iff {n : ℕ} (σ : Perm (Fin (2 * n))) :
    ∀ (p m : ℕ) (hmp : m + p = 2 * n),
      (historyOfPermAux σ p m hmp).IsDPerm (decide (Even m)) ↔
        ∀ i : Fin (2 * n), m ≤ (i : ℕ) → (Even (i : ℕ) → i ≤ σ i) ∧ (Odd (i : ℕ) → σ i ≤ i)
  | 0, m, hmp => by
    constructor
    · intro _ i hi; omega
    · intro _
      rw [historyOfPermAux_zero, MotzkinHistoryPath.isDPerm_castStart,
        MotzkinHistoryPath.isDPerm_nil]
      trivial
  | p + 1, m, hmp => by
    let i0 : Fin (2 * n) := ⟨m, by omega⟩
    rw [historyOfPermAux_succ]
    change (stepHistoryOfPerm σ i0 (historyOfPermAux σ p (m + 1) _)).IsDPerm
      (decide (Even (i0 : ℕ))) ↔ _
    rw [isDPerm_stepHistoryOfPerm_iff, isDPerm_historyOfPermAux_iff σ p (m + 1) (by omega)]
    constructor
    · rintro ⟨h0, htail⟩ i hi
      rcases eq_or_lt_of_le hi with heq | hlt
      · obtain rfl : i = i0 := Fin.ext heq.symm
        exact h0
      · exact htail i hlt
    · intro hall
      exact ⟨hall i0 (le_refl _), fun i hi ↦ hall i (Nat.le_of_lt hi)⟩

theorem isDPerm_historyOfPerm_iff {n : ℕ} (σ : Perm (Fin (2 * n))) :
    (historyOfPerm σ).IsDPerm true ↔ IsDPerm σ := by
  rw [historyOfPerm_def, MotzkinHistoryPath.isDPerm_castStart,
    show (true : Bool) = decide (Even 0) by rfl, isDPerm_historyOfPermAux_iff, isDPerm_def]
  constructor
  · intro h i; exact h i (Nat.zero_le _)
  · intro h i _; exact h i

end DPermHistory

/-! ### Prefix automaton state and invariant preservation -/

section PrefixAutomaton

lemma list_insertIdx_nodup {α : Type*} {l : List α} {k : ℕ} {x : α}
    (hl : l.Nodup) (hx : x ∉ l) (hk : k ≤ l.length) : (l.insertIdx k x).Nodup :=
  (List.perm_insertIdx x l hk).nodup_iff.mpr (List.nodup_cons.mpr ⟨hx, hl⟩)

lemma list_sublist_insertIdx {α : Type*} :
    ∀ (l : List α) (k : ℕ) (x : α), l.Sublist (l.insertIdx k x)
  | [], 0, x => List.Sublist.cons x (List.Sublist.refl _)
  | [], _ + 1, _ => List.Sublist.refl _
  | _ :: _, 0, x => List.Sublist.cons x (List.Sublist.refl _)
  | a :: as, k + 1, x => List.Sublist.cons_cons a (list_sublist_insertIdx as k x)

lemma list_perm_getD_eraseIdx {α : Type*} :
    ∀ (l : List α) (k : ℕ) (d : α), k < l.length → l.Perm (l.getD k d :: l.eraseIdx k)
  | _ :: _, 0, _, _ => by simp
  | a :: t, k + 1, d, hk => by
    have hk' : k < t.length := by simpa using hk
    have ih := list_perm_getD_eraseIdx t k d hk'
    simp only [List.getD_cons_succ, List.eraseIdx_cons_succ]
    exact (ih.cons a).trans (List.Perm.swap _ _ _)

lemma list_getD_mem {α : Type*} {l : List α} {k : ℕ} {d : α} (hk : k < l.length) :
    l.getD k d ∈ l :=
  (list_perm_getD_eraseIdx l k d hk).mem_iff.mpr (by simp)

/-- Prefix state of the Motzkin-history automaton for permutations on `Fin n`:
`upper` stores open outgoing-arc origins in strictly increasing order of their destinations,
`lower` stores open incoming-arc destinations in strictly decreasing order, and
`next?` records the partial assignment on closed vertices. -/
@[ext]
structure PermPrefixState (n : ℕ) where
  /-- Open outgoing-arc origins sorted by increasing destination. -/
  upper : List (Fin n)
  /-- Open incoming-arc destinations sorted in strictly decreasing order. -/
  lower : List (Fin n)
  /-- Partial assignment on vertices whose outgoing arc is already closed. -/
  next? : Fin n → Option (Fin n)

namespace PermPrefixState

/-- Initial empty prefix state at cut `0`. -/
def empty (n : ℕ) : PermPrefixState n := ⟨[], [], fun _ ↦ none⟩

@[simp] theorem empty_upper (n : ℕ) : (empty n).upper = [] := rfl
@[simp] theorem empty_lower (n : ℕ) : (empty n).lower = [] := rfl
@[simp] theorem empty_next? (n : ℕ) (x : Fin n) : (empty n).next? x = none := rfl

/-- Validity invariant for a prefix state at cut `m` (`m ≤ n`) and height `h`. -/
structure IsValid {n : ℕ} (m h : ℕ) (st : PermPrefixState n) : Prop where
  hm : m ≤ n
  upper_len : st.upper.length = h
  lower_len : st.lower.length = h
  upper_nodup : st.upper.Nodup
  lower_sorted : st.lower.Pairwise (· > ·)
  upper_lt : ∀ x ∈ st.upper, (x : ℕ) < m
  lower_lt : ∀ y ∈ st.lower, (y : ℕ) < m
  next?_dom : ∀ x : Fin n, (st.next? x).isSome ↔ (x : ℕ) < m ∧ x ∉ st.upper
  next?_range : ∀ y : Fin n, (∃ x : Fin n, st.next? x = some y) ↔ (y : ℕ) < m ∧ y ∉ st.lower
  next?_inj : ∀ x₁ x₂ y : Fin n, st.next? x₁ = some y → st.next? x₂ = some y → x₁ = x₂

theorem isValid_empty (n : ℕ) : IsValid 0 0 (empty n) where
  hm := Nat.zero_le n
  upper_len := rfl
  lower_len := rfl
  upper_nodup := List.nodup_nil
  lower_sorted := List.Pairwise.nil
  upper_lt _ h := by simp [empty] at h
  lower_lt _ h := by simp [empty] at h
  next?_dom _ := by simp [empty]
  next?_range _ := by simp [empty]
  next?_inj _ _ _ h1 := by simp [empty] at h1

theorem IsValid.lower_nodup {n m h : ℕ} {st : PermPrefixState n} (hv : st.IsValid m h) :
    st.lower.Nodup :=
  hv.lower_sorted.imp ne_of_gt

theorem IsValid.next?_none_of_ge {n m h : ℕ} {st : PermPrefixState n} (hv : st.IsValid m h)
    {x : Fin n} (hx : m ≤ (x : ℕ)) : st.next? x = none := by
  by_contra hne
  have hs : (st.next? x).isSome := Option.isSome_iff_ne_none.mpr hne
  exact not_lt_of_ge hx ((hv.next?_dom x).mp hs).1

theorem IsValid.next?_none_of_mem_upper {n m h : ℕ} {st : PermPrefixState n} (hv : st.IsValid m h)
    {x : Fin n} (hx : x ∈ st.upper) : st.next? x = none := by
  by_contra hne
  have hs : (st.next? x).isSome := Option.isSome_iff_ne_none.mpr hne
  exact ((hv.next?_dom x).mp hs).2 hx

theorem IsValid.next?_some_prop {n m h : ℕ} {st : PermPrefixState n} (hv : st.IsValid m h)
    {x y : Fin n} (hxy : st.next? x = some y) :
    (x : ℕ) < m ∧ x ∉ st.upper ∧ (y : ℕ) < m ∧ y ∉ st.lower := by
  have h1 := (hv.next?_dom x).mp (by simp [hxy])
  have h2 := (hv.next?_range y).mp ⟨x, hxy⟩
  exact ⟨h1.1, h1.2, h2.1, h2.2⟩

/-- Extract a permutation `Perm (Fin n)` from a valid terminal state at `(m = n, h = 0)`. -/
noncomputable def toPerm {n : ℕ} (st : PermPrefixState n) (hv : st.IsValid n 0) : Perm (Fin n) :=
  have hdom : ∀ x : Fin n, (st.next? x).isSome := fun x ↦
    (hv.next?_dom x).mpr ⟨x.isLt, fun hmem ↦ by
      have : st.upper = [] := List.eq_nil_of_length_eq_zero hv.upper_len
      simp [this] at hmem⟩
  let toFun : Fin n → Fin n := fun x ↦ (st.next? x).get (hdom x)
  have hinj : Function.Injective toFun := fun x₁ x₂ heq ↦ by
    have hs1 : st.next? x₁ = some (toFun x₁) := (Option.some_get (hdom x₁)).symm
    have hs2 : st.next? x₂ = some (toFun x₂) := (Option.some_get (hdom x₂)).symm
    rw [heq] at hs1
    exact hv.next?_inj x₁ x₂ (toFun x₂) hs1 hs2
  Equiv.ofBijective toFun ((Fintype.bijective_iff_injective_and_card toFun).mpr ⟨hinj, rfl⟩)

theorem toPerm_spec {n : ℕ} (st : PermPrefixState n) (hv : st.IsValid n 0) (x : Fin n) :
    st.next? x = some (st.toPerm hv x) := by
  change st.next? x = some ((st.next? x).get _)
  exact (Option.some_get _).symm

end PermPrefixState

/-- Single transition step of the Motzkin-history prefix automaton at vertex `i : Fin n`. -/
def stepPermState {n : ℕ} (i : Fin n) :
    ∀ {s : MotzkinStep} {h : ℕ}, MotzkinStepLabel s h → PermPrefixState n → PermPrefixState n
  | .up, _, .up _ ℓ, st =>
    ⟨st.upper.insertIdx ℓ.1 i, i :: st.lower, st.next?⟩
  | .down, _, .down _ ℓ, st =>
    let x0 := st.upper.headD i
    let y0 := st.lower.getD ℓ.1 i
    ⟨st.upper.tail, st.lower.eraseIdx ℓ.1,
      fun z ↦ if z = x0 then some i else if z = i then some y0 else st.next? z⟩
  | .level, _, .levelFix _, st =>
    ⟨st.upper, st.lower, fun z ↦ if z = i then some i else st.next? z⟩
  | .level, _, .levelCdrise _ ℓ, st =>
    let x0 := st.upper.headD i
    ⟨st.upper.tail.insertIdx ℓ.1 i, st.lower,
      fun z ↦ if z = x0 then some i else st.next? z⟩
  | .level, _, .levelCdfall _ ℓ, st =>
    let y0 := st.lower.getD ℓ.1 i
    ⟨st.upper, i :: st.lower.eraseIdx ℓ.1,
      fun z ↦ if z = i then some y0 else st.next? z⟩

@[simp] theorem stepPermState_up {n h : ℕ} (i : Fin n) (ℓ : Fin (h + 1))
    (st : PermPrefixState n) :
    stepPermState i (.up h ℓ) st = ⟨st.upper.insertIdx ℓ.1 i, i :: st.lower, st.next?⟩ := rfl

@[simp] theorem stepPermState_down {n h : ℕ} (i : Fin n) (ℓ : Fin h) (st : PermPrefixState n) :
    stepPermState i (.down h ℓ) st =
      ⟨st.upper.tail, st.lower.eraseIdx ℓ.1,
        fun z ↦ if z = st.upper.headD i then some i
          else if z = i then some (st.lower.getD ℓ.1 i) else st.next? z⟩ := rfl

@[simp] theorem stepPermState_levelFix {n h : ℕ} (i : Fin n) (st : PermPrefixState n) :
    stepPermState i (.levelFix h) st =
      ⟨st.upper, st.lower, fun z ↦ if z = i then some i else st.next? z⟩ := rfl

@[simp] theorem stepPermState_levelCdrise {n h : ℕ} (i : Fin n) (ℓ : Fin h)
    (st : PermPrefixState n) :
    stepPermState i (.levelCdrise h ℓ) st =
      ⟨st.upper.tail.insertIdx ℓ.1 i, st.lower,
        fun z ↦ if z = st.upper.headD i then some i else st.next? z⟩ := rfl

@[simp] theorem stepPermState_levelCdfall {n h : ℕ} (i : Fin n) (ℓ : Fin h)
    (st : PermPrefixState n) :
    stepPermState i (.levelCdfall h ℓ) st =
      ⟨st.upper, i :: st.lower.eraseIdx ℓ.1,
        fun z ↦ if z = i then some (st.lower.getD ℓ.1 i) else st.next? z⟩ := rfl

private lemma optionFn_update_isSome {n : ℕ} {f : Fin n → Option (Fin n)} {a v : Fin n}
    (z : Fin n) :
    ((if z = a then some v else f z).isSome) ↔ z = a ∨ (f z).isSome := by
  by_cases h : z = a <;> simp [h]

private lemma optionFn_update_range {n : ℕ} {f : Fin n → Option (Fin n)} {a v : Fin n}
    (ha : f a = none) (y : Fin n) :
    (∃ x, (if x = a then some v else f x) = some y) ↔ y = v ∨ ∃ x, f x = some y := by
  constructor
  · rintro ⟨x, hx⟩
    by_cases h : x = a
    · simp only [h, ↓reduceIte, Option.some.injEq] at hx
      exact Or.inl hx.symm
    · simp only [h, ↓reduceIte] at hx
      exact Or.inr ⟨x, hx⟩
  · rintro (rfl | ⟨x, hx⟩)
    · exact ⟨a, by simp⟩
    · have hxa : x ≠ a := fun h ↦ by simp [h, ha] at hx
      exact ⟨x, by simp [hxa, hx]⟩

private lemma optionFn_update_inj {n : ℕ} {f : Fin n → Option (Fin n)} {a v : Fin n}
    (hv : ∀ x, f x ≠ some v)
    (hinj : ∀ x₁ x₂ y, f x₁ = some y → f x₂ = some y → x₁ = x₂) :
    ∀ x₁ x₂ y, (if x₁ = a then some v else f x₁) = some y →
      (if x₂ = a then some v else f x₂) = some y → x₁ = x₂ := by
  intro x₁ x₂ y h1 h2
  by_cases h1a : x₁ = a <;> by_cases h2a : x₂ = a
  · rw [h1a, h2a]
  · simp only [h1a, h2a, ↓reduceIte, Option.some.injEq] at h1 h2
    exact absurd (h1 ▸ h2) (hv x₂)
  · simp only [h1a, h2a, ↓reduceIte, Option.some.injEq] at h1 h2
    exact absurd (h2 ▸ h1) (hv x₁)
  · simp only [h1a, h2a, ↓reduceIte] at h1 h2
    exact hinj x₁ x₂ y h1 h2

private lemma isValid_stepUp {n m h : ℕ} {st : PermPrefixState n} (hv : st.IsValid m h)
    (i : Fin n) (hi : (i : ℕ) = m) (hm : m + 1 ≤ n) (ℓ : Fin (h + 1)) :
    (stepPermState i (.up h ℓ) st).IsValid (m + 1) (h + 1) := by
  have hk : ℓ.1 ≤ st.upper.length := by rw [hv.upper_len]; exact Nat.le_of_lt_succ ℓ.isLt
  have hi_up : i ∉ st.upper := fun hmem ↦ (hv.upper_lt i hmem).ne hi
  refine ⟨hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hv.next?_inj⟩
  · rw [stepPermState, List.length_insertIdx, hv.upper_len]
    split_ifs <;> omega
  · simp [stepPermState, hv.lower_len]
  · exact list_insertIdx_nodup hv.upper_nodup hi_up hk
  · exact List.pairwise_cons.mpr ⟨fun y hy ↦ Fin.lt_def.mpr (hi ▸ hv.lower_lt y hy),
      hv.lower_sorted⟩
  · intro x hx
    rw [stepPermState, List.mem_insertIdx hk] at hx
    rcases hx with rfl | hx
    · omega
    · exact Nat.lt_succ_of_lt (hv.upper_lt x hx)
  · intro y hy
    simp only [stepPermState, List.mem_cons] at hy
    rcases hy with rfl | hy
    · omega
    · exact Nat.lt_succ_of_lt (hv.lower_lt y hy)
  · intro x
    simp only [stepPermState, List.mem_insertIdx hk, hv.next?_dom]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Nat.lt_succ_of_lt h1, ?_⟩
      rintro (rfl | hmem)
      · exact absurd hi h1.ne
      · exact h2 hmem
    · rintro ⟨h1, hnot⟩
      have hne : (x : ℕ) ≠ m := fun h ↦ hnot (Or.inl (Fin.ext (h.trans hi.symm)))
      exact ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) hne, fun hmem ↦ hnot (Or.inr hmem)⟩
  · intro y
    simp only [stepPermState, List.mem_cons, hv.next?_range]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Nat.lt_succ_of_lt h1, ?_⟩
      rintro (rfl | hmem)
      · exact absurd hi h1.ne
      · exact h2 hmem
    · rintro ⟨h1, hnot⟩
      have hne : (y : ℕ) ≠ m := fun h ↦ hnot (Or.inl (Fin.ext (h.trans hi.symm)))
      exact ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) hne, fun hmem ↦ hnot (Or.inr hmem)⟩

private lemma isValid_stepDown {n m h' : ℕ} {st : PermPrefixState n} (hv : st.IsValid m (h' + 1))
    (i : Fin n) (hi : (i : ℕ) = m) (hm : m + 1 ≤ n) (ℓ : Fin (h' + 1)) :
    (stepPermState i (.down (h' + 1) ℓ) st).IsValid (m + 1) h' := by
  have hup_len : st.upper.length = h' + 1 := hv.upper_len
  have hlo_len : st.lower.length = h' + 1 := hv.lower_len
  obtain ⟨x0, utail, hut⟩ : ∃ x0 utail, st.upper = x0 :: utail := by
    cases h : st.upper with
    | nil => simp [h] at hup_len
    | cons a t => exact ⟨a, t, rfl⟩
  have hx0_mem : x0 ∈ st.upper := by rw [hut]; simp
  have hx0_lt : (x0 : ℕ) < m := hv.upper_lt x0 hx0_mem
  have hx0_ne : x0 ≠ i := fun h ↦ hx0_lt.ne (congrArg Fin.val h |>.trans hi)
  have hx0_not : x0 ∉ utail := by
    have hnd := hv.upper_nodup
    rw [hut, List.nodup_cons] at hnd
    exact hnd.1
  have hℓ : ℓ.1 < st.lower.length := by rw [hlo_len]; exact ℓ.isLt
  set y0 := st.lower.getD ℓ.1 i
  have hperm := list_perm_getD_eraseIdx st.lower ℓ.1 i hℓ
  have hy0_mem : y0 ∈ st.lower := list_getD_mem hℓ
  have hy0_lt : (y0 : ℕ) < m := hv.lower_lt y0 hy0_mem
  have hy0_ne : y0 ≠ i := fun h ↦ hy0_lt.ne (congrArg Fin.val h |>.trans hi)
  have hy0_not : y0 ∉ st.lower.eraseIdx ℓ.1 := by
    have hnd := hv.lower_nodup
    rw [hperm.nodup_iff, List.nodup_cons] at hnd
    exact hnd.1
  let f1 : Fin n → Option (Fin n) := fun z ↦ if z = i then some y0 else st.next? z
  have hf1_none : f1 x0 = none := by
    simp [f1, hx0_ne, hv.next?_none_of_mem_upper hx0_mem]
  have hf1_no_i : ∀ x, f1 x ≠ some i := by
    intro x hfx
    by_cases hxi : x = i
    · simp [f1, hxi, hy0_ne] at hfx
    · simp only [f1, hxi, ↓reduceIte] at hfx
      exact absurd hi (hv.next?_some_prop hfx).2.2.1.ne
  have hf1_inj : ∀ x₁ x₂ y, f1 x₁ = some y → f1 x₂ = some y → x₁ = x₂ :=
    optionFn_update_inj (fun x hx ↦ (hv.next?_some_prop hx).2.2.2 hy0_mem) hv.next?_inj
  refine ⟨hm, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [stepPermState, hut] using hup_len
  · rw [stepPermState, List.length_eraseIdx, hlo_len]
    split_ifs <;> omega
  · have hnd := hv.upper_nodup
    rw [hut, List.nodup_cons] at hnd
    simpa [stepPermState, hut] using hnd.2
  · exact hv.lower_sorted.eraseIdx ℓ.1
  · intro x hx
    simp only [stepPermState, hut, List.tail_cons] at hx
    exact Nat.lt_succ_of_lt (hv.upper_lt x (hut ▸ List.mem_cons_of_mem x0 hx))
  · intro y hy
    simp only [stepPermState] at hy
    exact Nat.lt_succ_of_lt (hv.lower_lt y (hperm.mem_iff.mpr (List.mem_cons.mpr (Or.inr hy))))
  · intro z
    simp only [stepPermState, hut, List.headD_cons, List.tail_cons]
    change (if z = x0 then some i else f1 z).isSome ↔ _
    rw [optionFn_update_isSome]
    simp only [f1, optionFn_update_isSome, hv.next?_dom]
    constructor
    · rintro (rfl | rfl | ⟨hz1, hz2⟩)
      · exact ⟨Nat.lt_succ_of_lt hx0_lt, hx0_not⟩
      · exact ⟨by omega, fun hmem ↦
          (hv.upper_lt _ (hut ▸ List.mem_cons_of_mem x0 hmem)).ne hi⟩
      · exact ⟨Nat.lt_succ_of_lt hz1, fun hmem ↦ hz2 (hut ▸ List.mem_cons_of_mem x0 hmem)⟩
    · rintro ⟨hz1, hz2⟩
      by_cases hzx : z = x0
      · exact Or.inl hzx
      · by_cases hzi : z = i
        · exact Or.inr (Or.inl hzi)
        · have hzne : (z : ℕ) ≠ m := fun h ↦ hzi (Fin.ext (h.trans hi.symm))
          refine Or.inr (Or.inr ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hz1) hzne, fun hmem ↦ ?_⟩)
          rw [hut, List.mem_cons] at hmem
          exact hmem.elim hzx hz2
  · intro y
    simp only [stepPermState, hut, List.headD_cons]
    change (∃ x, (if x = x0 then some i else f1 x) = some y) ↔ _
    rw [optionFn_update_range hf1_none, optionFn_update_range (hv.next?_none_of_ge hi.ge),
      hv.next?_range y]
    constructor
    · rintro (rfl | rfl | ⟨hy1, hy2⟩)
      · refine ⟨by omega, fun hmem ↦ ?_⟩
        exact (hv.lower_lt _ (hperm.mem_iff.mpr (List.mem_cons.mpr (Or.inr hmem)))).ne hi
      · exact ⟨Nat.lt_succ_of_lt hy0_lt, hy0_not⟩
      · exact ⟨Nat.lt_succ_of_lt hy1,
          fun hmem ↦ hy2 (hperm.mem_iff.mpr (List.mem_cons.mpr (Or.inr hmem)))⟩
    · rintro ⟨hy1, hy2⟩
      by_cases hyi : y = i
      · exact Or.inl hyi
      · by_cases hy0 : y = y0
        · exact Or.inr (Or.inl hy0)
        · have hyne : (y : ℕ) ≠ m := fun h ↦ hyi (Fin.ext (h.trans hi.symm))
          refine Or.inr (Or.inr ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hy1) hyne, fun hmem ↦ ?_⟩)
          exact (List.mem_cons.mp (hperm.mem_iff.mp hmem)).elim hy0 hy2
  · intro x₁ x₂ y h1 h2
    simp only [stepPermState, hut, List.headD_cons] at h1 h2
    exact optionFn_update_inj hf1_no_i hf1_inj x₁ x₂ y h1 h2

private lemma isValid_stepFix {n m h : ℕ} {st : PermPrefixState n} (hv : st.IsValid m h)
    (i : Fin n) (hi : (i : ℕ) = m) (hm : m + 1 ≤ n) :
    (stepPermState i (.levelFix h) st).IsValid (m + 1) h := by
  refine ⟨hm, hv.upper_len, hv.lower_len, hv.upper_nodup, hv.lower_sorted, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx; exact Nat.lt_succ_of_lt (hv.upper_lt x hx)
  · intro y hy; exact Nat.lt_succ_of_lt (hv.lower_lt y hy)
  · intro z
    simp only [stepPermState, optionFn_update_isSome, hv.next?_dom]
    constructor
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨by omega, fun hmem ↦ (hv.upper_lt _ hmem).ne hi⟩
      · exact ⟨Nat.lt_succ_of_lt h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hzi : z = i
      · exact Or.inl hzi
      · have hzne : (z : ℕ) ≠ m := fun h ↦ hzi (Fin.ext (h.trans hi.symm))
        exact Or.inr ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) hzne, h2⟩
  · intro y
    simp only [stepPermState, optionFn_update_range (hv.next?_none_of_ge hi.ge), hv.next?_range]
    constructor
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨by omega, fun hmem ↦ (hv.lower_lt _ hmem).ne hi⟩
      · exact ⟨Nat.lt_succ_of_lt h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hyi : y = i
      · exact Or.inl hyi
      · have hyne : (y : ℕ) ≠ m := fun h ↦ hyi (Fin.ext (h.trans hi.symm))
        exact Or.inr ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) hyne, h2⟩
  · exact optionFn_update_inj (fun x hx ↦ absurd hi (hv.next?_some_prop hx).2.2.1.ne) hv.next?_inj

private lemma isValid_stepCdrise {n m h' : ℕ} {st : PermPrefixState n} (hv : st.IsValid m (h' + 1))
    (i : Fin n) (hi : (i : ℕ) = m) (hm : m + 1 ≤ n) (ℓ : Fin (h' + 1)) :
    (stepPermState i (.levelCdrise (h' + 1) ℓ) st).IsValid (m + 1) (h' + 1) := by
  have hup_len : st.upper.length = h' + 1 := hv.upper_len
  obtain ⟨x0, utail, hut⟩ : ∃ x0 utail, st.upper = x0 :: utail := by
    cases h : st.upper with
    | nil => simp [h] at hup_len
    | cons a t => exact ⟨a, t, rfl⟩
  have hk : ℓ.1 ≤ utail.length := by
    have hut_len : utail.length = h' := by simpa [hut] using hup_len
    rw [hut_len]; exact Nat.le_of_lt_succ ℓ.isLt
  have hx0_mem : x0 ∈ st.upper := by rw [hut]; simp
  have hx0_lt : (x0 : ℕ) < m := hv.upper_lt x0 hx0_mem
  have hx0_not : x0 ∉ utail := by
    have hnd := hv.upper_nodup
    rw [hut, List.nodup_cons] at hnd
    exact hnd.1
  have hi_utail : i ∉ utail := fun hmem ↦
    (hv.upper_lt i (hut ▸ List.mem_cons_of_mem x0 hmem)).ne hi
  refine ⟨hm, ?_, hv.lower_len, ?_, hv.lower_sorted, ?_, ?_, ?_, ?_, ?_⟩
  · rw [stepPermState, hut, List.tail_cons, List.length_insertIdx]
    have hut_len : utail.length = h' := by simpa [hut] using hup_len
    rw [hut_len]
    split_ifs <;> omega
  · have hnd := hv.upper_nodup
    rw [hut, List.nodup_cons] at hnd
    simpa [stepPermState, hut] using list_insertIdx_nodup hnd.2 hi_utail hk
  · intro x hx
    simp only [stepPermState, hut, List.tail_cons, List.mem_insertIdx hk] at hx
    rcases hx with rfl | hx
    · omega
    · exact Nat.lt_succ_of_lt (hv.upper_lt x (hut ▸ List.mem_cons_of_mem x0 hx))
  · intro y hy; exact Nat.lt_succ_of_lt (hv.lower_lt y hy)
  · intro z
    simp only [stepPermState, hut, List.headD_cons, List.tail_cons, List.mem_insertIdx hk,
      optionFn_update_isSome, hv.next?_dom]
    constructor
    · rintro (rfl | ⟨hz1, hz2⟩)
      · refine ⟨Nat.lt_succ_of_lt hx0_lt, ?_⟩
        rintro (h | h)
        · exact absurd hi (h ▸ hx0_lt).ne
        · exact hx0_not h
      · refine ⟨Nat.lt_succ_of_lt hz1, ?_⟩
        rintro (rfl | hmem)
        · exact absurd hi hz1.ne
        · exact hz2 (hut ▸ List.mem_cons_of_mem x0 hmem)
    · rintro ⟨hz1, hnot⟩
      by_cases hzx : z = x0
      · exact Or.inl hzx
      · have hzi : z ≠ i := fun h ↦ hnot (Or.inl h)
        have hzne : (z : ℕ) ≠ m := fun h ↦ hzi (Fin.ext (h.trans hi.symm))
        refine Or.inr ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hz1) hzne, fun hmem ↦ ?_⟩
        rw [List.mem_cons] at hmem
        exact hmem.elim hzx fun ht ↦ hnot (Or.inr ht)
  · intro y
    simp only [stepPermState, hut, List.headD_cons,
      optionFn_update_range (hv.next?_none_of_mem_upper hx0_mem), hv.next?_range]
    constructor
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨by omega, fun hmem ↦ (hv.lower_lt _ hmem).ne hi⟩
      · exact ⟨Nat.lt_succ_of_lt h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hyi : y = i
      · exact Or.inl hyi
      · have hyne : (y : ℕ) ≠ m := fun h ↦ hyi (Fin.ext (h.trans hi.symm))
        exact Or.inr ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) hyne, h2⟩
  · simp only [stepPermState, hut, List.headD_cons]
    exact optionFn_update_inj (fun x hx ↦ absurd hi (hv.next?_some_prop hx).2.2.1.ne) hv.next?_inj

private lemma isValid_stepCdfall {n m h' : ℕ} {st : PermPrefixState n} (hv : st.IsValid m (h' + 1))
    (i : Fin n) (hi : (i : ℕ) = m) (hm : m + 1 ≤ n) (ℓ : Fin (h' + 1)) :
    (stepPermState i (.levelCdfall (h' + 1) ℓ) st).IsValid (m + 1) (h' + 1) := by
  have hlo_len : st.lower.length = h' + 1 := hv.lower_len
  have hℓ : ℓ.1 < st.lower.length := by rw [hlo_len]; exact ℓ.isLt
  set y0 := st.lower.getD ℓ.1 i
  have hperm := list_perm_getD_eraseIdx st.lower ℓ.1 i hℓ
  have hy0_mem : y0 ∈ st.lower := list_getD_mem hℓ
  have hy0_lt : (y0 : ℕ) < m := hv.lower_lt y0 hy0_mem
  have hy0_not : y0 ∉ st.lower.eraseIdx ℓ.1 := by
    have hnd := hv.lower_nodup
    rw [hperm.nodup_iff, List.nodup_cons] at hnd
    exact hnd.1
  refine ⟨hm, hv.upper_len, ?_, hv.upper_nodup, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [stepPermState, List.length_cons, List.length_eraseIdx, hlo_len]
    split_ifs <;> omega
  · exact List.pairwise_cons.mpr ⟨fun y hy ↦ Fin.lt_def.mpr
      (hi ▸ hv.lower_lt y (hperm.mem_iff.mpr (List.mem_cons.mpr (Or.inr hy)))),
      hv.lower_sorted.eraseIdx ℓ.1⟩
  · intro x hx; exact Nat.lt_succ_of_lt (hv.upper_lt x hx)
  · intro y hy
    simp only [stepPermState, List.mem_cons] at hy
    rcases hy with rfl | hy
    · omega
    · exact Nat.lt_succ_of_lt (hv.lower_lt y (hperm.mem_iff.mpr (List.mem_cons.mpr (Or.inr hy))))
  · intro z
    simp only [stepPermState, optionFn_update_isSome, hv.next?_dom]
    constructor
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨by omega, fun hmem ↦ (hv.upper_lt _ hmem).ne hi⟩
      · exact ⟨Nat.lt_succ_of_lt h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases hzi : z = i
      · exact Or.inl hzi
      · have hzne : (z : ℕ) ≠ m := fun h ↦ hzi (Fin.ext (h.trans hi.symm))
        exact Or.inr ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) hzne, h2⟩
  · intro y
    simp only [stepPermState, List.mem_cons,
      optionFn_update_range (hv.next?_none_of_ge hi.ge), hv.next?_range]
    constructor
    · rintro (rfl | ⟨hy1, hy2⟩)
      · refine ⟨Nat.lt_succ_of_lt hy0_lt, ?_⟩
        rintro (h | hmem)
        · change y0 = i at h; exact absurd hi (h ▸ hy0_lt).ne
        · exact hy0_not hmem
      · refine ⟨Nat.lt_succ_of_lt hy1, ?_⟩
        rintro (rfl | hmem)
        · exact absurd hi hy1.ne
        · exact hy2 (hperm.mem_iff.mpr (List.mem_cons.mpr (Or.inr hmem)))
    · rintro ⟨hy1, hnot⟩
      by_cases hy0 : y = y0
      · exact Or.inl hy0
      · have hyi : y ≠ i := fun h ↦ hnot (Or.inl h)
        have hyne : (y : ℕ) ≠ m := fun h ↦ hyi (Fin.ext (h.trans hi.symm))
        refine Or.inr ⟨Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hy1) hyne, fun hmem ↦ ?_⟩
        exact (List.mem_cons.mp (hperm.mem_iff.mp hmem)).elim hy0 fun ht ↦ hnot (Or.inr ht)
  · simp only [stepPermState]
    exact optionFn_update_inj (fun x hx ↦ (hv.next?_some_prop hx).2.2.2 hy0_mem) hv.next?_inj

theorem isValid_stepPermState {n m h k : ℕ} {s : MotzkinStep} (hs : s.nextHeight? h = some k)
    (lbl : MotzkinStepLabel s h) {st : PermPrefixState n} (hv : st.IsValid m h)
    (hm : m + 1 ≤ n) :
    (stepPermState ⟨m, Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hm⟩ lbl st).IsValid (m + 1) k := by
  cases lbl with
  | up _ ℓ =>
    obtain rfl : h + 1 = k := Option.some.inj hs
    exact isValid_stepUp hv ⟨m, _⟩ rfl hm ℓ
  | down _ ℓ =>
    cases h with
    | zero => simp at hs
    | succ h' =>
      obtain rfl : h' = k := Option.some.inj hs
      exact isValid_stepDown hv ⟨m, _⟩ rfl hm ℓ
  | levelFix _ =>
    obtain rfl : h = k := Option.some.inj hs
    exact isValid_stepFix hv ⟨m, _⟩ rfl hm
  | levelCdrise _ ℓ =>
    cases h with
    | zero => exact ℓ.elim0
    | succ h' =>
      obtain rfl : h' + 1 = k := Option.some.inj hs
      exact isValid_stepCdrise hv ⟨m, _⟩ rfl hm ℓ
  | levelCdfall _ ℓ =>
    cases h with
    | zero => exact ℓ.elim0
    | succ h' =>
      obtain rfl : h' + 1 = k := Option.some.inj hs
      exact isValid_stepCdfall hv ⟨m, _⟩ rfl hm ℓ

/-- Execute a `MotzkinHistoryPath` of length `p` from cut `m` (`m + p = n`). -/
def runHistoryAux (n : ℕ) :
    ∀ {p m h l : ℕ}, m + p = n → MotzkinHistoryPath p h l → PermPrefixState n → PermPrefixState n
  | 0, _, _, _, _, .nil _, st => st
  | p + 1, m, _, _, hmp, .cons _ _ lbl tail, st =>
    let i : Fin n := ⟨m, Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos p)) hmp.le⟩
    runHistoryAux n (p := p) (m := m + 1) (by omega) tail (stepPermState i lbl st)

/-- Final state after running a full `MotzkinHistoryPath n 0 0` from the empty state. -/
def runHistory {n : ℕ} (ω : MotzkinHistoryPath n 0 0) : PermPrefixState n :=
  runHistoryAux n (zero_add n) ω (PermPrefixState.empty n)

theorem isValid_runHistoryAux {n : ℕ} :
    ∀ {p m h l : ℕ} (hmp : m + p = n) (ω : MotzkinHistoryPath p h l)
      {st : PermPrefixState n}, st.IsValid m h → (runHistoryAux n hmp ω st).IsValid n l
  | 0, m, _, _, hmp, .nil _, st, hv => by
    obtain rfl : m = n := by omega
    exact hv
  | p + 1, m, _, _, hmp, .cons _ hs lbl tail, st, hv => by
    rw [runHistoryAux]
    exact isValid_runHistoryAux (p := p) (m := m + 1) (by omega) tail
      (isValid_stepPermState hs lbl hv (by omega))

theorem isValid_runHistory {n : ℕ} (ω : MotzkinHistoryPath n 0 0) :
    (runHistory ω).IsValid n 0 :=
  isValid_runHistoryAux (zero_add n) ω (PermPrefixState.isValid_empty n)

/-- Permutation decoded from a `MotzkinHistoryPath n 0 0`. -/
noncomputable def permOfHistory {n : ℕ} (ω : MotzkinHistoryPath n 0 0) : Perm (Fin n) :=
  (runHistory ω).toPerm (isValid_runHistory ω)

@[simp] theorem runHistoryAux_nil {n m h : ℕ} (hmp : m + 0 = n)
    (st : PermPrefixState n) :
    runHistoryAux n hmp (MotzkinHistoryPath.nil h) st = st := rfl

@[simp] theorem runHistoryAux_cons {n p m h k l : ℕ} (hmp : m + (p + 1) = n)
    (s : MotzkinStep) (hs : s.nextHeight? h = some k) (lbl : MotzkinStepLabel s h)
    (tail : MotzkinHistoryPath p k l) (st : PermPrefixState n) :
    runHistoryAux n hmp (MotzkinHistoryPath.cons s hs lbl tail) st =
      runHistoryAux n (p := p) (m := m + 1) (by omega) tail
        (stepPermState
          ⟨m, Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.succ_pos p)) hmp.le⟩ lbl st) :=
  rfl

theorem runHistory_def {n : ℕ} (ω : MotzkinHistoryPath n 0 0) :
    runHistory ω = runHistoryAux n (zero_add n) ω (PermPrefixState.empty n) := rfl

theorem permOfHistory_def {n : ℕ} (ω : MotzkinHistoryPath n 0 0) :
    permOfHistory ω = (runHistory ω).toPerm (isValid_runHistory ω) := rfl

end PrefixAutomaton

end Papers.arxiv_2306_11500
