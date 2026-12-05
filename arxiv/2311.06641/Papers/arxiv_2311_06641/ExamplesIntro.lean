module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Nishimura, Efe A. Ok, "Best Complete
   Approximations of Preference Relations", arXiv:2311.06641 (v1),
   https://arxiv.org/abs/2311.06641v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06641.Duality
public import Papers.arxiv_2311_06641.CanonicalLayers
public import Mathlib.Data.Set.Card

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Sigma
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Examples 1–5 and Multi-Approximation Remark

This module formalizes Examples 1–5 and the remark after Example 5 from Nishimura and Ok,
"Best Complete Approximations of Preference Relations" (`arXiv:2311.06641v1`, Sections 2.2,
3.2, 3.3, and 5.1) using standard Lean axioms.

## Main declarations

- **Example 1**: `ex1R`, `ex1R₁`, `ex1R₂`, `ex1_ksbDist_one`, `ex1_ksbDist_two`,
  `ex1_choiceDiff_ncard_one`, `ex1_choiceDiff_ncard_two`, `ex1_topDiffDist_one`,
  `ex1_topDiffDist_two`.
- **Example 2**: `ex2R`, `ex2Comp`, `ex2_isCompletion_iff`, `ex2_comp_injective`,
  `ex2_topDiffDist`, `ex2_bcaSet`, `ex2_satisfiesConditionStar`, `ex2_ksbMinimizer_iff`.
- **Example 3**: `ex3R`, `ex3Comp₀`, `ex3Comp₁`, `ex3_isMaximalCompletion_iff`,
  `ex3_topDiffDist_zero`, `ex3_topDiffDist_one`, `ex3_bcaSet`,
  `ex3_satisfiesConditionStar`.
- **Example 4**: `ex4R`, `ex4Comp₀`, `ex4R_isPartialOrder`, `ex4_topDiffDist`, `ex4_bcaSet`,
  `ex4_satisfiesConditionStar`.
- **Example 5**: `ex5R`, `ex5Comp₀`, `ex5Comp₁`, `ex5_isMaximalCompletion_iff`,
  `ex5_topDiffDist_zero`, `ex5_topDiffDist_one`, `ex5_bcaSet`,
  `ex5_not_satisfiesConditionStar`, `ex5_satisfiesWeakConditionStar`.
- **Remark after Example 5**: `ex5RemR`, `ex5RemComp₁`, `ex5RemComp₂`, `ex5RemComp₃`,
  `ex5Rem_isMaximalCompletion_iff`, `ex5Rem_completeIndex`, `ex5Rem_topDiffDist`,
  `ex5Rem_bcaSet`, and `exists_preorder_card_bcaSet_eq`.

## Formalization Notes

- At `main.tex:956`, the remark defines $\succsim_1, \succsim_2, \succsim_3$ and writes
  $\mathrm{bca}(\succsim) = \{\succsim_0, \succsim_1, \succsim_2\}$ (a harmless index shift
  for $\{\succsim_1, \succsim_2, \succsim_3\}$).
-/

public section

namespace Papers.arxiv_2311_06641

open Finset

section FiniteHelpers

private lemma card_strictUpSet_eq {X : Type*} [Fintype X] (R : X → X → Prop)
    [DecidableRel R] (x : X) :
    (strictUpSet R x).card = (Finset.univ.filter fun y : X ↦ R y x ∧ ¬ R x y).card := by
  congr 1; ext y; simp only [mem_strictUpSet_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    Order.strictPart_iff]

private lemma completeIndex_eq_computable {X : Type*} [Fintype X] (R : X → X → Prop)
    [DecidableRel R] :
    completeIndex R = ∑ x : X, 2 ^ (Finset.univ.filter fun y : X ↦ R x y).card := by
  rw [completeIndex_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [score_def]; congr 2; ext y
  simp only [mem_downSet_iff, Finset.mem_filter, Finset.mem_univ, true_and]

private lemma topDiffDist_eq_computable {X : Type*} [Fintype X] [DecidableEq X]
    (R Q : X → X → Prop) [DecidableRel R] [DecidableRel Q] :
    topDiffDist R Q = ∑ x : X,
      (2 ^ (Fintype.card X - (Finset.univ.filter fun y : X ↦ Q y x ∧ ¬ Q x y).card - 1) +
        2 ^ (Fintype.card X - (Finset.univ.filter fun y : X ↦ R y x ∧ ¬ R x y).card - 1) -
          2 ^ ((Finset.univ.filter fun a : X ↦
            a ≠ x ∧ ¬ (R a x ∧ ¬ R x a) ∧ ¬ (Q a x ∧ ¬ Q x a)).card + 1)) := by
  rw [topDiffDist_eq_sum_strictUpSet]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  let inst : DecidablePred
      (fun a : X ↦ a ≠ x ∧ ¬ Order.StrictPart R a x ∧ ¬ Order.StrictPart Q a x) :=
    fun a ↦ decidable_of_iff (a ≠ x ∧ ¬ (R a x ∧ ¬ R x a) ∧ ¬ (Q a x ∧ ¬ Q x a))
      (by simp only [Order.strictPart_iff])
  have h3 := @alphaCount_eq_card X _ R Q x inst
  have h4 : (Finset.univ.filter fun a : X ↦
      a ≠ x ∧ ¬ Order.StrictPart R a x ∧ ¬ Order.StrictPart Q a x) =
      Finset.univ.filter fun a : X ↦
        a ≠ x ∧ ¬ (R a x ∧ ¬ R x a) ∧ ¬ (Q a x ∧ ¬ Q x a) := by
    ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Order.strictPart_iff]
  rw [card_strictUpSet_eq Q x, card_strictUpSet_eq R x, h3, h4]

private lemma topDiffDist_eq_of_isCompletion_val {X : Type*} [Fintype X]
    {R Q : X → X → Prop} [DecidableRel R] [DecidableRel Q] (h : IsCompletion R Q) (d : ℕ)
    (heq : 2 * d + ∑ x : X, 2 ^ (Finset.univ.filter fun y : X ↦ Q x y).card =
      2 * ∑ x : X, 2 ^ (Fintype.card X -
        (Finset.univ.filter fun y : X ↦ R y x ∧ ¬ R x y).card - 1)) :
    topDiffDist R Q = d := by
  have h0 := two_mul_topDiffDist_add_completeIndex h
  rw [completeIndex_eq_computable] at h0; simp only [card_strictUpSet_eq] at h0; omega

private lemma maximalElements_eq_filter {X : Type*} (S : Finset X) (R : X → X → Prop)
    [DecidableRel R] :
    maximalElements S R = S.filter fun x ↦ ∀ y ∈ S, ¬ (R y x ∧ ¬ R x y) := by
  ext x; simp only [mem_maximalElements_iff, Finset.mem_filter, Order.strictPart_iff]

private lemma layerSet_zero_eq {X : Type*} [Fintype X] (R : X → X → Prop) [DecidableRel R] :
    layerSet R 0 = Finset.univ.filter fun x ↦ ∀ y : X, ¬ (R y x ∧ ¬ R x y) := by
  rw [layerSet_def, layerRemaining_zero, maximalElements_eq_filter]; ext x; simp

private lemma conditionStarTarget_eq_filter {X : Type*} [Fintype X] [DecidableEq X]
    (R : X → X → Prop) [DecidableRel R] (i : ℕ) (S : Finset X) :
    conditionStarTarget R i S = Finset.univ.filter fun y ↦
      (∃ x ∈ S, R x y ∧ ¬ R y x) ∧ ∀ x ∈ layerSet R i \ S, ¬ (R x y ∧ ¬ R y x) := by
  ext y; simp only [mem_conditionStarTarget_iff, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_sdiff, and_imp, Order.strictPart_iff]

private lemma numLayers_eq_of_nonempty_empty {X : Type*} [Fintype X] {R : X → X → Prop}
    (hR : IsPreorder X R) {n : ℕ} (hn : 1 ≤ n) (hne : (layerSet R (n - 1)).Nonempty)
    (hemp : layerSet R n = ∅) : numLayers R = n := by
  have hlt : n - 1 < numLayers R := (layerSet_nonempty_iff hR).mp hne
  have hge : ¬ n < numLayers R := fun h ↦
    Finset.not_nonempty_empty (hemp ▸ (layerSet_nonempty_iff hR).mpr h)
  omega

private lemma ssubset_singleton_absurd {α : Type*} {x : α} {S : Finset α}
    (hS : S ⊂ {x}) (hSne : S.Nonempty) : False := by
  have h1 := Finset.card_lt_card hS; have h2 := Finset.card_pos.mpr hSne
  rw [Finset.card_singleton] at h1; omega

private lemma ssubset_pair_nonempty {α : Type*} [DecidableEq α] {a b : α} {S : Finset α}
    (hS : S ⊂ {a, b}) (hSne : S.Nonempty) : S = {a} ∨ S = {b} := by
  have h1 := Finset.card_lt_card hS; have h2 : ({a, b} : Finset α).card ≤ 2 := Finset.card_le_two
  have h3 := Finset.card_pos.mpr hSne
  obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp (by omega : S.card = 1)
  exact (Finset.mem_insert.mp (hS.1 (Finset.mem_singleton_self x))).imp
    (fun h ↦ by rw [h]) (fun h ↦ by rw [Finset.mem_singleton.mp h])

private lemma preorderIndex_target_empty {X : Type*} [Fintype X] {R : X → X → Prop}
    {i : ℕ} {S : Finset X} (hY : conditionStarTarget R i S = ∅) :
    preorderIndex (InvImage R (Subtype.val : {y : X // y ∈ conditionStarTarget R i S} → X)) =
      0 :=
  @preorderIndex_empty _ _ ⟨fun ⟨_, hy⟩ ↦ by rw [hY] at hy; simp at hy⟩ _

private lemma isMaximalCompletion_of_two_top {X : Type*} {R C₀ C₁ : X → X → Prop}
    (hC₀ : IsCompletion R C₀) (hC₁ : IsCompletion R C₁)
    (hcov : ∀ Q, IsCompletion R Q → Q ≤ C₀ ∨ Q ≤ C₁)
    (h01 : ¬ C₀ ≤ C₁) (h10 : ¬ C₁ ≤ C₀) (Q : X → X → Prop) :
    IsMaximalCompletion R Q ↔ Q = C₀ ∨ Q = C₁ := by
  simp only [isMaximalCompletion_iff]; constructor
  · rintro ⟨hQ, hmax⟩; rcases hcov Q hQ with h | h
    · exact Or.inl (funext fun x ↦ funext fun y ↦ propext ⟨fun q ↦ h x y q, hmax C₀ hC₀ h x y⟩)
    · exact Or.inr (funext fun x ↦ funext fun y ↦ propext ⟨fun q ↦ h x y q, hmax C₁ hC₁ h x y⟩)
  · rintro (rfl | rfl)
    · exact ⟨hC₀, fun _ hR'' hle ↦ (hcov _ hR'').elim id fun h ↦ absurd (hle.trans h) h01⟩
    · exact ⟨hC₁, fun _ hR'' hle ↦ (hcov _ hR'').elim (fun h ↦ absurd (hle.trans h) h10) id⟩

end FiniteHelpers

section Example1

/-- Base linear order $\succsim$ of Example 1 (`main.tex:420`), `0 ≻ 1 ≻ 2 ≻ 3 ≻ 4`. -/
def ex1R (x y : Fin 5) : Prop := x.1 ≤ y.1
/-- Definitional equality expanding `ex1R`. -/
lemma ex1R_def (x y : Fin 5) : ex1R x y = (x.1 ≤ y.1) := (rfl)
/-- Characterization of `ex1R`. -/
@[simp, grind =] lemma ex1R_iff {x y : Fin 5} : ex1R x y ↔ x.1 ≤ y.1 := Iff.rfl

/-- Linear order $\succsim_1$ of Example 1 (`main.tex:424`), swapping `0` and `1`. -/
def ex1R₁ (x y : Fin 5) : Prop :=
  (if x = 0 then 1 else if x = 1 then 0 else x.1) ≤
    if y = 0 then 1 else if y = 1 then 0 else y.1
/-- Definitional equality expanding `ex1R₁`. -/
lemma ex1R₁_def (x y : Fin 5) : ex1R₁ x y = ((if x = 0 then 1 else if x = 1 then 0 else x.1) ≤
    if y = 0 then 1 else if y = 1 then 0 else y.1) := (rfl)
/-- Characterization of `ex1R₁`. -/
@[simp, grind =] lemma ex1R₁_iff {x y : Fin 5} : ex1R₁ x y ↔
    (if x = 0 then 1 else if x = 1 then 0 else x.1) ≤
      if y = 0 then 1 else if y = 1 then 0 else y.1 := Iff.rfl

/-- Linear order $\succsim_2$ of Example 1 (`main.tex:425`), swapping `3` and `4`. -/
def ex1R₂ (x y : Fin 5) : Prop :=
  (if x = 3 then 4 else if x = 4 then 3 else x.1) ≤
    if y = 3 then 4 else if y = 4 then 3 else y.1
/-- Definitional equality expanding `ex1R₂`. -/
lemma ex1R₂_def (x y : Fin 5) : ex1R₂ x y = ((if x = 3 then 4 else if x = 4 then 3 else x.1) ≤
    if y = 3 then 4 else if y = 4 then 3 else y.1) := (rfl)
/-- Characterization of `ex1R₂`. -/
@[simp, grind =] lemma ex1R₂_iff {x y : Fin 5} : ex1R₂ x y ↔
    (if x = 3 then 4 else if x = 4 then 3 else x.1) ≤
      if y = 3 then 4 else if y = 4 then 3 else y.1 := Iff.rfl

private instance : DecidableRel ex1R := fun _ _ ↦ decidable_of_iff _ ex1R_iff.symm
private instance : DecidableRel ex1R₁ := fun _ _ ↦ decidable_of_iff _ ex1R₁_iff.symm
private instance : DecidableRel ex1R₂ := fun _ _ ↦ decidable_of_iff _ ex1R₂_iff.symm

/-- `ex1R`, `ex1R₁`, and `ex1R₂` are linear orders on `Fin 5`. -/
theorem ex1R_isLinearOrder : IsLinearOrder (Fin 5) ex1R :=
  { refl := fun _ ↦ le_rfl, trans := fun _ _ _ ↦ le_trans
    antisymm := fun a b h1 h2 ↦ by revert a b h1 h2; decide, total := fun _ _ ↦ le_total _ _ }

/-- `ex1R₁` is a linear order on `Fin 5`. -/
theorem ex1R₁_isLinearOrder : IsLinearOrder (Fin 5) ex1R₁ :=
  { refl := fun _ ↦ le_rfl, trans := fun _ _ _ ↦ le_trans
    antisymm := fun a b h1 h2 ↦ by revert a b h1 h2; decide, total := fun _ _ ↦ le_total _ _ }

/-- `ex1R₂` is a linear order on `Fin 5`. -/
theorem ex1R₂_isLinearOrder : IsLinearOrder (Fin 5) ex1R₂ :=
  { refl := fun _ ↦ le_rfl, trans := fun _ _ _ ↦ le_trans
    antisymm := fun a b h1 h2 ↦ by revert a b h1 h2; decide, total := fun _ _ ↦ le_total _ _ }

/-- **Example 1** (`main.tex:428`): $d_{\mathrm{KSB}}(\succsim, \succsim_1) = 2$. -/
theorem ex1_ksbDist_one : ksbDist ex1R ex1R₁ = 2 := by rw [ksbDist_eq_card_symmDiff]; decide

/-- **Example 1** (`main.tex:428`): $d_{\mathrm{KSB}}(\succsim, \succsim_2) = 2$. -/
theorem ex1_ksbDist_two : ksbDist ex1R ex1R₂ = 2 := by rw [ksbDist_eq_card_symmDiff]; decide

/-- **Example 1** (`main.tex:436`): `ex1R` and `ex1R₁` differ on $S$ iff $\{0, 1\} \subseteq S$. -/
theorem ex1_maximalElements_ne_one_iff (S : Finset (Fin 5)) :
    maximalElements S ex1R ≠ maximalElements S ex1R₁ ↔ (0 : Fin 5) ∈ S ∧ (1 : Fin 5) ∈ S := by
  constructor
  · intro hne; by_contra hnot; apply hne
    refine maximalElements_congr fun x hx y hy ↦ ?_
    simp only [Order.strictPart_iff]
    have hagree : ∀ a b : Fin 5, ¬ (a = 0 ∧ b = 1) → ¬ (a = 1 ∧ b = 0) →
        ((ex1R a b ∧ ¬ ex1R b a) ↔ (ex1R₁ a b ∧ ¬ ex1R₁ b a)) := by decide
    exact hagree x y (fun ⟨h0, h1⟩ ↦ hnot ⟨h0 ▸ hx, h1 ▸ hy⟩)
      (fun ⟨h1, h0⟩ ↦ hnot ⟨h0 ▸ hy, h1 ▸ hx⟩)
  · rintro ⟨h0, h1⟩ hEq
    have h0mem : (0 : Fin 5) ∈ maximalElements S ex1R := by
      refine mem_maximalElements_iff.mpr ⟨h0, fun y _ hy ↦ ?_⟩
      rw [Order.strictPart_iff] at hy
      exact (show ∀ a : Fin 5, ¬ (ex1R a 0 ∧ ¬ ex1R 0 a) by decide) y hy
    have hnot1 := (mem_maximalElements_iff.mp (hEq ▸ h0mem)).2 1 h1
    rw [Order.strictPart_iff] at hnot1; exact hnot1 (by decide)

/-- **Example 1** (`main.tex:431–435`): `ex1R` and `ex1R₂` differ uniquely on $S = \{3, 4\}$. -/
theorem ex1_maximalElements_ne_two_iff (S : Finset (Fin 5)) :
    maximalElements S ex1R ≠ maximalElements S ex1R₂ ↔ S = {(3 : Fin 5), 4} := by
  constructor
  · intro hne
    by_cases h34 : (3 : Fin 5) ∈ S ∧ (4 : Fin 5) ∈ S
    · by_cases htop : ∃ z ∈ S, z = 0 ∨ z = 1 ∨ z = 2
      · obtain ⟨z, hz, hztop⟩ := htop; exfalso; apply hne; ext x
        simp only [mem_maximalElements_iff]; by_cases hx34 : x = 3 ∨ x = 4
        · have h1 : Order.StrictPart ex1R z x := by
            rw [Order.strictPart_iff]
            rcases hx34 with rfl | rfl <;> rcases hztop with rfl | rfl | rfl <;> decide
          have h2 : Order.StrictPart ex1R₂ z x := by
            rw [Order.strictPart_iff]
            rcases hx34 with rfl | rfl <;> rcases hztop with rfl | rfl | rfl <;> decide
          exact ⟨fun ⟨_, hm⟩ ↦ absurd h1 (hm z hz), fun ⟨_, hm⟩ ↦ absurd h2 (hm z hz)⟩
        · have hagree : ∀ a b : Fin 5, ¬ (b = 3 ∨ b = 4) →
              (Order.StrictPart ex1R a b ↔ Order.StrictPart ex1R₂ a b) := fun a b hab ↦ by
            simp only [Order.strictPart_iff]; revert a b hab; decide
          exact and_congr_right fun _ ↦ forall₂_congr fun y _ ↦ not_congr (hagree y x hx34)
      · ext u; simp only [Finset.mem_insert, Finset.mem_singleton]; push Not at htop
        constructor
        · intro hu; fin_cases u <;> dsimp only
          · exact False.elim ((htop 0 hu).1 rfl)
          · exact False.elim ((htop 1 hu).2.1 rfl)
          · exact False.elim ((htop 2 hu).2.2 rfl)
          · exact Or.inl rfl
          · exact Or.inr rfl
        · exact fun h ↦ h.elim (· ▸ h34.1) (· ▸ h34.2)
    · exfalso; apply hne; refine maximalElements_congr fun x hx y hy ↦ ?_
      simp only [Order.strictPart_iff]
      have hagree : ∀ a b : Fin 5, ¬ (a = 3 ∧ b = 4) → ¬ (a = 4 ∧ b = 3) →
          ((ex1R a b ∧ ¬ ex1R b a) ↔ (ex1R₂ a b ∧ ¬ ex1R₂ b a)) := by decide
      exact hagree x y (fun ⟨h3, h4⟩ ↦ h34 ⟨h3 ▸ hx, h4 ▸ hy⟩)
        (fun ⟨h4, h3⟩ ↦ h34 ⟨h3 ▸ hy, h4 ▸ hx⟩)
  · rintro rfl hEq
    have h3mem : (3 : Fin 5) ∈ maximalElements ({3, 4} : Finset (Fin 5)) ex1R := by
      refine mem_maximalElements_iff.mpr ⟨by simp, fun y hy hlt ↦ ?_⟩
      rw [Order.strictPart_iff] at hlt; revert y hy hlt; decide
    have hnot := (mem_maximalElements_iff.mp (hEq ▸ h3mem)).2 4 (by simp)
    rw [Order.strictPart_iff] at hnot; exact hnot (by decide)

/-- **Example 1** (`main.tex:438`): `ex1R` and `ex1R₁` induce distinct choices on $8$ menus. -/
theorem ex1_choiceDiff_ncard_one :
    {S : Finset (Fin 5) | maximalElements S ex1R ≠ maximalElements S ex1R₁}.ncard = 8 := by
  classical
  have hset : {S : Finset (Fin 5) | maximalElements S ex1R ≠ maximalElements S ex1R₁} =
      ((Finset.univ.filter fun S : Finset (Fin 5) ↦ (0 : Fin 5) ∈ S ∧ (1 : Fin 5) ∈ S) :
        Set (Finset (Fin 5))) := by
    ext S; simp only [Set.mem_ofPred_eq, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
      true_and, ex1_maximalElements_ne_one_iff]
  rw [hset, Set.ncard_coe_finset]; decide

/-- **Example 1** (`main.tex:434`): `ex1R` and `ex1R₂` induce distinct choices on $1$ menu. -/
theorem ex1_choiceDiff_ncard_two :
    {S : Finset (Fin 5) | maximalElements S ex1R ≠ maximalElements S ex1R₂}.ncard = 1 := by
  have hset : {S : Finset (Fin 5) | maximalElements S ex1R ≠ maximalElements S ex1R₂} =
      ({({3, 4} : Finset (Fin 5))} : Set (Finset (Fin 5))) := by
    ext S; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, ex1_maximalElements_ne_two_iff]
  rw [hset, Set.ncard_singleton]

/-- **Example 1** (`main.tex:505`): $D(\succsim, \succsim_1) = 16$. -/
theorem ex1_topDiffDist_one : topDiffDist ex1R ex1R₁ = 16 := by
  rw [topDiffDist_eq_computable]; decide

/-- **Example 1** (`main.tex:505`): $D(\succsim, \succsim_2) = 2$. -/
theorem ex1_topDiffDist_two : topDiffDist ex1R ex1R₂ = 2 := by
  rw [topDiffDist_eq_computable]; decide

end Example1

section Example2

/-- Partial order $\succsim$ of Example 2 (`main.tex:556`), `0 ≻ 1 ≻ 2` with `3` incomparable. -/
def ex2R (u v : Fin 4) : Prop := u = v ∨ (u ≠ 3 ∧ v ≠ 3 ∧ u.1 ≤ v.1)
/-- Definitional equality expanding `ex2R`. -/
lemma ex2R_def (u v : Fin 4) : ex2R u v = (u = v ∨ (u ≠ 3 ∧ v ≠ 3 ∧ u.1 ≤ v.1)) := (rfl)
/-- Characterization of `ex2R`. -/
@[simp, grind =] lemma ex2R_iff {u v : Fin 4} :
    ex2R u v ↔ u = v ∨ (u ≠ 3 ∧ v ≠ 3 ∧ u.1 ≤ v.1) := Iff.rfl

/-- Rank function for the seven completions $\succsim_0, \dots, \succsim_6$ of Example 2. -/
def ex2Rank (i : Fin 7) (u : Fin 4) : ℕ := match i.1 with
  | 0 => if u = 3 then 0 else u.1 | 1 => if u = 3 then 1 else u.1
  | 2 => if u = 3 then 2 else u.1 | 3 => if u = 3 then 0 else u.1 + 1
  | 4 => if u = 3 then 1 else if u = 0 then 0 else u.1 + 1
  | 5 => if u = 3 then 2 else if u.1 ≤ 1 then u.1 else u.1 + 1 | _ => u.1
/-- Definitional equality expanding `ex2Rank`. -/
lemma ex2Rank_def (i : Fin 7) (u : Fin 4) : ex2Rank i u = (match i.1 with
  | 0 => if u = 3 then 0 else u.1 | 1 => if u = 3 then 1 else u.1
  | 2 => if u = 3 then 2 else u.1 | 3 => if u = 3 then 0 else u.1 + 1
  | 4 => if u = 3 then 1 else if u = 0 then 0 else u.1 + 1
  | 5 => if u = 3 then 2 else if u.1 ≤ 1 then u.1 else u.1 + 1 | _ => u.1) := (rfl)
/-- Simplification lemma for `ex2Rank`. -/
@[simp, grind =] lemma ex2Rank_apply (i : Fin 7) (u : Fin 4) : ex2Rank i u = match i.1 with
  | 0 => if u = 3 then 0 else u.1 | 1 => if u = 3 then 1 else u.1
  | 2 => if u = 3 then 2 else u.1 | 3 => if u = 3 then 0 else u.1 + 1
  | 4 => if u = 3 then 1 else if u = 0 then 0 else u.1 + 1
  | 5 => if u = 3 then 2 else if u.1 ≤ 1 then u.1 else u.1 + 1 | _ => u.1 := (rfl)

/-- The seven completions $\succsim_0, \dots, \succsim_6$ of Example 2 (`main.tex:682`). -/
def ex2Comp (i : Fin 7) (u v : Fin 4) : Prop := ex2Rank i u ≤ ex2Rank i v
/-- Definitional equality expanding `ex2Comp`. -/
lemma ex2Comp_def (i : Fin 7) (u v : Fin 4) :
    ex2Comp i u v = (ex2Rank i u ≤ ex2Rank i v) := (rfl)
/-- Characterization of `ex2Comp`. -/
@[simp, grind =] lemma ex2Comp_iff {i : Fin 7} {u v : Fin 4} :
    ex2Comp i u v ↔ ex2Rank i u ≤ ex2Rank i v := Iff.rfl

private instance : DecidableRel ex2R := fun _ _ ↦ decidable_of_iff _ ex2R_iff.symm
private instance (i : Fin 7) : DecidableRel (ex2Comp i) :=
  fun _ _ ↦ decidable_of_iff _ ex2Comp_iff.symm

/-- `ex2R` is a partial order on `Fin 4`. -/
theorem ex2R_isPartialOrder : IsPartialOrder (Fin 4) ex2R :=
  { refl := fun _ ↦ Or.inl rfl
    trans := fun a b c h1 h2 ↦ by revert a b c h1 h2; decide
    antisymm := fun a b h1 h2 ↦ by revert a b h1 h2; decide }

/-- Each `ex2Comp i` is a completion of `ex2R`. -/
lemma ex2Comp_isCompletion (i : Fin 7) : IsCompletion ex2R (ex2Comp i) := by
  refine isCompletion_iff.mpr ⟨⟨fun _ _ ↦ le_total _ _, fun _ _ _ ↦ le_trans⟩, ?_, ?_⟩
  · exact (by decide : ∀ j : Fin 7, ∀ u v : Fin 4, ex2R u v → ex2Comp j u v) i
  · intro u v huv; rw [Order.strictPart_iff] at huv ⊢
    exact (by decide : ∀ j : Fin 7, ∀ a b : Fin 4, ex2R a b → ¬ ex2R b a →
      ex2Comp j a b ∧ ¬ ex2Comp j b a) i u v huv.1 huv.2

/-- **Example 2** (`main.tex:681–682`): `ex2Comp 0..6` are the exact seven completions of `ex2R`. -/
theorem ex2_isCompletion_iff (Q : Fin 4 → Fin 4 → Prop) :
    IsCompletion ex2R Q ↔ ∃ i : Fin 7, Q = ex2Comp i := by
  constructor
  · intro hQ
    have h01 := hQ.strictPart_le 0 1 (by rw [Order.strictPart_iff]; decide)
    have h12 := hQ.strictPart_le 1 2 (by rw [Order.strictPart_iff]; decide)
    have h02 := hQ.isPreferenceRel.strictPart_trans h01 h12
    have hclose (j : Fin 7) (c1 : Q 3 0 ↔ ex2Comp j 3 0) (c2 : Q 0 3 ↔ ex2Comp j 0 3)
        (c3 : Q 3 1 ↔ ex2Comp j 3 1) (c4 : Q 1 3 ↔ ex2Comp j 1 3)
        (c5 : Q 3 2 ↔ ex2Comp j 3 2) (c6 : Q 2 3 ↔ ex2Comp j 2 3) : Q = ex2Comp j := by
      have hj := ex2Comp_isCompletion j
      have hj01 := hj.strictPart_le 0 1 (by rw [Order.strictPart_iff]; decide)
      have hj12 := hj.strictPart_le 1 2 (by rw [Order.strictPart_iff]; decide)
      have hj02 := hj.isPreferenceRel.strictPart_trans hj01 hj12
      funext u v; apply propext; fin_cases u <;> fin_cases v <;> first
        | exact iff_of_true (hQ.isPreferenceRel.refl _) (hj.isPreferenceRel.refl _)
        | exact iff_of_true h01.1 hj01.1 | exact iff_of_true h02.1 hj02.1
        | exact iff_of_true h12.1 hj12.1 | exact iff_of_false h01.2 hj01.2
        | exact iff_of_false h02.2 hj02.2 | exact iff_of_false h12.2 hj12.2
        | exact c1 | exact c2 | exact c3 | exact c4 | exact c5 | exact c6
    by_cases h30 : Q 3 0
    · have h31 := hQ.isPreferenceRel.trans h30 h01.1
      have h32 := hQ.isPreferenceRel.trans h30 h02.1
      have hn13 : ¬ Q 1 3 := fun h ↦ h01.2 (hQ.isPreferenceRel.trans h h30)
      have hn23 : ¬ Q 2 3 := fun h ↦ h02.2 (hQ.isPreferenceRel.trans h h30)
      by_cases h03 : Q 0 3
      · exact ⟨0, hclose 0 (iff_of_true h30 (by decide)) (iff_of_true h03 (by decide))
          (iff_of_true h31 (by decide)) (iff_of_false hn13 (by decide))
          (iff_of_true h32 (by decide)) (iff_of_false hn23 (by decide))⟩
      · exact ⟨3, hclose 3 (iff_of_true h30 (by decide)) (iff_of_false h03 (by decide))
          (iff_of_true h31 (by decide)) (iff_of_false hn13 (by decide))
          (iff_of_true h32 (by decide)) (iff_of_false hn23 (by decide))⟩
    · have h03 := (hQ.isPreferenceRel.complete 3 0).resolve_left h30
      by_cases h31 : Q 3 1
      · have h32 := hQ.isPreferenceRel.trans h31 h12.1
        have hn23 : ¬ Q 2 3 := fun h ↦ h12.2 (hQ.isPreferenceRel.trans h h31)
        by_cases h13 : Q 1 3
        · exact ⟨1, hclose 1 (iff_of_false h30 (by decide)) (iff_of_true h03 (by decide))
            (iff_of_true h31 (by decide)) (iff_of_true h13 (by decide))
            (iff_of_true h32 (by decide)) (iff_of_false hn23 (by decide))⟩
        · exact ⟨4, hclose 4 (iff_of_false h30 (by decide)) (iff_of_true h03 (by decide))
            (iff_of_true h31 (by decide)) (iff_of_false h13 (by decide))
            (iff_of_true h32 (by decide)) (iff_of_false hn23 (by decide))⟩
      · have h13 := (hQ.isPreferenceRel.complete 3 1).resolve_left h31
        by_cases h32 : Q 3 2
        · by_cases h23 : Q 2 3
          · exact ⟨2, hclose 2 (iff_of_false h30 (by decide)) (iff_of_true h03 (by decide))
              (iff_of_false h31 (by decide)) (iff_of_true h13 (by decide))
              (iff_of_true h32 (by decide)) (iff_of_true h23 (by decide))⟩
          · exact ⟨5, hclose 5 (iff_of_false h30 (by decide)) (iff_of_true h03 (by decide))
              (iff_of_false h31 (by decide)) (iff_of_true h13 (by decide))
              (iff_of_true h32 (by decide)) (iff_of_false h23 (by decide))⟩
        · have h23 := (hQ.isPreferenceRel.complete 3 2).resolve_left h32
          exact ⟨6, hclose 6 (iff_of_false h30 (by decide)) (iff_of_true h03 (by decide))
            (iff_of_false h31 (by decide)) (iff_of_true h13 (by decide))
            (iff_of_false h32 (by decide)) (iff_of_true h23 (by decide))⟩
  · rintro ⟨i, rfl⟩; exact ex2Comp_isCompletion i

/-- **Example 2**: all seven completions `ex2Comp 0..6` are pairwise distinct. -/
theorem ex2_comp_injective : Function.Injective ex2Comp := by
  intro i j h
  let sig : Fin 7 → Bool × Bool × Bool × Bool × Bool × Bool := fun k ↦
    (decide (ex2Comp k 3 0), decide (ex2Comp k 0 3), decide (ex2Comp k 3 1),
     decide (ex2Comp k 1 3), decide (ex2Comp k 3 2), decide (ex2Comp k 2 3))
  have hsig : sig i = sig j := by simp only [sig, h]
  exact (by decide : ∀ a b : Fin 7, sig a = sig b → a = b) i j hsig

/-- **Example 2** (`main.tex:683–685`): `D(ex2R, ex2Comp i) = 3, 5, 6, 7, 7, 7, 7`. -/
theorem ex2_topDiffDist (i : Fin 7) :
    topDiffDist ex2R (ex2Comp i) =
      if i = 0 then 3 else if i = 1 then 5 else if i = 2 then 6 else 7 := by
  refine topDiffDist_eq_of_isCompletion_val (ex2Comp_isCompletion i) _ ?_; revert i; decide

/-- **Example 2** (`main.tex:686–687`): $\mathrm{bca}(\succsim) = \{\succsim_0\}$. -/
theorem ex2_bcaSet : bcaSet ex2R = {ex2Comp 0} := by
  have hidx : ∀ i : Fin 7, completeIndex (ex2Comp i) ≤ completeIndex (ex2Comp 0) ∧
      (completeIndex (ex2Comp i) = completeIndex (ex2Comp 0) → i = 0) := by
    intro i; simp only [completeIndex_eq_computable]; revert i; decide
  ext Q; simp only [mem_bcaSet_iff, Set.mem_singleton_iff]
  rw [isBestCompleteApprox_iff_forall_isCompletion_completeIndex_le
    ex2R_isPartialOrder.toIsPreorder]
  refine ⟨fun ⟨hc, hm⟩ ↦ ?_, fun h ↦ h ▸ ⟨ex2Comp_isCompletion 0, fun _ hR'' ↦ ?_⟩⟩
  · obtain ⟨i, rfl⟩ := (ex2_isCompletion_iff Q).mp hc
    rw [(hidx i).2 (le_antisymm (hidx i).1 (hm (ex2Comp 0) (ex2Comp_isCompletion 0)))]
  · obtain ⟨i, rfl⟩ := (ex2_isCompletion_iff _).mp hR''; exact (hidx i).1

/-- **Example 2** (`main.tex:1674`): `ex2R` satisfies Condition $(*)$. -/
theorem ex2_satisfiesConditionStar : SatisfiesConditionStar ex2R := by
  have hpre := ex2R_isPartialOrder.toIsPreorder
  have hL0 : layerSet ex2R 0 = {0, 3} := by rw [layerSet_zero_eq]; decide
  have hR1 : layerRemaining ex2R 1 = {1, 2} := by
    rw [layerRemaining_succ, ← layerSet_def, hL0, layerRemaining_zero]; decide
  have hL1 : layerSet ex2R 1 = {1} := by
    rw [layerSet_def, hR1, maximalElements_eq_filter]; decide
  have hR2 : layerRemaining ex2R 2 = {2} := by
    rw [layerRemaining_succ, ← layerSet_def, hR1, hL1]; decide
  have hL2 : layerSet ex2R 2 = {2} := by
    rw [layerSet_def, hR2, maximalElements_eq_filter]; decide
  have hL3 : layerSet ex2R 3 = ∅ := by
    rw [layerSet_def, layerRemaining_succ, ← layerSet_def, hR2, hL2]
    rw [show ({2} : Finset (Fin 4)) \ {2} = ∅ from by decide, maximalElements_empty]
  have hnum := numLayers_eq_of_nonempty_empty hpre (by omega) (by rw [hL2]; simp) hL3
  rw [satisfiesConditionStar_iff]; intro i hi S hS hSne; rw [hnum] at hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · rw [hL0] at hS; rcases ssubset_pair_nonempty hS hSne with rfl | rfl
    · have hY : conditionStarTarget ex2R 0 {0} = {1, 2} := by
        rw [conditionStarTarget_eq_filter, hL0]; decide
      have hlin : IsLinearOrder {y : Fin 4 // y ∈ conditionStarTarget ex2R 0 {0}}
          (InvImage ex2R Subtype.val) :=
        { refl := fun a ↦ hpre.refl a.1
          trans := fun _ _ _ h1 h2 ↦ hpre.trans _ _ _ h1 h2
          antisymm := fun a b h1 h2 ↦ Subtype.ext (ex2R_isPartialOrder.antisymm _ _ h1 h2)
          total := fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
            rw [hY] at ha hb; simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
            rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
            · exact Or.inl (by simp [InvImage])
            · exact Or.inl (by simp [InvImage])
            · exact Or.inr (by simp [InvImage])
            · exact Or.inl (by simp [InvImage]) }
      rw [preorderIndex_of_isLinearOrder hlin, Fintype.card_coe, hY]; decide
    · rw [preorderIndex_target_empty (by rw [conditionStarTarget_eq_filter, hL0]; decide)]
      exact Nat.two_pow_pos _
  · rw [hL1] at hS; exact False.elim (ssubset_singleton_absurd hS hSne)
  · rw [hL2] at hS; exact False.elim (ssubset_singleton_absurd hS hSne)

/-- **Example 2** (`main.tex:1111–1113`): the exact $d_{\mathrm{KSB}}$-minimizers of `ex2R` over
`Order.IsPreferenceRel` are `ex2Comp 3..6` (all at distance $3$). -/
theorem ex2_ksbMinimizer_iff (Q : Fin 4 → Fin 4 → Prop) :
    (Order.IsPreferenceRel Q ∧ ∀ Q' : Fin 4 → Fin 4 → Prop, Order.IsPreferenceRel Q' →
        ksbDist ex2R Q ≤ ksbDist ex2R Q') ↔
      Q = ex2Comp 3 ∨ Q = ex2Comp 4 ∨ Q = ex2Comp 5 ∨ Q = ex2Comp 6 := by
  have hstrict : ∀ i : Fin 7, 3 ≤ i.1 →
      IsStrictCompletion ex2R (ex2Comp i) ∧ ksbDist ex2R (ex2Comp i) = 3 := by
    intro i hi; refine ⟨isStrictCompletion_iff.mpr ⟨ex2Comp_isCompletion i, fun u v hnc ↦ ?_⟩, ?_⟩
    · simp only [comparable_iff, Order.strictPart_iff] at hnc ⊢; revert i hi u v hnc; decide
    · rw [ksbDist_eq_card_symmDiff]; revert i hi; decide
  constructor
  · rintro ⟨hQ, hmin⟩
    have hle3 : ksbDist ex2R Q ≤ 3 :=
      (hmin (ex2Comp 3) (ex2Comp_isCompletion 3).isPreferenceRel).trans_eq (hstrict 3 (by decide)).2
    let d (a b : Fin 4) : ℕ := @ite ℕ (ex2R a b ↔ Q a b) (Classical.propDecidable _) 0 1 +
      @ite ℕ (ex2R b a ↔ Q b a) (Classical.propDecidable _) 0 1
    have h2 : 2 * ksbDist ex2R Q = ∑ x : Fin 4, ∑ y : Fin 4, d x y := by
      rw [ksbDist_eq_sum, ← Finset.univ_product_univ (α := Fin 4) (β := Fin 4), Finset.sum_product]
      dsimp only
      have hswap : (∑ x : Fin 4, ∑ y : Fin 4,
          @ite ℕ (ex2R x y ↔ Q x y) (Classical.propDecidable _) 0 1) = ∑ x : Fin 4, ∑ y : Fin 4,
          @ite ℕ (ex2R y x ↔ Q y x) (Classical.propDecidable _) 0 1 := Finset.sum_comm
      rw [two_mul]; conv_lhs => rhs; rw [hswap]
      dsimp only [d]; simp_rw [← Finset.sum_add_distrib]
    have hd_diag (x : Fin 4) : d x x = 0 := by
      have hrx : ex2R x x := ex2R_isPartialOrder.toIsPreorder.refl x
      have hqx : Q x x := hQ.refl x; simp only [d, hrx, hqx, iff_self, ↓reduceIte]
    have hsum_eq : ksbDist ex2R Q = d 0 1 + d 0 2 + d 1 2 + d 0 3 + d 1 3 + d 2 3 := by
      rw [Fin.sum_univ_four] at h2
      simp only [Fin.sum_univ_four, hd_diag, add_zero, zero_add] at h2
      have hs (a b : Fin 4) : d a b = d b a := add_comm _ _
      rw [hs 1 0, hs 2 0, hs 3 0, hs 2 1, hs 3 1, hs 3 2] at h2; omega
    have hinc (u : Fin 4) (hu1 : ¬ ex2R u 3) (hu2 : ¬ ex2R 3 u) :
        1 ≤ d u 3 ∧ (d u 3 = 1 ↔ (Q u 3 ∧ ¬ Q 3 u) ∨ (Q 3 u ∧ ¬ Q u 3)) := by
      by_cases heq1 : (ex2R u 3 ↔ Q u 3) <;> by_cases heq2 : (ex2R 3 u ↔ Q 3 u) <;>
        simp only [d, heq1, heq2, ↓reduceIte]
      · exfalso; rcases hQ.complete u 3 with h | h
        · exact hu1 (heq1.mpr h)
        · exact hu2 (heq2.mpr h)
      · refine ⟨by omega, iff_of_true trivial (Or.inr ⟨?_, fun h ↦ hu1 (heq1.mpr h)⟩)⟩
        by_contra hn; exact heq2 ⟨fun h ↦ absurd h hu2, fun h ↦ absurd h hn⟩
      · refine ⟨by omega, iff_of_true trivial (Or.inl ⟨?_, fun h ↦ hu2 (heq2.mpr h)⟩)⟩
        by_contra hn; exact heq1 ⟨fun h ↦ absurd h hu1, fun h ↦ absurd h hn⟩
      · refine ⟨by omega, iff_of_false (by omega) ?_⟩
        rintro (⟨_, hn⟩ | ⟨_, hn⟩)
        · exact heq2 ⟨fun a ↦ absurd a hu2, fun a ↦ absurd a hn⟩
        · exact heq1 ⟨fun a ↦ absurd a hu1, fun a ↦ absurd a hn⟩
    have h03_b := hinc 0 (by decide) (by decide); have h13_b := hinc 1 (by decide) (by decide)
    have h23_b := hinc 2 (by decide) (by decide)
    have h03_ge := h03_b.1; have h13_ge := h13_b.1; have h23_ge := h23_b.1
    have hcmp (a b : Fin 4) (ha : ex2R a b) (hb : ¬ ex2R b a) : d a b = 0 ↔ Q a b ∧ ¬ Q b a := by
      by_cases heq1 : (ex2R a b ↔ Q a b) <;> by_cases heq2 : (ex2R b a ↔ Q b a) <;>
        simp only [d, heq1, heq2, ↓reduceIte]
      · exact iff_of_true trivial ⟨heq1.mp ha, fun h ↦ hb (heq2.mpr h)⟩
      · refine iff_of_false (by omega) ?_; rintro ⟨_, hn⟩
        exact heq2 ⟨fun h ↦ absurd h hb, fun h ↦ absurd h hn⟩
      · refine iff_of_false (by omega) ?_; rintro ⟨hq, _⟩
        exact heq1 ⟨fun _ ↦ hq, fun _ ↦ ha⟩
      · refine iff_of_false (by omega) ?_; rintro ⟨hq, _⟩
        exact heq1 ⟨fun _ ↦ hq, fun _ ↦ ha⟩
    have h01_0 := (hcmp 0 1 (by decide) (by decide)).mp (by omega)
    have h02_0 := (hcmp 0 2 (by decide) (by decide)).mp (by omega)
    have h12_0 := (hcmp 1 2 (by decide) (by decide)).mp (by omega)
    have hcomp : IsCompletion ex2R Q := by
      refine isCompletion_iff.mpr ⟨hQ, fun u v huv ↦ ?_, fun u v huv ↦ ?_⟩
      · fin_cases u <;> fin_cases v <;> dsimp only <;> first
          | exact hQ.refl _ | exact h01_0.1 | exact h02_0.1 | exact h12_0.1
          | exact False.elim (by revert huv; decide)
      · rw [Order.strictPart_iff] at huv ⊢
        fin_cases u <;> fin_cases v <;> dsimp only <;> first
          | exact h01_0 | exact h02_0 | exact h12_0 | exact False.elim (by revert huv; decide)
    obtain ⟨i, rfl⟩ := (ex2_isCompletion_iff Q).mp hcomp
    have h03_1 := h03_b.2.mp (by omega); have h13_1 := h13_b.2.mp (by omega)
    have h23_1 := h23_b.2.mp (by omega)
    fin_cases i
    · exact False.elim (by revert h03_1; decide)
    · exact False.elim (by revert h13_1; decide)
    · exact False.elim (by revert h23_1; decide)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr rfl))
  · rintro (rfl | rfl | rfl | rfl) <;>
      exact ⟨(ex2Comp_isCompletion _).isPreferenceRel, fun _ hQ' ↦
        strictCompletion_minimizes_ksbDist (hstrict _ (by decide)).1 hQ'⟩

end Example2

section Example3

/-- Partial order $\succsim$ of Example 3 (`main.tex:694`), `0 ≻ 1 ≻ 2` and `0 ≻ 3`. -/
def ex3R (u v : Fin 4) : Prop := u = v ∨ u = 0 ∨ (u = 1 ∧ v = 2)
/-- Definitional equality expanding `ex3R`. -/
lemma ex3R_def (u v : Fin 4) : ex3R u v = (u = v ∨ u = 0 ∨ (u = 1 ∧ v = 2)) := (rfl)
/-- Characterization of `ex3R`. -/
@[simp, grind =] lemma ex3R_iff {u v : Fin 4} :
    ex3R u v ↔ u = v ∨ u = 0 ∨ (u = 1 ∧ v = 2) := Iff.rfl

/-- Maximal completion $\succsim_0$ of Example 3 (`main.tex:736–746`), `{0} ≻ {1,3} ≻ {2}`. -/
def ex3Comp₀ (u v : Fin 4) : Prop := (if u = 3 then 1 else u.1) ≤ if v = 3 then 1 else v.1
/-- Definitional equality expanding `ex3Comp₀`. -/
lemma ex3Comp₀_def (u v : Fin 4) :
    ex3Comp₀ u v = ((if u = 3 then 1 else u.1) ≤ if v = 3 then 1 else v.1) := (rfl)
/-- Characterization of `ex3Comp₀`. -/
@[simp, grind =] lemma ex3Comp₀_iff {u v : Fin 4} :
    ex3Comp₀ u v ↔ (if u = 3 then 1 else u.1) ≤ if v = 3 then 1 else v.1 := Iff.rfl

/-- Maximal completion $\succsim_1$ of Example 3 (`main.tex:748–758`), `{0} ≻ {1} ≻ {2,3}`. -/
def ex3Comp₁ (u v : Fin 4) : Prop := (if u = 3 then 2 else u.1) ≤ if v = 3 then 2 else v.1
/-- Definitional equality expanding `ex3Comp₁`. -/
lemma ex3Comp₁_def (u v : Fin 4) :
    ex3Comp₁ u v = ((if u = 3 then 2 else u.1) ≤ if v = 3 then 2 else v.1) := (rfl)
/-- Characterization of `ex3Comp₁`. -/
@[simp, grind =] lemma ex3Comp₁_iff {u v : Fin 4} :
    ex3Comp₁ u v ↔ (if u = 3 then 2 else u.1) ≤ if v = 3 then 2 else v.1 := Iff.rfl

private instance : DecidableRel ex3R := fun _ _ ↦ decidable_of_iff _ ex3R_iff.symm
private instance : DecidableRel ex3Comp₀ := fun _ _ ↦ decidable_of_iff _ ex3Comp₀_iff.symm
private instance : DecidableRel ex3Comp₁ := fun _ _ ↦ decidable_of_iff _ ex3Comp₁_iff.symm

/-- `ex3R` is a partial order on `Fin 4`. -/
theorem ex3R_isPartialOrder : IsPartialOrder (Fin 4) ex3R :=
  { refl := fun _ ↦ Or.inl rfl
    trans := fun a b c h1 h2 ↦ by revert a b c h1 h2; decide
    antisymm := fun a b h1 h2 ↦ by revert a b h1 h2; decide }

private lemma ex3Comp₀_isCompletion : IsCompletion ex3R ex3Comp₀ :=
  isCompletion_iff.mpr ⟨⟨fun _ _ ↦ le_total _ _, fun _ _ _ ↦ le_trans⟩,
    fun u v h ↦ by revert u v h; decide, fun u v h ↦ by
      rw [Order.strictPart_iff] at h ⊢; revert u v h; decide⟩

private lemma ex3Comp₁_isCompletion : IsCompletion ex3R ex3Comp₁ :=
  isCompletion_iff.mpr ⟨⟨fun _ _ ↦ le_total _ _, fun _ _ _ ↦ le_trans⟩,
    fun u v h ↦ by revert u v h; decide, fun u v h ↦ by
      rw [Order.strictPart_iff] at h ⊢; revert u v h; decide⟩

/-- **Example 3** (`main.tex:768–769`): `ex3Comp₀` and `ex3Comp₁` are the maximal completions. -/
theorem ex3_isMaximalCompletion_iff (Q : Fin 4 → Fin 4 → Prop) :
    IsMaximalCompletion ex3R Q ↔ Q = ex3Comp₀ ∨ Q = ex3Comp₁ := by
  refine isMaximalCompletion_of_two_top ex3Comp₀_isCompletion ex3Comp₁_isCompletion (fun Q hQ ↦ ?_)
    (fun h ↦ absurd (h 3 1 (by decide)) (by decide))
    (fun h ↦ absurd (h 2 3 (by decide)) (by decide)) Q
  have h01 := hQ.strictPart_le 0 1 (by rw [Order.strictPart_iff]; decide)
  have h12 := hQ.strictPart_le 1 2 (by rw [Order.strictPart_iff]; decide)
  have h02 := hQ.isPreferenceRel.strictPart_trans h01 h12
  have h03 := hQ.strictPart_le 0 3 (by rw [Order.strictPart_iff]; decide)
  by_cases h23 : Q 2 3
  · right; have hn31 : ¬ Q 3 1 := fun h31 ↦ h12.2 (hQ.isPreferenceRel.trans h23 h31)
    intro u v huv; fin_cases u <;> fin_cases v <;> dsimp only <;> first
      | exact by decide | exact False.elim (h01.2 huv) | exact False.elim (h02.2 huv)
      | exact False.elim (h12.2 huv) | exact False.elim (h03.2 huv) | exact False.elim (hn31 huv)
  · left; intro u v huv; fin_cases u <;> fin_cases v <;> dsimp only <;> first
      | exact by decide | exact False.elim (h01.2 huv) | exact False.elim (h02.2 huv)
      | exact False.elim (h12.2 huv) | exact False.elim (h03.2 huv) | exact False.elim (h23 huv)

/-- **Example 3** (`main.tex:772–773`): $D(\succsim, \succsim_0) = 1$. -/
theorem ex3_topDiffDist_zero : topDiffDist ex3R ex3Comp₀ = 1 :=
  topDiffDist_eq_of_isCompletion_val ex3Comp₀_isCompletion 1 (by decide)

/-- **Example 3** (`main.tex:772–773`): $D(\succsim, \succsim_1) = 2$. -/
theorem ex3_topDiffDist_one : topDiffDist ex3R ex3Comp₁ = 2 :=
  topDiffDist_eq_of_isCompletion_val ex3Comp₁_isCompletion 2 (by decide)

/-- **Example 3** (`main.tex:773–774`): $\mathrm{bca}(\succsim) = \{\succsim_0\}$. -/
theorem ex3_bcaSet : bcaSet ex3R = {ex3Comp₀} := by
  have hidx : completeIndex ex3Comp₁ ≤ completeIndex ex3Comp₀ ∧
      completeIndex ex3Comp₁ ≠ completeIndex ex3Comp₀ := by
    simp only [completeIndex_eq_computable]; decide
  ext Q; simp only [mem_bcaSet_iff, Set.mem_singleton_iff]
  rw [isBestCompleteApprox_iff_forall_isMaximalCompletion_completeIndex_le
    ex3R_isPartialOrder.toIsPreorder]
  refine ⟨fun ⟨hm, hle⟩ ↦ ?_, fun h ↦ h ▸ ⟨(ex3_isMaximalCompletion_iff _).mpr (Or.inl rfl), ?_⟩⟩
  · rcases (ex3_isMaximalCompletion_iff Q).mp hm with rfl | rfl
    · rfl
    · exact False.elim (hidx.2 (le_antisymm hidx.1
        (hle _ ((ex3_isMaximalCompletion_iff _).mpr (Or.inl rfl)))))
  · intro R'' hR''; rcases (ex3_isMaximalCompletion_iff R'').mp hR'' with rfl | rfl
    exacts [le_rfl, hidx.1]

/-- **Example 3** (`main.tex:1674`): `ex3R` satisfies Condition $(*)$. -/
theorem ex3_satisfiesConditionStar : SatisfiesConditionStar ex3R := by
  have hpre := ex3R_isPartialOrder.toIsPreorder
  have hL0 : layerSet ex3R 0 = {0} := by rw [layerSet_zero_eq]; decide
  have hR1 : layerRemaining ex3R 1 = {1, 2, 3} := by
    rw [layerRemaining_succ, ← layerSet_def, hL0, layerRemaining_zero]; decide
  have hL1 : layerSet ex3R 1 = {1, 3} := by
    rw [layerSet_def, hR1, maximalElements_eq_filter]; decide
  have hR2 : layerRemaining ex3R 2 = {2} := by
    rw [layerRemaining_succ, ← layerSet_def, hR1, hL1]; decide
  have hL2 : layerSet ex3R 2 = {2} := by
    rw [layerSet_def, hR2, maximalElements_eq_filter]; decide
  have hL3 : layerSet ex3R 3 = ∅ := by
    rw [layerSet_def, layerRemaining_succ, ← layerSet_def, hR2, hL2]
    rw [show ({2} : Finset (Fin 4)) \ {2} = ∅ from by decide, maximalElements_empty]
  have hnum := numLayers_eq_of_nonempty_empty hpre (by omega) (by rw [hL2]; simp) hL3
  rw [satisfiesConditionStar_iff]; intro i hi S hS hSne; rw [hnum] at hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · rw [hL0] at hS; exact False.elim (ssubset_singleton_absurd hS hSne)
  · rw [hL1] at hS; rcases ssubset_pair_nonempty hS hSne with rfl | rfl
    · have hY : conditionStarTarget ex3R 1 {1} = {2} := by
        rw [conditionStarTarget_eq_filter, hL1]; decide
      have hsub := (preorderIndex_bounds (isPreorder_invImage
        (Subtype.val : {y : Fin 4 // y ∈ conditionStarTarget ex3R 1 {1}} → Fin 4) hpre)).2
      rw [Fintype.card_coe, hY, Finset.card_singleton] at hsub
      rw [hY]; simp only [Finset.card_singleton]; omega
    · rw [preorderIndex_target_empty (by rw [conditionStarTarget_eq_filter, hL1]; decide)]
      exact Nat.two_pow_pos _
  · rw [hL2] at hS; exact False.elim (ssubset_singleton_absurd hS hSne)

end Example3

section Example4

/-- Partial order $\succsim$ of Example 4 (`main.tex:781–784`), `0 ≻ i ≻ k + 1`. -/
def ex4R (k : ℕ) (u v : Fin (k + 2)) : Prop := u = v ∨ u = 0 ∨ v.1 = k + 1
/-- Definitional equality expanding `ex4R`. -/
lemma ex4R_def (k : ℕ) (u v : Fin (k + 2)) :
    ex4R k u v = (u = v ∨ u = 0 ∨ v.1 = k + 1) := (rfl)
/-- Characterization of `ex4R`. -/
@[simp, grind =] lemma ex4R_iff {k : ℕ} {u v : Fin (k + 2)} :
    ex4R k u v ↔ u = v ∨ u = 0 ∨ v.1 = k + 1 := Iff.rfl

/-- Total preorder $\succsim_0$ of Example 4 (`main.tex:783, 842–850`), `{0} ≻ {1..k} ≻ {k+1}`. -/
def ex4Comp₀ (k : ℕ) (u v : Fin (k + 2)) : Prop :=
  (if u = 0 then 0 else if u.1 = k + 1 then 2 else 1) ≤
    if v = 0 then 0 else if v.1 = k + 1 then 2 else 1
/-- Definitional equality expanding `ex4Comp₀`. -/
lemma ex4Comp₀_def (k : ℕ) (u v : Fin (k + 2)) :
    ex4Comp₀ k u v = ((if u = 0 then 0 else if u.1 = k + 1 then 2 else 1) ≤
      if v = 0 then 0 else if v.1 = k + 1 then 2 else 1) := (rfl)
/-- Characterization of `ex4Comp₀`. -/
@[simp, grind =] lemma ex4Comp₀_iff {k : ℕ} {u v : Fin (k + 2)} :
    ex4Comp₀ k u v ↔ (if u = 0 then 0 else if u.1 = k + 1 then 2 else 1) ≤
      if v = 0 then 0 else if v.1 = k + 1 then 2 else 1 := Iff.rfl

/-- `ex4R k` is a partial order on `Fin (k + 2)`. -/
theorem ex4R_isPartialOrder (k : ℕ) : IsPartialOrder (Fin (k + 2)) (ex4R k) :=
  { refl := fun _ ↦ Or.inl rfl
    trans := fun a b c h1 h2 ↦ by
      rcases h1 with rfl | rfl | hb
      · exact h2
      · exact Or.inr (Or.inl rfl)
      · rcases h2 with rfl | rfl | hc
        exacts [Or.inr (Or.inr hb), by simp at hb, Or.inr (Or.inr hc)]
    antisymm := fun a b h1 h2 ↦ by
      rcases h1 with rfl | rfl | hb
      · rfl
      · rcases h2 with rfl | rfl | h0
        exacts [rfl, rfl, by simp at h0]
      · rcases h2 with rfl | rfl | ha
        exacts [rfl, by simp at hb, Fin.ext (ha.trans hb.symm)] }

private lemma ex4_strictPart_eq (k : ℕ) :
    Order.StrictPart (ex4R k) = Order.StrictPart (ex4Comp₀ k) := by
  funext u v; apply propext; simp only [Order.strictPart_iff, ex4R_iff, ex4Comp₀_iff]
  have h0k : (0 : Fin (k + 2)).1 ≠ k + 1 := by simp
  constructor
  · rintro ⟨huv, hvu⟩
    rcases huv with rfl | rfl | hv
    · exact absurd (Or.inl rfl) hvu
    · have hv0 : v ≠ 0 := fun h ↦ hvu (Or.inl h)
      simp only [↓reduceIte, hv0]; split_ifs <;> decide
    · have hv0 : v ≠ 0 := fun h ↦ h0k (h ▸ hv)
      by_cases hu0 : u = 0
      · subst hu0; simp only [↓reduceIte, hv0, hv]; decide
      · have huk : u.1 ≠ k + 1 := fun h ↦ hvu (Or.inr (Or.inr h))
        simp only [hu0, huk, hv0, hv, ↓reduceIte]; decide
  · rintro ⟨hle, hgt⟩
    by_cases hu0 : u = 0
    · subst hu0; simp only [↓reduceIte] at hle hgt
      have hv0 : v ≠ 0 := fun h ↦ by subst h; simp at hgt
      refine ⟨Or.inr (Or.inl rfl), ?_⟩
      rintro (rfl | h | h); exacts [hv0 rfl, hv0 h, h0k h]
    · by_cases huk : u.1 = k + 1
      · simp only [hu0, huk, ↓reduceIte] at hle hgt
        split_ifs at hle hgt <;> omega
      · simp only [hu0, huk, ↓reduceIte] at hle hgt
        by_cases hv0 : v = 0
        · subst hv0; simp at hle
        · by_cases hvk : v.1 = k + 1
          · refine ⟨Or.inr (Or.inr hvk), ?_⟩
            rintro (rfl | h | h); exacts [huk hvk, hv0 h, huk h]
          · simp [hv0, hvk] at hgt

/-- **Example 4** (`main.tex:856`): $D(\succsim, \succsim_0) = 0$. -/
theorem ex4_topDiffDist (k : ℕ) : topDiffDist (ex4R k) (ex4Comp₀ k) = 0 :=
  topDiffDist_eq_zero_iff_strictPart_eq.mpr (ex4_strictPart_eq k)

/-- **Example 4** (`main.tex:782–784`): $\mathrm{bca}(\succsim) = \{\succsim_0\}$. -/
theorem ex4_bcaSet (k : ℕ) : bcaSet (ex4R k) = {ex4Comp₀ k} := by
  have h0pref : Order.IsPreferenceRel (ex4Comp₀ k) :=
    ⟨fun _ _ ↦ le_total _ _, fun _ _ _ ↦ le_trans⟩
  ext Q; simp only [mem_bcaSet_iff, Set.mem_singleton_iff]; constructor
  · intro hQ
    have h0 := Nat.eq_zero_of_le_zero ((ex4_topDiffDist k) ▸ hQ.dist_le h0pref)
    rw [topDiffDist_eq_zero_iff_strictPart_eq, ex4_strictPart_eq,
      ← topDiffDist_eq_zero_iff_strictPart_eq] at h0
    exact ((topDiffDist_eq_zero_iff_eq_of_isPreferenceRel h0pref hQ.isPreferenceRel).mp h0).symm
  · rintro rfl; exact isBestCompleteApprox_iff.mpr
      ⟨h0pref, fun _ _ ↦ by rw [ex4_topDiffDist]; exact Nat.zero_le _⟩

/-- **Example 4** (`main.tex:1674`): for $k \ge 2$, `ex4R k` satisfies Condition $(*)$. -/
theorem ex4_satisfiesConditionStar (k : ℕ) (hk : 2 ≤ k) : SatisfiesConditionStar (ex4R k) := by
  classical
  have hpre := (ex4R_isPartialOrder k).toIsPreorder
  let last : Fin (k + 2) := ⟨k + 1, by omega⟩; let mid : Fin (k + 2) := ⟨1, by omega⟩
  have hlast_ne0 : last ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [last] at this
  have hmid_ne0 : mid ≠ 0 := fun h ↦ by have := congrArg Fin.val h; simp [mid] at this
  have hL0 : layerSet (ex4R k) 0 = {0} := by
    ext u; simp only [mem_layerSet_iff, layerRemaining_zero, Finset.mem_univ, true_and,
      true_implies, Finset.mem_singleton, Order.strictPart_iff, ex4R_iff]
    refine ⟨fun h ↦ by_contra fun hu0 ↦ h 0 ⟨Or.inr (Or.inl rfl), fun h' ↦
      h'.elim (fun h1 ↦ hu0 h1) (fun h1 ↦ h1.elim (fun h2 ↦ hu0 h2) (by simp))⟩, ?_⟩
    rintro rfl y ⟨h1, h2⟩; rcases h1 with rfl | rfl | h1
    exacts [h2 (Or.inl rfl), h2 (Or.inl rfl), by simp at h1]
  have hR1 : layerRemaining (ex4R k) 1 = Finset.univ.erase 0 := by
    rw [layerRemaining_succ, ← layerSet_def, hL0, layerRemaining_zero,
      Finset.sdiff_singleton_eq_erase]
  have hL1 : layerSet (ex4R k) 1 = (Finset.univ.erase 0).erase last := by
    ext u; simp only [mem_layerSet_iff, hR1, Finset.mem_erase, Finset.mem_univ, and_true,
      Order.strictPart_iff, ex4R_iff]
    constructor
    · rintro ⟨hu0, hmax⟩; refine ⟨fun hlast ↦ ?_, hu0⟩
      refine hmax mid hmid_ne0 ⟨Or.inr (Or.inr (by simp [last, hlast])), fun h' ↦ ?_⟩
      rcases h' with h' | h' | h'
      · have := congrArg Fin.val h'; simp [mid, last, hlast] at this; omega
      · exact hlast_ne0 (hlast ▸ h')
      · simp [mid] at h'; omega
    · rintro ⟨hulast, hu0⟩; refine ⟨hu0, fun y hy0 ⟨h1, h2⟩ ↦ ?_⟩
      rcases h1 with rfl | rfl | hulast'
      exacts [h2 (Or.inl rfl), hy0 rfl, hulast (Fin.ext (by simp [last, hulast']))]
  have hR2 : layerRemaining (ex4R k) 2 = {last} := by
    rw [layerRemaining_succ, ← layerSet_def, hR1, hL1]
    ext u; simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_univ, and_true,
      Finset.mem_singleton]
    refine ⟨fun ⟨hu0, h⟩ ↦ by_contra fun hul ↦ h ⟨hul, hu0⟩, ?_⟩
    rintro rfl; exact ⟨hlast_ne0, fun ⟨a, _⟩ ↦ a rfl⟩
  have hL2 : layerSet (ex4R k) 2 = {last} := by
    rw [layerSet_def, hR2, maximalElements_singleton]
  have hL3 : layerSet (ex4R k) 3 = ∅ := by
    rw [layerSet_def, layerRemaining_succ, ← layerSet_def, hR2, hL2, Finset.sdiff_self,
      maximalElements_empty]
  have hnum := numLayers_eq_of_nonempty_empty hpre (by omega) (by rw [hL2]; simp) hL3
  rw [satisfiesConditionStar_iff]; intro i hi S hS hSne; rw [hnum] at hi
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by omega) with rfl | rfl | rfl
  · rw [hL0] at hS; exact False.elim (ssubset_singleton_absurd hS hSne)
  · have hY : conditionStarTarget (ex4R k) 1 S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]; intro y hy
      rw [mem_conditionStarTarget_iff] at hy; obtain ⟨⟨x, hxS, hxlt⟩, hno⟩ := hy
      have hx_mem := hS.1 hxS; rw [hL1, Finset.mem_erase, Finset.mem_erase] at hx_mem
      rw [Order.strictPart_iff, ex4R_iff] at hxlt
      have hylast : y = last := by
        rcases hxlt.1 with rfl | hx0 | hyl
        exacts [False.elim (hxlt.2 (Or.inl rfl)), False.elim (hx_mem.2.1 hx0),
          Fin.ext (by simp [last, hyl])]
      obtain ⟨z, hzL, hzS⟩ := Finset.exists_of_ssubset hS
      have hz_mem := hzL; rw [hL1, Finset.mem_erase, Finset.mem_erase] at hz_mem
      refine hno z hzL hzS ?_; rw [Order.strictPart_iff, ex4R_iff]
      refine ⟨Or.inr (Or.inr (by simp [last, hylast])), fun h' ↦ ?_⟩
      rcases h' with h' | h' | h'
      exacts [hz_mem.1 (hylast ▸ h'.symm), hlast_ne0 (hylast ▸ h'),
        hz_mem.1 (Fin.ext (by dsimp only [last]; exact h'))]
    rw [preorderIndex_target_empty hY]; exact Nat.two_pow_pos _
  · rw [hL2] at hS; exact False.elim (ssubset_singleton_absurd hS hSne)

end Example4

section Example5

/-- Partial order $\succsim$ of Example 5 (`main.tex:861–864`), `0 ≻ 1` and `0 ≻ 2`. -/
def ex5R (u v : Fin 4) : Prop := u = v ∨ (u = 0 ∧ (v = 1 ∨ v = 2))
/-- Definitional equality expanding `ex5R`. -/
lemma ex5R_def (u v : Fin 4) : ex5R u v = (u = v ∨ (u = 0 ∧ (v = 1 ∨ v = 2))) := (rfl)
/-- Characterization of `ex5R`. -/
@[simp, grind =] lemma ex5R_iff {u v : Fin 4} :
    ex5R u v ↔ u = v ∨ (u = 0 ∧ (v = 1 ∨ v = 2)) := Iff.rfl

/-- Maximal completion $\succsim_0$ of Example 5 (`main.tex:903–912`), `{0, 3} ≻ {1, 2}`. -/
def ex5Comp₀ (u v : Fin 4) : Prop :=
  (if u = 0 ∨ u = 3 then 0 else 1) ≤ if v = 0 ∨ v = 3 then 0 else 1
/-- Definitional equality expanding `ex5Comp₀`. -/
lemma ex5Comp₀_def (u v : Fin 4) :
    ex5Comp₀ u v = ((if u = 0 ∨ u = 3 then 0 else 1) ≤ if v = 0 ∨ v = 3 then 0 else 1) := (rfl)
/-- Characterization of `ex5Comp₀`. -/
@[simp, grind =] lemma ex5Comp₀_iff {u v : Fin 4} :
    ex5Comp₀ u v ↔ (if u = 0 ∨ u = 3 then 0 else 1) ≤ if v = 0 ∨ v = 3 then 0 else 1 := Iff.rfl

/-- Maximal completion $\succsim_1$ of Example 5 (`main.tex:914–924`), `{0} ≻ {1, 2, 3}`. -/
def ex5Comp₁ (u v : Fin 4) : Prop := (if u = 0 then 0 else 1) ≤ if v = 0 then 0 else 1
/-- Definitional equality expanding `ex5Comp₁`. -/
lemma ex5Comp₁_def (u v : Fin 4) :
    ex5Comp₁ u v = ((if u = 0 then 0 else 1) ≤ if v = 0 then 0 else 1) := (rfl)
/-- Characterization of `ex5Comp₁`. -/
@[simp, grind =] lemma ex5Comp₁_iff {u v : Fin 4} :
    ex5Comp₁ u v ↔ (if u = 0 then 0 else 1) ≤ if v = 0 then 0 else 1 := Iff.rfl

private instance : DecidableRel ex5R := fun _ _ ↦ decidable_of_iff _ ex5R_iff.symm
private instance : DecidableRel ex5Comp₀ := fun _ _ ↦ decidable_of_iff _ ex5Comp₀_iff.symm
private instance : DecidableRel ex5Comp₁ := fun _ _ ↦ decidable_of_iff _ ex5Comp₁_iff.symm

/-- `ex5R` is a partial order on `Fin 4`. -/
theorem ex5R_isPartialOrder : IsPartialOrder (Fin 4) ex5R :=
  { refl := fun _ ↦ Or.inl rfl
    trans := fun a b c h1 h2 ↦ by revert a b c h1 h2; decide
    antisymm := fun a b h1 h2 ↦ by revert a b h1 h2; decide }

private lemma ex5Comp₀_isCompletion : IsCompletion ex5R ex5Comp₀ :=
  isCompletion_iff.mpr ⟨⟨fun _ _ ↦ le_total _ _, fun _ _ _ ↦ le_trans⟩,
    fun u v h ↦ by revert u v h; decide, fun u v h ↦ by
      rw [Order.strictPart_iff] at h ⊢; revert u v h; decide⟩

private lemma ex5Comp₁_isCompletion : IsCompletion ex5R ex5Comp₁ :=
  isCompletion_iff.mpr ⟨⟨fun _ _ ↦ le_total _ _, fun _ _ _ ↦ le_trans⟩,
    fun u v h ↦ by revert u v h; decide, fun u v h ↦ by
      rw [Order.strictPart_iff] at h ⊢; revert u v h; decide⟩

/-- **Example 5** (`main.tex:935–936`): `ex5Comp₀` and `ex5Comp₁` are the maximal completions. -/
theorem ex5_isMaximalCompletion_iff (Q : Fin 4 → Fin 4 → Prop) :
    IsMaximalCompletion ex5R Q ↔ Q = ex5Comp₀ ∨ Q = ex5Comp₁ := by
  refine isMaximalCompletion_of_two_top ex5Comp₀_isCompletion ex5Comp₁_isCompletion (fun Q hQ ↦ ?_)
    (fun h ↦ absurd (h 3 0 (by decide)) (by decide))
    (fun h ↦ absurd (h 1 3 (by decide)) (by decide)) Q
  have h01 := hQ.strictPart_le 0 1 (by rw [Order.strictPart_iff]; decide)
  have h02 := hQ.strictPart_le 0 2 (by rw [Order.strictPart_iff]; decide)
  by_cases h30 : Q 3 0
  · left; have hn13 : ¬ Q 1 3 := fun h13 ↦ h01.2 (hQ.isPreferenceRel.trans h13 h30)
    have hn23 : ¬ Q 2 3 := fun h23 ↦ h02.2 (hQ.isPreferenceRel.trans h23 h30)
    intro u v huv; fin_cases u <;> fin_cases v <;> dsimp only <;> first
      | exact by decide | exact False.elim (h01.2 huv) | exact False.elim (h02.2 huv)
      | exact False.elim (hn13 huv) | exact False.elim (hn23 huv)
  · right; intro u v huv; fin_cases u <;> fin_cases v <;> dsimp only <;> first
      | exact by decide | exact False.elim (h01.2 huv) | exact False.elim (h02.2 huv)
      | exact False.elim (h30 huv)

/-- **Example 5** (`main.tex:938–939`): $D(\succsim, \succsim_0) = 4$. -/
theorem ex5_topDiffDist_zero : topDiffDist ex5R ex5Comp₀ = 4 :=
  topDiffDist_eq_of_isCompletion_val ex5Comp₀_isCompletion 4 (by decide)

/-- **Example 5** (`main.tex:938–939`): $D(\succsim, \succsim_1) = 4$. -/
theorem ex5_topDiffDist_one : topDiffDist ex5R ex5Comp₁ = 4 :=
  topDiffDist_eq_of_isCompletion_val ex5Comp₁_isCompletion 4 (by decide)

/-- **Example 5** (`main.tex:939–940`): $\mathrm{bca}(\succsim) = \{\succsim_0, \succsim_1\}$. -/
theorem ex5_bcaSet : bcaSet ex5R = {ex5Comp₀, ex5Comp₁} := by
  have heq : completeIndex ex5Comp₀ = completeIndex ex5Comp₁ := by
    simp only [completeIndex_eq_computable]; decide
  ext Q; simp only [mem_bcaSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [isBestCompleteApprox_iff_forall_isMaximalCompletion_completeIndex_le
    ex5R_isPartialOrder.toIsPreorder]
  refine ⟨fun ⟨hm, _⟩ ↦ (ex5_isMaximalCompletion_iff Q).mp hm, fun hQ ↦
    ⟨(ex5_isMaximalCompletion_iff Q).mpr hQ, fun R'' hR'' ↦ ?_⟩⟩
  rcases (ex5_isMaximalCompletion_iff R'').mp hR'' with rfl | rfl <;>
    rcases hQ with rfl | rfl <;> omega

private lemma ex5_layers :
    layerSet ex5R 0 = {0, 3} ∧ layerSet ex5R 1 = {1, 2} ∧ numLayers ex5R = 2 := by
  have hpre := ex5R_isPartialOrder.toIsPreorder
  have hL0 : layerSet ex5R 0 = {0, 3} := by rw [layerSet_zero_eq]; decide
  have hR1 : layerRemaining ex5R 1 = {1, 2} := by
    rw [layerRemaining_succ, ← layerSet_def, hL0, layerRemaining_zero]; decide
  have hL1 : layerSet ex5R 1 = {1, 2} := by
    rw [layerSet_def, hR1, maximalElements_eq_filter]; decide
  have hL2 : layerSet ex5R 2 = ∅ := by
    rw [layerSet_def, layerRemaining_succ, ← layerSet_def, hR1, hL1]
    rw [show ({1, 2} : Finset (Fin 4)) \ {1, 2} = ∅ from by decide, maximalElements_empty]
  exact ⟨hL0, hL1, numLayers_eq_of_nonempty_empty hpre (by omega) (by rw [hL1]; simp) hL2⟩

private lemma ex5_target00_eq : conditionStarTarget ex5R 0 {0} = {1, 2} := by
  rw [conditionStarTarget_eq_filter, ex5_layers.1]; decide

private lemma ex5_target00_index :
    preorderIndex
      (InvImage ex5R (Subtype.val : {y // y ∈ conditionStarTarget ex5R 0 {0}} → Fin 4)) = 8 := by
  have heq : InvImage ex5R (Subtype.val : {y // y ∈ conditionStarTarget ex5R 0 {0}} → Fin 4) =
      (· = ·) := by
    funext ⟨a, ha⟩ ⟨b, hb⟩; apply propext; rw [ex5_target00_eq] at ha hb
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    simp only [InvImage, Subtype.ext_iff]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  rw [heq, preorderIndex_eq_rel, Fintype.card_coe, ex5_target00_eq]; decide

/-- **Example 5** (`main.tex:1675–1678`): `ex5R` fails strict Condition $(*)$. -/
theorem ex5_not_satisfiesConditionStar : ¬ SatisfiesConditionStar ex5R := by
  rw [satisfiesConditionStar_iff]; intro hstar
  have h0 : 0 < numLayers ex5R := by rw [ex5_layers.2.2]; omega
  have hss : ({0} : Finset (Fin 4)) ⊂ layerSet ex5R 0 := by rw [ex5_layers.1]; decide
  have hlt := hstar 0 h0 {0} hss ⟨0, by simp⟩
  rw [ex5_target00_index, ex5_target00_eq] at hlt; revert hlt; decide

/-- **Example 5** (`main.tex:1675–1678`): `ex5R` satisfies weak Condition $(*)$. -/
theorem ex5_satisfiesWeakConditionStar : SatisfiesWeakConditionStar ex5R := by
  obtain ⟨hL0, hL1, hnum⟩ := ex5_layers
  rw [satisfiesWeakConditionStar_iff]; intro i hi S hS hSne; rw [hnum] at hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [hL0] at hS; rcases ssubset_pair_nonempty hS hSne with rfl | rfl
    · rw [ex5_target00_index, ex5_target00_eq]; decide
    · rw [preorderIndex_target_empty (by rw [conditionStarTarget_eq_filter, hL0]; decide)]
      exact Nat.zero_le _
  · rw [hL1] at hS; rcases ssubset_pair_nonempty hS hSne with rfl | rfl
    · rw [preorderIndex_target_empty (by rw [conditionStarTarget_eq_filter, hL1]; decide)]
      exact Nat.zero_le _
    · rw [preorderIndex_target_empty (by rw [conditionStarTarget_eq_filter, hL1]; decide)]
      exact Nat.zero_le _

end Example5

section RemarkAfterExample5

/-- Tier index on `{1..9}` for Remark after Example 5: `0` (`a_1`), `1` (`a_2..a_3`),
`2` (`a_4..a_9`). -/
def ex5RemATier (u : Fin 10) : ℕ := if u.1 = 1 then 0 else if u.1 ≤ 3 then 1 else 2
/-- Definitional equality expanding `ex5RemATier`. -/
lemma ex5RemATier_def (u : Fin 10) :
    ex5RemATier u = (if u.1 = 1 then 0 else if u.1 ≤ 3 then 1 else 2) := (rfl)
/-- Simplification lemma for `ex5RemATier`. -/
@[simp, grind =] lemma ex5RemATier_apply (u : Fin 10) :
    ex5RemATier u = if u.1 = 1 then 0 else if u.1 ≤ 3 then 1 else 2 := (rfl)

/-- Preorder $\succsim$ of the Remark after Example 5 (`main.tex:945–950`). -/
def ex5RemR (u v : Fin 10) : Prop :=
  u = v ∨ (u ≠ 0 ∧ v ≠ 0 ∧ ex5RemATier u ≤ ex5RemATier v)
/-- Definitional equality expanding `ex5RemR`. -/
lemma ex5RemR_def (u v : Fin 10) :
    ex5RemR u v = (u = v ∨ (u ≠ 0 ∧ v ≠ 0 ∧ ex5RemATier u ≤ ex5RemATier v)) := (rfl)
/-- Characterization of `ex5RemR`. -/
@[simp, grind =] lemma ex5RemR_iff {u v : Fin 10} :
    ex5RemR u v ↔ u = v ∨ (u ≠ 0 ∧ v ≠ 0 ∧ ex5RemATier u ≤ ex5RemATier v) := Iff.rfl

/-- Completion $\succsim_1$ (`x ~ a_1`) of the Remark after Example 5 (`main.tex:951–952`). -/
def ex5RemComp₁ (u v : Fin 10) : Prop :=
  (if u = 0 then 0 else ex5RemATier u) ≤ if v = 0 then 0 else ex5RemATier v
/-- Definitional equality expanding `ex5RemComp₁`. -/
lemma ex5RemComp₁_def (u v : Fin 10) : ex5RemComp₁ u v =
    ((if u = 0 then 0 else ex5RemATier u) ≤ if v = 0 then 0 else ex5RemATier v) := (rfl)
/-- Characterization of `ex5RemComp₁`. -/
@[simp, grind =] lemma ex5RemComp₁_iff {u v : Fin 10} : ex5RemComp₁ u v ↔
    (if u = 0 then 0 else ex5RemATier u) ≤ if v = 0 then 0 else ex5RemATier v := Iff.rfl

/-- Completion $\succsim_2$ (`x ~ a_2`) of the Remark after Example 5 (`main.tex:952–953`). -/
def ex5RemComp₂ (u v : Fin 10) : Prop :=
  (if u = 0 then 1 else ex5RemATier u) ≤ if v = 0 then 1 else ex5RemATier v
/-- Definitional equality expanding `ex5RemComp₂`. -/
lemma ex5RemComp₂_def (u v : Fin 10) : ex5RemComp₂ u v =
    ((if u = 0 then 1 else ex5RemATier u) ≤ if v = 0 then 1 else ex5RemATier v) := (rfl)
/-- Characterization of `ex5RemComp₂`. -/
@[simp, grind =] lemma ex5RemComp₂_iff {u v : Fin 10} : ex5RemComp₂ u v ↔
    (if u = 0 then 1 else ex5RemATier u) ≤ if v = 0 then 1 else ex5RemATier v := Iff.rfl

/-- Completion $\succsim_3$ (`x ~ a_4`) of the Remark after Example 5 (`main.tex:953–954`). -/
def ex5RemComp₃ (u v : Fin 10) : Prop :=
  (if u = 0 then 2 else ex5RemATier u) ≤ if v = 0 then 2 else ex5RemATier v
/-- Definitional equality expanding `ex5RemComp₃`. -/
lemma ex5RemComp₃_def (u v : Fin 10) : ex5RemComp₃ u v =
    ((if u = 0 then 2 else ex5RemATier u) ≤ if v = 0 then 2 else ex5RemATier v) := (rfl)
/-- Characterization of `ex5RemComp₃`. -/
@[simp, grind =] lemma ex5RemComp₃_iff {u v : Fin 10} : ex5RemComp₃ u v ↔
    (if u = 0 then 2 else ex5RemATier u) ≤ if v = 0 then 2 else ex5RemATier v := Iff.rfl

private instance : DecidableRel ex5RemR := fun _ _ ↦ decidable_of_iff _ ex5RemR_iff.symm
private instance : DecidableRel ex5RemComp₁ := fun _ _ ↦ decidable_of_iff _ ex5RemComp₁_iff.symm
private instance : DecidableRel ex5RemComp₂ := fun _ _ ↦ decidable_of_iff _ ex5RemComp₂_iff.symm
private instance : DecidableRel ex5RemComp₃ := fun _ _ ↦ decidable_of_iff _ ex5RemComp₃_iff.symm

/-- `ex5RemR` is a preorder on `Fin 10`. -/
theorem ex5RemR_isPreorder : IsPreorder (Fin 10) ex5RemR :=
  { refl := fun _ ↦ Or.inl rfl
    trans := fun _ _ _ h1 h2 ↦ by
      rcases h1 with rfl | ⟨hu, hv, huv⟩
      · exact h2
      · rcases h2 with rfl | ⟨_, hw, hvw⟩
        · exact Or.inr ⟨hu, hv, huv⟩
        · exact Or.inr ⟨hu, hw, le_trans huv hvw⟩ }

private lemma ex5RemComp_isCompletion (j : ℕ) :
    IsCompletion ex5RemR (fun u v ↦ (if u = 0 then j else ex5RemATier u) ≤
      if v = 0 then j else ex5RemATier v) := by
  refine isCompletion_iff.mpr ⟨⟨fun _ _ ↦ le_total _ _, fun _ _ _ ↦ le_trans⟩, ?_, ?_⟩
  · intro u v huv; rcases huv with rfl | ⟨hu, hv, h⟩
    · exact le_rfl
    · simp only [hu, hv, ↓reduceIte]; exact h
  · intro u v huv; rw [Order.strictPart_iff] at huv ⊢
    rcases huv.1 with rfl | ⟨hu, hv, h⟩
    · exact absurd (Or.inl rfl) huv.2
    · simp only [hu, hv, ↓reduceIte]
      have hnot : ¬ ex5RemATier v ≤ ex5RemATier u := fun h' ↦ huv.2 (Or.inr ⟨hv, hu, h'⟩)
      omega

/-- **Remark after Example 5** (`main.tex:951–954`): `ex5RemComp₁`, `ex5RemComp₂`, and
`ex5RemComp₃` are the exact three maximal completions of `ex5RemR`. -/
theorem ex5Rem_isMaximalCompletion_iff (Q : Fin 10 → Fin 10 → Prop) :
    IsMaximalCompletion ex5RemR Q ↔ Q = ex5RemComp₁ ∨ Q = ex5RemComp₂ ∨ Q = ex5RemComp₃ := by
  have hC1 : IsCompletion ex5RemR ex5RemComp₁ := ex5RemComp_isCompletion 0
  have hC2 : IsCompletion ex5RemR ex5RemComp₂ := ex5RemComp_isCompletion 1
  have hC3 : IsCompletion ex5RemR ex5RemComp₃ := ex5RemComp_isCompletion 2
  have hcov : ∀ Q', IsCompletion ex5RemR Q' →
      Q' ≤ ex5RemComp₁ ∨ Q' ≤ ex5RemComp₂ ∨ Q' ≤ ex5RemComp₃ := by
    intro Q' hQ'
    have hpair (u v : Fin 10) (hu : u ≠ 0) (hv : v ≠ 0) (hq : Q' u v) :
        ex5RemATier u ≤ ex5RemATier v := by
      by_contra hlt
      have hstr : Order.StrictPart ex5RemR v u := by
        rw [Order.strictPart_iff]; refine ⟨Or.inr ⟨hv, hu, by omega⟩, fun h ↦ ?_⟩
        rcases h with rfl | ⟨_, _, h'⟩ <;> omega
      exact (hQ'.strictPart_le v u hstr).2 hq
    by_cases h01 : Q' 0 1
    · left; intro u v huv; by_cases hu : u = 0 <;> by_cases hv : v = 0
      · subst u v; decide
      · subst u; exact show ex5RemComp₁ 0 v by simp [hv]
      · subst v; rw [ex5RemComp₁_iff]; simp only [hu, ↓reduceIte]; by_contra hlt
        have h1u : Order.StrictPart ex5RemR 1 u := by
          rw [Order.strictPart_iff]; refine ⟨Or.inr ⟨by decide, hu, by simp [ex5RemATier]⟩,
            fun h ↦ by rcases h with rfl | ⟨_, _, h'⟩ <;> simp_all [ex5RemATier]⟩
        exact (hQ'.strictPart_le 1 u h1u).2 (hQ'.isPreferenceRel.trans huv h01)
      · rw [ex5RemComp₁_iff]; simp only [hu, hv, ↓reduceIte]; exact hpair u v hu hv huv
    · by_cases h02 : Q' 0 2
      · right; left; intro u v huv; by_cases hu : u = 0 <;> by_cases hv : v = 0
        · subst u v; decide
        · subst u; rw [ex5RemComp₂_iff]; simp only [hv, ↓reduceIte]; by_contra hlt
          have hv1 : v = 1 := by
            simp only [ex5RemATier] at hlt
            split_ifs at hlt with h1 <;> [exact Fin.ext h1; omega; omega]
          exact h01 (hv1 ▸ huv)
        · subst v; rw [ex5RemComp₂_iff]; simp only [hu, ↓reduceIte]; by_contra hlt
          have htu : ex5RemATier u = 2 := by
            have : ex5RemATier u ≤ 2 := by simp only [ex5RemATier]; split_ifs <;> omega
            omega
          have h2u : Order.StrictPart ex5RemR 2 u := by
            rw [Order.strictPart_iff]
            refine ⟨Or.inr ⟨by decide, hu, by rw [ex5RemATier_apply 2, htu]; decide⟩, fun h ↦ ?_⟩
            rcases h with rfl | ⟨_, _, h'⟩
            · simp at htu
            · have h2t : ex5RemATier 2 = 1 := rfl
              omega
          exact (hQ'.strictPart_le 2 u h2u).2 (hQ'.isPreferenceRel.trans huv h02)
        · rw [ex5RemComp₂_iff]; simp only [hu, hv, ↓reduceIte]; exact hpair u v hu hv huv
      · right; right; intro u v huv; by_cases hu : u = 0 <;> by_cases hv : v = 0
        · subst u v; decide
        · subst u; rw [ex5RemComp₃_iff]; simp only [hv, ↓reduceIte]; by_contra hlt
          have htv : ex5RemATier v ≤ 1 := by omega
          simp only [ex5RemATier] at htv; split_ifs at htv with h1 h2
          · exact h01 ((Fin.ext h1 : v = 1) ▸ huv)
          · exact h02 (hQ'.isPreferenceRel.trans huv (hQ'.le v 2
              (Or.inr ⟨hv, by decide, by simp [ex5RemATier, h1, h2]⟩)))
          · omega
        · subst v; rw [ex5RemComp₃_iff]; simp only [hu, ↓reduceIte]
          simp only [ex5RemATier]; split_ifs <;> omega
        · rw [ex5RemComp₃_iff]; simp only [hu, hv, ↓reduceIte]; exact hpair u v hu hv huv
  have hn12 : ¬ ex5RemComp₁ ≤ ex5RemComp₂ := fun h ↦ absurd (h 0 1 (by decide)) (by decide)
  have hn13 : ¬ ex5RemComp₁ ≤ ex5RemComp₃ := fun h ↦ absurd (h 0 1 (by decide)) (by decide)
  have hn21 : ¬ ex5RemComp₂ ≤ ex5RemComp₁ := fun h ↦ absurd (h 2 0 (by decide)) (by decide)
  have hn23 : ¬ ex5RemComp₂ ≤ ex5RemComp₃ := fun h ↦ absurd (h 0 2 (by decide)) (by decide)
  have hn31 : ¬ ex5RemComp₃ ≤ ex5RemComp₁ := fun h ↦ absurd (h 2 0 (by decide)) (by decide)
  have hn32 : ¬ ex5RemComp₃ ≤ ex5RemComp₂ := fun h ↦ absurd (h 4 0 (by decide)) (by decide)
  simp only [isMaximalCompletion_iff]; constructor
  · rintro ⟨hQ, hm⟩; rcases hcov Q hQ with h | h | h
    · exact Or.inl (funext fun x ↦ funext fun y ↦ propext ⟨fun q ↦ h x y q, hm _ hC1 h x y⟩)
    · exact Or.inr (Or.inl (funext fun x ↦ funext fun y ↦ propext
        ⟨fun q ↦ h x y q, hm _ hC2 h x y⟩))
    · exact Or.inr (Or.inr (funext fun x ↦ funext fun y ↦ propext
        ⟨fun q ↦ h x y q, hm _ hC3 h x y⟩))
  · rintro (rfl | rfl | rfl)
    · exact ⟨hC1, fun _ hR'' hle ↦ (hcov _ hR'').elim id fun h ↦ h.elim
        (fun h' ↦ absurd (hle.trans h') hn12) (fun h' ↦ absurd (hle.trans h') hn13)⟩
    · exact ⟨hC2, fun _ hR'' hle ↦ (hcov _ hR'').elim (fun h ↦ absurd (hle.trans h) hn21)
        fun h ↦ h.elim id (fun h' ↦ absurd (hle.trans h') hn23)⟩
    · exact ⟨hC3, fun _ hR'' hle ↦ (hcov _ hR'').elim (fun h ↦ absurd (hle.trans h) hn31)
        fun h ↦ h.elim (fun h' ↦ absurd (hle.trans h') hn32) id⟩

/-- **Remark after Example 5** (`main.tex:954–957`): all three maximal completions have index
`2944`. -/
theorem ex5Rem_completeIndex :
    completeIndex ex5RemComp₁ = 2944 ∧ completeIndex ex5RemComp₂ = 2944 ∧
      completeIndex ex5RemComp₃ = 2944 := by
  simp only [completeIndex_eq_computable]; decide

/-- **Remark after Example 5** (`main.tex:954–956`): all three maximal completions have distance
`448`. -/
theorem ex5Rem_topDiffDist :
    topDiffDist ex5RemR ex5RemComp₁ = 448 ∧ topDiffDist ex5RemR ex5RemComp₂ = 448 ∧
      topDiffDist ex5RemR ex5RemComp₃ = 448 :=
  ⟨topDiffDist_eq_of_isCompletion_val (ex5RemComp_isCompletion 0) 448 (by decide),
   topDiffDist_eq_of_isCompletion_val (ex5RemComp_isCompletion 1) 448 (by decide),
   topDiffDist_eq_of_isCompletion_val (ex5RemComp_isCompletion 2) 448 (by decide)⟩

/-- **Remark after Example 5** (`main.tex:956`): $\mathrm{bca}(\succsim) =
\{\succsim_1, \succsim_2, \succsim_3\}$. -/
theorem ex5Rem_bcaSet : bcaSet ex5RemR = {ex5RemComp₁, ex5RemComp₂, ex5RemComp₃} := by
  ext Q; simp only [mem_bcaSet_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [isBestCompleteApprox_iff_forall_isMaximalCompletion_completeIndex_le ex5RemR_isPreorder]
  have hidx := ex5Rem_completeIndex
  refine ⟨fun ⟨hm, _⟩ ↦ (ex5Rem_isMaximalCompletion_iff Q).mp hm, fun hQ ↦
    ⟨(ex5Rem_isMaximalCompletion_iff Q).mpr hQ, fun R'' hR'' ↦ ?_⟩⟩
  rcases (ex5Rem_isMaximalCompletion_iff R'').mp hR'' with rfl | rfl | rfl <;>
    rcases hQ with rfl | rfl | rfl <;> omega

private def tierSize : ℕ → ℕ
  | 0 => 1
  | n + 1 => 2 ^ (tierSize n + 1) - 2

private lemma one_le_tierSize (n : ℕ) : 1 ≤ tierSize n := by
  induction n with
  | zero => decide
  | succ n ih =>
    have : 4 ≤ 2 ^ (tierSize n + 1) :=
      (by norm_num : 4 = 2 ^ 2).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    rw [tierSize]; omega

private abbrev TierElt (k : ℕ) := Option (Σ j : Fin k, Fin (tierSize j.1))

private def tierR (k : ℕ) (u v : TierElt k) : Prop := match u, v with
  | none, none => True | some a, some b => a.1 ≤ b.1 | _, _ => False

private lemma tierR_isPreorder (k : ℕ) : IsPreorder (TierElt k) (tierR k) :=
  { refl := fun u ↦ by cases u <;> simp [tierR]
    trans := fun a b c hab hbc ↦ by
      cases a with
      | none => cases b with
        | none => cases c with
          | none => trivial
          | some _ => exact False.elim hbc
        | some _ => exact False.elim hab
      | some _ => cases b with
        | none => exact False.elim hab
        | some _ => cases c with
          | none => exact False.elim hbc
          | some _ => exact le_trans hab hbc }

private def tierComp (k : ℕ) (j : Fin k) (u v : TierElt k) : Prop :=
  (match u with | none => j | some a => a.1) ≤ match v with | none => j | some b => b.1

private lemma tierComp_isCompletion {k : ℕ} (j : Fin k) :
    IsCompletion (tierR k) (tierComp k j) := by
  refine isCompletion_iff.mpr ⟨⟨fun _ _ ↦ le_total _ _, fun _ _ _ ↦ le_trans⟩, ?_, ?_⟩
  · intro u v huv; cases u <;> cases v
    · exact le_rfl
    · exact False.elim huv
    · exact False.elim huv
    · exact huv
  · intro u v huv; rw [Order.strictPart_iff] at huv ⊢; cases u <;> cases v
    · exact absurd trivial huv.2
    · exact False.elim huv.1
    · exact False.elim huv.1
    · exact huv

private lemma tierComp_inj {k : ℕ} {j₁ j₂ : Fin k} (hle : tierComp k j₁ ≤ tierComp k j₂) :
    j₁ = j₂ := by
  let rep (i : Fin k) : TierElt k := some ⟨i, ⟨0, one_le_tierSize i.1⟩⟩
  have h1 := hle none (rep j₁) (by simp [tierComp, rep])
  have h2 := hle (rep j₁) none (by simp [tierComp, rep])
  simp only [tierComp, rep] at h1 h2; exact le_antisymm h2 h1

private lemma tier_isMaximalCompletion_iff {k : ℕ} (hk : 1 ≤ k) (Q : TierElt k → TierElt k → Prop) :
    IsMaximalCompletion (tierR k) Q ↔ ∃ j : Fin k, Q = tierComp k j := by
  classical
  let rep (i : Fin k) : TierElt k := some ⟨i, ⟨0, one_le_tierSize i.1⟩⟩
  have hcov : ∀ Q', IsCompletion (tierR k) Q' → ∃ j : Fin k, Q' ≤ tierComp k j := by
    intro Q' hQ'
    have heqv (a : Σ i : Fin k, Fin (tierSize i.1)) : AntisymmRel Q' (some a) (rep a.1) :=
      hQ'.antisymmRel_le _ _ ⟨by simp [tierR, rep], by simp [tierR, rep]⟩
    have hpair (a b : Σ i : Fin k, Fin (tierSize i.1)) (hq : Q' (some a) (some b)) : a.1 ≤ b.1 := by
      by_contra hlt
      have hstr : Order.StrictPart (tierR k) (some b) (some a) := by
        rw [Order.strictPart_iff]; simp [tierR]; omega
      exact (hQ'.strictPart_le _ _ hstr).2 hq
    let A : Finset (Fin k) := Finset.univ.filter fun i ↦ Q' (rep i) none
    by_cases hA : A.Nonempty
    · refine ⟨A.max' hA, fun u v huv ↦ ?_⟩
      have hjA := (Finset.mem_filter.mp (A.max'_mem hA)).2
      cases u with
      | none => cases v with
        | none => simp [tierComp]
        | some b =>
          simp only [tierComp]; by_contra hlt
          have hstr : Order.StrictPart (tierR k) (some b) (rep (A.max' hA)) := by
            rw [Order.strictPart_iff]; dsimp only [tierR, rep]
            exact ⟨Fin.le_def.mpr (by omega), fun h ↦ by rw [Fin.le_def] at h; omega⟩
          exact (hQ'.strictPart_le _ _ hstr).2 (hQ'.isPreferenceRel.trans hjA huv)
      | some a => cases v with
        | none =>
          simp only [tierComp]; by_contra hlt
          exact not_le_of_gt (lt_of_not_ge hlt) (A.le_max' a.1 (Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hQ'.isPreferenceRel.trans (heqv a).2 huv⟩))
        | some b => exact hpair a b huv
    · rw [Finset.not_nonempty_iff_eq_empty] at hA
      refine ⟨⟨0, hk⟩, fun u v huv ↦ ?_⟩
      cases u with
      | none => cases v with
        | none => simp [tierComp]
        | some b => dsimp only [tierComp]; exact Fin.le_def.mpr (Nat.zero_le _)
      | some a => cases v with
        | none =>
          exfalso
          have hmem : a.1 ∈ A := Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, hQ'.isPreferenceRel.trans (heqv a).2 huv⟩
          rw [hA] at hmem; simp at hmem
        | some b => exact hpair a b huv
  simp only [isMaximalCompletion_iff]; constructor
  · rintro ⟨hQ, hm⟩; obtain ⟨j, hle⟩ := hcov Q hQ
    exact ⟨j, funext fun u ↦ funext fun v ↦ propext ⟨fun q ↦ hle u v q,
      hm _ (tierComp_isCompletion j) hle u v⟩⟩
  · rintro ⟨j, rfl⟩; refine ⟨tierComp_isCompletion j, fun R'' hR'' hle ↦ ?_⟩
    obtain ⟨j', hle'⟩ := hcov R'' hR''; obtain rfl := tierComp_inj (hle.trans hle'); exact hle'

private lemma tierComp_completeIndex_step {k j : ℕ} (hj : j + 1 < k) :
    completeIndex (tierComp k ⟨j, by omega⟩) = completeIndex (tierComp k ⟨j + 1, hj⟩) := by
  classical
  let j₀ : Fin k := ⟨j, by omega⟩; let j₁ : Fin k := ⟨j + 1, hj⟩
  let S (i : Fin k) : ℕ := ∑ r ∈ Finset.univ.filter (i ≤ ·), tierSize r.1
  have hcard_down (j' : Fin k) (u : TierElt k) : (downSet (tierComp k j') u).card =
      match u with | none => 1 + S j' | some a => (if a.1 ≤ j' then 1 else 0) + S a.1 := by
    let g := (Finset.univ.filter fun b : Σ r : Fin k, Fin (tierSize r.1) ↦
      (match u with | none => j' | some a => a.1) ≤ b.1)
    have hbij : (downSet (tierComp k j') u).card =
        (if (match u with | none => j' | some a => a.1) ≤ j' then 1 else 0) + g.card := by
      have hds : downSet (tierComp k j') u = (if (match u with | none => j' | some a => a.1) ≤ j'
          then {none} else ∅) ∪ g.map ⟨some, Option.some_injective _⟩ := by
        ext v; simp only [mem_downSet_iff, tierComp, Finset.mem_union, Finset.mem_map,
          Function.Embedding.coeFn_mk, Finset.mem_filter, Finset.mem_univ, true_and, g]
        cases v with
        | none => split_ifs with h <;> simp [h]
        | some b => split_ifs <;> simp
      rw [hds, Finset.card_union_of_disjoint (by split_ifs <;> simp), Finset.card_map]
      split_ifs <;> simp
    have hg : ∀ i : Fin k, (Finset.univ.filter fun b : Σ r : Fin k, Fin (tierSize r.1) ↦
        i ≤ b.1).card = S i := fun i ↦ by
      have hsig : ((Finset.univ.filter (i ≤ ·)).sigma
          fun r : Fin k ↦ (Finset.univ : Finset (Fin (tierSize r.1)))).card = S i := by
        rw [Finset.card_sigma]; simp [S]
      rw [← hsig]
      refine Finset.card_bij (fun b _ ↦ b) (fun b hb ↦ ?_) (fun _ _ _ _ h ↦ h)
        (fun p hp ↦ ⟨p, ?_, rfl⟩)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb
        exact Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩,
          Finset.mem_univ _⟩
      · simp_all [Finset.mem_sigma, Finset.mem_filter]
    cases u with
    | none => simp only [hbij, le_rfl, ↓reduceIte]; rw [hg]
    | some a => simp only [hbij, g]; rw [hg]
  have hci (j' : Fin k) : completeIndex (tierComp k j') =
      2 ^ (1 + S j') + ∑ i : Fin k, tierSize i.1 * 2 ^ ((if i ≤ j' then 1 else 0) + S i) := by
    rw [completeIndex_def, Fintype.sum_option, score_def, hcard_down j' none, Fintype.sum_sigma]
    congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have : ∀ x : Fin (tierSize i.1), score (tierComp k j') (some ⟨i, x⟩) =
        2 ^ ((if i ≤ j' then 1 else 0) + S i) := fun x ↦ by rw [score_def, hcard_down j' _]
    simp [this]
  rw [hci j₀, hci j₁, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₁)]
  have hrest : ∑ i ∈ Finset.univ.erase j₁,
      tierSize i.1 * 2 ^ ((if i ≤ j₀ then 1 else 0) + S i) =
      ∑ i ∈ Finset.univ.erase j₁, tierSize i.1 * 2 ^ ((if i ≤ j₁ then 1 else 0) + S i) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i.1 ≠ j + 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
    have hiff : i ≤ j₀ ↔ i ≤ j₁ := by rw [Fin.le_def, Fin.le_def]; dsimp [j₀, j₁]; omega
    simp [hiff]
  rw [hrest]
  have hnle : ¬ j₁ ≤ j₀ := by rw [Fin.le_def]; dsimp [j₀, j₁]; omega
  simp only [hnle, ↓reduceIte, le_rfl, zero_add]
  have hS : S j₀ = tierSize j + S j₁ := by
    have hsub : Finset.univ.filter (j₀ ≤ ·) = insert j₀ (Finset.univ.filter (j₁ ≤ ·)) := by
      ext r; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]
      rw [Fin.le_def, Fin.le_def]; dsimp [j₀, j₁]; omega
    have hnot : j₀ ∉ Finset.univ.filter (j₁ ≤ ·) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [Fin.le_def]; dsimp [j₀, j₁]
      omega
    simp only [S, hsub, Finset.sum_insert hnot]; rfl
  have hts : tierSize (j + 1) + 2 = 2 ^ (tierSize j + 1) := by
    have h1 := one_le_tierSize j
    have h4 : 4 ≤ 2 ^ (tierSize j + 1) :=
      (by norm_num : 4 = 2 ^ 2).trans_le (Nat.pow_le_pow_right (by omega) (by omega))
    rw [tierSize]; omega
  have hj1_val : tierSize j₁.1 = tierSize (j + 1) := rfl
  rw [hS, hj1_val]
  have hpow : 2 ^ (1 + (tierSize j + S j₁)) = 2 ^ (tierSize j + 1) * 2 ^ S j₁ := by
    rw [← pow_add]; congr 1; omega
  rw [hpow, ← hts, add_comm 1 (S j₁), pow_succ]; ring

/-- **Remark after Example 5** (`main.tex:957–959`): for every $k \ge 1$, there exists a finite
preorder $R$ with $|\mathrm{bca}(R)| = k$. -/
theorem exists_preorder_card_bcaSet_eq (k : ℕ) (hk : 1 ≤ k) :
    ∃ (Y : Type) (_ : Fintype Y) (R : Y → Y → Prop), IsPreorder Y R ∧
      ∃ S : Finset (Y → Y → Prop), S.card = k ∧ (S : Set (Y → Y → Prop)) = bcaSet R := by
  classical
  have hidx_eq : ∀ j : Fin k,
      completeIndex (tierComp k j) = completeIndex (tierComp k ⟨0, hk⟩) := by
    intro ⟨j, hj⟩; induction j with
    | zero => rfl
    | succ m ih => exact (tierComp_completeIndex_step hj).symm.trans (ih (by omega))
  have hinj : Function.Injective (tierComp k) := fun _ _ h ↦ tierComp_inj h.le
  let S : Finset (TierElt k → TierElt k → Prop) := (Finset.univ : Finset (Fin k)).image (tierComp k)
  refine ⟨TierElt k, inferInstance, tierR k, tierR_isPreorder k, S, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  · ext Q
    simp only [Finset.mem_coe, Finset.mem_image, Finset.mem_univ, true_and, mem_bcaSet_iff, S]
    rw [isBestCompleteApprox_iff_forall_isMaximalCompletion_completeIndex_le (tierR_isPreorder k),
      tier_isMaximalCompletion_iff hk]
    refine ⟨fun ⟨j, hj⟩ ↦ ⟨⟨j, hj.symm⟩, fun R'' hR'' ↦ ?_⟩, fun ⟨⟨j, hj⟩, _⟩ ↦ ⟨j, hj.symm⟩⟩
    obtain ⟨j'', rfl⟩ := (tier_isMaximalCompletion_iff hk R'').mp hR''
    subst hj; rw [hidx_eq j'', hidx_eq j]

end RemarkAfterExample5

end Papers.arxiv_2311_06641
