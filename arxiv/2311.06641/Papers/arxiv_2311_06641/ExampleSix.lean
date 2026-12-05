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

public import Papers.arxiv_2311_06641.CanonicalCompletion

import Mathlib.Tactic.FinCases

/-!
# Example 6: The 6-Fence, the 6-Crown, Maximal-Completion Erratum, and Unique BCA

This module formalizes Example 6 from Nishimura and Ok, "Best Complete Approximations of
Preference Relations" (`arXiv:2311.06641v1`, Section 3.3, Figure 6, and Section 5.1) under
standard Lean axioms.

On `Fin 6` (with `0, 1, 2, 3, 4, 5` representing $x_1, x_2, x_3, x_4, x_5, x_6$ respectively,
so `{0, 2, 4}` forms the bottom antichain and `{1, 3, 5}` forms the top antichain), we define:
- `ex6Fence` ($\succsim_1$, the $6$-fence): reflexive closure of `1 ≻ {0, 2}`, `3 ≻ {2, 4}`,
  `5 ≻ 4`;
- `ex6Crown` ($\succsim_2$, the $6$-crown): reflexive closure of `1 ≻ {0, 2}`, `3 ≻ {2, 4}`,
  `5 ≻ {4, 0}`;
- `ex6Canon` ($\succsim_3$): the two-tier total preorder `{1, 3, 5} ≻ {0, 2, 4}`;
- `ex6AltMax`: the three-tier total preorder `{1, 3} ≻ {2, 5} ≻ {0, 4}`.

## Main declarations

- `Papers.arxiv_2311_06641.ex6Fence`, `Papers.arxiv_2311_06641.ex6Fence_isPartialOrder`
- `Papers.arxiv_2311_06641.ex6Crown`, `Papers.arxiv_2311_06641.ex6Crown_isPartialOrder`
- `Papers.arxiv_2311_06641.ex6Canon`, `Papers.arxiv_2311_06641.ex6Canon_isPreferenceRel`
- `Papers.arxiv_2311_06641.ex6AltMax`,
  `Papers.arxiv_2311_06641.ex6AltMax_isMaximalCompletion_ex6Fence`,
  `Papers.arxiv_2311_06641.ex6AltMax_isMaximalCompletion_ex6Crown`,
  `Papers.arxiv_2311_06641.ex6AltMax_ne_ex6Canon`,
  `Papers.arxiv_2311_06641.ex6Fence_not_unique_maximalCompletion`,
  `Papers.arxiv_2311_06641.ex6Crown_not_unique_maximalCompletion`
- `Papers.arxiv_2311_06641.canonicalCompletion_ex6Fence`,
  `Papers.arxiv_2311_06641.canonicalCompletion_ex6Crown`,
  `Papers.arxiv_2311_06641.ex6Fence_satisfiesConditionStar`,
  `Papers.arxiv_2311_06641.ex6Crown_satisfiesConditionStar`,
  `Papers.arxiv_2311_06641.bcaSet_ex6Fence`, `Papers.arxiv_2311_06641.bcaSet_ex6Crown`
- `Papers.arxiv_2311_06641.completeIndex_ex6AltMax`,
  `Papers.arxiv_2311_06641.completeIndex_ex6Canon`,
  `Papers.arxiv_2311_06641.completeIndex_ex6AltMax_lt_ex6Canon`

## Source correspondence

- `main.tex` (Section 3.3, Example 6 and Figure 6, lines 963–1068):
  `ex6Fence`, `ex6Crown`, `ex6Canon`, `bcaSet_ex6Fence`, `bcaSet_ex6Crown`.
- `main.tex` (Section 5.1, line 1674 and Theorem 5):
  `ex6Fence_satisfiesConditionStar`, `ex6Crown_satisfiesConditionStar`,
  `canonicalCompletion_ex6Fence`, `canonicalCompletion_ex6Crown`.

## Formalization Notes

- `main.tex` (`1065–1068`, `arXiv:2311.06641v1`): Example 6 claims that *"The only maximal
  completion of either $\succsim_1$ or $\succsim_2$ is the preorder $\succsim_3$."* This is false
  for both the $6$-fence (`ex6Fence_not_unique_maximalCompletion`) and the $6$-crown
  (`ex6Crown_not_unique_maximalCompletion`), as witnessed by the three-tier total preorder
  `ex6AltMax` (`{1, 3} ≻ {2, 5} ≻ {0, 4}`). However, `completeIndex ex6AltMax = 168 < 216 =
  completeIndex ex6Canon`, and both `ex6Fence` and `ex6Crown` satisfy Condition $(*)$, so their
  unique best complete approximation is indeed `ex6Canon` by Theorem 5.
-/

public section

namespace Papers.arxiv_2311_06641

open Finset

section Relations

/-- The $6$-fence partial order on `Fin 6`, given by the reflexive closure of `1 ≻ {0, 2}`,
`3 ≻ {2, 4}`, and `5 ≻ 4`. -/
def ex6Fence (u v : Fin 6) : Prop :=
  u = v ∨ (u = 1 ∧ (v = 0 ∨ v = 2)) ∨ (u = 3 ∧ (v = 2 ∨ v = 4)) ∨ (u = 5 ∧ v = 4)

/-- Definitional equality expanding `ex6Fence`. -/
lemma ex6Fence_def (u v : Fin 6) :
    ex6Fence u v =
      (u = v ∨ (u = 1 ∧ (v = 0 ∨ v = 2)) ∨ (u = 3 ∧ (v = 2 ∨ v = 4)) ∨ (u = 5 ∧ v = 4)) :=
  (rfl)

/-- Characterization of `ex6Fence`. -/
@[simp, grind =] lemma ex6Fence_iff {u v : Fin 6} :
    ex6Fence u v ↔
      u = v ∨ (u = 1 ∧ (v = 0 ∨ v = 2)) ∨ (u = 3 ∧ (v = 2 ∨ v = 4)) ∨ (u = 5 ∧ v = 4) :=
  Iff.rfl

/-- The $6$-crown partial order on `Fin 6`, given by the reflexive closure of `1 ≻ {0, 2}`,
`3 ≻ {2, 4}`, and `5 ≻ {4, 0}`. -/
def ex6Crown (u v : Fin 6) : Prop :=
  u = v ∨ (u = 1 ∧ (v = 0 ∨ v = 2)) ∨ (u = 3 ∧ (v = 2 ∨ v = 4)) ∨
    (u = 5 ∧ (v = 4 ∨ v = 0))

/-- Definitional equality expanding `ex6Crown`. -/
lemma ex6Crown_def (u v : Fin 6) :
    ex6Crown u v =
      (u = v ∨ (u = 1 ∧ (v = 0 ∨ v = 2)) ∨ (u = 3 ∧ (v = 2 ∨ v = 4)) ∨
        (u = 5 ∧ (v = 4 ∨ v = 0))) :=
  (rfl)

/-- Characterization of `ex6Crown`. -/
@[simp, grind =] lemma ex6Crown_iff {u v : Fin 6} :
    ex6Crown u v ↔
      u = v ∨ (u = 1 ∧ (v = 0 ∨ v = 2)) ∨ (u = 3 ∧ (v = 2 ∨ v = 4)) ∨
        (u = 5 ∧ (v = 4 ∨ v = 0)) :=
  Iff.rfl

/-- The canonical two-tier total preorder `{1, 3, 5} ≻ {0, 2, 4}` on `Fin 6`. -/
def ex6Canon (u v : Fin 6) : Prop :=
  (if u = 1 ∨ u = 3 ∨ u = 5 then (0 : ℕ) else 1) ≤
    (if v = 1 ∨ v = 3 ∨ v = 5 then 0 else 1)

/-- Definitional equality expanding `ex6Canon`. -/
lemma ex6Canon_def (u v : Fin 6) :
    ex6Canon u v =
      ((if u = 1 ∨ u = 3 ∨ u = 5 then (0 : ℕ) else 1) ≤
        (if v = 1 ∨ v = 3 ∨ v = 5 then 0 else 1)) :=
  (rfl)

/-- Characterization of `ex6Canon`. -/
@[simp, grind =] lemma ex6Canon_iff {u v : Fin 6} :
    ex6Canon u v ↔
      (if u = 1 ∨ u = 3 ∨ u = 5 then (0 : ℕ) else 1) ≤
        (if v = 1 ∨ v = 3 ∨ v = 5 then 0 else 1) :=
  Iff.rfl

/-- The alternative three-tier total preorder `{1, 3} ≻ {2, 5} ≻ {0, 4}` on `Fin 6`, which is
a maximal completion of both the $6$-fence and the $6$-crown distinct from `ex6Canon`. -/
def ex6AltMax (u v : Fin 6) : Prop :=
  (if u = 1 ∨ u = 3 then (0 : ℕ) else if u = 2 ∨ u = 5 then 1 else 2) ≤
    (if v = 1 ∨ v = 3 then 0 else if v = 2 ∨ v = 5 then 1 else 2)

/-- Definitional equality expanding `ex6AltMax`. -/
lemma ex6AltMax_def (u v : Fin 6) :
    ex6AltMax u v =
      ((if u = 1 ∨ u = 3 then (0 : ℕ) else if u = 2 ∨ u = 5 then 1 else 2) ≤
        (if v = 1 ∨ v = 3 then 0 else if v = 2 ∨ v = 5 then 1 else 2)) :=
  (rfl)

/-- Characterization of `ex6AltMax`. -/
@[simp, grind =] lemma ex6AltMax_iff {u v : Fin 6} :
    ex6AltMax u v ↔
      (if u = 1 ∨ u = 3 then (0 : ℕ) else if u = 2 ∨ u = 5 then 1 else 2) ≤
        (if v = 1 ∨ v = 3 then 0 else if v = 2 ∨ v = 5 then 1 else 2) :=
  Iff.rfl

private instance : DecidableRel ex6Fence := fun _ _ ↦ decidable_of_iff _ ex6Fence_iff.symm
private instance : DecidableRel ex6Crown := fun _ _ ↦ decidable_of_iff _ ex6Crown_iff.symm
private instance : DecidableRel ex6Canon := fun _ _ ↦ decidable_of_iff _ ex6Canon_iff.symm
private instance : DecidableRel ex6AltMax := fun _ _ ↦ decidable_of_iff _ ex6AltMax_iff.symm

/-- `ex6Fence` is a partial order on `Fin 6`. -/
theorem ex6Fence_isPartialOrder : IsPartialOrder (Fin 6) ex6Fence where
  refl _ := ex6Fence_iff.mpr (Or.inl rfl)
  trans u v w huv hvw := by revert u v w huv hvw; decide
  antisymm u v huv hvu := by revert u v huv hvu; decide

/-- `ex6Crown` is a partial order on `Fin 6`. -/
theorem ex6Crown_isPartialOrder : IsPartialOrder (Fin 6) ex6Crown where
  refl _ := ex6Crown_iff.mpr (Or.inl rfl)
  trans u v w huv hvw := by revert u v w huv hvw; decide
  antisymm u v huv hvu := by revert u v huv hvu; decide

/-- `ex6Canon` is a complete preference relation on `Fin 6`. -/
theorem ex6Canon_isPreferenceRel : Order.IsPreferenceRel ex6Canon :=
  ⟨fun _ _ ↦ le_total _ _, fun _ _ _ ↦ le_trans⟩

end Relations

section ErratumCounterexample

private lemma ex6Fence_le_ex6Crown : ex6Fence ≤ ex6Crown := by
  intro u v huv; revert u v huv; decide

private lemma ex6Fence_strictPart_le_ex6Crown :
    Order.StrictPart ex6Fence ≤ Order.StrictPart ex6Crown := by
  intro u v huv; rw [Order.strictPart_iff] at huv ⊢; revert u v huv; decide

private lemma ex6AltMax_isCompletion_ex6Crown : IsCompletion ex6Crown ex6AltMax := by
  refine isCompletion_iff.mpr ⟨⟨fun _ _ ↦ le_total _ _, fun _ _ _ ↦ le_trans⟩, ?_, ?_⟩
  · intro u v huv; revert u v huv; decide
  · intro u v huv; rw [Order.strictPart_iff] at huv ⊢; revert u v huv; decide

private lemma ex6AltMax_isCompletion_ex6Fence : IsCompletion ex6Fence ex6AltMax :=
  isCompletion_iff.mpr
    ⟨ex6AltMax_isCompletion_ex6Crown.isPreferenceRel,
      ex6Fence_le_ex6Crown.trans ex6AltMax_isCompletion_ex6Crown.le,
      ex6Fence_strictPart_le_ex6Crown.trans ex6AltMax_isCompletion_ex6Crown.strictPart_le⟩

/-- `ex6AltMax` is a maximal completion of the $6$-fence `ex6Fence`. -/
theorem ex6AltMax_isMaximalCompletion_ex6Fence : IsMaximalCompletion ex6Fence ex6AltMax := by
  refine isMaximalCompletion_iff.mpr
    ⟨ex6AltMax_isCompletion_ex6Fence, fun R'' hR'' hle u v huv'' ↦ by_contra fun hnot ↦ ?_⟩
  have hsp := hR''.strictPart_le
  have h25 : R'' 2 5 := hle 2 5 (by decide)
  have h40 : R'' 4 0 := hle 4 0 (by decide)
  have h04 : R'' 0 4 := hle 0 4 (by decide)
  have h12 : Order.StrictPart R'' 1 2 := hsp 1 2 (by rw [Order.strictPart_iff]; decide)
  have h32 : Order.StrictPart R'' 3 2 := hsp 3 2 (by rw [Order.strictPart_iff]; decide)
  have h10 : Order.StrictPart R'' 1 0 := hsp 1 0 (by rw [Order.strictPart_iff]; decide)
  have h34 : Order.StrictPart R'' 3 4 := hsp 3 4 (by rw [Order.strictPart_iff]; decide)
  have h54 : Order.StrictPart R'' 5 4 := hsp 5 4 (by rw [Order.strictPart_iff]; decide)
  have htr := hR''.isPreferenceRel
  fin_cases u <;> fin_cases v
  all_goals first
    | exact hnot (by decide)
    | exact h12.2 huv''
    | exact h32.2 huv''
    | exact h10.2 huv''
    | exact h34.2 huv''
    | exact h54.2 huv''
    | exact h12.2 (htr.trans h25 huv'')
    | exact h32.2 (htr.trans h25 huv'')
    | exact h10.2 (htr.trans h04 huv'')
    | exact h34.2 (htr.trans h40 huv'')
    | exact h54.2 (htr.trans h40 huv'')
    | exact h54.2 (htr.trans huv'' h25)
    | exact h54.2 (htr.trans h40 (htr.trans huv'' h25))

/-- `ex6AltMax` is a maximal completion of the $6$-crown `ex6Crown`. -/
theorem ex6AltMax_isMaximalCompletion_ex6Crown : IsMaximalCompletion ex6Crown ex6AltMax :=
  isMaximalCompletion_iff.mpr ⟨ex6AltMax_isCompletion_ex6Crown, fun R'' hR'' hle ↦
    (isMaximalCompletion_iff.mp ex6AltMax_isMaximalCompletion_ex6Fence).2 R''
      (isCompletion_iff.mpr ⟨hR''.isPreferenceRel, ex6Fence_le_ex6Crown.trans hR''.le,
        ex6Fence_strictPart_le_ex6Crown.trans hR''.strictPart_le⟩) hle⟩

/-- `ex6AltMax` is distinct from the canonical completion `ex6Canon`. -/
theorem ex6AltMax_ne_ex6Canon : ex6AltMax ≠ ex6Canon := by
  intro heq
  have h25 := congrFun (congrFun heq 2) 5
  exact absurd (h25.mp (by decide)) (by decide)

/-- Counterexample refuting the uniqueness of maximal completions for the $6$-fence:
not every maximal completion of `ex6Fence` equals `ex6Canon`. -/
theorem ex6Fence_not_unique_maximalCompletion :
    ¬ (∀ Q, IsMaximalCompletion ex6Fence Q → Q = ex6Canon) :=
  fun h ↦ ex6AltMax_ne_ex6Canon (h ex6AltMax ex6AltMax_isMaximalCompletion_ex6Fence)

/-- Counterexample refuting the uniqueness of maximal completions for the $6$-crown:
not every maximal completion of `ex6Crown` equals `ex6Canon`. -/
theorem ex6Crown_not_unique_maximalCompletion :
    ¬ (∀ Q, IsMaximalCompletion ex6Crown Q → Q = ex6Canon) :=
  fun h ↦ ex6AltMax_ne_ex6Canon (h ex6AltMax ex6AltMax_isMaximalCompletion_ex6Crown)

end ErratumCounterexample

section CanonicalAndConditionStar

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

private lemma ex6_canonicalCompletion_of_layers {R : Fin 6 → Fin 6 → Prop}
    (hL0 : layerSet R 0 = {1, 3, 5}) (hL1 : layerSet R 1 = {0, 2, 4}) :
    canonicalCompletion R = ex6Canon := by
  have hidx : ∀ u : Fin 6, layerIdx R u = if u = 1 ∨ u = 3 ∨ u = 5 then 0 else 1 := fun u ↦ by
    fin_cases u
    · exact layerIdx_eq_of_mem (hL1 ▸ by decide)
    · exact layerIdx_eq_of_mem (hL0 ▸ by decide)
    · exact layerIdx_eq_of_mem (hL1 ▸ by decide)
    · exact layerIdx_eq_of_mem (hL0 ▸ by decide)
    · exact layerIdx_eq_of_mem (hL1 ▸ by decide)
    · exact layerIdx_eq_of_mem (hL0 ▸ by decide)
  funext u v; apply propext
  rw [canonicalCompletion_iff, hidx u, hidx v, ex6Canon_iff]

private lemma ex6_satisfiesConditionStar_of_layers {R : Fin 6 → Fin 6 → Prop}
    (hL0 : layerSet R 0 = {1, 3, 5})
    (hL1 : layerSet R 1 = {0, 2, 4}) (hnum : numLayers R = 2)
    (hbot_eq : ∀ u ∈ ({0, 2, 4} : Finset (Fin 6)), ∀ v ∈ ({0, 2, 4} : Finset (Fin 6)),
      R u v ↔ u = v)
    (hbot_no_strict : ∀ u ∈ ({0, 2, 4} : Finset (Fin 6)), ∀ v : Fin 6, ¬ (R u v ∧ ¬ R v u))
    (hsingleton : ∀ a ∈ ({1, 3, 5} : Finset (Fin 6)),
      (conditionStarTarget R 0 {a}).card ≤ 1) :
    SatisfiesConditionStar R := by
  rw [satisfiesConditionStar_iff]
  intro i hi S hS hSne
  rw [hnum] at hi
  rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
  · rw [hL0] at hS
    have hY_sub : conditionStarTarget R 0 S ⊆ {0, 2, 4} := by
      intro y hy
      obtain ⟨x, _, hxy⟩ := (mem_conditionStarTarget_iff.mp hy).1
      have hy_not_L0 : y ∉ layerSet R 0 := fun hy0 ↦ (mem_layerSet_iff.mp hy0).2 x
        (by simp [layerRemaining_zero]) hxy
      rw [hL0] at hy_not_L0
      fin_cases y <;> simp_all
    have hY_eq :
        InvImage R (Subtype.val : {y : Fin 6 // y ∈ conditionStarTarget R 0 S} → Fin 6) =
          (· = ·) := by
      funext y₁ y₂; apply propext
      exact (hbot_eq y₁.1 (hY_sub y₁.2) y₂.1 (hY_sub y₂.2)).trans Subtype.ext_iff.symm
    rw [hY_eq, preorderIndex_eq_rel, Fintype.card_coe]
    have hS_lt3 : S.card < 3 := by
      simpa using Finset.card_lt_card hS
    have hS_pos : 0 < S.card := Finset.card_pos.mpr hSne
    have hY_lt : (conditionStarTarget R 0 S).card < 2 ^ S.card := by
      rcases (show S.card = 1 ∨ S.card = 2 by omega) with hcard1 | hcard2
      · obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp hcard1
        have ha : a ∈ ({1, 3, 5} : Finset (Fin 6)) := hS.1 (Finset.mem_singleton_self a)
        have hle1 := hsingleton a ha
        simp only [Finset.card_singleton, pow_one]
        omega
      · have hle3 : (conditionStarTarget R 0 S).card ≤ 3 :=
          (Finset.card_le_card hY_sub).trans (by decide)
        rw [hcard2]
        omega
    rw [pow_add]
    exact Nat.mul_lt_mul_of_pos_right hY_lt (Nat.two_pow_pos _)
  · have hY_empty : conditionStarTarget R 1 S = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro y hy
      obtain ⟨x, hxS, hxy⟩ := (mem_conditionStarTarget_iff.mp hy).1
      rw [Order.strictPart_iff] at hxy
      exact hbot_no_strict x (hL1 ▸ hS.1 hxS) y hxy
    have : IsEmpty {y : Fin 6 // y ∈ conditionStarTarget R 1 S} :=
      ⟨fun ⟨_, hy⟩ ↦ by rw [hY_empty] at hy; simp at hy⟩
    rw [preorderIndex_empty]
    exact Nat.two_pow_pos _

private lemma ex6Fence_layers :
    layerSet ex6Fence 0 = {1, 3, 5} ∧ layerSet ex6Fence 1 = {0, 2, 4} ∧
      numLayers ex6Fence = 2 := by
  have hL0 : layerSet ex6Fence 0 = {1, 3, 5} := by rw [layerSet_zero_eq]; decide
  have hR1 : layerRemaining ex6Fence 1 = {0, 2, 4} := by
    rw [layerRemaining_succ, ← layerSet_def, hL0, layerRemaining_zero]; decide
  have hL1 : layerSet ex6Fence 1 = {0, 2, 4} := by
    rw [layerSet_def, hR1, maximalElements_eq_filter]; decide
  have hR2 : layerRemaining ex6Fence 2 = ∅ := by
    rw [layerRemaining_succ, ← layerSet_def, hR1, hL1]; decide
  have hL2 : layerSet ex6Fence 2 = ∅ := by rw [layerSet_def, hR2, maximalElements_empty]
  exact ⟨hL0, hL1, numLayers_eq_of_nonempty_empty ex6Fence_isPartialOrder.toIsPreorder
    (by omega) (by rw [hL1]; simp) hL2⟩

private lemma ex6Crown_layers :
    layerSet ex6Crown 0 = {1, 3, 5} ∧ layerSet ex6Crown 1 = {0, 2, 4} ∧
      numLayers ex6Crown = 2 := by
  have hL0 : layerSet ex6Crown 0 = {1, 3, 5} := by rw [layerSet_zero_eq]; decide
  have hR1 : layerRemaining ex6Crown 1 = {0, 2, 4} := by
    rw [layerRemaining_succ, ← layerSet_def, hL0, layerRemaining_zero]; decide
  have hL1 : layerSet ex6Crown 1 = {0, 2, 4} := by
    rw [layerSet_def, hR1, maximalElements_eq_filter]; decide
  have hR2 : layerRemaining ex6Crown 2 = ∅ := by
    rw [layerRemaining_succ, ← layerSet_def, hR1, hL1]; decide
  have hL2 : layerSet ex6Crown 2 = ∅ := by rw [layerSet_def, hR2, maximalElements_empty]
  exact ⟨hL0, hL1, numLayers_eq_of_nonempty_empty ex6Crown_isPartialOrder.toIsPreorder
    (by omega) (by rw [hL1]; simp) hL2⟩

/-- The canonical completion of the $6$-fence `ex6Fence` is `ex6Canon`. -/
theorem canonicalCompletion_ex6Fence : canonicalCompletion ex6Fence = ex6Canon :=
  ex6_canonicalCompletion_of_layers ex6Fence_layers.1 ex6Fence_layers.2.1

/-- The canonical completion of the $6$-crown `ex6Crown` is `ex6Canon`. -/
theorem canonicalCompletion_ex6Crown : canonicalCompletion ex6Crown = ex6Canon :=
  ex6_canonicalCompletion_of_layers ex6Crown_layers.1 ex6Crown_layers.2.1

/-- `ex6Canon` is a maximal completion of the $6$-fence `ex6Fence`. -/
theorem ex6Canon_isMaximalCompletion_ex6Fence : IsMaximalCompletion ex6Fence ex6Canon :=
  canonicalCompletion_ex6Fence ▸
    canonicalCompletion_isMaximalCompletion ex6Fence_isPartialOrder.toIsPreorder

/-- `ex6Canon` is a maximal completion of the $6$-crown `ex6Crown`. -/
theorem ex6Canon_isMaximalCompletion_ex6Crown : IsMaximalCompletion ex6Crown ex6Canon :=
  canonicalCompletion_ex6Crown ▸
    canonicalCompletion_isMaximalCompletion ex6Crown_isPartialOrder.toIsPreorder

/-- The $6$-fence `ex6Fence` satisfies Condition $(*)$. -/
theorem ex6Fence_satisfiesConditionStar : SatisfiesConditionStar ex6Fence :=
  ex6_satisfiesConditionStar_of_layers
    ex6Fence_layers.1 ex6Fence_layers.2.1 ex6Fence_layers.2.2
    (by decide) (by decide)
    (fun a ha ↦ by
      rw [conditionStarTarget_eq_filter, ex6Fence_layers.1]
      revert a ha; decide)

/-- The $6$-crown `ex6Crown` satisfies Condition $(*)$. -/
theorem ex6Crown_satisfiesConditionStar : SatisfiesConditionStar ex6Crown :=
  ex6_satisfiesConditionStar_of_layers
    ex6Crown_layers.1 ex6Crown_layers.2.1 ex6Crown_layers.2.2
    (by decide) (by decide)
    (fun a ha ↦ by
      rw [conditionStarTarget_eq_filter, ex6Crown_layers.1]
      revert a ha; decide)

/-- By Theorem 5, the unique best complete approximation of `ex6Fence` is `ex6Canon`. -/
theorem bcaSet_ex6Fence : bcaSet ex6Fence = {ex6Canon} := by
  rw [bcaSet_eq_singleton_canonicalCompletion_of_conditionStar
      ex6Fence_isPartialOrder.toIsPreorder ex6Fence_satisfiesConditionStar,
    canonicalCompletion_ex6Fence]

/-- By Theorem 5, the unique best complete approximation of `ex6Crown` is `ex6Canon`. -/
theorem bcaSet_ex6Crown : bcaSet ex6Crown = {ex6Canon} := by
  rw [bcaSet_eq_singleton_canonicalCompletion_of_conditionStar
      ex6Crown_isPartialOrder.toIsPreorder ex6Crown_satisfiesConditionStar,
    canonicalCompletion_ex6Crown]

private lemma completeIndex_eq_computable {X : Type*} [Fintype X] (R : X → X → Prop)
    [DecidableRel R] :
    completeIndex R = ∑ x : X, 2 ^ (Finset.univ.filter fun y : X ↦ R x y).card := by
  rw [completeIndex_def]; refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [score_def]; congr 2; ext y
  simp only [mem_downSet_iff, Finset.mem_filter, Finset.mem_univ, true_and]

/-- The complete index of `ex6AltMax` is `168`. -/
theorem completeIndex_ex6AltMax : completeIndex ex6AltMax = 168 := by
  rw [completeIndex_eq_computable]; decide

/-- The complete index of `ex6Canon` is `216`. -/
theorem completeIndex_ex6Canon : completeIndex ex6Canon = 216 := by
  rw [completeIndex_eq_computable]; decide

/-- `ex6AltMax` has strictly smaller complete index than `ex6Canon` (`168 < 216`). -/
theorem completeIndex_ex6AltMax_lt_ex6Canon :
    completeIndex ex6AltMax < completeIndex ex6Canon := by
  rw [completeIndex_ex6AltMax, completeIndex_ex6Canon]; omega

end CanonicalAndConditionStar

end Papers.arxiv_2311_06641
