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

public import Papers.arxiv_2311_06641.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Completions, Condition (*), and Psi Calculus

This module formalizes the layered maximal-set decomposition of a finite preorder, its canonical
completion $\succsim^*$, Condition $(*)$ and weak Condition $(*)$, and the real-valued $\Psi$ and
layer-weight calculus $f$ from Nishimura and Ok, "Best Complete Approximations of Preference
Relations" (`arXiv:2311.06641v1`, Section 5.1 and Appendix proof of Theorem 5).

## Main declarations

- `layerRemaining`, `layerSet`, `numLayers`, `layerIdx`, `canonicalCompletion`,
  `canonicalCompletion_isMaximalCompletion`, `canonicalCompletion_eq_of_isPreferenceRel`:
  layered maximal sets $M_i^{\succsim}$ and canonical completion $\succsim^*$
  (`main.tex:1627–1642`).
- `conditionStarTarget`, `SatisfiesConditionStar`, `SatisfiesWeakConditionStar`,
  `satisfiesConditionStar_of_isLinearOrder`: Condition $(*)$ and weak Condition $(*)$
  (`main.tex:1653–1667, 1694–1700`).
- `psiRel`, `layerWeightSum`, `completeIndex_eq_two_pow_mul_psiRel`, `layerWeightSum_append`,
  `psiRel_eq_layerWeightSum`, `two_mul_two_pow_sub_one_le`, `layerWeightSum_swap_gt`,
  `layerWeightSum_swap_ge`: $\Psi$ and $f$ identities `(pf1)`, `(pf2)`, `(pf3)`
  (`main.tex:2786–2827, 2957–2984`).
-/

public section

namespace Papers.arxiv_2311_06641

open Finset

section LayeredMaximalSets

variable {X : Type*} [Fintype X]

/-- Remaining elements of $X$ at step $i$ after peeling off $i$ maximal layers. -/
noncomputable def layerRemaining (R : X → X → Prop) : ℕ → Finset X
  | 0 => Finset.univ
  | i + 1 => by
    classical exact layerRemaining R i \ maximalElements (layerRemaining R i) R

/-- Base case `layerRemaining R 0 = Finset.univ`. -/
@[simp] lemma layerRemaining_zero (R : X → X → Prop) : layerRemaining R 0 = Finset.univ := (rfl)

/-- Membership characterization for `layerRemaining R (i + 1)`. -/
lemma mem_layerRemaining_succ_iff {R : X → X → Prop} {i : ℕ} {x : X} :
    x ∈ layerRemaining R (i + 1) ↔
      x ∈ layerRemaining R i ∧ x ∉ maximalElements (layerRemaining R i) R := by
  classical
  change x ∈ layerRemaining R i \ maximalElements (layerRemaining R i) R ↔ _
  exact Finset.mem_sdiff

/-- Step equality for `layerRemaining R (i + 1)` with an explicit `[DecidableEq X]`. -/
lemma layerRemaining_succ [DecidableEq X] (R : X → X → Prop) (i : ℕ) :
    layerRemaining R (i + 1) =
      layerRemaining R i \ maximalElements (layerRemaining R i) R := by
  ext x; rw [mem_layerRemaining_succ_iff, Finset.mem_sdiff]

/-- The $i$-th maximal layer $M_{i+1}^R := M(X_i, R)$ (0-indexed). -/
noncomputable def layerSet (R : X → X → Prop) (i : ℕ) : Finset X :=
  maximalElements (layerRemaining R i) R

/-- Definitional equality expanding `layerSet`. -/
lemma layerSet_def (R : X → X → Prop) (i : ℕ) :
    layerSet R i = maximalElements (layerRemaining R i) R := (rfl)

/-- Membership characterization for `layerSet`. -/
@[simp, grind =] lemma mem_layerSet_iff {R : X → X → Prop} {i : ℕ} {x : X} :
    x ∈ layerSet R i ↔
      x ∈ layerRemaining R i ∧ ∀ y ∈ layerRemaining R i, ¬ Order.StrictPart R y x :=
  mem_maximalElements_iff

/-- Every layer `layerSet R i` is contained in `layerRemaining R i`. -/
lemma layerSet_subset_layerRemaining (R : X → X → Prop) (i : ℕ) :
    layerSet R i ⊆ layerRemaining R i :=
  layerSet_def R i ▸ maximalElements_subset _ _

/-- `layerRemaining R (i + 1)` is a subset of `layerRemaining R i`. -/
lemma layerRemaining_succ_subset (R : X → X → Prop) (i : ℕ) :
    layerRemaining R (i + 1) ⊆ layerRemaining R i := fun _ hx ↦
  (mem_layerRemaining_succ_iff.mp hx).1

/-- `layerRemaining R` is antitone in the step index. -/
lemma layerRemaining_antitone {R : X → X → Prop} {i j : ℕ} (h : i ≤ j) :
    layerRemaining R j ⊆ layerRemaining R i := by
  induction j with
  | zero => obtain rfl : i = 0 := Nat.le_zero.mp h; exact Subset.rfl
  | succ k ih =>
    rcases Nat.le_succ_iff.mp h with hik | rfl
    · exact (layerRemaining_succ_subset R k).trans (ih hik)
    · exact Subset.rfl

/-- Each layer `layerSet R i` is disjoint from `layerRemaining R (i + 1)`. -/
lemma layerSet_disjoint_layerRemaining_succ (R : X → X → Prop) (i : ℕ) :
    Disjoint (layerSet R i) (layerRemaining R (i + 1)) :=
  Finset.disjoint_left.mpr fun _ hx1 hx2 ↦
    (mem_layerRemaining_succ_iff.mp hx2).2 (layerSet_def R i ▸ hx1)

/-- Distinct layers `layerSet R i` and `layerSet R j` (`i < j`) are disjoint. -/
lemma layerSet_disjoint_of_lt {R : X → X → Prop} {i j : ℕ} (h : i < j) :
    Disjoint (layerSet R i) (layerSet R j) :=
  (layerSet_disjoint_layerRemaining_succ R i).mono_right
    ((layerSet_subset_layerRemaining R j).trans (layerRemaining_antitone h))

/-- The maximal layers `layerSet R i` are pairwise disjoint. -/
lemma pairwise_disjoint_layerSet (R : X → X → Prop) :
    Pairwise fun i j ↦ Disjoint (layerSet R i) (layerSet R j) := fun _ _ hij ↦
  (lt_or_gt_of_ne hij).elim layerSet_disjoint_of_lt fun h ↦ (layerSet_disjoint_of_lt h).symm

/-- `layerRemaining R i` equals `Finset.univ` minus the union of the earlier layers. -/
lemma layerRemaining_eq_sdiff_biUnion [DecidableEq X] (R : X → X → Prop) (i : ℕ) :
    layerRemaining R i = Finset.univ \ (Finset.range i).biUnion (layerSet R) := by
  induction i with
  | zero => simp
  | succ k ih =>
    rw [layerRemaining_succ, ← layerSet_def, ih, Finset.range_add_one, Finset.biUnion_insert]
    ext x; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_union, true_and]; tauto

/-- `layerSet R i` equals the maximal elements of
`Finset.univ \ (Finset.range i).biUnion (layerSet R)`. -/
lemma layerSet_eq_maximalElements_sdiff [DecidableEq X] (R : X → X → Prop) (i : ℕ) :
    layerSet R i =
      maximalElements (Finset.univ \ (Finset.range i).biUnion (layerSet R)) R := by
  rw [layerSet_def, layerRemaining_eq_sdiff_biUnion]

/-- The number $m(R)$ of nonempty maximal layers of $R$. -/
noncomputable def numLayers (R : X → X → Prop) : ℕ := by
  classical
  exact ((Finset.range (Fintype.card X)).filter fun i ↦ (layerSet R i).Nonempty).card

/-- Characterization of `numLayers` with an explicit `[DecidablePred]` instance. -/
lemma numLayers_eq_card_filter (R : X → X → Prop)
    [DecidablePred fun i ↦ (layerSet R i).Nonempty] :
    numLayers R =
      ((Finset.range (Fintype.card X)).filter fun i ↦ (layerSet R i).Nonempty).card := by
  classical
  unfold numLayers; congr 1; ext i; simp only [Finset.mem_filter]

/-- `numLayers R ≤ Fintype.card X`. -/
lemma numLayers_le_card (R : X → X → Prop) : numLayers R ≤ Fintype.card X := by
  classical
  rw [numLayers_eq_card_filter]
  exact (Finset.card_filter_le _ _).trans_eq (Finset.card_range _)

/-- If `layerRemaining R j` is nonempty and `i ≤ j`, then `layerRemaining R i` is nonempty. -/
lemma layerRemaining_nonempty_of_le {R : X → X → Prop} {i j : ℕ} (hij : i ≤ j)
    (hj : (layerRemaining R j).Nonempty) : (layerRemaining R i).Nonempty :=
  ⟨hj.choose, layerRemaining_antitone hij hj.choose_spec⟩

/-- For a preorder $R$, `layerSet R i` is nonempty iff `layerRemaining R i` is nonempty. -/
lemma layerSet_nonempty_iff_layerRemaining_nonempty {R : X → X → Prop} (hR : IsPreorder X R)
    (i : ℕ) : (layerSet R i).Nonempty ↔ (layerRemaining R i).Nonempty :=
  ⟨fun ⟨x, hx⟩ ↦ ⟨x, layerSet_subset_layerRemaining R i hx⟩,
    fun h ↦ layerSet_def R i ▸ maximalElements_nonempty hR h⟩

/-- For a preorder $R$, if `layerSet R j` is nonempty and `i ≤ j`, then `layerSet R i` is
nonempty. -/
lemma layerSet_nonempty_of_le {R : X → X → Prop} (hR : IsPreorder X R) {i j : ℕ} (hij : i ≤ j)
    (hj : (layerSet R j).Nonempty) : (layerSet R i).Nonempty :=
  (layerSet_nonempty_iff_layerRemaining_nonempty hR i).mpr
    (layerRemaining_nonempty_of_le hij
      ((layerSet_nonempty_iff_layerRemaining_nonempty hR j).mp hj))

private lemma lt_card_of_layerSet_nonempty {R : X → X → Prop} (hR : IsPreorder X R) {i : ℕ}
    (hi : (layerSet R i).Nonempty) : i < Fintype.card X := by
  classical
  let I := Finset.range (i + 1)
  have h1 : i + 1 ≤ ∑ k ∈ I, (layerSet R k).card :=
    (by simp [I] : i + 1 = ∑ _k ∈ I, 1).trans_le <| Finset.sum_le_sum fun k hk ↦
      Finset.card_pos.mpr (layerSet_nonempty_of_le hR
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)) hi)
  have h2 : ∑ k ∈ I, (layerSet R k).card = (I.biUnion (layerSet R)).card :=
    (Finset.card_biUnion fun a _ b _ hab ↦ pairwise_disjoint_layerSet R hab).symm
  have h3 : (I.biUnion (layerSet R)).card ≤ Fintype.card X := Finset.card_le_univ _
  omega

private lemma filter_eq_range_of_downward {F : Finset ℕ}
    (hdown : ∀ ⦃i j : ℕ⦄, j ∈ F → i ≤ j → i ∈ F) : F = Finset.range F.card := by
  refine Finset.eq_of_subset_of_card_le (fun j hj ↦ Finset.mem_range.mpr ?_) (by simp)
  exact (Finset.card_range (j + 1)).symm.trans_le (Finset.card_le_card fun i hi ↦
    hdown hj (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))

/-- For a preorder $R$, `layerSet R i` is nonempty iff `i < numLayers R`. -/
lemma layerSet_nonempty_iff {R : X → X → Prop} (hR : IsPreorder X R) {i : ℕ} :
    (layerSet R i).Nonempty ↔ i < numLayers R := by
  classical
  let F := (Finset.range (Fintype.card X)).filter fun k ↦ (layerSet R k).Nonempty
  have hFeq : F = Finset.range (numLayers R) := by
    rw [← (numLayers_eq_card_filter R).symm]
    refine filter_eq_range_of_downward fun a b hb hab ↦ ?_
    simp only [F, Finset.mem_filter, Finset.mem_range] at hb ⊢
    exact ⟨lt_of_le_of_lt hab hb.1, layerSet_nonempty_of_le hR hab hb.2⟩
  refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
  · have hiF : i ∈ F := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (lt_card_of_layerSet_nonempty hR hi), hi⟩
    rwa [hFeq, Finset.mem_range] at hiF
  · have hiF : i ∈ F := hFeq ▸ Finset.mem_range.mpr hi
    exact (Finset.mem_filter.mp hiF).2

/-- For a preorder $R$, `layerSet R i` is empty when `numLayers R ≤ i`. -/
lemma layerSet_eq_empty_of_numLayers_le {R : X → X → Prop} (hR : IsPreorder X R) {i : ℕ}
    (hi : numLayers R ≤ i) : layerSet R i = ∅ :=
  Finset.not_nonempty_iff_eq_empty.mp fun hne ↦
    Nat.not_le_of_lt ((layerSet_nonempty_iff hR).mp hne) hi

/-- For a preorder $R$, `layerRemaining R i` is empty when `numLayers R ≤ i`. -/
lemma layerRemaining_eq_empty_of_numLayers_le {R : X → X → Prop} (hR : IsPreorder X R) {i : ℕ}
    (hi : numLayers R ≤ i) : layerRemaining R i = ∅ :=
  Finset.not_nonempty_iff_eq_empty.mp fun hne ↦ Nat.not_le_of_lt
    ((layerSet_nonempty_iff hR).mp ((layerSet_nonempty_iff_layerRemaining_nonempty hR i).mpr hne))
    hi

/-- For a preorder $R$, the first `numLayers R` maximal layers cover `Finset.univ`. -/
lemma biUnion_range_numLayers [DecidableEq X] {R : X → X → Prop} (hR : IsPreorder X R) :
    (Finset.range (numLayers R)).biUnion (layerSet R) = Finset.univ := by
  ext x; simp only [Finset.mem_univ, iff_true]; by_contra hx
  have hrem : x ∈ layerRemaining R (numLayers R) := by
    rw [layerRemaining_eq_sdiff_biUnion, Finset.mem_sdiff]; exact ⟨Finset.mem_univ x, hx⟩
  exact Nat.lt_irrefl _ ((layerSet_nonempty_iff hR).mp
    ((layerSet_nonempty_iff_layerRemaining_nonempty hR (numLayers R)).mpr ⟨x, hrem⟩))

/-- Every element $x \in X$ lies in some `layerSet R i` with `i < numLayers R`. -/
lemma exists_mem_layerSet {R : X → X → Prop} (hR : IsPreorder X R) (x : X) :
    ∃ i < numLayers R, x ∈ layerSet R i := by
  classical
  have hx : x ∈ (Finset.range (numLayers R)).biUnion (layerSet R) :=
    biUnion_range_numLayers hR ▸ Finset.mem_univ x
  simpa only [Finset.mem_biUnion, Finset.mem_range] using hx

/-- If `X` is nonempty and $R$ is a preorder, then `0 < numLayers R`. -/
lemma numLayers_pos [Nonempty X] {R : X → X → Prop} (hR : IsPreorder X R) : 0 < numLayers R := by
  obtain ⟨x⟩ := ‹Nonempty X›
  obtain ⟨i, hi, _⟩ := exists_mem_layerSet hR x
  exact Nat.lt_of_le_of_lt (Nat.zero_le i) hi

/-- The cardinalities of the maximal layers sum to `Fintype.card X`. -/
lemma sum_card_layerSet {R : X → X → Prop} (hR : IsPreorder X R) :
    ∑ i ∈ Finset.range (numLayers R), (layerSet R i).card = Fintype.card X := by
  classical
  rw [← Finset.card_biUnion fun a _ b _ hab ↦ pairwise_disjoint_layerSet R hab,
    biUnion_range_numLayers hR, Finset.card_univ]

/-- The unique layer index `i < numLayers R` such that `x ∈ layerSet R i` (for a preorder $R$). -/
noncomputable def layerIdx (R : X → X → Prop) (x : X) : ℕ := by
  classical exact if h : ∃ i, x ∈ layerSet R i then Nat.find h else 0

/-- If `x ∈ layerSet R i`, then `layerIdx R x = i`. -/
lemma layerIdx_eq_of_mem {R : X → X → Prop} {x : X} {i : ℕ} (hx : x ∈ layerSet R i) :
    layerIdx R x = i := by
  classical
  have h : ∃ k, x ∈ layerSet R k := ⟨i, hx⟩
  have heq : layerIdx R x = Nat.find h := by dsimp only [layerIdx]; split_ifs; rfl
  rw [heq]; by_contra hne
  exact Finset.disjoint_left.mp (pairwise_disjoint_layerSet R hne) (Nat.find_spec h) hx

/-- For a preorder $R$, every $x \in X$ belongs to `layerSet R (layerIdx R x)`. -/
lemma mem_layerSet_layerIdx {R : X → X → Prop} (hR : IsPreorder X R) (x : X) :
    x ∈ layerSet R (layerIdx R x) := by
  obtain ⟨i, _, hi⟩ := exists_mem_layerSet hR x; rwa [layerIdx_eq_of_mem hi]

/-- For a preorder $R$, `layerIdx R x < numLayers R`. -/
lemma layerIdx_lt_numLayers {R : X → X → Prop} (hR : IsPreorder X R) (x : X) :
    layerIdx R x < numLayers R :=
  (layerSet_nonempty_iff hR).mp ⟨x, mem_layerSet_layerIdx hR x⟩

/-- For a preorder $R$, `layerIdx R x = i ↔ x ∈ layerSet R i`. -/
lemma layerIdx_eq_iff {R : X → X → Prop} (hR : IsPreorder X R) {x : X} {i : ℕ} :
    layerIdx R x = i ↔ x ∈ layerSet R i :=
  ⟨fun h ↦ h ▸ mem_layerSet_layerIdx hR x, layerIdx_eq_of_mem⟩

/-- Canonical completion $\succsim^*$ of $R$: $x \succsim^* y$ iff `layerIdx R x ≤ layerIdx R y`. -/
noncomputable def canonicalCompletion (R : X → X → Prop) (x y : X) : Prop :=
  layerIdx R x ≤ layerIdx R y

/-- Definitional equality expanding `canonicalCompletion`. -/
lemma canonicalCompletion_def (R : X → X → Prop) (x y : X) :
    canonicalCompletion R x y = (layerIdx R x ≤ layerIdx R y) := (rfl)

/-- Characterization of `canonicalCompletion`. -/
@[simp, grind =] lemma canonicalCompletion_iff {R : X → X → Prop} {x y : X} :
    canonicalCompletion R x y ↔ layerIdx R x ≤ layerIdx R y := Iff.rfl

/-- `canonicalCompletion R` is always a complete preference relation. -/
lemma canonicalCompletion_isPreferenceRel (R : X → X → Prop) :
    Order.IsPreferenceRel (canonicalCompletion R) :=
  ⟨fun x y ↦ le_total (layerIdx R x) (layerIdx R y), fun _ _ _ ↦ le_trans⟩

private lemma mem_layerSet_of_rel {R : X → X → Prop} (hR : IsPreorder X R) {i : ℕ} {x y : X}
    (hx : x ∈ layerRemaining R i) (hy : y ∈ layerSet R i) (hxy : R x y) :
    x ∈ layerSet R i := by
  rw [layerSet_def, mem_maximalElements_iff] at hy ⊢
  refine ⟨hx, fun z hz hzx ↦ hy.2 z hz ⟨@IsTrans.trans X R hR.toIsTrans _ _ _ hzx.1 hxy,
    fun hyz ↦ hzx.2 (@IsTrans.trans X R hR.toIsTrans _ _ _ hxy hyz)⟩⟩

/-- For any preorder $R$, `canonicalCompletion R` is a completion of $R$. -/
theorem canonicalCompletion_isCompletion {R : X → X → Prop} (hR : IsPreorder X R) :
    IsCompletion R (canonicalCompletion R) := by
  have hle_of_rel : ∀ x y : X, R x y → layerIdx R x ≤ layerIdx R y := by
    intro x y hxy; by_contra hlt
    have hji : layerIdx R y < layerIdx R x := Nat.lt_of_not_le hlt
    have hx_rem : x ∈ layerRemaining R (layerIdx R y) := layerRemaining_antitone hji.le
      (layerSet_subset_layerRemaining R (layerIdx R x) (mem_layerSet_layerIdx hR x))
    exact hji.ne' ((layerIdx_eq_iff hR).mpr
      (mem_layerSet_of_rel hR hx_rem (mem_layerSet_layerIdx hR y) hxy))
  refine isCompletion_iff.mpr ⟨canonicalCompletion_isPreferenceRel R, hle_of_rel, fun x y hxy ↦ ?_⟩
  have hle := hle_of_rel x y hxy.1
  refine ⟨hle, fun hyx ↦ ?_⟩
  have hx_rem : x ∈ layerRemaining R (layerIdx R y) := (le_antisymm hle hyx) ▸
    layerSet_subset_layerRemaining R (layerIdx R x) (mem_layerSet_layerIdx hR x)
  exact (mem_layerSet_iff.mp (mem_layerSet_layerIdx hR y)).2 x hx_rem hxy

/-- For any preorder $R$, `canonicalCompletion R` is a maximal completion of $R$. -/
theorem canonicalCompletion_isMaximalCompletion {R : X → X → Prop} (hR : IsPreorder X R) :
    IsMaximalCompletion R (canonicalCompletion R) := by
  refine isMaximalCompletion_iff.mpr
    ⟨canonicalCompletion_isCompletion hR, fun R'' hR'' hle x y hxy'' ↦ ?_⟩
  rw [canonicalCompletion_iff]; by_contra hlt
  have hji : layerIdx R y < layerIdx R x := Nat.lt_of_not_le hlt
  have hx_rem_succ : x ∈ layerRemaining R (layerIdx R y + 1) := layerRemaining_antitone hji
    (layerSet_subset_layerRemaining R (layerIdx R x) (mem_layerSet_layerIdx hR x))
  obtain ⟨hx_rem, hx_not_max⟩ := mem_layerRemaining_succ_iff.mp hx_rem_succ
  obtain ⟨m, hm_max, hmx⟩ := exists_mem_maximalElements_rel hR hx_rem
  have hm_layer : m ∈ layerSet R (layerIdx R y) := layerSet_def R _ ▸ hm_max
  have hstrict_mx : Order.StrictPart R m x := ⟨hmx, fun hxm ↦ hx_not_max
    (layerSet_def R _ ▸ mem_layerSet_of_rel hR hx_rem hm_layer hxm)⟩
  have hym'' : R'' y m :=
    hle y m (canonicalCompletion_iff.mpr ((layerIdx_eq_iff hR).mpr hm_layer).symm.le)
  exact (hR''.isPreferenceRel.strictPart_of_rel_of_strictPart hym''
    (hR''.strictPart_le m x hstrict_mx)).2 hxy''

/-- For any complete preference relation $R$, `canonicalCompletion R = R`. -/
theorem canonicalCompletion_eq_of_isPreferenceRel {R : X → X → Prop}
    (hR : Order.IsPreferenceRel R) : canonicalCompletion R = R :=
  (isCompletion_iff_eq_of_isPreferenceRel hR).mp (canonicalCompletion_isCompletion hR.isPreorder)

/-- For any complete preference relation $R'$, `R' x y ↔ layerIdx R' x ≤ layerIdx R' y`. -/
lemma rel_iff_layerIdx_le {R' : X → X → Prop} (hR' : Order.IsPreferenceRel R') {x y : X} :
    R' x y ↔ layerIdx R' x ≤ layerIdx R' y := by
  have h := congrFun (congrFun (canonicalCompletion_eq_of_isPreferenceRel hR') x) y
  rw [canonicalCompletion_def] at h; exact iff_of_eq h.symm

/-- For any complete preference relation $R'$,
`AntisymmRel R' x y ↔ layerIdx R' x = layerIdx R' y`. -/
lemma antisymmRel_iff_layerIdx_eq {R' : X → X → Prop} (hR' : Order.IsPreferenceRel R')
    {x y : X} : AntisymmRel R' x y ↔ layerIdx R' x = layerIdx R' y := by
  simp only [AntisymmRel, rel_iff_layerIdx_le hR', le_antisymm_iff]

/-- For any complete preference relation $R'$,
`Order.StrictPart R' x y ↔ layerIdx R' x < layerIdx R' y`. -/
lemma strictPart_iff_layerIdx_lt {R' : X → X → Prop} (hR' : Order.IsPreferenceRel R')
    {x y : X} : Order.StrictPart R' x y ↔ layerIdx R' x < layerIdx R' y := by
  simp only [Order.strictPart_iff, rel_iff_layerIdx_le hR']; omega

/-- If $R'$ is a complete preference relation and $i < j$, then every element of `layerSet R' i` is
strictly preferred to every element of `layerSet R' j`. -/
lemma strictPart_of_mem_layerSet_of_lt {R' : X → X → Prop} (hR' : Order.IsPreferenceRel R')
    {i j : ℕ} (hij : i < j) {x y : X} (hx : x ∈ layerSet R' i) (hy : y ∈ layerSet R' j) :
    Order.StrictPart R' x y := by
  rw [strictPart_iff_layerIdx_lt hR', layerIdx_eq_of_mem hx, layerIdx_eq_of_mem hy]; exact hij

private lemma layerIdx_ge_of_mem_layerRemaining {R : X → X → Prop} (hR : IsPreorder X R)
    {i : ℕ} {x : X} (hx : x ∈ layerRemaining R i) : i ≤ layerIdx R x := by
  by_contra hlt
  exact Finset.disjoint_left.mp (layerSet_disjoint_layerRemaining_succ R (layerIdx R x))
    (mem_layerSet_layerIdx hR x) (layerRemaining_antitone (Nat.lt_of_not_le hlt) hx)

/-- For a preorder $R$, the maximal layers of `canonicalCompletion R` agree with those of $R$. -/
lemma layerSet_canonicalCompletion {R : X → X → Prop} (hR : IsPreorder X R) (i : ℕ) :
    layerSet (canonicalCompletion R) i = layerSet R i := by
  suffices h : layerRemaining (canonicalCompletion R) i = layerRemaining R i ∧
      layerSet (canonicalCompletion R) i = layerSet R i from h.2
  have step : ∀ k, layerRemaining (canonicalCompletion R) k = layerRemaining R k →
      layerSet (canonicalCompletion R) k = layerSet R k := fun k hrem ↦ by
    ext x; rw [mem_layerSet_iff, hrem]
    refine ⟨fun ⟨hx, hmax⟩ ↦ by_contra fun hxk ↦ ?_, fun hx ↦
      ⟨layerSet_subset_layerRemaining R k hx, fun y hy hlt ↦ hlt.2 (canonicalCompletion_iff.mpr
        ((layerIdx_eq_of_mem hx) ▸ layerIdx_ge_of_mem_layerRemaining hR hy))⟩⟩
    have hlt : k < layerIdx R x := Nat.lt_of_le_of_ne
      (layerIdx_ge_of_mem_layerRemaining hR hx) fun heq ↦ hxk ((layerIdx_eq_iff hR).mp heq.symm)
    obtain ⟨y, hy⟩ := (layerSet_nonempty_iff hR).mpr (lt_trans hlt (layerIdx_lt_numLayers hR x))
    exact hmax y (layerSet_subset_layerRemaining R k hy) ⟨canonicalCompletion_iff.mpr
      ((layerIdx_eq_of_mem hy).symm ▸ hlt.le), fun hxy ↦ Nat.not_lt_of_le
        (canonicalCompletion_iff.mp hxy) ((layerIdx_eq_of_mem hy) ▸ hlt)⟩
  induction i with
  | zero => exact ⟨rfl, step 0 rfl⟩
  | succ k ih =>
    have hrem : layerRemaining (canonicalCompletion R) (k + 1) = layerRemaining R (k + 1) := by
      ext x; rw [mem_layerRemaining_succ_iff, ← layerSet_def, ih.1, ih.2,
        mem_layerRemaining_succ_iff, ← layerSet_def]
    exact ⟨hrem, step (k + 1) hrem⟩

end LayeredMaximalSets

section ConditionStar

variable {X : Type*} [Fintype X]

/-- The Condition $(*)$ target subset $Y \subseteq X$ associated with layer `i` and nonempty
proper subset `S ⊂ layerSet R i`. -/
noncomputable def conditionStarTarget (R : X → X → Prop) (i : ℕ) (S : Finset X) : Finset X := by
  classical
  exact Finset.univ.filter fun y ↦
    (∃ x ∈ S, Order.StrictPart R x y) ∧ ∀ x ∈ layerSet R i \ S, ¬ Order.StrictPart R x y

/-- Membership characterization for `conditionStarTarget`. -/
@[simp, grind =] lemma mem_conditionStarTarget_iff {R : X → X → Prop} {i : ℕ} {S : Finset X}
    {y : X} :
    y ∈ conditionStarTarget R i S ↔
      (∃ x ∈ S, Order.StrictPart R x y) ∧
        ∀ x ∈ layerSet R i, x ∉ S → ¬ Order.StrictPart R x y := by
  classical
  change (y ∈ Finset.univ.filter _) ↔ _
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, and_imp]

/-- Condition $(*)$ (`main.tex` line 1653): for every layer $i < m(R)$ and nonempty proper subset
$S \subset M_{i+1}^R$, $\mathbb{I}(R|_Y) < 2^{|S| + |Y|}$ for the target $Y$. -/
def SatisfiesConditionStar (R : X → X → Prop) : Prop :=
  ∀ i < numLayers R, ∀ S ⊂ layerSet R i, S.Nonempty →
    preorderIndex (InvImage R (Subtype.val : {y : X // y ∈ conditionStarTarget R i S} → X)) <
      2 ^ (S.card + (conditionStarTarget R i S).card)

/-- Definitional equality expanding `SatisfiesConditionStar`. -/
lemma satisfiesConditionStar_def (R : X → X → Prop) :
    SatisfiesConditionStar R =
      (∀ i < numLayers R, ∀ S ⊂ layerSet R i, S.Nonempty →
        preorderIndex (InvImage R (Subtype.val : {y : X // y ∈ conditionStarTarget R i S} → X)) <
          2 ^ (S.card + (conditionStarTarget R i S).card)) := (rfl)

/-- Characterization of `SatisfiesConditionStar`. -/
@[simp, grind =] lemma satisfiesConditionStar_iff {R : X → X → Prop} :
    SatisfiesConditionStar R ↔
      ∀ i < numLayers R, ∀ S ⊂ layerSet R i, S.Nonempty →
        preorderIndex (InvImage R (Subtype.val : {y : X // y ∈ conditionStarTarget R i S} → X)) <
          2 ^ (S.card + (conditionStarTarget R i S).card) := Iff.rfl

/-- Weak Condition $(*)$ (`main.tex` line 1696): $\mathbb{I}(R|_Y) \le 2^{|S| + |Y|}$. -/
def SatisfiesWeakConditionStar (R : X → X → Prop) : Prop :=
  ∀ i < numLayers R, ∀ S ⊂ layerSet R i, S.Nonempty →
    preorderIndex (InvImage R (Subtype.val : {y : X // y ∈ conditionStarTarget R i S} → X)) ≤
      2 ^ (S.card + (conditionStarTarget R i S).card)

/-- Definitional equality expanding `SatisfiesWeakConditionStar`. -/
lemma satisfiesWeakConditionStar_def (R : X → X → Prop) :
    SatisfiesWeakConditionStar R =
      (∀ i < numLayers R, ∀ S ⊂ layerSet R i, S.Nonempty →
        preorderIndex (InvImage R (Subtype.val : {y : X // y ∈ conditionStarTarget R i S} → X)) ≤
          2 ^ (S.card + (conditionStarTarget R i S).card)) := (rfl)

/-- Characterization of `SatisfiesWeakConditionStar`. -/
@[simp, grind =] lemma satisfiesWeakConditionStar_iff {R : X → X → Prop} :
    SatisfiesWeakConditionStar R ↔
      ∀ i < numLayers R, ∀ S ⊂ layerSet R i, S.Nonempty →
        preorderIndex (InvImage R (Subtype.val : {y : X // y ∈ conditionStarTarget R i S} → X)) ≤
          2 ^ (S.card + (conditionStarTarget R i S).card) := Iff.rfl

/-- Strict Condition $(*)$ implies weak Condition $(*)$. -/
lemma SatisfiesConditionStar.weak {R : X → X → Prop} (h : SatisfiesConditionStar R) :
    SatisfiesWeakConditionStar R := fun i hi S hS hSne ↦ Nat.le_of_lt (h i hi S hS hSne)

/-- Every linear order satisfies Condition $(*)$ vacuously, as each layer has size at most $1$.
-/
theorem satisfiesConditionStar_of_isLinearOrder {R : X → X → Prop} (hR : IsLinearOrder X R) :
    SatisfiesConditionStar R := by
  intro i _ S hS hSne
  have hcard1 : (layerSet R i).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
    rw [mem_layerSet_iff] at hx hy
    rcases @Std.Total.total X R hR.toTotal x y with h1 | h2
    · exact @Std.Antisymm.antisymm X R hR.toAntisymm x y h1
        (by by_contra hnot; exact hy.2 x hx.1 ⟨h1, hnot⟩)
    · exact @Std.Antisymm.antisymm X R hR.toAntisymm x y
        (by by_contra hnot; exact hx.2 y hy.1 ⟨h2, hnot⟩) h2
  have hlt : S.card < (layerSet R i).card := Finset.card_lt_card hS
  have hpos : 0 < S.card := Finset.card_pos.mpr hSne
  omega

end ConditionStar

section PsiCalculus

variable {X : Type*}

/-- The normalized index functional $\Psi(R) := \sum_{x \in X} 2^{-|x^{\uparrow, \succ}|}$. -/
noncomputable def psiRel [Fintype X] (R : X → X → Prop) : ℝ :=
  ∑ x : X, (2 : ℝ) ^ (-((strictUpSet R x).card : ℤ))

/-- Definitional equality expanding `psiRel`. -/
lemma psiRel_def [Fintype X] (R : X → X → Prop) :
    psiRel R = ∑ x : X, (2 : ℝ) ^ (-((strictUpSet R x).card : ℤ)) := (rfl)

/-- `psiRel R` is non-negative. -/
lemma psiRel_nonneg [Fintype X] (R : X → X → Prop) : 0 ≤ psiRel R :=
  Finset.sum_nonneg fun _ _ ↦ zpow_nonneg (by norm_num) _

/-- For any complete preference relation $R$, $\mathbb{I}(R) = 2^{|X|} \Psi(R)$. -/
theorem completeIndex_eq_two_pow_mul_psiRel [Fintype X] {R : X → X → Prop}
    (hR : Order.IsPreferenceRel R) :
    (completeIndex R : ℝ) = (2 : ℝ) ^ (Fintype.card X) * psiRel R := by
  rw [completeIndex_def, psiRel_def, Finset.mul_sum]; push_cast
  refine Finset.sum_congr rfl fun x _ ↦ ?_; rw [score_def]
  have hcard := card_downSet_add_card_strictUpSet hR x
  rw [show ((2 ^ (downSet R x).card : ℕ) : ℝ) = (2 : ℝ) ^ ((downSet R x).card : ℤ) by norm_cast,
    show ((downSet R x).card : ℤ) = (Fintype.card X : ℤ) + -((strictUpSet R x).card : ℤ) by omega,
    zpow_add₀ (by norm_num), zpow_natCast]

/-- The layer-weight function $f(n_1, \dots, n_k) = n_1 + 2^{-n_1} f(n_2, \dots, n_k)$. -/
noncomputable def layerWeightSum : List ℕ → ℝ
  | [] => 0
  | n :: ns => (n : ℝ) + (2 : ℝ) ^ (-(n : ℤ)) * layerWeightSum ns

/-- Base case `layerWeightSum [] = 0`. -/
@[simp] lemma layerWeightSum_nil : layerWeightSum [] = 0 := (rfl)

/-- Recursive step `layerWeightSum (n :: ns) = n + 2^(-n) * layerWeightSum ns`. -/
@[simp] lemma layerWeightSum_cons (n : ℕ) (ns : List ℕ) :
    layerWeightSum (n :: ns) = (n : ℝ) + (2 : ℝ) ^ (-(n : ℤ)) * layerWeightSum ns := (rfl)

/-- Singleton evaluation `layerWeightSum [n] = n`. -/
lemma layerWeightSum_singleton (n : ℕ) : layerWeightSum [n] = n := by simp

/-- `layerWeightSum l` is non-negative for every list of natural numbers `l`. -/
lemma layerWeightSum_nonneg (l : List ℕ) : 0 ≤ layerWeightSum l := by
  induction l with
  | nil => simp
  | cons n ns ih =>
    rw [layerWeightSum_cons]
    exact add_nonneg (Nat.cast_nonneg n) (mul_nonneg (zpow_nonneg (by norm_num) _) ih)

/-- Equation `(pf2)` (`main.tex` line 2825):
$f(l_1 \mathbin{++} l_2) = f(l_1) + 2^{-\sum l_1} f(l_2)$. -/
theorem layerWeightSum_append (l₁ l₂ : List ℕ) :
    layerWeightSum (l₁ ++ l₂) =
      layerWeightSum l₁ + (2 : ℝ) ^ (-(l₁.sum : ℤ)) * layerWeightSum l₂ := by
  induction l₁ with
  | nil => simp
  | cons n ns ih =>
    rw [List.cons_append, layerWeightSum_cons, ih, layerWeightSum_cons, List.sum_cons]
    have hpow : (2 : ℝ) ^ (-(n : ℤ)) * (2 : ℝ) ^ (-(ns.sum : ℤ)) =
        (2 : ℝ) ^ (-((n + ns.sum : ℕ) : ℤ)) := by
      rw [← zpow_add₀ (by norm_num)]; congr 1; omega
    rw [mul_add, ← add_assoc, ← mul_assoc, hpow]

private lemma ofFn_eq_map_range (m : ℕ) (g : ℕ → ℕ) :
    (List.ofFn fun i : Fin m ↦ g i.1) = (List.range m).map g :=
  List.ext_getElem (by simp) fun i _ _ ↦ by simp

private lemma sum_map_range (m : ℕ) (g : ℕ → ℕ) :
    ((List.range m).map g).sum = ∑ j ∈ Finset.range m, g j := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, List.sum_append, List.sum_singleton,
      Finset.sum_range_succ, ih]

private lemma layerWeightSum_map_range (m : ℕ) (g : ℕ → ℕ) :
    layerWeightSum ((List.range m).map g) =
      ∑ i ∈ Finset.range m, (g i : ℝ) * (2 : ℝ) ^ (-(∑ j ∈ Finset.range i, g j : ℤ)) := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ, List.map_append, List.map_singleton, layerWeightSum_append, ih,
      Finset.sum_range_succ, layerWeightSum_singleton, sum_map_range, mul_comm (g k : ℝ)]
    push_cast; rfl

/-- Equation `(pf1)` (`main.tex` line 2817): for any complete preference relation $R$,
$\Psi(R) = f(|M_1^R|, \dots, |M_{m(R)}^R|)$. -/
theorem psiRel_eq_layerWeightSum [Fintype X] {R : X → X → Prop} (hR : Order.IsPreferenceRel R) :
    psiRel R =
      layerWeightSum (List.ofFn fun i : Fin (numLayers R) ↦ (layerSet R i.1).card) := by
  classical
  rw [ofFn_eq_map_range (numLayers R) (fun j ↦ (layerSet R j).card),
    layerWeightSum_map_range, psiRel_def]
  have hstrict (x : X) :
      (strictUpSet R x).card = ∑ j ∈ Finset.range (layerIdx R x), (layerSet R j).card := by
    have heq : strictUpSet R x = (Finset.range (layerIdx R x)).biUnion (layerSet R) := by
      ext y; simp only [mem_strictUpSet_iff, Finset.mem_biUnion, Finset.mem_range,
        strictPart_iff_layerIdx_lt hR]
      exact ⟨fun hy ↦ ⟨layerIdx R y, hy, mem_layerSet_layerIdx hR.isPreorder y⟩,
        fun ⟨j, hj, hy⟩ ↦ by rwa [layerIdx_eq_of_mem hy]⟩
    rw [heq, Finset.card_biUnion fun a _ b _ hab ↦ pairwise_disjoint_layerSet R hab]
  calc ∑ x : X, (2 : ℝ) ^ (-((strictUpSet R x).card : ℤ))
      = ∑ x ∈ (Finset.range (numLayers R)).biUnion (layerSet R),
          (2 : ℝ) ^ (-((strictUpSet R x).card : ℤ)) := by rw [biUnion_range_numLayers hR.isPreorder]
    _ = ∑ i ∈ Finset.range (numLayers R), ∑ x ∈ layerSet R i,
          (2 : ℝ) ^ (-((strictUpSet R x).card : ℤ)) :=
        Finset.sum_biUnion fun a _ b _ hab ↦ pairwise_disjoint_layerSet R hab
    _ = ∑ i ∈ Finset.range (numLayers R), ((layerSet R i).card : ℝ) *
          (2 : ℝ) ^ (-(∑ j ∈ Finset.range i, (layerSet R j).card : ℤ)) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        have hconst : ∀ x ∈ layerSet R i, (2 : ℝ) ^ (-((strictUpSet R x).card : ℤ)) =
            (2 : ℝ) ^ (-(∑ j ∈ Finset.range i, (layerSet R j).card : ℤ)) := by
          intro x hx; rw [hstrict x, layerIdx_eq_of_mem hx]; push_cast; rfl
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

/-- Pure $\mathbb{N}$ inequality $2(2^b - 1) \le b \cdot 2^b$ for all $b \in \mathbb{N}$. -/
lemma two_mul_two_pow_sub_one_le (b : ℕ) : 2 * (2 ^ b - 1) ≤ b * 2 ^ b := by
  induction b with
  | zero => simp
  | succ k ih =>
    have h1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    have hpow : 2 ^ (k + 1) - 1 = 2 ^ k + (2 ^ k - 1) := by rw [Nat.pow_succ]; omega
    rw [hpow, mul_add, Nat.pow_succ]; nlinarith

/-- Real-valued consequence $1 - 2^{-b} \le b / 2$ for all $b \in \mathbb{N}$. -/
lemma one_sub_two_zpow_neg_le_half (b : ℕ) :
    1 - (2 : ℝ) ^ (-(b : ℤ)) ≤ (b : ℝ) / 2 := by
  have h1 : 1 ≤ 2 ^ b := Nat.one_le_two_pow
  have hcast : ((2 * (2 ^ b - 1) : ℕ) : ℝ) ≤ ((b * 2 ^ b : ℕ) : ℝ) := by
    exact_mod_cast two_mul_two_pow_sub_one_le b
  push_cast [h1] at hcast
  have hpos : (0 : ℝ) < (2 : ℝ) ^ b := pow_pos (by norm_num) b
  rw [zpow_neg, zpow_natCast]
  have hmul : 2 * (1 - ((2 : ℝ) ^ b)⁻¹) * (2 : ℝ) ^ b ≤ (b : ℝ) * (2 : ℝ) ^ b := by
    rw [mul_sub, sub_mul, mul_one, mul_assoc, inv_mul_cancel₀ hpos.ne']; linarith
  linarith [le_of_mul_le_mul_right hmul hpos]

private lemma layerWeightSum_swap_diff (n_t a b : ℕ) (mid : List ℕ) :
    layerWeightSum ((n_t + b) :: mid ++ [a]) - layerWeightSum (n_t :: mid ++ [a + b]) =
      (1 - (2 : ℝ) ^ (-((n_t + mid.sum : ℕ) : ℤ))) * (b : ℝ) -
        (2 : ℝ) ^ (-(n_t : ℤ)) * (1 - (2 : ℝ) ^ (-(b : ℤ))) * layerWeightSum (mid ++ [a]) := by
  have hpow1 : (2 : ℝ) ^ (-((n_t + b : ℕ) : ℤ)) =
      (2 : ℝ) ^ (-(n_t : ℤ)) * (2 : ℝ) ^ (-(b : ℤ)) := by
    rw [← zpow_add₀ (by norm_num)]; congr 1; omega
  have hpow2 : (2 : ℝ) ^ (-(n_t : ℤ)) * (2 : ℝ) ^ (-(mid.sum : ℤ)) =
      (2 : ℝ) ^ (-((n_t + mid.sum : ℕ) : ℤ)) := by
    rw [← zpow_add₀ (by norm_num)]; congr 1; omega
  rw [List.cons_append, List.cons_append, layerWeightSum_cons, layerWeightSum_cons,
    layerWeightSum_append, layerWeightSum_append, layerWeightSum_singleton,
    layerWeightSum_singleton, hpow1,
    show ((n_t + b : ℕ) : ℝ) = (n_t : ℝ) + (b : ℝ) from Nat.cast_add n_t b,
    show ((a + b : ℕ) : ℝ) = (a : ℝ) + (b : ℝ) from Nat.cast_add a b]
  rw [← hpow2]; ring

private lemma half_mul_le_swap_first {n_t b : ℕ} (mid : List ℕ) (hn : 1 ≤ n_t) :
    (b : ℝ) / 2 ≤ (1 - (2 : ℝ) ^ (-((n_t + mid.sum : ℕ) : ℤ))) * (b : ℝ) := by
  have hnr := zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num)
    (show -((n_t + mid.sum : ℕ) : ℤ) ≤ -1 by omega)
  rw [show (2 : ℝ) ^ (-1 : ℤ) = 1 / 2 by norm_num] at hnr
  nlinarith [show (0 : ℝ) ≤ (b : ℝ) from Nat.cast_nonneg b]

private lemma swap_coeff_mul_two_pow (n_t b : ℕ) :
    (2 : ℝ) ^ (-(n_t : ℤ)) * (1 - (2 : ℝ) ^ (-(b : ℤ))) * (2 : ℝ) ^ n_t =
      1 - (2 : ℝ) ^ (-(b : ℤ)) := by
  calc (2 : ℝ) ^ (-(n_t : ℤ)) * (1 - (2 : ℝ) ^ (-(b : ℤ))) * (2 : ℝ) ^ n_t
      = ((2 : ℝ) ^ (-(n_t : ℤ)) * (2 : ℝ) ^ (n_t : ℤ)) * (1 - (2 : ℝ) ^ (-(b : ℤ))) := by
        rw [zpow_natCast]; ring
    _ = 1 - (2 : ℝ) ^ (-(b : ℤ)) := by rw [← zpow_add₀ (by norm_num)]; simp

/-- Equation `(pf3)` (`main.tex` lines 2950, 2970–2984): strict swap inequality for
`layerWeightSum` under Condition $(*)$. -/
theorem layerWeightSum_swap_gt {n_t a b : ℕ} {mid : List ℕ} (hn : 1 ≤ n_t) (hb : 1 ≤ b)
    (hlt : layerWeightSum (mid ++ [a]) < (2 : ℝ) ^ n_t) :
    layerWeightSum (n_t :: mid ++ [a + b]) < layerWeightSum ((n_t + b) :: mid ++ [a]) := by
  have hbpow : (2 : ℝ) ^ (-(b : ℤ)) < 1 := by
    simpa using zpow_lt_zpow_right₀ (show (1 : ℝ) < 2 by norm_num) (show (-(b : ℤ)) < 0 by omega)
  have hpos : 0 < (2 : ℝ) ^ (-(n_t : ℤ)) * (1 - (2 : ℝ) ^ (-(b : ℤ))) :=
    mul_pos (zpow_pos (by norm_num) _) (sub_pos.mpr hbpow)
  linarith [layerWeightSum_swap_diff n_t a b mid, half_mul_le_swap_first (b := b) mid hn,
    one_sub_two_zpow_neg_le_half b,
    (mul_lt_mul_of_pos_left hlt hpos).trans_eq (swap_coeff_mul_two_pow n_t b)]

/-- Non-strict swap inequality for `layerWeightSum` under weak Condition $(*)$ (holds for all
$b \in \mathbb{N}$). -/
theorem layerWeightSum_swap_ge {n_t a b : ℕ} {mid : List ℕ} (hn : 1 ≤ n_t)
    (hle : layerWeightSum (mid ++ [a]) ≤ (2 : ℝ) ^ n_t) :
    layerWeightSum (n_t :: mid ++ [a + b]) ≤ layerWeightSum ((n_t + b) :: mid ++ [a]) := by
  have hbpow : (2 : ℝ) ^ (-(b : ℤ)) ≤ 1 := by
    simpa using zpow_le_zpow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) (show (-(b : ℤ)) ≤ 0 by omega)
  have hnonneg : 0 ≤ (2 : ℝ) ^ (-(n_t : ℤ)) * (1 - (2 : ℝ) ^ (-(b : ℤ))) :=
    mul_nonneg (zpow_nonneg (by norm_num) _) (sub_nonneg.mpr hbpow)
  linarith [layerWeightSum_swap_diff n_t a b mid, half_mul_le_swap_first (b := b) mid hn,
    one_sub_two_zpow_neg_le_half b,
    (mul_le_mul_of_nonneg_left hle hnonneg).trans_eq (swap_coeff_mul_two_pow n_t b)]

end PsiCalculus

end Papers.arxiv_2311_06641
