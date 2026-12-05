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

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Duality Examples: Examples 7 and 8

Formalizes Examples 7 and 8 (`arXiv:2311.06641v1`, §§4.3, 5.1; `main.tex:1359–1597, 1678–1684`,
Figs. 7–8) under standard Lean axioms. **Erratum** (`main.tex:1588–1590`): Example 8 claims `ex8R`
has "exactly three maximal completions"; `ex8_not_only_three_maximalCompletions` refutes this
(there are 9, classified in `ex8_isMaximalCompletion_iff`, though `bcaSet ex8R = {ex8Comp₁}`).
-/

public section

namespace Papers.arxiv_2311_06641

open Finset

private lemma exists_strictPart_layerSet_of_isMaximalCompletion {X : Type*} [Fintype X]
    {R Q : X → X → Prop} (hmax : IsMaximalCompletion R Q) {i : ℕ} (hi : i + 1 < numLayers Q) :
    ∃ u ∈ layerSet Q i, ∃ v ∈ layerSet Q (i + 1), Order.StrictPart R u v := by
  by_contra hno; push Not at hno; have hQ := hmax.isCompletion.isPreferenceRel
  let g (n : ℕ) : ℕ := if n = i + 1 then i else n
  have hg {a b : ℕ} (hab : a ≤ b) : g a ≤ g b := by dsimp only [g]; split_ifs <;> omega
  let Q' (x y : X) : Prop := g (layerIdx Q x) ≤ g (layerIdx Q y)
  have hQQ' : Q ≤ Q' := fun x y h ↦ hg ((rel_iff_layerIdx_le hQ).mp h)
  have hcomp' : IsCompletion R Q' := isCompletion_iff.mpr
    ⟨⟨fun _ _ ↦ le_total _ _, fun _ _ _ ↦ le_trans⟩, fun x y h ↦
      hQQ' x y (hmax.isCompletion.le x y h), fun x y h ↦ by
      have hlt := (strictPart_iff_layerIdx_lt hQ).mp (hmax.isCompletion.strictPart_le x y h)
      refine ⟨hg hlt.le, fun hyx ↦ ?_⟩
      have hxi : layerIdx Q x = i ∧ layerIdx Q y = i + 1 := by
        dsimp only [Q', g] at hyx; split_ifs at hyx <;> omega
      exact hno x (hxi.1 ▸ mem_layerSet_layerIdx hQ.isPreorder x) y
        (hxi.2 ▸ mem_layerSet_layerIdx hQ.isPreorder y) h⟩
  obtain ⟨u, hu⟩ := (layerSet_nonempty_iff hQ.isPreorder).mpr (Nat.lt_of_succ_lt hi)
  obtain ⟨v, hv⟩ := (layerSet_nonempty_iff hQ.isPreorder).mpr hi
  have hle := (rel_iff_layerIdx_le hQ).mp ((isMaximalCompletion_iff.mp hmax).2 Q' hcomp' hQQ' v u
    (by dsimp only [Q', g]; rw [layerIdx_eq_of_mem hu, layerIdx_eq_of_mem hv]; split_ifs <;> omega))
  rw [layerIdx_eq_of_mem hu, layerIdx_eq_of_mem hv] at hle; omega

private lemma preorderIndex_invImage_eq_card {X : Type*} {R : X → X → Prop} {Y : Finset X}
    (hY : ∀ y₁ ∈ Y, ∀ y₂ ∈ Y, R y₁ y₂ ↔ y₁ = y₂) :
    preorderIndex (InvImage R (Subtype.val : {y : X // y ∈ Y} → X)) = Y.card * 2 ^ Y.card := by
  rw [show InvImage R (Subtype.val : {y : X // y ∈ Y} → X) = (· = ·) from funext fun y₁ ↦
      funext fun y₂ ↦ propext ((hY y₁.1 y₁.2 y₂.1 y₂.2).trans Subtype.ext_iff.symm),
    preorderIndex_eq_rel, Fintype.card_coe]

section Example7
/-- The partial order $\succsim$ of Example 7 on `Fin (k + 2)` (`0=x`, `1=a`, `2..k+1=a₁..a_k`). -/
def ex7R (k : ℕ) (u v : Fin (k + 2)) : Prop := u = v ∨ (u.1 = 1 ∧ 2 ≤ v.1)
/-- Definitional equality expanding `ex7R`. -/
lemma ex7R_def (k : ℕ) (u v : Fin (k + 2)) : ex7R k u v = (u = v ∨ (u.1 = 1 ∧ 2 ≤ v.1)) := (rfl)
/-- Characterization of `ex7R`. -/
@[simp, grind =] lemma ex7R_iff {k : ℕ} {u v : Fin (k + 2)} :
    ex7R k u v ↔ u = v ∨ (u.1 = 1 ∧ 2 ≤ v.1) := Iff.rfl
private lemma ex7R_strictPart_iff {k : ℕ} {u v : Fin (k + 2)} :
    Order.StrictPart (ex7R k) u v ↔ u.1 = 1 ∧ 2 ≤ v.1 := by
  rw [Order.strictPart_iff, ex7R_iff, ex7R_iff]
  exact ⟨by rintro ⟨rfl | h, hne⟩; exacts [absurd (Or.inl rfl) hne, h],
    fun h ↦ ⟨Or.inr h, by rintro (rfl | ⟨_, _⟩) <;> omega⟩⟩
/-- `ex7R k` is a partial order on `Fin (k + 2)` for every `k`. -/
theorem ex7R_isPartialOrder (k : ℕ) : IsPartialOrder (Fin (k + 2)) (ex7R k) where
  refl _ := ex7R_iff.mpr (Or.inl rfl)
  trans _ _ _ h1 h2 := by
    rcases ex7R_iff.mp h1 with rfl | ⟨hu, hv⟩; · exact h2
    rcases ex7R_iff.mp h2 with rfl | ⟨_, _⟩; exacts [ex7R_iff.mpr (Or.inr ⟨hu, hv⟩), by omega]
  antisymm _ _ h1 h2 := by
    rcases ex7R_iff.mp h1 with rfl | ⟨_, _⟩; · rfl
    rcases ex7R_iff.mp h2 with rfl | ⟨_, _⟩; exacts [rfl, by omega]

/-- First maximal completion $\succsim_0$ of `ex7R k`, with tiers `{x, a} ≻ {a₁, ..., a_k}`. -/
def ex7Comp₀ (k : ℕ) (u v : Fin (k + 2)) : Prop := u.1 < 2 ∨ 2 ≤ v.1
/-- Definitional equality expanding `ex7Comp₀`. -/
lemma ex7Comp₀_def (k : ℕ) (u v : Fin (k + 2)) : ex7Comp₀ k u v = (u.1 < 2 ∨ 2 ≤ v.1) := (rfl)
/-- Characterization of `ex7Comp₀`. -/
@[simp, grind =] lemma ex7Comp₀_iff {k : ℕ} {u v : Fin (k + 2)} :
    ex7Comp₀ k u v ↔ u.1 < 2 ∨ 2 ≤ v.1 := Iff.rfl

/-- Second maximal completion $\succsim_1$ of `ex7R k`, with tiers `{a} ≻ {x, a₁, ..., a_k}`. -/
def ex7Comp₁ (k : ℕ) (u v : Fin (k + 2)) : Prop := u.1 = 1 ∨ v.1 ≠ 1
/-- Definitional equality expanding `ex7Comp₁`. -/
lemma ex7Comp₁_def (k : ℕ) (u v : Fin (k + 2)) : ex7Comp₁ k u v = (u.1 = 1 ∨ v.1 ≠ 1) := (rfl)
/-- Characterization of `ex7Comp₁`. -/
@[simp, grind =] lemma ex7Comp₁_iff {k : ℕ} {u v : Fin (k + 2)} :
    ex7Comp₁ k u v ↔ u.1 = 1 ∨ v.1 ≠ 1 := Iff.rfl
private lemma ex7_twoTier_isCompletion {k : ℕ} (Q : Fin (k + 2) → Fin (k + 2) → Prop)
    (p : Fin (k + 2) → Prop) (hQ : ∀ u v, Q u v ↔ p u ∨ ¬ p v)
    (h1 : ∀ u : Fin (k + 2), u.1 = 1 → p u) (h2 : ∀ v : Fin (k + 2), 2 ≤ v.1 → ¬ p v) :
    IsCompletion (ex7R k) Q :=
  isCompletion_iff.mpr ⟨⟨fun _ _ ↦ by rw [hQ, hQ]; tauto, fun _ _ _ a b ↦ by
    rw [hQ] at a b ⊢; tauto⟩, fun _ v h ↦ (hQ _ _).mpr ((ex7R_iff.mp h).elim
    (fun e ↦ e ▸ Classical.em _) fun ⟨_, hv⟩ ↦ Or.inr (h2 v hv)), fun u v h ↦ by
    obtain ⟨hu, hv⟩ := ex7R_strictPart_iff.mp h; rw [Order.strictPart_iff, hQ, hQ]
    have := h1 u hu; have := h2 v hv; tauto⟩
/-- `ex7Comp₀ k` is a maximal completion of `ex7R k`. -/
theorem ex7Comp₀_isMaximalCompletion (k : ℕ) : IsMaximalCompletion (ex7R k) (ex7Comp₀ k) := by
  refine isMaximalCompletion_iff.mpr ⟨ex7_twoTier_isCompletion _ (·.1 < 2)
    (fun _ _ ↦ ex7Comp₀_iff.trans (or_congr_right Nat.not_lt.symm)) (fun _ h ↦ by omega)
    (fun _ h ↦ by omega), fun R'' hR'' hle u v huv'' ↦ by_contra fun hnot ↦ ?_⟩
  rw [ex7Comp₀_iff] at hnot; rcases (by omega : v.1 = 0 ∨ v.1 = 1) with hv0 | hv1
  · exact (hR''.isPreferenceRel.strictPart_of_rel_of_strictPart (hle v ⟨1, by omega⟩
      (by simp [hv0])) (hR''.strictPart_le ⟨1, by omega⟩ u
      (ex7R_strictPart_iff.mpr ⟨rfl, by omega⟩))).2 huv''
  · exact (hR''.strictPart_le _ _ (ex7R_strictPart_iff.mpr ⟨hv1, by omega⟩)).2 huv''
/-- `ex7Comp₁ k` is a maximal completion of `ex7R k` when `2 ≤ k`. -/
theorem ex7Comp₁_isMaximalCompletion {k : ℕ} (hk : 2 ≤ k) :
    IsMaximalCompletion (ex7R k) (ex7Comp₁ k) := by
  refine isMaximalCompletion_iff.mpr ⟨ex7_twoTier_isCompletion _ (·.1 = 1)
    (fun _ _ ↦ ex7Comp₁_iff) (fun _ h ↦ h) (fun _ h ↦ by omega),
    fun R'' hR'' hle u v huv'' ↦ by_contra fun hnot ↦ ?_⟩
  rw [ex7Comp₁_iff] at hnot; by_cases hu2 : 2 ≤ u.1
  · exact (hR''.strictPart_le _ _ (ex7R_strictPart_iff.mpr ⟨by omega, hu2⟩)).2 huv''
  · exact (hR''.isPreferenceRel.strictPart_of_strictPart_of_rel
      (hR''.strictPart_le _ ⟨2, by omega⟩ (ex7R_strictPart_iff.mpr ⟨by omega, le_rfl⟩))
      (hle ⟨2, by omega⟩ u (by simp [show u.1 ≠ 1 by omega]))).2 huv''
/-- For `2 ≤ k`, the maximal completions of `ex7R k` are `ex7Comp₀ k` and `ex7Comp₁ k`. -/
theorem ex7_isMaximalCompletion_iff {k : ℕ} (hk : 2 ≤ k) {Q : Fin (k + 2) → Fin (k + 2) → Prop} :
    IsMaximalCompletion (ex7R k) Q ↔ Q = ex7Comp₀ k ∨ Q = ex7Comp₁ k := by
  refine ⟨fun hmax ↦ ?_, by rintro (rfl | rfl); exacts
    [ex7Comp₀_isMaximalCompletion k, ex7Comp₁_isMaximalCompletion hk]⟩
  have hQ := hmax.isCompletion.isPreferenceRel
  have hsp (u v : Fin (k + 2)) (h : u.1 = 1 ∧ 2 ≤ v.1) := (strictPart_iff_layerIdx_lt hQ).mp
    (hmax.isCompletion.strictPart_le u v (ex7R_strictPart_iff.mpr h))
  have h_ex (i : ℕ) (hi : i + 1 < numLayers Q) : layerIdx Q ⟨1, by omega⟩ = i := by
    obtain ⟨u, hu, _, _, huv⟩ := exists_strictPart_layerSet_of_isMaximalCompletion hmax hi
    exact layerIdx_eq_of_mem ((Fin.ext (ex7R_strictPart_iff.mp huv).1 : u = ⟨1, by omega⟩) ▸ hu)
  have := hsp ⟨1, by omega⟩ ⟨2, by omega⟩ ⟨rfl, le_rfl⟩
  have := layerIdx_lt_numLayers hQ.isPreorder ⟨2, by omega⟩
  have := layerIdx_lt_numLayers hQ.isPreorder ⟨0, by omega⟩
  have hnum : numLayers Q ≤ 2 := by_contra fun _ ↦
    (by have := h_ex 0 (by omega); have := h_ex 1 (by omega); omega : False)
  have htier (w : Fin (k + 2)) : layerIdx Q w =
      if w.1 = 1 then 0 else if w.1 = 0 then layerIdx Q ⟨0, by omega⟩ else 1 := by
    split_ifs with hw1 hw0
    · exact (congrArg (layerIdx Q) (Fin.ext hw1 : w = ⟨1, by omega⟩)).trans (by omega)
    · exact congrArg (layerIdx Q) (Fin.ext hw0)
    · have := hsp ⟨1, by omega⟩ w ⟨rfl, by omega⟩
      have := layerIdx_lt_numLayers hQ.isPreorder w; omega
  rcases (by omega : layerIdx Q ⟨0, by omega⟩ = 0 ∨ layerIdx Q ⟨0, by omega⟩ = 1) with hx | hx
  · left; funext u v; apply propext
    rw [rel_iff_layerIdx_le hQ, ex7Comp₀_iff, htier u, htier v, hx]; split_ifs <;> omega
  · right; funext u v; apply propext
    rw [rel_iff_layerIdx_le hQ, ex7Comp₁_iff, htier u, htier v, hx]; split_ifs <;> omega
private lemma card_filter_lt_two (k : ℕ) :
    (Finset.univ.filter fun u : Fin (k + 2) ↦ u.1 < 2).card = 2 := by
  rw [show (Finset.univ.filter fun u : Fin (k + 2) ↦ u.1 < 2) = {⟨0, by omega⟩, ⟨1, by omega⟩} by
      ext u; simp only [mem_filter, mem_univ, true_and, mem_insert, mem_singleton, Fin.ext_iff]
      omega, card_pair (by intro h; have := congrArg Fin.val h; simp at this)]
private lemma completeIndex_twoTier {k : ℕ} (R : Fin (k + 2) → Fin (k + 2) → Prop)
    (p : Fin (k + 2) → Prop) [DecidablePred p] (hR : ∀ u v, R u v ↔ p u ∨ ¬ p v)
    {a : ℕ} (ha : (Finset.univ.filter p).card = a) :
    completeIndex R = a * 2 ^ (k + 2) + (k + 2 - a) * 2 ^ (k + 2 - a) := by
  classical
  have hb : (Finset.univ.filter fun u ↦ ¬ p u).card = k + 2 - a := by
    have h := card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (k + 2)))) p
    rw [ha, card_univ, Fintype.card_fin] at h; omega
  rw [completeIndex_def, ← sum_filter_add_sum_filter_not Finset.univ p,
    sum_congr rfl fun u hu ↦ show score R u = 2 ^ (k + 2) by rw [score_def,
      show downSet R u = Finset.univ by ext v; simp [hR, (mem_filter.mp hu).2],
      card_univ, Fintype.card_fin],
    sum_congr rfl fun u hu ↦ show score R u = 2 ^ (k + 2 - a) by rw [score_def,
      show downSet R u = Finset.univ.filter fun v ↦ ¬ p v by
        ext v; simp [hR, (mem_filter.mp hu).2], hb],
    sum_const, sum_const, smul_eq_mul, smul_eq_mul, ha, hb]
/-- The index of `ex7Comp₀ k` is `2 * 2 ^ (k + 2) + k * 2 ^ k`. -/
theorem completeIndex_ex7Comp₀ (k : ℕ) :
    completeIndex (ex7Comp₀ k) = 2 * 2 ^ (k + 2) + k * 2 ^ k := by
  simpa using completeIndex_twoTier (ex7Comp₀ k) (·.1 < 2)
    (fun _ _ ↦ ex7Comp₀_iff.trans (or_congr_right Nat.not_lt.symm)) (card_filter_lt_two k)
/-- The index of `ex7Comp₁ k` is `2 ^ (k + 2) + (k + 1) * 2 ^ (k + 1)`. -/
theorem completeIndex_ex7Comp₁ (k : ℕ) :
    completeIndex (ex7Comp₁ k) = 2 ^ (k + 2) + (k + 1) * 2 ^ (k + 1) :=
  (completeIndex_twoTier (ex7Comp₁ k) (·.1 = 1) (fun _ _ ↦ ex7Comp₁_iff)
    (by rw [show (Finset.univ.filter fun u : Fin (k + 2) ↦ u.1 = 1) = {⟨1, by omega⟩} by
      ext u; simp [Fin.ext_iff], card_singleton])).trans (by rw [one_mul]; rfl)
/-- When `k = 2`, `completeIndex (ex7Comp₀ 2) = 40`. -/
theorem completeIndex_ex7Comp₀_two : completeIndex (ex7Comp₀ 2) = 40 := by
  rw [completeIndex_ex7Comp₀]; norm_num
/-- When `k = 2`, `completeIndex (ex7Comp₁ 2) = 40`. -/
theorem completeIndex_ex7Comp₁_two : completeIndex (ex7Comp₁ 2) = 40 := by
  rw [completeIndex_ex7Comp₁]; norm_num
/-- For `k = 2`, `bcaSet (ex7R 2) = {ex7Comp₀ 2, ex7Comp₁ 2}`. -/
theorem bcaSet_ex7R_two : bcaSet (ex7R 2) = {ex7Comp₀ 2, ex7Comp₁ 2} := by
  ext Q; rw [mem_bcaSet_iff, isBestCompleteApprox_iff_forall_isMaximalCompletion_completeIndex_le
    (ex7R_isPartialOrder 2).toIsPreorder, ex7_isMaximalCompletion_iff (le_refl 2)]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨And.left, fun hQ ↦ ⟨hQ, fun Q' hQ' ↦ ?_⟩⟩
  rcases (ex7_isMaximalCompletion_iff (le_refl 2)).mp hQ' with rfl | rfl <;>
    rcases hQ with rfl | rfl <;> simp [completeIndex_ex7Comp₀_two, completeIndex_ex7Comp₁_two]
/-- For `3 ≤ k`, `bcaSet (ex7R k) = {ex7Comp₁ k}`. -/
theorem bcaSet_ex7R_of_three_le {k : ℕ} (hk : 3 ≤ k) : bcaSet (ex7R k) = {ex7Comp₁ k} := by
  have hlt : completeIndex (ex7Comp₀ k) < completeIndex (ex7Comp₁ k) := by
    rw [completeIndex_ex7Comp₀, completeIndex_ex7Comp₁]; simp only [pow_succ]
    have h := Nat.mul_lt_mul_of_pos_right (by omega : 8 + k < 6 + 2 * k) (Nat.two_pow_pos k)
    rw [show 2 * (2 ^ k * 2 * 2) + k * 2 ^ k = (8 + k) * 2 ^ k by ring,
      show 2 ^ k * 2 * 2 + (k + 1) * (2 ^ k * 2) = (6 + 2 * k) * 2 ^ k by ring]; exact h
  ext Q; rw [mem_bcaSet_iff, isBestCompleteApprox_iff_forall_isMaximalCompletion_completeIndex_le
    (ex7R_isPartialOrder k).toIsPreorder, ex7_isMaximalCompletion_iff (by omega),
    Set.mem_singleton_iff]
  refine ⟨fun ⟨hQ, hm⟩ ↦ hQ.elim (fun h0 ↦ absurd (hm (ex7Comp₁ k)
    ((ex7_isMaximalCompletion_iff (by omega)).mpr (Or.inr rfl))) (by rw [h0]; omega)) id, ?_⟩
  rintro rfl; refine ⟨Or.inr rfl, fun Q' hQ' ↦ ?_⟩
  rcases (ex7_isMaximalCompletion_iff (by omega)).mp hQ' with rfl | rfl; exacts [hlt.le, le_rfl]
private lemma ex7R_layerSet_zero (k : ℕ) :
    layerSet (ex7R k) 0 = Finset.univ.filter fun u : Fin (k + 2) ↦ u.1 < 2 := by
  ext u; rw [mem_layerSet_iff, layerRemaining_zero]
  simp only [mem_filter, mem_univ, true_and, ex7R_strictPart_iff]
  exact ⟨fun hu ↦ by_contra fun _ ↦ hu ⟨1, by omega⟩ trivial ⟨rfl, by omega⟩, fun _ _ _ ↦ by omega⟩
/-- For `k = 2`, `ex7R 2` satisfies weak Condition `(*)`. -/
theorem ex7R_weakConditionStar_two : SatisfiesWeakConditionStar (ex7R 2) := by
  rw [satisfiesWeakConditionStar_iff]
  have hl0 : layerSet (ex7R 2) 0 = {0, 1} := by rw [ex7R_layerSet_zero]; ext u; fin_cases u <;> simp
  intro j _ S hS _; by_cases h1 : (1 : Fin 4) ∈ S
  · obtain rfl : j = 0 := by_contra fun hj ↦ disjoint_left.mp
      (layerSet_disjoint_layerRemaining_succ (ex7R 2) 0) (hl0 ▸ by simp)
      (layerRemaining_antitone (Nat.pos_of_ne_zero hj)
        (layerSet_subset_layerRemaining _ _ (hS.1 h1)))
    obtain rfl : S = {1} := eq_singleton_iff_unique_mem.mpr ⟨h1, fun x hx ↦ by
      have h0 : (0 : Fin 4) ∉ S := fun _ ↦ hS.2 (hl0 ▸ fun y hy ↦ by fin_cases y <;> simp_all)
      have := hl0 ▸ hS.1 hx; fin_cases x <;> simp_all⟩
    have ht : conditionStarTarget (ex7R 2) 0 {1} = {2, 3} := by
      ext y; rw [mem_conditionStarTarget_iff, hl0]; fin_cases y <;> simp
    rw [preorderIndex_invImage_eq_card fun y₁ hy₁ y₂ hy₂ ↦ by
      rw [ht] at hy₁ hy₂; fin_cases y₁ <;> fin_cases y₂ <;> simp_all [ex7R_iff], ht]; decide
  · have : IsEmpty {y : Fin 4 // y ∈ conditionStarTarget (ex7R 2) j S} := ⟨fun ⟨_, hy⟩ ↦ by
      obtain ⟨u, hu, h⟩ := (mem_conditionStarTarget_iff.mp hy).1
      exact h1 ((Fin.ext (ex7R_strictPart_iff.mp h).1 : u = 1) ▸ hu)⟩
    rw [preorderIndex_empty]; exact Nat.zero_le _
/-- For all `2 ≤ k`, `ex7R k` fails strict Condition `(*)`. -/
theorem ex7R_not_conditionStar {k : ℕ} (hk : 2 ≤ k) : ¬ SatisfiesConditionStar (ex7R k) := by
  rw [satisfiesConditionStar_iff]; intro hstar
  have hl0 := ex7R_layerSet_zero k
  have ht : conditionStarTarget (ex7R k) 0 {⟨1, by omega⟩} =
      Finset.univ.filter fun y : Fin (k + 2) ↦ 2 ≤ y.1 := by
    ext y; rw [mem_conditionStarTarget_iff, hl0]
    simp only [mem_singleton, ex7R_strictPart_iff, mem_filter, mem_univ, true_and]
    exact ⟨by rintro ⟨⟨_, rfl, _, hy⟩, _⟩; exact hy,
      fun hy ↦ ⟨⟨⟨1, by omega⟩, rfl, rfl, hy⟩, fun _ _ hx hst ↦ hx (Fin.ext hst.1)⟩⟩
  have hc2 : (Finset.univ.filter fun u : Fin (k + 2) ↦ 2 ≤ u.1).card = k := by
    have h1 := card_filter_add_card_filter_not
      (s := (Finset.univ : Finset (Fin (k + 2)))) (·.1 < 2)
    simp only [card_filter_lt_two, card_univ, Fintype.card_fin, Nat.not_lt] at h1; omega
  have hlt := hstar 0 ((layerSet_nonempty_iff (ex7R_isPartialOrder k).toIsPreorder).mp
    ⟨⟨0, by omega⟩, by simp [hl0]⟩) {⟨1, by omega⟩}
    (by rw [hl0, ssubset_iff_of_subset (by simp)]; exact ⟨⟨0, by omega⟩, by simp, by simp⟩)
    (singleton_nonempty _)
  rw [preorderIndex_invImage_eq_card fun y₁ hy₁ _ _ ↦ by
      rw [ht, mem_filter] at hy₁; simp only [ex7R_iff, mem_univ, true_and] at hy₁ ⊢
      exact ⟨by rintro (rfl | ⟨_, _⟩); exacts [rfl, by omega], Or.inl⟩,
    ht, hc2, card_singleton] at hlt
  have := Nat.mul_le_mul_right (2 ^ k) hk; rw [Nat.add_comm, pow_succ'] at hlt; omega

/-- Remark after Example 7: on `{x, a}`, the `ex7Comp₁ k`-maximum elements form a proper subset
of the `ex7R k`-maximal elements (for every `k`). -/
theorem ex7_maximumElements_ssubset_maximalElements (k : ℕ) :
    maximumElements ({0, 1} : Finset (Fin (k + 2))) (ex7Comp₁ k) ⊂
      maximalElements ({0, 1} : Finset (Fin (k + 2))) (ex7R k) := by
  have h0 : ((0 : Fin (k + 2)) : ℕ) = 0 := Fin.val_zero _
  have h1 : ((1 : Fin (k + 2)) : ℕ) = 1 := Fin.val_one _
  have hmax1 : maximumElements ({0, 1} : Finset (Fin (k + 2))) (ex7Comp₁ k) = {1} := by
    ext u; rw [mem_maximumElements_iff, mem_singleton]; simp only [mem_insert, mem_singleton,
      ex7Comp₁_iff]
    exact ⟨by rintro ⟨rfl | rfl, hu⟩; exacts [(by have := hu 1 (Or.inr rfl); omega), rfl],
      by rintro rfl; exact ⟨Or.inr rfl, fun _ _ ↦ Or.inl h1⟩⟩
  have hmaxR : maximalElements ({0, 1} : Finset (Fin (k + 2))) (ex7R k) = {0, 1} := by
    ext u; rw [mem_maximalElements_iff]; simp only [mem_insert, mem_singleton, ex7R_strictPart_iff]
    exact ⟨And.left, fun hu ↦ ⟨hu, fun v _ _ ↦ by rcases hu with rfl | rfl <;> omega⟩⟩
  rw [hmax1, hmaxR, ssubset_iff_of_subset (fun _ hu ↦ mem_insert_of_mem hu)]
  exact ⟨0, mem_insert_self 0 {1}, fun h ↦ by have := congrArg Fin.val (mem_singleton.mp h); omega⟩
/-- Remark after Example 7: for `3 ≤ k`, maximizing any `R' ∈ bcaSet (ex7R k)` on `{x, a}` is
strictly sharper than `maximalElements` relative to `ex7R k`. -/
theorem ex7_bca_maximumElements_ssubset {k : ℕ} (hk : 3 ≤ k)
    {R' : Fin (k + 2) → Fin (k + 2) → Prop} (hR' : R' ∈ bcaSet (ex7R k)) :
    maximumElements ({0, 1} : Finset (Fin (k + 2))) R' ⊂
      maximalElements ({0, 1} : Finset (Fin (k + 2))) (ex7R k) := by
  rw [bcaSet_ex7R_of_three_le hk, Set.mem_singleton_iff] at hR'
  subst hR'; exact ex7_maximumElements_ssubset_maximalElements k
end Example7
section Example8
/-- The partial order $\succsim$ of Example 8 on `Fin 7`
(`0=α, 1=a, 2=b, 3=c, 4=d, 5=x, 6=y`). -/
def ex8R (u v : Fin 7) : Prop :=
  u = v ∨ u = 0 ∨ (u = 1 ∧ 2 ≤ v.1 ∧ v.1 ≤ 4) ∨ (u = 5 ∧ v = 6)
/-- Definitional equality expanding `ex8R`. -/
lemma ex8R_def (u v : Fin 7) :
    ex8R u v = (u = v ∨ u = 0 ∨ (u = 1 ∧ 2 ≤ v.1 ∧ v.1 ≤ 4) ∨ (u = 5 ∧ v = 6)) := (rfl)
/-- Characterization of `ex8R`. -/
@[simp, grind =] lemma ex8R_iff {u v : Fin 7} :
    ex8R u v ↔ u = v ∨ u = 0 ∨ (u = 1 ∧ 2 ≤ v.1 ∧ v.1 ≤ 4) ∨ (u = 5 ∧ v = 6) := Iff.rfl
private lemma ex8R_strictPart_iff {u v : Fin 7} : Order.StrictPart ex8R u v ↔
    (u = 0 ∧ v ≠ 0) ∨ (u = 1 ∧ 2 ≤ v.1 ∧ v.1 ≤ 4) ∨ (u = 5 ∧ v = 6) := by
  rw [Order.strictPart_iff, ex8R_iff, ex8R_iff]; fin_cases u <;> fin_cases v <;> decide
/-- `ex8R` is a partial order on `Fin 7`. -/
theorem ex8R_isPartialOrder : IsPartialOrder (Fin 7) ex8R where
  refl _ := ex8R_iff.mpr (Or.inl rfl)
  trans u v w huv hvw := by fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all [ex8R_iff]
  antisymm u v huv hvu := by fin_cases u <;> fin_cases v <;> simp_all [ex8R_iff]

/-- First displayed maximal completion $\succsim_0$ of `ex8R`: `{α} ≻ {a, x} ≻ {b, c, d, y}`. -/
def ex8Comp₀ (u v : Fin 7) : Prop :=
  (if u = 0 then (0 : ℕ) else if u = 1 ∨ u = 5 then 1 else 2) ≤
    if v = 0 then 0 else if v = 1 ∨ v = 5 then 1 else 2
/-- Definitional equality expanding `ex8Comp₀`. -/
lemma ex8Comp₀_def (u v : Fin 7) : ex8Comp₀ u v = ((if u = 0 then (0 : ℕ) else if u = 1 ∨ u = 5
    then 1 else 2) ≤ if v = 0 then 0 else if v = 1 ∨ v = 5 then 1 else 2) := (rfl)
/-- Characterization of `ex8Comp₀`. -/
@[simp, grind =] lemma ex8Comp₀_iff {u v : Fin 7} : ex8Comp₀ u v ↔ ((if u = 0 then (0 : ℕ) else
    if u = 1 ∨ u = 5 then 1 else 2) ≤ if v = 0 then 0 else if v = 1 ∨ v = 5 then 1 else 2) :=
  Iff.rfl

/-- Second maximal completion $\succsim_1$ of `ex8R`: `{α} ≻ {a} ≻ {b, c, d, x} ≻ {y}`. -/
def ex8Comp₁ (u v : Fin 7) : Prop :=
  (if u = 0 then (0 : ℕ) else if u = 1 then 1 else if u = 6 then 3 else 2) ≤
    if v = 0 then 0 else if v = 1 then 1 else if v = 6 then 3 else 2
/-- Definitional equality expanding `ex8Comp₁`. -/
lemma ex8Comp₁_def (u v : Fin 7) : ex8Comp₁ u v = ((if u = 0 then (0 : ℕ) else if u = 1 then 1
    else if u = 6 then 3 else 2) ≤ if v = 0 then 0 else if v = 1 then 1 else if v = 6 then 3
    else 2) := (rfl)
/-- Characterization of `ex8Comp₁`. -/
@[simp, grind =] lemma ex8Comp₁_iff {u v : Fin 7} : ex8Comp₁ u v ↔ ((if u = 0 then (0 : ℕ) else
    if u = 1 then 1 else if u = 6 then 3 else 2) ≤ if v = 0 then 0 else if v = 1 then 1 else
    if v = 6 then 3 else 2) := Iff.rfl

/-- Third maximal completion $\succsim_2$ of `ex8R`: `{α} ≻ {x} ≻ {a, y} ≻ {b, c, d}`. -/
def ex8Comp₂ (u v : Fin 7) : Prop :=
  (if u = 0 then (0 : ℕ) else if u = 5 then 1 else if u = 1 ∨ u = 6 then 2 else 3) ≤
    if v = 0 then 0 else if v = 5 then 1 else if v = 1 ∨ v = 6 then 2 else 3
/-- Definitional equality expanding `ex8Comp₂`. -/
lemma ex8Comp₂_def (u v : Fin 7) : ex8Comp₂ u v = ((if u = 0 then (0 : ℕ) else if u = 5 then 1
    else if u = 1 ∨ u = 6 then 2 else 3) ≤ if v = 0 then 0 else if v = 5 then 1 else
    if v = 1 ∨ v = 6 then 2 else 3) := (rfl)
/-- Characterization of `ex8Comp₂`. -/
@[simp, grind =] lemma ex8Comp₂_iff {u v : Fin 7} : ex8Comp₂ u v ↔ ((if u = 0 then (0 : ℕ) else
    if u = 5 then 1 else if u = 1 ∨ u = 6 then 2 else 3) ≤ if v = 0 then 0 else if v = 5 then 1
    else if v = 1 ∨ v = 6 then 2 else 3) := Iff.rfl

/-- Family of maximal completions `{α} ≻ {a} ≻ S ∪ {x} ≻ ({b, c, d} \ S) ∪ {y}` of `ex8R`
for nonempty `S ⊆ {2, 3, 4}`. For `S = {2, 3, 4}` this coincides with `ex8Comp₁`. -/
def ex8CompSplit (S : Finset (Fin 7)) (u v : Fin 7) : Prop :=
  (if u = 0 then (0 : ℕ) else if u = 1 then 1 else if u ∈ S ∨ u = 5 then 2 else 3) ≤
    if v = 0 then 0 else if v = 1 then 1 else if v ∈ S ∨ v = 5 then 2 else 3
/-- Definitional equality expanding `ex8CompSplit`. -/
lemma ex8CompSplit_def (S : Finset (Fin 7)) (u v : Fin 7) : ex8CompSplit S u v =
    ((if u = 0 then (0 : ℕ) else if u = 1 then 1 else if u ∈ S ∨ u = 5 then 2 else 3) ≤
      if v = 0 then 0 else if v = 1 then 1 else if v ∈ S ∨ v = 5 then 2 else 3) := (rfl)
/-- Characterization of `ex8CompSplit`. -/
@[simp, grind =] lemma ex8CompSplit_iff {S : Finset (Fin 7)} {u v : Fin 7} : ex8CompSplit S u v ↔
    ((if u = 0 then (0 : ℕ) else if u = 1 then 1 else if u ∈ S ∨ u = 5 then 2 else 3) ≤
      if v = 0 then 0 else if v = 1 then 1 else if v ∈ S ∨ v = 5 then 2 else 3) := Iff.rfl
/-- `ex8CompSplit {2, 3, 4}` equals `ex8Comp₁`. -/
lemma ex8CompSplit_eq_ex8Comp₁ : ex8CompSplit {2, 3, 4} = ex8Comp₁ := by
  funext u v; apply propext; rw [ex8CompSplit_iff, ex8Comp₁_iff]; fin_cases u <;> fin_cases v <;>
    decide
private lemma ex8_tier_isCompletion (R' : Fin 7 → Fin 7 → Prop) (r : Fin 7 → ℕ)
    (hR' : ∀ u v, R' u v ↔ r u ≤ r v) (h0 : ∀ v : Fin 7, v ≠ 0 → r 0 < r v)
    (h1 : r 1 < r 2 ∧ r 1 < r 3 ∧ r 1 < r 4) (h56 : r 5 < r 6) : IsCompletion ex8R R' := by
  refine isCompletion_iff.mpr ⟨⟨fun u v ↦ (le_total (r u) (r v)).imp (hR' u v).mpr (hR' v u).mpr,
    fun u v w a b ↦ (hR' u w).mpr (((hR' u v).mp a).trans ((hR' v w).mp b))⟩, fun u v huv ↦ ?_,
    fun u v hst ↦ ?_⟩
  · rw [ex8R_iff] at huv; rw [hR']; rcases huv with rfl | rfl | ⟨rfl, _, _⟩ | ⟨rfl, rfl⟩
    exacts [le_rfl, if hv : v = 0 then hv ▸ le_rfl else (h0 v hv).le,
      by fin_cases v <;> simp_all <;> omega, h56.le]
  · rw [ex8R_strictPart_iff] at hst; rw [Order.strictPart_iff, hR', hR']
    rcases hst with ⟨rfl, hv⟩ | ⟨rfl, _, _⟩ | ⟨rfl, rfl⟩
    exacts [⟨(h0 v hv).le, Nat.not_le.mpr (h0 v hv)⟩,
      by fin_cases v <;> simp_all <;> omega, ⟨h56.le, Nat.not_le.mpr h56⟩]
/-- `ex8Comp₀` is a maximal completion of `ex8R`. -/
theorem ex8Comp₀_isMaximalCompletion : IsMaximalCompletion ex8R ex8Comp₀ := by
  refine isMaximalCompletion_iff.mpr ⟨ex8_tier_isCompletion ex8Comp₀ _ (fun _ _ ↦ ex8Comp₀_iff)
    (fun v hv ↦ by fin_cases v <;> simp_all) (by decide) (by decide),
    fun R'' hR'' hle u v huv'' ↦ by_contra fun hnot ↦ ?_⟩
  have hsp := hR''.strictPart_le; fin_cases v <;> fin_cases u <;> simp only [ex8Comp₀_iff] at hnot
  all_goals first | exact hnot (by decide) |
    exact (hsp _ _ (ex8R_strictPart_iff.mpr (by decide))).2 huv'' |
    exact (hR''.isPreferenceRel.strictPart_of_rel_of_strictPart (hle 1 5 (by simp))
      (hsp 5 6 (ex8R_strictPart_iff.mpr (by decide)))).2 huv'' |
    exact (hR''.isPreferenceRel.strictPart_of_rel_of_strictPart (hle 5 1 (by simp))
      (hsp 1 _ (ex8R_strictPart_iff.mpr (by decide)))).2 huv''
/-- `ex8Comp₂` is a maximal completion of `ex8R`. -/
theorem ex8Comp₂_isMaximalCompletion : IsMaximalCompletion ex8R ex8Comp₂ := by
  refine isMaximalCompletion_iff.mpr ⟨ex8_tier_isCompletion ex8Comp₂ _ (fun _ _ ↦ ex8Comp₂_iff)
    (fun v hv ↦ by fin_cases v <;> simp_all) (by decide) (by decide),
    fun R'' hR'' hle u v huv'' ↦ by_contra fun hnot ↦ ?_⟩
  have hsp := hR''.strictPart_le; have h61 : R'' 6 1 := hle 6 1 (by simp)
  have h51 := hR''.isPreferenceRel.strictPart_of_strictPart_of_rel
    (hsp 5 6 (ex8R_strictPart_iff.mpr (by decide))) h61
  fin_cases v <;> fin_cases u <;> simp only [ex8Comp₂_iff] at hnot
  all_goals first | exact hnot (by decide) |
    exact (hsp _ _ (ex8R_strictPart_iff.mpr (by decide))).2 huv'' | exact h51.2 huv'' |
    exact (hR''.isPreferenceRel.strictPart_of_strictPart_of_rel h51
      (hsp 1 _ (ex8R_strictPart_iff.mpr (by decide))).1).2 huv'' |
    exact (hR''.isPreferenceRel.strictPart_of_rel_of_strictPart h61
      (hsp 1 _ (ex8R_strictPart_iff.mpr (by decide)))).2 huv''
/-- Every `ex8CompSplit S` (`S ⊆ {2, 3, 4}`, `S.Nonempty`) is a maximal completion of `ex8R`. -/
theorem ex8CompSplit_isMaximalCompletion {S : Finset (Fin 7)} (hS : S ⊆ {2, 3, 4})
    (hSne : S.Nonempty) : IsMaximalCompletion ex8R (ex8CompSplit S) := by
  have h6S : (6 : Fin 7) ∉ S := fun h ↦ by have := hS h; simp at this
  refine isMaximalCompletion_iff.mpr ⟨ex8_tier_isCompletion (ex8CompSplit S) _
    (fun _ _ ↦ ex8CompSplit_iff) (fun v hv ↦ by fin_cases v <;> split_ifs <;> simp_all)
    ⟨by split_ifs <;> omega, by split_ifs <;> omega, by split_ifs <;> omega⟩ (by simp [h6S]),
    fun R'' hR'' hle u v huv'' ↦ by_contra fun hnot ↦ ?_⟩
  rw [ex8CompSplit_iff] at hnot; obtain ⟨s₀, hs₀⟩ := hSne
  have hs₀m : 2 ≤ s₀.1 ∧ s₀.1 ≤ 4 := by have := hS hs₀; fin_cases s₀ <;> simp_all
  have h56 := hR''.strictPart_le 5 6 (ex8R_strictPart_iff.mpr (by decide))
  have h15 := hR''.isPreferenceRel.strictPart_of_strictPart_of_rel
    (hR''.strictPart_le 1 s₀ (ex8R_strictPart_iff.mpr (Or.inr (Or.inl ⟨rfl, hs₀m⟩))))
    (hle s₀ 5 (by simp [show s₀ ≠ 0 by rintro rfl; omega,
      show s₀ ≠ 1 by rintro rfl; omega, hs₀]))
  have hu0 : u ≠ 0 := fun h ↦ hnot (by simp [h])
  by_cases hv0 : v = 0
  · subst v; exact (hR''.strictPart_le 0 u (ex8R_strictPart_iff.mpr (Or.inl ⟨rfl, hu0⟩))).2 huv''
  · by_cases hv1 : v = 1
    · subst v; have hu1 : u ≠ 1 := fun h ↦ hnot (by simp [h])
      fin_cases u <;> first | contradiction | exact h15.2 huv'' |
        exact (hR''.isPreferenceRel.strictPart_trans h15 h56).2 huv'' |
        exact (hR''.strictPart_le 1 _ (ex8R_strictPart_iff.mpr (by decide))).2 huv''
    · have hv2 : v ∈ S ∨ v = 5 := by_contra fun hn ↦
        hnot (by simp only [hv0, hv1, hn, ↓reduceIte]; split_ifs <;> omega)
      have hu1 : u ≠ 1 := fun h ↦ hnot (by simp [h, hv0, hv1, hv2])
      have hu2 : ¬ (u ∈ S ∨ u = 5) := fun h ↦ hnot (by simp [hu0, hu1, h, hv0, hv1, hv2])
      exact h56.2 (hR''.isPreferenceRel.trans (hle 6 u (by simp [h6S, hu0, hu1, hu2]))
        (hR''.isPreferenceRel.trans huv'' (hle v 5 (by simp [hv0, hv1, hv2]))))
/-- `ex8Comp₁` is a maximal completion of `ex8R`. -/
theorem ex8Comp₁_isMaximalCompletion : IsMaximalCompletion ex8R ex8Comp₁ :=
  ex8CompSplit_eq_ex8Comp₁ ▸ ex8CompSplit_isMaximalCompletion (Subset.refl _) ⟨2, by simp⟩
/-- **Erratum counterexample** (`main.tex:1588–1590`): `ex8R` has strictly more than the three
maximal completions `ex8Comp₀`, `ex8Comp₁`, `ex8Comp₂` (e.g., `ex8CompSplit {2}`). -/
theorem ex8_not_only_three_maximalCompletions : ¬ (∀ Q : Fin 7 → Fin 7 → Prop,
    IsMaximalCompletion ex8R Q → Q = ex8Comp₀ ∨ Q = ex8Comp₁ ∨ Q = ex8Comp₂) := by
  intro hall; rcases hall _ (ex8CompSplit_isMaximalCompletion (S := {2}) (by simp) ⟨2, by simp⟩)
    with h | h | h <;> [have := congrFun (congrFun h 2) 5;
      have := congrFun (congrFun h 6) 3; have := congrFun (congrFun h 2) 6] <;> simp at this
private lemma ex8_eq_of_tier {Q : Fin 7 → Fin 7 → Prop} (hQ : Order.IsPreferenceRel Q)
    (r : Fin 7 → ℕ) (hidx : ∀ u : Fin 7, layerIdx Q u = r u)
    (R' : Fin 7 → Fin 7 → Prop) (hR' : ∀ u v : Fin 7, R' u v ↔ r u ≤ r v) : Q = R' := by
  funext u v; apply propext; rw [rel_iff_layerIdx_le hQ, hidx u, hidx v, hR' u v]
private lemma ex8_false_of_layer3 {Q : Fin 7 → Fin 7 → Prop} (hmax : IsMaximalCompletion ex8R Q)
    (h0 : layerIdx Q 0 = 0) (h1 : layerIdx Q 1 = 1 ∨ layerIdx Q 1 = 2)
    (h5 : layerIdx Q 5 = 1 ∨ layerIdx Q 5 = 2) (hne : layerIdx Q 1 ≠ layerIdx Q 5)
    (h2346 : layerIdx Q 2 = 3 ∧ layerIdx Q 3 = 3 ∧ layerIdx Q 4 = 3 ∧ layerIdx Q 6 = 3) :
    False := by
  have hQ := hmax.isCompletion.isPreferenceRel
  have hle : Q ≤ ex8Comp₀ := fun u v huv ↦ by
    have := (rel_iff_layerIdx_le hQ).mp huv; rw [ex8Comp₀_iff]
    by_cases hu0 : u = 0; · simp [hu0]
    by_cases hv0 : v = 0; · fin_cases u <;> simp_all
    by_cases hu15 : u = 1 ∨ u = 5; · by_cases hv15 : v = 1 ∨ v = 5 <;> simp [hu0, hv0, hu15, hv15]
    have : layerIdx Q u = 3 := by fin_cases u <;> simp_all
    by_cases hv15 : v = 1 ∨ v = 5; · rcases hv15 with rfl | rfl <;> omega
    simp [hu0, hv0, hu15, hv15]
  have hm := (isMaximalCompletion_iff.mp hmax).2
    ex8Comp₀ ex8Comp₀_isMaximalCompletion.isCompletion hle
  have := (rel_iff_layerIdx_le hQ).mp (hm 1 5 (ex8Comp₀_iff.mpr (by decide)))
  have := (rel_iff_layerIdx_le hQ).mp (hm 5 1 (ex8Comp₀_iff.mpr (by decide))); omega

/-- **Repaired classification** of all maximal completions of `ex8R` (9 total: `ex8Comp₀`,
`ex8Comp₁`, `ex8Comp₂`, and `ex8CompSplit S` for the 6 nonempty proper subsets `S ⊂ {2, 3, 4}`). -/
theorem ex8_isMaximalCompletion_iff {Q : Fin 7 → Fin 7 → Prop} :
    IsMaximalCompletion ex8R Q ↔
      Q = ex8Comp₀ ∨ Q = ex8Comp₁ ∨ Q = ex8Comp₂ ∨
        ∃ S : Finset (Fin 7), S ⊂ {2, 3, 4} ∧ S.Nonempty ∧ Q = ex8CompSplit S := by
  refine ⟨fun hmax ↦ ?_, by rintro (rfl | rfl | rfl | ⟨S, hS, hSne, rfl⟩); exacts
    [ex8Comp₀_isMaximalCompletion, ex8Comp₁_isMaximalCompletion,
      ex8Comp₂_isMaximalCompletion, ex8CompSplit_isMaximalCompletion hS.1 hSne]⟩
  have hQ := hmax.isCompletion.isPreferenceRel
  have hsp (u v : Fin 7) (h : (u = 0 ∧ v ≠ 0) ∨ (u = 1 ∧ 2 ≤ v.1 ∧ v.1 ≤ 4) ∨
      (u = 5 ∧ v = 6) := by decide) := (strictPart_iff_layerIdx_lt hQ).mp
    (hmax.isCompletion.strictPart_le u v (ex8R_strictPart_iff.mpr h))
  have hlt (u : Fin 7) := layerIdx_lt_numLayers hQ.isPreorder u
  have := hsp 1 2; have := hsp 1 3; have := hsp 1 4; have := hsp 5 6
  have := hsp 0 1; have := hsp 0 5; have := hlt 2; have := hlt 3; have := hlt 4; have := hlt 6
  have hstep (r : ℕ) (hrn : r + 1 < numLayers Q) :
      r = layerIdx Q 0 ∨ r = layerIdx Q 1 ∨ r = layerIdx Q 5 := by
    obtain ⟨u, hu, _, _, huv⟩ := exists_strictPart_layerSet_of_isMaximalCompletion hmax hrn
    rcases ex8R_strictPart_iff.mp huv with ⟨rfl, _⟩ | ⟨rfl, _⟩ | ⟨rfl, _⟩ <;>
      simp [layerIdx_eq_of_mem hu]
  have h0_zero : layerIdx Q 0 = 0 := by rcases hstep 0 (by omega) with h | h | h <;> omega
  have hmin1 : layerIdx Q 1 = 1 ∨ layerIdx Q 5 = 1 :=
    by_contra fun _ ↦ by rcases hstep 1 (by omega) with h | h | h <;> omega
  have hmax2 : layerIdx Q 1 ≤ 2 ∧ layerIdx Q 5 ≤ 2 :=
    by_contra fun _ ↦ by rcases hstep 2 (by omega) with h | h | h <;> omega
  have hnum_le : numLayers Q ≤ max (layerIdx Q 1) (layerIdx Q 5) + 2 := by_contra fun _ ↦ by
    rcases hstep (max (layerIdx Q 1) (layerIdx Q 5) + 1) (by omega) with h | h | h <;> omega
  rcases (by omega : (layerIdx Q 1 = 1 ∧ layerIdx Q 5 = 1) ∨ (layerIdx Q 1 = 1 ∧ layerIdx Q 5 = 2)
      ∨ (layerIdx Q 1 = 2 ∧ layerIdx Q 5 = 1)) with ⟨h1, h5⟩ | ⟨h1, h5⟩ | ⟨h1, h5⟩
  · left; exact ex8_eq_of_tier hQ _ (fun u ↦ by fin_cases u <;> simp <;> omega) ex8Comp₀
      fun _ _ ↦ ex8Comp₀_iff
  · let S : Finset (Fin 7) := ({2, 3, 4} : Finset (Fin 7)).filter fun w ↦ layerIdx Q w = 2
    have hS_sub : S ⊆ {2, 3, 4} := filter_subset _ _; have h6_eq : layerIdx Q 6 = 3 := by omega
    by_cases hSne : S.Nonempty
    · have hSmem (w : Fin 7) (hw : w ∈ ({2, 3, 4} : Finset (Fin 7))) :
          w ∈ S ↔ layerIdx Q w = 2 := by simp [S, hw]
      have h6S : (6 : Fin 7) ∉ S := fun h ↦ by have := hS_sub h; simp at this
      have hQ_eq : Q = ex8CompSplit S := ex8_eq_of_tier hQ _ (fun u ↦ by
          fin_cases u <;> simp only [Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
            or_false, or_true, eq_false h6S, hSmem 2 (by decide),
            hSmem 3 (by decide), hSmem 4 (by decide)] <;> (try split_ifs) <;> omega)
        (ex8CompSplit S) fun _ _ ↦ ex8CompSplit_iff
      by_cases hfull : S = {2, 3, 4}
      · right; left; rw [hQ_eq, hfull, ex8CompSplit_eq_ex8Comp₁]
      · exact Or.inr (Or.inr (Or.inr
          ⟨S, Finset.ssubset_iff_subset_ne.mpr ⟨hS_sub, hfull⟩, hSne, hQ_eq⟩))
    · have : ∀ w ∈ ({2, 3, 4} : Finset (Fin 7)), layerIdx Q w ≠ 2 := fun w hm hw ↦
        hSne ⟨w, mem_filter.mpr ⟨hm, hw⟩⟩
      exact False.elim (ex8_false_of_layer3 hmax h0_zero (Or.inl h1) (Or.inr h5) (by omega)
        ⟨by have := this 2 (by decide); omega, by have := this 3 (by decide); omega,
          by have := this 4 (by decide); omega, h6_eq⟩)
  · by_cases h6 : layerIdx Q 6 = 2
    · right; right; left; exact ex8_eq_of_tier hQ _
        (fun u ↦ by fin_cases u <;> simp <;> omega) ex8Comp₂ fun _ _ ↦ ex8Comp₂_iff
    · exact False.elim (ex8_false_of_layer3 hmax h0_zero (Or.inr h1) (Or.inl h5) (by omega)
        ⟨by omega, by omega, by omega, by omega⟩)
private lemma completeIndex_fin7 (R : Fin 7 → Fin 7 → Prop) (r : Fin 7 → ℕ)
    (hR : ∀ u v, R u v ↔ r u ≤ r v) : completeIndex R =
      ∑ u : Fin 7, 2 ^ (Finset.univ.filter fun v : Fin 7 ↦ r u ≤ r v).card := by
  classical
  rw [completeIndex_def]; refine sum_congr rfl fun u _ ↦ ?_
  rw [score_def]; congr 2; ext v; simp [hR]
/-- `completeIndex ex8Comp₀ = 320` (`2^7 + 192`). -/
theorem completeIndex_ex8Comp₀ : completeIndex ex8Comp₀ = 320 := by
  rw [completeIndex_fin7 ex8Comp₀ _ fun _ _ ↦ ex8Comp₀_iff]; decide
/-- `completeIndex ex8Comp₁ = 322` (`2^7 + 194`). -/
theorem completeIndex_ex8Comp₁ : completeIndex ex8Comp₁ = 322 := by
  rw [completeIndex_fin7 ex8Comp₁ _ fun _ _ ↦ ex8Comp₁_iff]; decide
/-- `completeIndex ex8Comp₂ = 280` (`2^7 + 152`). -/
theorem completeIndex_ex8Comp₂ : completeIndex ex8Comp₂ = 280 := by
  rw [completeIndex_fin7 ex8Comp₂ _ fun _ _ ↦ ex8Comp₂_iff]; decide
/-- Every proper split `ex8CompSplit S` (`∅ ≠ S ⊂ {2, 3, 4}`) has `completeIndex < 322`. -/
theorem completeIndex_ex8CompSplit_lt {S : Finset (Fin 7)} (hS : S ⊂ {2, 3, 4})
    (hSne : S.Nonempty) : completeIndex (ex8CompSplit S) < 322 := by
  have hmem := (by decide : ({2, 3, 4} : Finset (Fin 7)).powerset =
    {∅, {2}, {3}, {4}, {2, 3}, {2, 4}, {3, 4}, {2, 3, 4}}) ▸ mem_powerset.mpr hS.1
  simp only [mem_insert, mem_singleton] at hmem
  rcases hmem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hSne.ne_empty
  all_goals first | exact absurd Subset.rfl hS.2 |
    (rw [completeIndex_fin7 (ex8CompSplit _) _ fun _ _ ↦ ex8CompSplit_iff]; decide)
/-- `bcaSet ex8R = {ex8Comp₁}` still holds despite the six extra maximal completions. -/
theorem bcaSet_ex8R : bcaSet ex8R = {ex8Comp₁} := by
  ext Q; rw [mem_bcaSet_iff, isBestCompleteApprox_iff_forall_isMaximalCompletion_completeIndex_le
    ex8R_isPartialOrder.toIsPreorder, ex8_isMaximalCompletion_iff, Set.mem_singleton_iff]
  refine ⟨fun ⟨hQ, hm⟩ ↦ ?_, ?_⟩
  · have h1 := hm ex8Comp₁ ex8Comp₁_isMaximalCompletion
    rcases hQ with rfl | rfl | rfl | ⟨S, hS, hSne, rfl⟩
    exacts [by rw [completeIndex_ex8Comp₀, completeIndex_ex8Comp₁] at h1; omega, rfl,
      by rw [completeIndex_ex8Comp₂, completeIndex_ex8Comp₁] at h1; omega,
      by have := completeIndex_ex8CompSplit_lt hS hSne; rw [completeIndex_ex8Comp₁] at h1; omega]
  · rintro rfl; refine ⟨Or.inr (Or.inl rfl), fun Q' hQ' ↦ ?_⟩
    rcases ex8_isMaximalCompletion_iff.mp hQ' with rfl | rfl | rfl | ⟨S, hS, hSne, rfl⟩
    exacts [by rw [completeIndex_ex8Comp₀, completeIndex_ex8Comp₁]; omega, le_rfl,
      by rw [completeIndex_ex8Comp₂, completeIndex_ex8Comp₁]; omega,
      (completeIndex_ex8CompSplit_lt hS hSne).le.trans (by rw [completeIndex_ex8Comp₁])]
/-- `ex8R` fails Condition `(*)` (witnessed at layer `1` by `S = {1}`, `Y = {2, 3, 4}`). -/
theorem ex8R_not_conditionStar : ¬ SatisfiesConditionStar ex8R := by
  rw [satisfiesConditionStar_iff]; intro hstar
  have hl0 : layerSet ex8R 0 = {0} := by
    ext u; rw [mem_layerSet_iff, layerRemaining_zero]
    simp only [mem_univ, true_and, mem_singleton, ex8R_strictPart_iff]; fin_cases u <;> decide
  have hr1 : layerRemaining ex8R 1 = Finset.univ.erase 0 := by
    ext u; rw [mem_layerRemaining_succ_iff, ← layerSet_def, hl0, layerRemaining_zero]
    simp [mem_erase]
  have hl1 : layerSet ex8R 1 = {1, 5} := by
    ext u; rw [mem_layerSet_iff, hr1, mem_erase]
    simp only [mem_univ, and_true, mem_insert, mem_singleton, ex8R_strictPart_iff]
    fin_cases u <;> decide
  have htarget : conditionStarTarget ex8R 1 {1} = {2, 3, 4} := by
    ext y; rw [mem_conditionStarTarget_iff, hl1]; fin_cases y <;> simp
  have hlt := hstar 1 ((layerSet_nonempty_iff ex8R_isPartialOrder.toIsPreorder).mp
    ⟨1, by rw [hl1]; simp⟩) {1}
    (by rw [hl1, ssubset_iff_of_subset (by simp)]; exact ⟨5, by simp, by decide⟩)
    (singleton_nonempty 1)
  rw [preorderIndex_invImage_eq_card fun y₁ hy₁ y₂ hy₂ ↦ by
      rw [htarget] at hy₁ hy₂; fin_cases y₁ <;> fin_cases y₂ <;> simp_all [ex8R_iff],
    htarget] at hlt
  norm_num at hlt
end Example8

end Papers.arxiv_2311_06641
