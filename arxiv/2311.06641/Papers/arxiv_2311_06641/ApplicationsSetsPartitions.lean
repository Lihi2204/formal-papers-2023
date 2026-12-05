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
public import Mathlib.Order.ModularLattice
public import Mathlib.Order.Partition.Finpartition

import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases

/-!
# Applications: Containment Order and Partition Refinement Order

This module formalizes Sections 5.2 and 5.3 (Proposition 6, Lemma 7, the $d_{\mathrm{KSB}}$
remark, and Proposition 8) and the partition-lattice non-modularity remark (`main.tex` lines
1709–1981, 2089–2096) from Nishimura and Ok (`arXiv:2311.06641v1`), using standard Lean axioms.
-/

public section

namespace Papers.arxiv_2311_06641

open Finset

private lemma preorderIndex_lt_two_pow_of_card_lt {X : Type*} [Fintype X] {R : X → X → Prop}
    (hR : IsPreorder X R) {i : ℕ} {𝒯 : Finset X} (f : X → Finset X)
    (hf_map : ∀ S ∈ conditionStarTarget R i 𝒯, f S ⊆ 𝒯)
    (hf_inj : Set.InjOn f (conditionStarTarget R i 𝒯))
    (hf_miss : ∃ T₀ ∈ 𝒯, ∀ S ∈ conditionStarTarget R i 𝒯, f S ≠ {T₀}) :
    preorderIndex (InvImage R
        (Subtype.val : {y : X // y ∈ conditionStarTarget R i 𝒯} → X)) <
      2 ^ (𝒯.card + (conditionStarTarget R i 𝒯).card) := by
  classical
  let Y := conditionStarTarget R i 𝒯
  obtain ⟨T₀, hT₀, hmiss⟩ := hf_miss
  have hY_le := Finset.card_le_card_of_injOn f (fun S hS ↦
    Finset.mem_erase.mpr ⟨hmiss S hS, Finset.mem_powerset.mpr (hf_map S hS)⟩) hf_inj
  rw [Finset.card_erase_of_mem (Finset.mem_powerset.mpr (Finset.singleton_subset_iff.mpr hT₀)),
    Finset.card_powerset] at hY_le
  have hY_lt : (conditionStarTarget R i 𝒯).card < 2 ^ 𝒯.card := by
    have := @Nat.one_le_two_pow 𝒯.card; omega
  have hbound := (preorderIndex_bounds
    (isPreorder_invImage (Subtype.val : {y : X // y ∈ Y} → X) hR)).2
  rw [Fintype.card_coe] at hbound
  exact hbound.trans_lt
    ((Nat.mul_lt_mul_of_pos_right hY_lt (Nat.two_pow_pos Y.card)).trans_eq (by rw [pow_add]))

section ContainmentOrder

/-- The containment order $\supseteq$ on $2^Z$: `containmentRel A B` iff $B \subseteq A$. -/
def containmentRel {Z : Type*} (A B : Finset Z) : Prop := B ⊆ A
/-- Definitional equality expanding `containmentRel`. -/
lemma containmentRel_def {Z : Type*} (A B : Finset Z) : containmentRel A B = (B ⊆ A) := (rfl)
/-- Characterization of `containmentRel`. -/
@[simp, grind =] lemma containmentRel_iff {Z : Type*} {A B : Finset Z} :
    containmentRel A B ↔ B ⊆ A := Iff.rfl

/-- The cardinality ordering $\ge_{\mathrm{card}}$ on $2^Z$: `cardOrder A B` iff $|B| \le |A|$. -/
def cardOrder {Z : Type*} (A B : Finset Z) : Prop := B.card ≤ A.card
/-- Definitional equality expanding `cardOrder`. -/
lemma cardOrder_def {Z : Type*} (A B : Finset Z) : cardOrder A B = (B.card ≤ A.card) := (rfl)
/-- Characterization of `cardOrder`. -/
@[simp, grind =] lemma cardOrder_iff {Z : Type*} {A B : Finset Z} :
    cardOrder A B ↔ B.card ≤ A.card := Iff.rfl

/-- `containmentRel` is a partial order on `Finset Z`. -/
theorem containmentRel_isPartialOrder {Z : Type*} :
    IsPartialOrder (Finset Z) (containmentRel (Z := Z)) where
  refl _ := Subset.rfl; trans _ _ _ h1 h2 := h2.trans h1
  antisymm _ _ h1 h2 := Subset.antisymm h2 h1

/-- `cardOrder` is a complete preference relation on `Finset Z`. -/
theorem cardOrder_isPreferenceRel {Z : Type*} : Order.IsPreferenceRel (cardOrder (Z := Z)) :=
  ⟨fun A B ↦ le_total B.card A.card, fun _ _ _ h1 h2 ↦ h2.trans h1⟩

private lemma containmentRel_strictPart_iff {Z : Type*} {A B : Finset Z} :
    Order.StrictPart (containmentRel (Z := Z)) A B ↔ B ⊂ A := by
  rw [Order.strictPart_iff, containmentRel_iff, containmentRel_iff, Finset.ssubset_def]

private lemma layerRemaining_containmentRel_and_layerSet {Z : Type*} [Fintype Z] (i : ℕ) :
    layerRemaining (containmentRel (Z := Z)) i =
      (Finset.univ.filter fun S : Finset Z ↦ S.card + i ≤ Fintype.card Z) ∧
    layerSet (containmentRel (Z := Z)) i =
      (Finset.univ.filter fun S : Finset Z ↦ S.card + i = Fintype.card Z) := by
  classical
  have step (k : ℕ) (hk : layerRemaining (containmentRel (Z := Z)) k =
      Finset.univ.filter fun S : Finset Z ↦ S.card + k ≤ Fintype.card Z) :
      layerSet (containmentRel (Z := Z)) k =
        Finset.univ.filter fun S : Finset Z ↦ S.card + k = Fintype.card Z := by
    ext S; simp only [mem_layerSet_iff, hk, Finset.mem_filter, Finset.mem_univ, true_and,
      containmentRel_strictPart_iff]
    refine ⟨fun ⟨hle, hmax⟩ ↦ le_antisymm hle (not_lt.mp fun hlt ↦ ?_),
      fun heq ↦ ⟨heq.le, fun T _ hST ↦ by have := Finset.card_lt_card hST; omega⟩⟩
    obtain ⟨x, hx⟩ : ∃ x : Z, x ∉ S := by
      by_contra hall; push Not at hall
      rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ] at hlt; omega
    exact hmax (insert x S) (by rw [Finset.card_insert_of_notMem hx]; omega)
      (Finset.ssubset_insert hx)
  induction i with
  | zero =>
    have h0 : layerRemaining (containmentRel (Z := Z)) 0 = Finset.univ.filter fun S : Finset Z ↦
        S.card + 0 ≤ Fintype.card Z := by ext S; simp [Finset.card_le_univ]
    exact ⟨h0, step 0 h0⟩
  | succ k ih =>
    have hrem : layerRemaining (containmentRel (Z := Z)) (k + 1) = Finset.univ.filter
        fun S : Finset Z ↦ S.card + (k + 1) ≤ Fintype.card Z := by
      ext S; rw [mem_layerRemaining_succ_iff, ← layerSet_def, ih.1, ih.2]; simp; omega
    exact ⟨hrem, step (k + 1) hrem⟩

/-- The $i$-th maximal layer of `containmentRel` consists of subsets of cardinality $|Z| - i$. -/
theorem layerSet_containmentRel {Z : Type*} [Fintype Z] (i : ℕ) :
    layerSet (containmentRel (Z := Z)) i =
      Finset.univ.filter fun S : Finset Z ↦ S.card + i = Fintype.card Z :=
  (layerRemaining_containmentRel_and_layerSet i).2

/-- `numLayers (containmentRel (Z := Z)) = Fintype.card Z + 1`. -/
theorem numLayers_containmentRel {Z : Type*} [Fintype Z] :
    numLayers (containmentRel (Z := Z)) = Fintype.card Z + 1 := by
  have hpre := containmentRel_isPartialOrder (Z := Z).toIsPreorder
  have h1 := (layerSet_nonempty_iff hpre).mp (⟨∅, by rw [layerSet_containmentRel]; simp⟩ :
    (layerSet (containmentRel (Z := Z)) (Fintype.card Z)).Nonempty)
  have h2 : ¬ Fintype.card Z + 1 < numLayers (containmentRel (Z := Z)) := fun h ↦ by
    obtain ⟨S, hS⟩ := (layerSet_nonempty_iff hpre).mpr h
    rw [layerSet_containmentRel, Finset.mem_filter] at hS; omega
  omega

/-- The canonical completion of `containmentRel` on $2^Z$ is `cardOrder`. -/
theorem canonicalCompletion_containmentRel {Z : Type*} [Fintype Z] :
    canonicalCompletion (containmentRel (Z := Z)) = cardOrder := by
  funext A B; apply propext
  have hmem (S : Finset Z) : layerIdx (containmentRel (Z := Z)) S = Fintype.card Z - S.card :=
    layerIdx_eq_of_mem <| (layerSet_containmentRel (Z := Z) (Fintype.card Z - S.card)).symm ▸
      Finset.mem_filter.mpr ⟨Finset.mem_univ S, by have := Finset.card_le_univ S; omega⟩
  rw [canonicalCompletion_iff, hmem A, hmem B, cardOrder_iff]
  have := Finset.card_le_univ A; have := Finset.card_le_univ B; omega

/-- **Lemma 7** (`main.tex:1788–1843`): `containmentRel` on $2^Z$ satisfies Condition $(*)$. -/
theorem containmentRel_satisfiesConditionStar {Z : Type*} [Fintype Z] :
    SatisfiesConditionStar (containmentRel (Z := Z)) := by
  classical
  rw [satisfiesConditionStar_iff]
  intro i hi 𝒯 h𝒯 h𝒯ne
  rw [numLayers_containmentRel] at hi
  by_cases hi0 : i = 0
  · subst hi0; have h0 : (layerSet (containmentRel (Z := Z)) 0).card ≤ 1 := Finset.card_le_one.mpr
      fun A hA B hB ↦ by rw [layerSet_containmentRel, Finset.mem_filter] at hA hB; exact
        (Finset.eq_univ_of_card A (by omega)).trans (Finset.eq_univ_of_card B (by omega)).symm
    have := Finset.card_lt_card h𝒯; have := Finset.card_pos.mpr h𝒯ne; omega
  let m : ℕ := Fintype.card Z - i
  let Y := conditionStarTarget (containmentRel (Z := Z)) i 𝒯
  let f : Finset Z → Finset (Finset Z) := fun S ↦ 𝒯.filter fun T ↦ S ⊂ T
  have havoid : ∀ S ∈ Y, ∀ x : Z, x ∉ S → ∃ T' ∈ f S, x ∉ T' := fun S hSY x hxS ↦ by
    obtain ⟨⟨T, hT, hTS⟩, hnot⟩ := mem_conditionStarTarget_iff.mp hSY
    rw [containmentRel_strictPart_iff] at hTS
    have hTlayer := h𝒯.1 hT; rw [layerSet_containmentRel, Finset.mem_filter] at hTlayer
    have hTcard : T.card = m := by omega
    by_cases hxT : x ∈ T
    · obtain ⟨y, hyT⟩ : ∃ y : Z, y ∉ T := by_contra fun hall ↦ by
        push Not at hall
        rw [Finset.eq_univ_iff_forall.mpr hall, Finset.card_univ] at hTcard; omega
      let T' : Finset Z := insert y (T.erase x)
      have hT'card : T'.card = m := by
        have := Finset.card_lt_card hTS
        rw [Finset.card_insert_of_notMem fun h ↦ hyT (Finset.erase_subset x T h),
          Finset.card_erase_of_mem hxT, hTcard]; omega
      have hST' : S ⊂ T' := Finset.ssubset_iff_subset_ne.mpr
        ⟨fun z hz ↦ Finset.mem_insert_of_mem
          (Finset.mem_erase.mpr ⟨fun heq ↦ hxS (heq ▸ hz), hTS.1 hz⟩), fun heq ↦ by
          have := Finset.card_lt_card hTS; rw [heq, hT'card, hTcard] at this; exact this.ne rfl⟩
      have hT'in : T' ∈ 𝒯 := by_contra fun hn ↦ hnot T'
        (by rw [layerSet_containmentRel, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by omega⟩)
        hn (containmentRel_strictPart_iff.mpr hST')
      exact ⟨T', Finset.mem_filter.mpr ⟨hT'in, hST'⟩, fun hxT' ↦
        (Finset.mem_insert.mp hxT').elim (fun h ↦ hyT (h ▸ hxT)) (Finset.notMem_erase x T)⟩
    · exact ⟨T, Finset.mem_filter.mpr ⟨hT, hTS⟩, hxT⟩
  have hmem_iff : ∀ S ∈ Y, ∀ x : Z, x ∈ S ↔ ∀ T ∈ f S, x ∈ T := fun S hSY x ↦
    ⟨fun hx T hTf ↦ (Finset.mem_filter.mp hTf).2.1 hx, fun hall ↦ by_contra fun hxS ↦
      let ⟨T', hT'f, hxT'⟩ := havoid S hSY x hxS; hxT' (hall T' hT'f)⟩
  obtain ⟨T₀, hT₀⟩ := h𝒯ne
  refine preorderIndex_lt_two_pow_of_card_lt containmentRel_isPartialOrder.toIsPreorder f
    (fun S _ ↦ Finset.filter_subset _ _)
    (fun S₁ hS₁ S₂ hS₂ hfeq ↦ by ext x; rw [hmem_iff S₁ hS₁ x, hmem_iff S₂ hS₂ x, hfeq])
    ⟨T₀, hT₀, fun S hSY heq ↦ ?_⟩
  have hST₀ : S = T₀ := by ext x; rw [hmem_iff S hSY x, heq]; simp
  exact (Finset.mem_filter.mp (heq ▸ Finset.mem_singleton_self T₀)).2.ne hST₀

/-- **Proposition 6** (`main.tex:1740–1747`): `bcaSet (containmentRel (Z := Z)) = {cardOrder}`. -/
theorem bcaSet_containmentRel {Z : Type*} [Fintype Z] :
    bcaSet (containmentRel (Z := Z)) = {cardOrder} := by
  rw [bcaSet_eq_singleton_canonicalCompletion_of_conditionStar
    containmentRel_isPartialOrder.toIsPreorder containmentRel_satisfiesConditionStar,
    canonicalCompletion_containmentRel]

end ContainmentOrder

section ContainmentKSBRemark

/-- First $d_{\mathrm{KSB}}$-minimizer on $2^{\mathrm{Fin}\ 2}$ (`main.tex:1778`). -/
def containmentKSB₁ (A B : Finset (Fin 2)) : Prop :=
  (if (0 : Fin 2) ∈ A then 0 else 2) + (if (1 : Fin 2) ∈ A then 0 else 1) ≤
    (if (0 : Fin 2) ∈ B then 0 else 2) + (if (1 : Fin 2) ∈ B then 0 else 1)
/-- Definitional equality expanding `containmentKSB₁`. -/
lemma containmentKSB₁_def (A B : Finset (Fin 2)) :
    containmentKSB₁ A B =
      ((if (0 : Fin 2) ∈ A then 0 else 2) + (if (1 : Fin 2) ∈ A then 0 else 1) ≤
        (if (0 : Fin 2) ∈ B then 0 else 2) + (if (1 : Fin 2) ∈ B then 0 else 1)) := (rfl)
/-- Characterization of `containmentKSB₁`. -/
@[simp, grind =] lemma containmentKSB₁_iff {A B : Finset (Fin 2)} :
    containmentKSB₁ A B ↔
      (if (0 : Fin 2) ∈ A then 0 else 2) + (if (1 : Fin 2) ∈ A then 0 else 1) ≤
        (if (0 : Fin 2) ∈ B then 0 else 2) + (if (1 : Fin 2) ∈ B then 0 else 1) := Iff.rfl

/-- Second $d_{\mathrm{KSB}}$-minimizer on $2^{\mathrm{Fin}\ 2}$ (`main.tex:1779`). -/
def containmentKSB₂ (A B : Finset (Fin 2)) : Prop :=
  (if (1 : Fin 2) ∈ A then 0 else 2) + (if (0 : Fin 2) ∈ A then 0 else 1) ≤
    (if (1 : Fin 2) ∈ B then 0 else 2) + (if (0 : Fin 2) ∈ B then 0 else 1)
/-- Definitional equality expanding `containmentKSB₂`. -/
lemma containmentKSB₂_def (A B : Finset (Fin 2)) :
    containmentKSB₂ A B =
      ((if (1 : Fin 2) ∈ A then 0 else 2) + (if (0 : Fin 2) ∈ A then 0 else 1) ≤
        (if (1 : Fin 2) ∈ B then 0 else 2) + (if (0 : Fin 2) ∈ B then 0 else 1)) := (rfl)
/-- Characterization of `containmentKSB₂`. -/
@[simp, grind =] lemma containmentKSB₂_iff {A B : Finset (Fin 2)} :
    containmentKSB₂ A B ↔
      (if (1 : Fin 2) ∈ A then 0 else 2) + (if (0 : Fin 2) ∈ A then 0 else 1) ≤
        (if (1 : Fin 2) ∈ B then 0 else 2) + (if (0 : Fin 2) ∈ B then 0 else 1) := Iff.rfl

private instance instDecidableRelContainmentFin2 :
    DecidableRel (containmentRel (Z := Fin 2)) := fun A B ↦ inferInstanceAs (Decidable (B ⊆ A))
private instance instDecidableRelCardOrderFin2 : DecidableRel (cardOrder (Z := Fin 2)) :=
  fun A B ↦ inferInstanceAs (Decidable (B.card ≤ A.card))
private instance instDecidableRelContainmentKSB₁ : DecidableRel containmentKSB₁ :=
  fun _ _ ↦ decidable_of_iff _ containmentKSB₁_iff.symm
private instance instDecidableRelContainmentKSB₂ : DecidableRel containmentKSB₂ :=
  fun _ _ ↦ decidable_of_iff _ containmentKSB₂_iff.symm

/-- `containmentKSB₁` is a complete preference relation on `Finset (Fin 2)`. -/
theorem containmentKSB₁_isPreferenceRel : Order.IsPreferenceRel containmentKSB₁ :=
  ⟨fun _ _ ↦ le_total _ _, fun _ _ _ h1 h2 ↦ h1.trans h2⟩

/-- `containmentKSB₂` is a complete preference relation on `Finset (Fin 2)`. -/
theorem containmentKSB₂_isPreferenceRel : Order.IsPreferenceRel containmentKSB₂ :=
  ⟨fun _ _ ↦ le_total _ _, fun _ _ _ h1 h2 ↦ h1.trans h2⟩

/-- Strict ranking $\{0, 1\} \succ_1 \{0\} \succ_1 \{1\} \succ_1 \varnothing$. -/
theorem containmentKSB₁_strictPart_chain :
    Order.StrictPart containmentKSB₁ {0, 1} {0} ∧ Order.StrictPart containmentKSB₁ {0} {1} ∧
      Order.StrictPart containmentKSB₁ {1} ∅ := by simp only [Order.strictPart_iff]; decide

/-- Strict ranking $\{0, 1\} \succ_2 \{1\} \succ_2 \{0\} \succ_2 \varnothing$. -/
theorem containmentKSB₂_strictPart_chain :
    Order.StrictPart containmentKSB₂ {0, 1} {1} ∧ Order.StrictPart containmentKSB₂ {1} {0} ∧
      Order.StrictPart containmentKSB₂ {0} ∅ := by simp only [Order.strictPart_iff]; decide

/-- $d_{\mathrm{KSB}}(\supseteq, \succsim_1) = 1$ on $2^{\mathrm{Fin}\ 2}$. -/
theorem ksbDist_containmentRel_ksb₁ : ksbDist (containmentRel (Z := Fin 2)) containmentKSB₁ = 1 :=
  by rw [ksbDist_eq_card_symmDiff]; decide

/-- $d_{\mathrm{KSB}}(\supseteq, \succsim_2) = 1$ on $2^{\mathrm{Fin}\ 2}$. -/
theorem ksbDist_containmentRel_ksb₂ : ksbDist (containmentRel (Z := Fin 2)) containmentKSB₂ = 1 :=
  by rw [ksbDist_eq_card_symmDiff]; decide

/-- $d_{\mathrm{KSB}}(\supseteq, \ge_{\mathrm{card}}) = 2$ on $2^{\mathrm{Fin}\ 2}$. -/
theorem ksbDist_containmentRel_cardOrder :
    ksbDist (containmentRel (Z := Fin 2)) (cardOrder (Z := Fin 2)) = 2 := by
  rw [ksbDist_eq_card_symmDiff]; decide

/-- **Remark after Proposition 6** (`main.tex:1772–1780`): on $Z = \mathrm{Fin}\ 2$, a complete
preference relation $Q$ minimizes $d_{\mathrm{KSB}}(\supseteq, \cdot)$ iff
$Q = \succsim_1$ or $Q = \succsim_2$. -/
theorem containmentRel_ksbMinimizer_iff (Q : Finset (Fin 2) → Finset (Fin 2) → Prop) :
    (Order.IsPreferenceRel Q ∧
        ∀ Q' : Finset (Fin 2) → Finset (Fin 2) → Prop, Order.IsPreferenceRel Q' →
          ksbDist (containmentRel (Z := Fin 2)) Q ≤ ksbDist (containmentRel (Z := Fin 2)) Q') ↔
      Q = containmentKSB₁ ∨ Q = containmentKSB₂ := by
  classical
  let ind (R : Finset (Fin 2) → Finset (Fin 2) → Prop)
      (p : Finset (Fin 2) × Finset (Fin 2)) : ℕ :=
    @ite ℕ (containmentRel p.1 p.2 ↔ R p.1 p.2) (Classical.propDecidable _) 0 1
  have hind1 : ∀ {R : Finset (Fin 2) → Finset (Fin 2) → Prop} {x y : Finset (Fin 2)},
      ¬ containmentRel x y → R x y → ind R (x, y) = 1 := fun {_ _ _} hn hr ↦ by
    dsimp only [ind]; split_ifs with h <;> first | exact absurd (h.mpr hr) hn | rfl
  have hge1 : ∀ R : Finset (Fin 2) → Finset (Fin 2) → Prop, Order.IsPreferenceRel R →
      1 ≤ ksbDist (containmentRel (Z := Fin 2)) R := fun R hR ↦ by
    rw [ksbDist_eq_sum]
    have hstep (x y : Finset (Fin 2)) (hn : ¬ containmentRel x y) (hr : R x y) :
        1 ≤ ∑ p : Finset (Fin 2) × Finset (Fin 2), ind R p := by
      have := Finset.add_sum_erase Finset.univ (ind R) (Finset.mem_univ (x, y))
      rw [hind1 hn hr] at this; omega
    exact (hR.complete {0} {1}).elim (hstep {0} {1} (by decide)) (hstep {1} {0} (by decide))
  constructor
  · rintro ⟨hQ, hmin⟩
    have hsum : ∑ p : Finset (Fin 2) × Finset (Fin 2), ind Q p ≤ 1 := by
      simpa [ksbDist_eq_sum, ind] using (hmin containmentKSB₁
        containmentKSB₁_isPreferenceRel).trans_eq ksbDist_containmentRel_ksb₁
    have hsolve (p₀ : Finset (Fin 2) × Finset (Fin 2)) (hn₀ : ¬ containmentRel p₀.1 p₀.2)
        (hq₀ : Q p₀.1 p₀.2) (K : Finset (Fin 2) → Finset (Fin 2) → Prop) (hKp₀ : K p₀.1 p₀.2)
        (hK_rest : ∀ A B : Finset (Fin 2), (A, B) ≠ p₀ → (containmentRel A B ↔ K A B)) :
        Q = K := by
      have hrest : ∑ q ∈ Finset.univ.erase p₀, ind Q q = 0 := by
        have := Finset.add_sum_erase Finset.univ (ind Q) (Finset.mem_univ p₀)
        rw [hind1 hn₀ hq₀] at this; omega
      funext A B; apply propext
      by_cases hAB : (A, B) = p₀
      · rw [Prod.ext_iff] at hAB; rcases hAB with ⟨rfl, rfl⟩; exact iff_of_true hq₀ hKp₀
      · have hq0 := Finset.sum_eq_zero_iff.mp hrest _
          (Finset.mem_erase.mpr ⟨hAB, Finset.mem_univ _⟩)
        exact (by_contra fun hnot ↦ by
          have hne : ¬ (containmentRel A B ↔ Q A B) := fun heq ↦ hnot heq.symm
          dsimp only [ind] at hq0; split_ifs at hq0 : Q A B ↔ containmentRel A B).trans
          (hK_rest A B hAB)
    exact (hQ.complete {0} {1}).imp
      (fun hab ↦ hsolve ({0}, {1}) (by decide) hab containmentKSB₁ (by decide) (by decide))
      (fun hba ↦ hsolve ({1}, {0}) (by decide) hba containmentKSB₂ (by decide) (by decide))
  · rintro (rfl | rfl)
    · exact ⟨containmentKSB₁_isPreferenceRel, fun Q' hQ' ↦
        ksbDist_containmentRel_ksb₁.symm ▸ hge1 Q' hQ'⟩
    · exact ⟨containmentKSB₂_isPreferenceRel, fun Q' hQ' ↦
        ksbDist_containmentRel_ksb₂.symm ▸ hge1 Q' hQ'⟩

/-- Neither $d_{\mathrm{KSB}}$-minimizer on $2^{\mathrm{Fin}\ 2}$ equals `cardOrder`. -/
theorem cardOrder_ne_containmentKSB :
    (cardOrder (Z := Fin 2)) ≠ containmentKSB₁ ∧
      (cardOrder (Z := Fin 2)) ≠ containmentKSB₂ :=
  ⟨fun h ↦ by simpa [cardOrder_iff, containmentKSB₁_iff] using congrFun (congrFun h {1}) {0},
   fun h ↦ by simpa [cardOrder_iff, containmentKSB₂_iff] using congrFun (congrFun h {0}) {1}⟩

end ContainmentKSBRemark

section RefinementOrder

/-- Partition refinement $\sqsupseteq$ on `Finpartition Finset.univ` (`T ≤ S`). -/
def refinementRel {Z : Type*} [Fintype Z] [DecidableEq Z]
    (S T : Finpartition (Finset.univ : Finset Z)) : Prop := T ≤ S
/-- Definitional equality expanding `refinementRel`. -/
lemma refinementRel_def {Z : Type*} [Fintype Z] [DecidableEq Z]
    (S T : Finpartition (Finset.univ : Finset Z)) : refinementRel S T = (T ≤ S) := (rfl)
/-- Characterization of `refinementRel`. -/
@[simp, grind =] lemma refinementRel_iff {Z : Type*} [Fintype Z] [DecidableEq Z]
    {S T : Finpartition (Finset.univ : Finset Z)} : refinementRel S T ↔ T ≤ S := Iff.rfl

/-- `refinementRel` is a partial order on `Finpartition (Finset.univ : Finset Z)`. -/
theorem refinementRel_isPartialOrder {Z : Type*} [Fintype Z] [DecidableEq Z] :
    IsPartialOrder (Finpartition (Finset.univ : Finset Z)) (refinementRel (Z := Z)) where
  refl _ := le_rfl; trans _ _ _ h1 h2 := h2.trans h1; antisymm _ _ h1 h2 := le_antisymm h2 h1

/-- Cell-count preference $\sqsupseteq^*$ on `Finpartition Finset.univ`. -/
def refinementCardOrder {Z : Type*} [Fintype Z] [DecidableEq Z]
    (S T : Finpartition (Finset.univ : Finset Z)) : Prop := S.parts.card ≤ T.parts.card
/-- Definitional equality expanding `refinementCardOrder`. -/
lemma refinementCardOrder_def {Z : Type*} [Fintype Z] [DecidableEq Z]
    (S T : Finpartition (Finset.univ : Finset Z)) :
    refinementCardOrder S T = (S.parts.card ≤ T.parts.card) := (rfl)
/-- Characterization of `refinementCardOrder`. -/
@[simp, grind =] lemma refinementCardOrder_iff {Z : Type*} [Fintype Z] [DecidableEq Z]
    {S T : Finpartition (Finset.univ : Finset Z)} :
    refinementCardOrder S T ↔ S.parts.card ≤ T.parts.card := Iff.rfl

/-- `refinementCardOrder` is a complete preference relation on `Finpartition Finset.univ`. -/
theorem refinementCardOrder_isPreferenceRel {Z : Type*} [Fintype Z] [DecidableEq Z] :
    Order.IsPreferenceRel (refinementCardOrder (Z := Z)) :=
  ⟨fun S T ↦ le_total S.parts.card T.parts.card, fun _ _ _ h1 h2 ↦ h1.trans h2⟩

private lemma refinementRel_strictPart_iff {Z : Type*} [Fintype Z] [DecidableEq Z]
    {S T : Finpartition (Finset.univ : Finset Z)} :
    Order.StrictPart (refinementRel (Z := Z)) S T ↔ T < S := by
  rw [Order.strictPart_iff, refinementRel_iff, refinementRel_iff, lt_iff_le_not_ge]

private lemma eq_of_le_of_card_parts_eq {Z : Type*} [Fintype Z] [DecidableEq Z]
    {P Q : Finpartition (Finset.univ : Finset Z)} (hPQ : P ≤ Q)
    (hcard : Q.parts.card = P.parts.card) : P = Q := by
  classical
  choose φ hφQ hφ_sub using fun p : P.parts ↦ hPQ p.2
  let φ' : P.parts → Q.parts := fun p ↦ ⟨φ p, hφQ p⟩
  have hφ'_inj : Function.Injective φ' := ((Fintype.bijective_iff_surjective_and_card φ').mpr
    ⟨fun q ↦ by
      obtain ⟨p, hp, hpq⟩ := Finpartition.exists_le_of_le hPQ q.2
      obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hp
      exact ⟨⟨p, hp⟩, Subtype.ext <|
        Q.eq_of_mem_parts (hφQ ⟨p, hp⟩) q.2 (hφ_sub ⟨p, hp⟩ hx) (hpq hx)⟩,
      by simp [hcard]⟩).1
  have hsub : P.parts ⊆ Q.parts := fun p hp ↦ by
    have hpeq : p = φ ⟨p, hp⟩ := Subset.antisymm (hφ_sub ⟨p, hp⟩) fun x hx ↦
      by_contra fun hxp ↦ by
        obtain ⟨p', hp', hxp'⟩ := P.exists_mem (Finset.mem_univ x)
        have hp'ne : (⟨p', hp'⟩ : P.parts) ≠ ⟨p, hp⟩ := fun heq ↦ hxp (by cases heq; exact hxp')
        exact hp'ne (hφ'_inj (Subtype.ext <|
          Q.eq_of_mem_parts (hφQ ⟨p', hp'⟩) (hφQ ⟨p, hp⟩) (hφ_sub ⟨p', hp'⟩ hxp') hx))
    exact hpeq ▸ hφQ ⟨p, hp⟩
  exact Finpartition.ext (Finset.eq_of_subset_of_card_le hsub hcard.le)

private lemma card_parts_lt_of_lt {Z : Type*} [Fintype Z] [DecidableEq Z]
    {P Q : Finpartition (Finset.univ : Finset Z)} (h : P < Q) : Q.parts.card < P.parts.card :=
  lt_of_le_of_ne (Finpartition.card_mono h.le) fun heq ↦ h.ne (eq_of_le_of_card_parts_eq h.le heq)

private def mergeParts {Z : Type*} [Fintype Z] [DecidableEq Z]
    (S : Finpartition (Finset.univ : Finset Z)) (U : Finset (Finset Z))
    (hU : U ⊆ S.parts) (hUne : U.Nonempty) : Finpartition (Finset.univ : Finset Z) :=
  Finpartition.ofExistsUnique (insert (U.biUnion id) (S.parts \ U))
    (fun _ _ ↦ Finset.subset_univ _)
    (fun a _ ↦ by
      obtain ⟨s, hs, has⟩ := S.exists_mem (Finset.mem_univ a)
      by_cases hsU : s ∈ U
      · refine ⟨U.biUnion id, ⟨Finset.mem_insert_self _ _,
          Finset.mem_biUnion.mpr ⟨s, hsU, has⟩⟩, fun t ⟨ht, hat⟩ ↦ ?_⟩
        rcases Finset.mem_insert.mp ht with rfl | ht'; · rfl
        exact False.elim ((Finset.mem_sdiff.mp ht').2
          ((S.eq_of_mem_parts (Finset.mem_sdiff.mp ht').1 hs hat has) ▸ hsU))
      · refine ⟨s, ⟨Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hs, hsU⟩), has⟩,
          fun t ⟨ht, hat⟩ ↦ ?_⟩
        rcases Finset.mem_insert.mp ht with rfl | ht'
        · obtain ⟨u, huU, hau⟩ := Finset.mem_biUnion.mp hat
          exact False.elim (hsU (S.eq_of_mem_parts (hU huU) hs hau has ▸ huU))
        · exact S.eq_of_mem_parts (Finset.mem_sdiff.mp ht').1 hs hat has)
    (fun hemp ↦ by
      rcases Finset.mem_insert.mp hemp with heq | hmem
      · obtain ⟨u, huU⟩ := hUne; obtain ⟨a, ha⟩ := S.nonempty_of_mem_parts (hU huU)
        have hm : a ∈ U.biUnion id := Finset.mem_biUnion.mpr ⟨u, huU, ha⟩
        rw [← heq] at hm; simp at hm
      · exact S.empty_notMem_parts (Finset.mem_sdiff.mp hmem).1)

private lemma parts_mergeParts {Z : Type*} [Fintype Z] [DecidableEq Z]
    (S : Finpartition (Finset.univ : Finset Z)) (U : Finset (Finset Z))
    (hU : U ⊆ S.parts) (hUne : U.Nonempty) :
    (mergeParts S U hU hUne).parts = insert (U.biUnion id) (S.parts \ U) := (rfl)

private lemma card_parts_mergeParts {Z : Type*} [Fintype Z] [DecidableEq Z]
    (S : Finpartition (Finset.univ : Finset Z)) (U : Finset (Finset Z))
    (hU : U ⊆ S.parts) (hUne : U.Nonempty) :
    (mergeParts S U hU hUne).parts.card + U.card = S.parts.card + 1 := by
  have hnot : U.biUnion id ∉ S.parts \ U := fun hmem ↦ by
    obtain ⟨u, huU⟩ := hUne; obtain ⟨a, ha⟩ := S.nonempty_of_mem_parts (hU huU)
    exact (Finset.mem_sdiff.mp hmem).2 ((S.eq_of_mem_parts (hU huU) (Finset.mem_sdiff.mp hmem).1
      ha (Finset.mem_biUnion.mpr ⟨u, huU, ha⟩)) ▸ huU)
  rw [parts_mergeParts, Finset.card_insert_of_notMem hnot, Finset.card_sdiff_of_subset hU]
  have := Finset.card_le_card hU; omega

private lemma lt_mergeParts {Z : Type*} [Fintype Z] [DecidableEq Z]
    (S : Finpartition (Finset.univ : Finset Z)) (U : Finset (Finset Z))
    (hU : U ⊆ S.parts) (hUne : U.Nonempty) (hcard : 2 ≤ U.card) :
    S < mergeParts S U hU hUne := by
  refine lt_of_le_not_ge (fun s hs ↦ ?_) fun hge ↦ by
    have := Finpartition.card_mono hge; have := card_parts_mergeParts S U hU hUne; omega
  by_cases hsU : s ∈ U
  · exact ⟨U.biUnion id, parts_mergeParts S U hU hUne ▸ Finset.mem_insert_self _ _,
      Finset.subset_biUnion_of_mem id hsU⟩
  · exact ⟨s, parts_mergeParts S U hU hUne ▸ Finset.mem_insert_of_mem
      (Finset.mem_sdiff.mpr ⟨hs, hsU⟩), Subset.rfl⟩

private lemma layerRemaining_refinementRel_and_layerSet {Z : Type*} [Fintype Z] [DecidableEq Z]
    [Nonempty Z] (i : ℕ) :
    layerRemaining (refinementRel (Z := Z)) i =
      (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset Z) ↦ i + 1 ≤ P.parts.card) ∧
    layerSet (refinementRel (Z := Z)) i =
      (Finset.univ.filter fun P : Finpartition (Finset.univ : Finset Z) ↦
        P.parts.card = i + 1) := by
  have hstep (k : ℕ) (hk : layerRemaining (refinementRel (Z := Z)) k =
      Finset.univ.filter fun P : Finpartition (Finset.univ : Finset Z) ↦ k + 1 ≤ P.parts.card) :
      layerSet (refinementRel (Z := Z)) k =
        Finset.univ.filter fun P : Finpartition (Finset.univ : Finset Z) ↦
          P.parts.card = k + 1 := by
    ext P; simp only [mem_layerSet_iff, hk, Finset.mem_filter, Finset.mem_univ, true_and,
      refinementRel_strictPart_iff]
    refine ⟨fun ⟨hle, hmax⟩ ↦ le_antisymm (not_lt.mp fun hlt ↦ ?_) hle,
      fun heq ↦ ⟨heq.ge, fun Q _ hPQ ↦ by have := card_parts_lt_of_lt hPQ; omega⟩⟩
    obtain ⟨U, hUP, hU2⟩ := Finset.exists_subset_card_eq (by omega : 2 ≤ P.parts.card)
    have hUne : U.Nonempty := Finset.card_pos.mp (by omega)
    have hQm := card_parts_mergeParts P U hUP hUne
    exact hmax (mergeParts P U hUP hUne) (by omega) (lt_mergeParts P U hUP hUne (by omega))
  induction i with
  | zero =>
    have h0 : layerRemaining (refinementRel (Z := Z)) 0 = Finset.univ.filter fun P :
        Finpartition (Finset.univ : Finset Z) ↦ 0 + 1 ≤ P.parts.card := by
      ext P; simp only [layerRemaining_zero, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun _ ↦ Finset.card_pos.mpr (P.parts_nonempty Finset.univ_nonempty.ne_empty),
        fun _ ↦ trivial⟩
    exact ⟨h0, hstep 0 h0⟩
  | succ k ih =>
    have hrem : layerRemaining (refinementRel (Z := Z)) (k + 1) = Finset.univ.filter fun P :
        Finpartition (Finset.univ : Finset Z) ↦ k + 1 + 1 ≤ P.parts.card := by
      ext P; rw [mem_layerRemaining_succ_iff, ← layerSet_def, ih.1, ih.2]; simp; omega
    exact ⟨hrem, hstep (k + 1) hrem⟩

/-- The $i$-th maximal layer of `refinementRel` consists of partitions with $i + 1$ cells. -/
theorem layerSet_refinementRel {Z : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z] (i : ℕ) :
    layerSet (refinementRel (Z := Z)) i =
      Finset.univ.filter fun P : Finpartition (Finset.univ : Finset Z) ↦ P.parts.card = i + 1 :=
  (layerRemaining_refinementRel_and_layerSet i).2

/-- `numLayers (refinementRel (Z := Z)) = Fintype.card Z` for nonempty finite $Z$. -/
theorem numLayers_refinementRel {Z : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z] :
    numLayers (refinementRel (Z := Z)) = Fintype.card Z := by
  have hpre := refinementRel_isPartialOrder (Z := Z).toIsPreorder
  have hpos : 1 ≤ Fintype.card Z := Fintype.card_pos
  have h1 := (layerSet_nonempty_iff hpre).mp
    (⟨⊥, by rw [layerSet_refinementRel, Finset.mem_filter]
            exact ⟨Finset.mem_univ _, by rw [Finpartition.card_bot, Finset.card_univ]; omega⟩⟩ :
      (layerSet (refinementRel (Z := Z)) (Fintype.card Z - 1)).Nonempty)
  have h2 : ¬ Fintype.card Z < numLayers (refinementRel (Z := Z)) := fun h ↦ by
    obtain ⟨P, hP⟩ := (layerSet_nonempty_iff hpre).mpr h
    rw [layerSet_refinementRel, Finset.mem_filter] at hP
    have := (P.card_parts_le_card : P.parts.card ≤ (Finset.univ : Finset Z).card)
    rw [Finset.card_univ] at this; omega
  omega

/-- The canonical completion of `refinementRel` on `Finpartition Finset.univ` is
`refinementCardOrder`. -/
theorem canonicalCompletion_refinementRel {Z : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z] :
    canonicalCompletion (refinementRel (Z := Z)) = refinementCardOrder := by
  funext S T; apply propext
  have hpos (P : Finpartition (Finset.univ : Finset Z)) : 1 ≤ P.parts.card :=
    Finset.card_pos.mpr (P.parts_nonempty Finset.univ_nonempty.ne_empty)
  have hidx (P : Finpartition (Finset.univ : Finset Z)) :
      layerIdx (refinementRel (Z := Z)) P = P.parts.card - 1 :=
    layerIdx_eq_of_mem <| (layerSet_refinementRel (Z := Z) (P.parts.card - 1)).symm ▸
      Finset.mem_filter.mpr ⟨Finset.mem_univ P, by have := hpos P; omega⟩
  rw [canonicalCompletion_iff, hidx S, hidx T, refinementCardOrder_iff]
  have := hpos S; have := hpos T; omega

/-- **Lemma 8 / Condition `(*)` for refinement** (`main.tex:1925–1980`). -/
theorem refinementRel_satisfiesConditionStar {Z : Type*} [Fintype Z] [DecidableEq Z]
    [Nonempty Z] : SatisfiesConditionStar (refinementRel (Z := Z)) := by
  classical
  rw [satisfiesConditionStar_iff]
  intro i hi 𝕋 h𝕋 h𝕋ne
  rw [numLayers_refinementRel] at hi
  have hnot_le1 : ¬ (layerSet (refinementRel (Z := Z)) i).card ≤ 1 := fun h1 ↦ by
    have := Finset.card_lt_card h𝕋; have := Finset.card_pos.mpr h𝕋ne; omega
  by_cases hi0 : i = 0
  · subst hi0; refine absurd (Finset.card_le_one.mpr fun P hP Q hQ ↦ ?_) hnot_le1
    have htop1 : (⊤ : Finpartition (Finset.univ : Finset Z)).parts.card = 1 := by
      have := (Finset.card_le_card (Finpartition.parts_top_subset (Finset.univ : Finset Z)))
        |>.trans_eq (Finset.card_singleton _)
      have := Finset.card_pos.mpr ((⊤ : Finpartition (Finset.univ : Finset Z)).parts_nonempty
        Finset.univ_nonempty.ne_empty); omega
    rw [layerSet_refinementRel, Finset.mem_filter] at hP hQ
    exact (eq_of_le_of_card_parts_eq le_top (htop1.trans (by omega))).trans
      (eq_of_le_of_card_parts_eq le_top (htop1.trans (by omega))).symm
  by_cases hi_top : i + 1 = Fintype.card Z
  · refine absurd (Finset.card_le_one.mpr fun P hP Q hQ ↦ ?_) hnot_le1
    rw [layerSet_refinementRel, Finset.mem_filter] at hP hQ
    have hbot (R : Finpartition (Finset.univ : Finset Z)) (hR : R.parts.card = i + 1) : ⊥ = R :=
      eq_of_le_of_card_parts_eq bot_le (by rw [Finpartition.card_bot, Finset.card_univ]; omega)
    exact (hbot P (by omega)).symm.trans (hbot Q (by omega))
  have hi_pos : 1 ≤ i := Nat.pos_of_ne_zero hi0
  let Y := conditionStarTarget (refinementRel (Z := Z)) i 𝕋
  let f : Finpartition (Finset.univ : Finset Z) →
      Finset (Finpartition (Finset.univ : Finset Z)) :=
    fun S ↦ 𝕋.filter fun T ↦ Order.StrictPart (refinementRel (Z := Z)) T S
  have hglb : ∀ S ∈ Y, ∀ R : Finpartition (Finset.univ : Finset Z),
      (∀ T ∈ f S, refinementRel T R) → refinementRel S R := fun S hSY R hRbound ↦ by
    rw [refinementRel_iff]; by_contra hnot_le
    obtain ⟨r, hrR, hnot_sub⟩ : ∃ r ∈ R.parts, ∀ s ∈ S.parts, ¬ (r ⊆ s) := by
      simpa [LE.le] using hnot_le
    obtain ⟨x₁, hx₁r⟩ := R.nonempty_of_mem_parts hrR
    obtain ⟨s₁, hs₁S, hx₁s₁⟩ := S.exists_mem (Finset.mem_univ x₁)
    obtain ⟨x₂, hx₂r, hx₂s₁⟩ : ∃ x₂ ∈ r, x₂ ∉ s₁ :=
      by_contra fun h ↦ by push Not at h; exact hnot_sub s₁ hs₁S h
    obtain ⟨s₂, hs₂S, hx₂s₂⟩ := S.exists_mem (Finset.mem_univ x₂)
    have hs₁₂ : s₁ ≠ s₂ := fun heq ↦ hx₂s₁ (heq ▸ hx₂s₂)
    obtain ⟨⟨T₀, hT₀𝕋, hT₀S⟩, hnot_other⟩ := mem_conditionStarTarget_iff.mp hSY
    have hS_gt : i + 1 < S.parts.card := by
      have := h𝕋.1 hT₀𝕋; rw [layerSet_refinementRel, Finset.mem_filter] at this
      have := card_parts_lt_of_lt (refinementRel_strictPart_iff.mp hT₀S); omega
    have hrem_card : S.parts.card - i - 1 ≤ ((S.parts.erase s₁).erase s₂).card := by
      rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hs₁₂.symm, hs₂S⟩),
        Finset.card_erase_of_mem hs₁S]; omega
    obtain ⟨U₀, hU₀sub, hU₀card⟩ := Finset.exists_subset_card_eq hrem_card
    let U : Finset (Finset Z) := insert s₂ U₀
    have hUS : U ⊆ S.parts := Finset.insert_subset hs₂S
      (hU₀sub.trans ((Finset.erase_subset s₂ _).trans (Finset.erase_subset s₁ _)))
    have hUne : U.Nonempty := ⟨s₂, Finset.mem_insert_self s₂ U₀⟩
    have hUcard : U.card = S.parts.card - i := by
      rw [Finset.card_insert_of_notMem (fun h ↦ Finset.notMem_erase s₂ _ (hU₀sub h)), hU₀card]
      omega
    have hs₁U : s₁ ∉ U := fun h ↦ (Finset.mem_insert.mp h).elim hs₁₂ fun h' ↦
      Finset.notMem_erase s₁ S.parts (Finset.erase_subset s₂ _ (hU₀sub h'))
    let T := mergeParts S U hUS hUne
    have hTm : T.parts.card + U.card = S.parts.card + 1 := card_parts_mergeParts S U hUS hUne
    have hTS : Order.StrictPart (refinementRel (Z := Z)) T S :=
      refinementRel_strictPart_iff.mpr (lt_mergeParts S U hUS hUne (by omega))
    have hT𝕋 : T ∈ 𝕋 := by_contra fun hn ↦ hnot_other T
      (by rw [layerSet_refinementRel, Finset.mem_filter]; exact ⟨Finset.mem_univ _, by omega⟩)
      hn hTS
    obtain ⟨t, htT, hrt⟩ := refinementRel_iff.mp
      (hRbound T (Finset.mem_filter.mpr ⟨hT𝕋, hTS⟩)) hrR
    rw [parts_mergeParts] at htT
    rcases Finset.mem_insert.mp htT with rfl | ht'
    · obtain ⟨u, huU, hx₁u⟩ := Finset.mem_biUnion.mp (hrt hx₁r)
      exact hs₁U (S.eq_of_mem_parts (hUS huU) hs₁S hx₁u hx₁s₁ ▸ huU)
    · have hts₂ := S.eq_of_mem_parts (Finset.mem_sdiff.mp ht').1 hs₂S (hrt hx₂r) hx₂s₂
      exact (Finset.mem_sdiff.mp ht').2 (hts₂ ▸ Finset.mem_insert_self s₂ U₀)
  obtain ⟨T₀, hT₀⟩ := h𝕋ne
  refine preorderIndex_lt_two_pow_of_card_lt refinementRel_isPartialOrder.toIsPreorder f
    (fun S _ ↦ Finset.filter_subset _ _) (fun S₁ hS₁ S₂ hS₂ hfeq ↦ le_antisymm
      (hglb S₂ hS₂ S₁ fun T hT ↦ (refinementRel_strictPart_iff.mp
        (Finset.mem_filter.mp (show T ∈ f S₁ from hfeq ▸ hT)).2).le)
      (hglb S₁ hS₁ S₂ fun T hT ↦ (refinementRel_strictPart_iff.mp
        (Finset.mem_filter.mp (show T ∈ f S₂ from hfeq.symm ▸ hT)).2).le))
    ⟨T₀, hT₀, fun S hSY heq ↦ ?_⟩
  exact (refinementRel_strictPart_iff.mp (Finset.mem_filter.mp
    (show T₀ ∈ f S from heq ▸ Finset.mem_singleton_self T₀)).2).not_ge <|
    refinementRel_iff.mp <| hglb S hSY T₀ fun T hT ↦ by
      rw [heq, Finset.mem_singleton] at hT; subst hT; exact le_rfl

/-- **Proposition 8** (`main.tex:1891–1900`): `bcaSet (refinementRel (Z := Z)) =
{refinementCardOrder}`. -/
theorem bcaSet_refinementRel {Z : Type*} [Fintype Z] [DecidableEq Z] [Nonempty Z] :
    bcaSet (refinementRel (Z := Z)) = {refinementCardOrder} := by
  rw [bcaSet_eq_singleton_canonicalCompletion_of_conditionStar
    refinementRel_isPartialOrder.toIsPreorder refinementRel_satisfiesConditionStar,
    canonicalCompletion_refinementRel]

end RefinementOrder

section RefinementNonModularity

private def mkFin4Partition (parts : Finset (Finset (Fin 4)))
    (hcov : ∀ a : Fin 4, ∃ t ∈ parts, a ∈ t ∧ ∀ t' ∈ parts, a ∈ t' → t' = t)
    (hne : ∅ ∉ parts) : Finpartition (Finset.univ : Finset (Fin 4)) :=
  Finpartition.ofExistsUnique parts (fun _ _ ↦ Finset.subset_univ _)
    (fun a _ ↦ let ⟨t, ht, hat, hu⟩ := hcov a; ⟨t, ⟨ht, hat⟩, fun t' ⟨h1, h2⟩ ↦ hu t' h1 h2⟩) hne

/-- **Non-modularity witness** (`main.tex:2092–2094`) in `Finpartition Finset.univ`. -/
theorem finpartition_fin4_pentagon_witness :
    ∃ a b c : Finpartition (Finset.univ : Finset (Fin 4)),
      a < c ∧ IsLUB {a, b} (⊤ : Finpartition (Finset.univ : Finset (Fin 4))) ∧
      IsGLB {b, c} (⊥ : Finpartition (Finset.univ : Finset (Fin 4))) ∧
      IsLUB {a, b ⊓ c} a ∧ IsGLB {⊤, c} c := by
  let a := mkFin4Partition {{0, 1}, {2}, {3}} (by decide) (by decide)
  let b := mkFin4Partition {{0, 2}, {1, 3}} (by decide) (by decide)
  let c := mkFin4Partition {{0, 1}, {2, 3}} (by decide) (by decide)
  have hac : a ≤ c := fun p hp ↦ by
    change p ∈ ({{0, 1}, {2}, {3}} : Finset (Finset (Fin 4))) at hp
    change ∃ q ∈ ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))), p ⊆ q; revert p hp; decide
  have hnca : ¬ (c ≤ a) := fun h ↦
    (by decide : ¬ ∀ p ∈ ({{0, 1}, {2, 3}} : Finset (Finset (Fin 4))),
      ∃ q ∈ ({{0, 1}, {2}, {3}} : Finset (Finset (Fin 4))), p ⊆ q) h
  have hlub_ab : IsLUB {a, b} (⊤ : Finpartition (Finset.univ : Finset (Fin 4))) := by
    refine ⟨fun _ _ ↦ le_top, fun U hU ↦ ?_⟩
    have hbU := hU (Set.mem_insert_of_mem a (Set.mem_singleton b))
    obtain ⟨u, huU, h0u⟩ := U.exists_mem (Finset.mem_univ (0 : Fin 4))
    obtain ⟨u₁, hu₁U, h01⟩ := hU (Set.mem_insert a {b}) (Finset.mem_insert_self _ _)
    have h1u : (1 : Fin 4) ∈ u := (U.eq_of_mem_parts huU hu₁U h0u (h01 (by simp))) ▸ h01 (by simp)
    obtain ⟨u₂, hu₂U, h02⟩ := hbU (Finset.mem_insert_self _ _)
    have h2u : (2 : Fin 4) ∈ u := (U.eq_of_mem_parts huU hu₂U h0u (h02 (by simp))) ▸ h02 (by simp)
    obtain ⟨u₃, hu₃U, h13⟩ := hbU (by decide : ({1, 3} : Finset (Fin 4)) ∈ b.parts)
    have h3u : (3 : Fin 4) ∈ u := (U.eq_of_mem_parts huU hu₃U h1u (h13 (by simp))) ▸ h13 (by simp)
    intro p _; exact ⟨u, huU, fun x _ ↦ by fin_cases x <;> assumption⟩
  have hbc : b ⊓ c = ⊥ := Finpartition.ext (by
    rw [Finpartition.parts_inf, Finpartition.parts_bot]
    simp only [b, c, mkFin4Partition, Finpartition.ofExistsUnique_parts]; decide)
  exact ⟨a, b, c, lt_of_le_not_ge hac hnca, hlub_ab,
    ⟨fun x hx ↦ hx.elim (fun h ↦ h ▸ hbc ▸ inf_le_left) (fun h ↦ h ▸ hbc ▸ inf_le_right),
      fun L hL ↦ hbc ▸ le_inf (hL (Set.mem_insert b {c}))
        (hL (Set.mem_insert_of_mem b (Set.mem_singleton c)))⟩,
    ⟨fun x hx ↦ hx.elim (· ▸ le_rfl) (fun h ↦ h ▸ hbc ▸ bot_le),
      fun U hU ↦ hU (Set.mem_insert a {b ⊓ c})⟩,
    ⟨fun x hx ↦ hx.elim (· ▸ le_top) (· ▸ le_rfl),
      fun L hL ↦ hL (Set.mem_insert_of_mem ⊤ (Set.mem_singleton c))⟩⟩

/-- **Non-modularity of $(\mathbf{Par}(Z), \sqsupseteq)$ for $|Z| = 4$** (`main.tex:2092–2094`):
no lattice structure on `Finpartition Finset.univ` inducing `refinementRel` is modular. -/
theorem finpartition_fin4_not_modularLattice
    (L : Lattice (Finpartition (Finset.univ : Finset (Fin 4))))
    (hL : ∀ P Q, @LE.le _ L.toLE P Q ↔ refinementRel P Q) :
    ¬ @IsModularLattice (Finpartition (Finset.univ : Finset (Fin 4))) L := by
  intro hmod
  obtain ⟨a, b, c, hac_lt, hlub_ab, hglb_bc, _, _⟩ := finpartition_fin4_pentagon_witness
  let supL := @Max.max _ L.toMax; let infL := @Min.min _ L.toMin
  have hsup_cb : supL c b = ⊥ := le_antisymm (hglb_bc.2 fun x hx ↦ hx.elim
    (· ▸ (hL b _).mp (@le_sup_right _ L.toSemilatticeSup c b))
    (· ▸ (hL c _).mp (@le_sup_left _ L.toSemilatticeSup c b))) bot_le
  have hinf_bot_a : infL (supL c b) a = a := hsup_cb ▸ le_antisymm
    ((hL a _).mp (@le_inf _ L.toSemilatticeInf a ⊥ a ((hL a ⊥).mpr bot_le) ((hL a a).mpr le_rfl)))
    ((hL _ a).mp (@inf_le_right _ L.toSemilatticeInf ⊥ a))
  have hinf_ba : infL b a = ⊤ := le_antisymm le_top (hlub_ab.2 fun x hx ↦ hx.elim
    (· ▸ (hL _ a).mp (@inf_le_right _ L.toSemilatticeInf b a))
    (· ▸ (hL _ b).mp (@inf_le_left _ L.toSemilatticeInf b a)))
  have hsup_c_top : supL c (infL b a) = c := hinf_ba ▸ le_antisymm
    ((hL c _).mp (@le_sup_left _ L.toSemilatticeSup c ⊤))
    ((hL _ c).mp (@sup_le _ L.toSemilatticeSup c ⊤ c ((hL c c).mpr le_rfl) ((hL ⊤ c).mpr le_top)))
  have hmod_eq : infL (supL c b) a = supL c (infL b a) :=
    @sup_inf_assoc_of_le _ L hmod c b a ((hL c a).mpr hac_lt.le)
  rw [hinf_bot_a, hsup_c_top] at hmod_eq; exact hac_lt.ne hmod_eq

/-- **Non-modularity of $(\mathbf{Par}(Z), \sqsupseteq)$ for all $|Z| \ge 4$**
(`main.tex:2092–2094`): whenever $4 \le |Z|$, no lattice structure on `Finpartition Finset.univ`
inducing `refinementRel` is modular. -/
theorem finpartition_not_modularLattice_of_four_le_card {Z : Type*} [Fintype Z] [DecidableEq Z]
    (hZ : 4 ≤ Fintype.card Z) (L : Lattice (Finpartition (Finset.univ : Finset Z)))
    (hL : ∀ P Q, @LE.le _ L.toLE P Q ↔ refinementRel P Q) :
    ¬ @IsModularLattice (Finpartition (Finset.univ : Finset Z)) L := by
  intro hmod
  obtain ⟨f⟩ := Function.Embedding.nonempty_of_card_le
    (by simpa using hZ : Fintype.card (Fin 4) ≤ Fintype.card Z)
  have hf_inj : ∀ i j : Fin 4, f i = f j ↔ i = j := fun i j ↦ f.injective.eq_iff
  let rest : Finset Z := Finset.univ \ (Finset.univ.image f)
  have hf_not_rest : ∀ i : Fin 4, f i ∉ rest := fun i h ↦
    (Finset.mem_sdiff.mp h).2 (Finset.mem_image_of_mem f (Finset.mem_univ i))
  have hz_cases : ∀ z : Z, z ∈ rest ∨ z = f 0 ∨ z = f 1 ∨ z = f 2 ∨ z = f 3 := fun z ↦ by
    by_cases hz : z ∈ rest
    · exact Or.inl hz
    · simp only [rest, Finset.mem_sdiff, Finset.mem_univ, true_and, not_not,
        Finset.mem_image] at hz
      obtain ⟨i, _, rfl⟩ := hz
      fin_cases i <;> simp
  let p01r : Finset Z := {f 0, f 1} ∪ rest
  let p2 : Finset Z := {f 2}
  let p3 : Finset Z := {f 3}
  let p23 : Finset Z := {f 2, f 3}
  let p02 : Finset Z := {f 0, f 2}
  let p13 : Finset Z := {f 1, f 3}
  have hf2_n01r : f 2 ∉ p01r := by
    simp only [p01r, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hf_inj]
    push Not; exact ⟨⟨by decide, by decide⟩, hf_not_rest 2⟩
  have hf3_n01r : f 3 ∉ p01r := by
    simp only [p01r, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, hf_inj]
    push Not; exact ⟨⟨by decide, by decide⟩, hf_not_rest 3⟩
  let partsA : Finset (Finset Z) := {p01r, p2, p3}
  let A : Finpartition (Finset.univ : Finset Z) := Finpartition.ofExistsUnique partsA
    (fun _ _ ↦ Finset.subset_univ _)
    (fun z _ ↦ by
      rcases hz_cases z with hz | rfl | rfl | rfl | rfl
      · refine ⟨p01r, ⟨by simp [partsA], Finset.mem_union_right _ hz⟩, fun s ⟨hs, hzs⟩ ↦ ?_⟩
        rcases Finset.mem_insert.mp hs with rfl | hs'
        · rfl
        · rcases Finset.mem_insert.mp hs' with rfl | hs''
          · exact absurd (Finset.mem_singleton.mp hzs) (fun h ↦ hf_not_rest 2 (h ▸ hz))
          · rw [Finset.mem_singleton] at hs''; subst hs''
            exact absurd (Finset.mem_singleton.mp hzs) (fun h ↦ hf_not_rest 3 (h ▸ hz))
      · refine ⟨p01r, ⟨by simp [partsA], by simp [p01r]⟩, fun s ⟨hs, hzs⟩ ↦ ?_⟩
        simp only [partsA, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        · rfl
        · simp [p2, hf_inj] at hzs
        · simp [p3, hf_inj] at hzs
      · refine ⟨p01r, ⟨by simp [partsA], by simp [p01r]⟩, fun s ⟨hs, hzs⟩ ↦ ?_⟩
        simp only [partsA, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        · rfl
        · simp [p2, hf_inj] at hzs
        · simp [p3, hf_inj] at hzs
      · refine ⟨p2, ⟨by simp [partsA], by simp [p2]⟩, fun s ⟨hs, hzs⟩ ↦ ?_⟩
        simp only [partsA, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        · exact absurd hzs hf2_n01r
        · rfl
        · simp [p3, hf_inj] at hzs
      · refine ⟨p3, ⟨by simp [partsA], by simp [p3]⟩, fun s ⟨hs, hzs⟩ ↦ ?_⟩
        simp only [partsA, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl
        · exact absurd hzs hf3_n01r
        · simp [p2, hf_inj] at hzs
        · rfl)
    (fun h ↦ by
      simp only [partsA, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h | h
      · exact absurd (by simp [p01r] : f 0 ∈ p01r) (h ▸ Finset.notMem_empty _)
      · exact absurd (by simp [p2] : f 2 ∈ p2) (h ▸ Finset.notMem_empty _)
      · exact absurd (by simp [p3] : f 3 ∈ p3) (h ▸ Finset.notMem_empty _))
  let partsC : Finset (Finset Z) := {p01r, p23}
  let C : Finpartition (Finset.univ : Finset Z) := Finpartition.ofExistsUnique partsC
    (fun _ _ ↦ Finset.subset_univ _)
    (fun z _ ↦ by
      rcases hz_cases z with hz | rfl | rfl | rfl | rfl
      · refine ⟨p01r, ⟨by simp [partsC], Finset.mem_union_right _ hz⟩, fun s ⟨hs, hzs⟩ ↦ ?_⟩
        simp only [partsC, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · rfl
        · simp only [p23, Finset.mem_insert, Finset.mem_singleton] at hzs
          rcases hzs with rfl | rfl <;> exact absurd hz (hf_not_rest _)
      · refine ⟨p01r, ⟨by simp [partsC], by simp [p01r]⟩, fun s ⟨hs, hzs⟩ ↦ ?_⟩
        simp only [partsC, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · rfl
        · simp [p23, hf_inj] at hzs
      · refine ⟨p01r, ⟨by simp [partsC], by simp [p01r]⟩, fun s ⟨hs, hzs⟩ ↦ ?_⟩
        simp only [partsC, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · rfl
        · simp [p23, hf_inj] at hzs
      · refine ⟨p23, ⟨by simp [partsC], by simp [p23]⟩, fun s ⟨hs, hzs⟩ ↦ ?_⟩
        simp only [partsC, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · exact absurd hzs hf2_n01r
        · rfl
      · refine ⟨p23, ⟨by simp [partsC], by simp [p23]⟩, fun s ⟨hs, hzs⟩ ↦ ?_⟩
        simp only [partsC, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · exact absurd hzs hf3_n01r
        · rfl)
    (fun h ↦ by
      simp only [partsC, Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h
      · exact absurd (by simp [p01r] : f 0 ∈ p01r) (h ▸ Finset.notMem_empty _)
      · exact absurd (by simp [p23] : f 2 ∈ p23) (h ▸ Finset.notMem_empty _))
  let partsB : Finset (Finset Z) := insert p02 (insert p13 (rest.image fun z ↦ {z}))
  let B : Finpartition (Finset.univ : Finset Z) := Finpartition.ofExistsUnique partsB
    (fun _ _ ↦ Finset.subset_univ _)
    (fun z _ ↦ by
      rcases hz_cases z with hz | rfl | rfl | rfl | rfl
      · refine ⟨{z}, ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
            (Finset.mem_image_of_mem _ hz)), Finset.mem_singleton_self z⟩, fun s ⟨hs, hzs⟩ ↦ ?_⟩
        simp only [partsB, Finset.mem_insert, Finset.mem_image] at hs
        rcases hs with rfl | rfl | ⟨w, _, rfl⟩
        · simp only [p02, Finset.mem_insert, Finset.mem_singleton] at hzs
          rcases hzs with rfl | rfl <;> exact absurd hz (hf_not_rest _)
        · simp only [p13, Finset.mem_insert, Finset.mem_singleton] at hzs
          rcases hzs with rfl | rfl <;> exact absurd hz (hf_not_rest _)
        · rw [Finset.mem_singleton.mp hzs]
      · refine ⟨p02, ⟨by simp [partsB], by simp [p02]⟩, fun s ⟨hs, hzs⟩ ↦ ?_⟩
        simp only [partsB, Finset.mem_insert, Finset.mem_image] at hs
        rcases hs with rfl | rfl | ⟨w, hw, rfl⟩
        · rfl
        · simp [p13, hf_inj] at hzs
        · exact absurd (Finset.mem_singleton.mp hzs ▸ hw) (hf_not_rest 0)
      · refine ⟨p13, ⟨by simp [partsB], by simp [p13]⟩, fun s ⟨hs, hzs⟩ ↦ ?_⟩
        simp only [partsB, Finset.mem_insert, Finset.mem_image] at hs
        rcases hs with rfl | rfl | ⟨w, hw, rfl⟩
        · simp [p02, hf_inj] at hzs
        · rfl
        · exact absurd (Finset.mem_singleton.mp hzs ▸ hw) (hf_not_rest 1)
      · refine ⟨p02, ⟨by simp [partsB], by simp [p02]⟩, fun s ⟨hs, hzs⟩ ↦ ?_⟩
        simp only [partsB, Finset.mem_insert, Finset.mem_image] at hs
        rcases hs with rfl | rfl | ⟨w, hw, rfl⟩
        · rfl
        · simp [p13, hf_inj] at hzs
        · exact absurd (Finset.mem_singleton.mp hzs ▸ hw) (hf_not_rest 2)
      · refine ⟨p13, ⟨by simp [partsB], by simp [p13]⟩, fun s ⟨hs, hzs⟩ ↦ ?_⟩
        simp only [partsB, Finset.mem_insert, Finset.mem_image] at hs
        rcases hs with rfl | rfl | ⟨w, hw, rfl⟩
        · simp [p02, hf_inj] at hzs
        · rfl
        · exact absurd (Finset.mem_singleton.mp hzs ▸ hw) (hf_not_rest 3))
    (fun h ↦ by
      simp only [partsB, Finset.mem_insert, Finset.mem_image] at h
      rcases h with h | h | ⟨w, _, hw⟩
      · exact absurd (by simp [p02] : f 0 ∈ p02) (h ▸ Finset.notMem_empty _)
      · exact absurd (by simp [p13] : f 1 ∈ p13) (h ▸ Finset.notMem_empty _)
      · exact Finset.singleton_ne_empty w hw)
  have hAC : A ≤ C := fun p hp ↦ by
    change p ∈ partsA at hp
    simp only [partsA, Finset.mem_insert, Finset.mem_singleton] at hp
    rcases hp with rfl | rfl | rfl
    · exact ⟨p01r, by simp [C, partsC], Subset.rfl⟩
    · exact ⟨p23, by simp [C, partsC], by simp [p2, p23]⟩
    · exact ⟨p23, by simp [C, partsC], by simp [p3, p23]⟩
  have hnotCA : ¬ (C ≤ A) := fun hCA ↦ by
    obtain ⟨q, hqA, hp23q⟩ := hCA (by simp [C, partsC] : p23 ∈ C.parts)
    change q ∈ partsA at hqA
    simp only [partsA, Finset.mem_insert, Finset.mem_singleton] at hqA
    rcases hqA with rfl | rfl | rfl
    · exact hf2_n01r (hp23q (by simp [p23]))
    · have : f 3 ∈ p2 := hp23q (by simp [p23])
      simp [p2, hf_inj] at this
    · have : f 2 ∈ p3 := hp23q (by simp [p23])
      simp [p3, hf_inj] at this
  have hac_lt : A < C := lt_of_le_not_ge hAC hnotCA
  have hlub_ab : IsLUB {A, B} (⊤ : Finpartition (Finset.univ : Finset Z)) := by
    refine ⟨fun _ _ ↦ le_top, fun U hU ↦ ?_⟩
    have hAU := hU (Set.mem_insert A {B})
    have hBU := hU (Set.mem_insert_of_mem A (Set.mem_singleton B))
    obtain ⟨u, huU, hp01u⟩ := hAU (by simp [A, partsA] : p01r ∈ A.parts)
    have hf0u : f 0 ∈ u := hp01u (by simp [p01r])
    have hf1u : f 1 ∈ u := hp01u (by simp [p01r])
    obtain ⟨u₂, hu₂U, hp02u⟩ := hBU (by simp [B, partsB] : p02 ∈ B.parts)
    have hf2u : f 2 ∈ u :=
      (U.eq_of_mem_parts huU hu₂U hf0u (hp02u (by simp [p02]))) ▸ hp02u (by simp [p02])
    obtain ⟨u₃, hu₃U, hp13u⟩ := hBU (by simp [B, partsB] : p13 ∈ B.parts)
    have hf3u : f 3 ∈ u :=
      (U.eq_of_mem_parts huU hu₃U hf1u (hp13u (by simp [p13]))) ▸ hp13u (by simp [p13])
    intro p _
    refine ⟨u, huU, fun z _ ↦ ?_⟩
    rcases hz_cases z with hz | rfl | rfl | rfl | rfl
    · exact hp01u (Finset.mem_union_right _ hz)
    · exact hf0u
    · exact hf1u
    · exact hf2u
    · exact hf3u
  have hglb_bc : IsGLB {B, C} (⊥ : Finpartition (Finset.univ : Finset Z)) := by
    refine ⟨fun _ _ ↦ bot_le, fun W hW ↦ ?_⟩
    have hWB := hW (Set.mem_insert B {C})
    have hWC := hW (Set.mem_insert_of_mem B (Set.mem_singleton C))
    intro w hwW
    obtain ⟨x, hxw⟩ := W.nonempty_of_mem_parts hwW
    obtain ⟨b, hbB, hwb⟩ := hWB hwW
    obtain ⟨c, hcC, hwc⟩ := hWC hwW
    change b ∈ partsB at hbB
    change c ∈ partsC at hcC
    refine ⟨{x}, by rw [Finpartition.parts_bot]; simp,
      fun y hyw ↦ Finset.mem_singleton.mpr ?_⟩
    have hxb := hwb hxw; have hyb := hwb hyw
    have hxc := hwc hxw; have hyc := hwc hyw
    simp only [partsB, Finset.mem_insert, Finset.mem_image] at hbB
    simp only [partsC, Finset.mem_insert, Finset.mem_singleton] at hcC
    rcases hbB with rfl | rfl | ⟨z, _, rfl⟩
    · rcases hcC with rfl | rfl
      · have h_eq : ∀ v ∈ p02, v ∈ p01r → v = f 0 := fun v hv hv' ↦ by
          simp only [p02, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · rfl
          · exact absurd hv' hf2_n01r
        exact (h_eq y hyb hyc).trans (h_eq x hxb hxc).symm
      · have h_eq : ∀ v ∈ p02, v ∈ p23 → v = f 2 := fun v hv hv' ↦ by
          simp only [p02, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · simp [p23, hf_inj] at hv'
          · rfl
        exact (h_eq y hyb hyc).trans (h_eq x hxb hxc).symm
    · rcases hcC with rfl | rfl
      · have h_eq : ∀ v ∈ p13, v ∈ p01r → v = f 1 := fun v hv hv' ↦ by
          simp only [p13, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · rfl
          · exact absurd hv' hf3_n01r
        exact (h_eq y hyb hyc).trans (h_eq x hxb hxc).symm
      · have h_eq : ∀ v ∈ p13, v ∈ p23 → v = f 3 := fun v hv hv' ↦ by
          simp only [p13, Finset.mem_insert, Finset.mem_singleton] at hv
          rcases hv with rfl | rfl
          · simp [p23, hf_inj] at hv'
          · rfl
        exact (h_eq y hyb hyc).trans (h_eq x hxb hxc).symm
    · exact (Finset.mem_singleton.mp hyb).trans (Finset.mem_singleton.mp hxb).symm
  let supL := @Max.max _ L.toMax; let infL := @Min.min _ L.toMin
  have hsup_cb : supL C B = ⊥ := le_antisymm (hglb_bc.2 fun x hx ↦ hx.elim
    (· ▸ (hL B _).mp (@le_sup_right _ L.toSemilatticeSup C B))
    (· ▸ (hL C _).mp (@le_sup_left _ L.toSemilatticeSup C B))) bot_le
  have hinf_bot_a : infL (supL C B) A = A := hsup_cb ▸ le_antisymm
    ((hL A _).mp (@le_inf _ L.toSemilatticeInf A ⊥ A ((hL A ⊥).mpr bot_le) ((hL A A).mpr le_rfl)))
    ((hL _ A).mp (@inf_le_right _ L.toSemilatticeInf ⊥ A))
  have hinf_ba : infL B A = ⊤ := le_antisymm le_top (hlub_ab.2 fun x hx ↦ hx.elim
    (· ▸ (hL _ A).mp (@inf_le_right _ L.toSemilatticeInf B A))
    (· ▸ (hL _ B).mp (@inf_le_left _ L.toSemilatticeInf B A)))
  have hsup_c_top : supL C (infL B A) = C := hinf_ba ▸ le_antisymm
    ((hL C _).mp (@le_sup_left _ L.toSemilatticeSup C ⊤))
    ((hL _ C).mp (@sup_le _ L.toSemilatticeSup C ⊤ C ((hL C C).mpr le_rfl) ((hL ⊤ C).mpr le_top)))
  have hmod_eq : infL (supL C B) A = supL C (infL B A) :=
    @sup_inf_assoc_of_le _ L hmod C B A ((hL C A).mpr hac_lt.le)
  rw [hinf_bot_a, hsup_c_top] at hmod_eq; exact hac_lt.ne hmod_eq

end RefinementNonModularity

end Papers.arxiv_2311_06641
