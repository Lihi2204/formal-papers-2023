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

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset

/-!
# Strict Part Containment for Best Complete Approximations (Lemma A.1)

This module formalizes Lemma A.1 of Nishimura and Ok, "Best Complete Approximations of
Preference Relations" (`arXiv:2311.06641v1`, Appendix Section 7.1), showing that any best
complete approximation of a preorder preserves strict preference.

## Main declarations

- `Papers.arxiv_2311_06641.strictPart_le_of_isBestCompleteApprox` (Lemma A.1)

## Source correspondence

- `main.tex` (Lemma A.1, lines 2217–2412):
  `strictPart_le_of_isBestCompleteApprox`.

## Formalization Notes

None for the declarations in this module.
-/

public section

namespace Papers.arxiv_2311_06641

open Finset
open scoped symmDiff

section MaximalCompletionProof

variable {X : Type*}

private lemma topDiffOn_eq_card_sdiff {R Q : X → X → Prop} (hQ : Order.IsPreferenceRel Q)
    {S : Finset X} (hsub : maximumElements S Q ⊆ maximalElements S R) :
    topDiffOn S R Q + (maximumElements S Q).card = (maximalElements S R).card := by
  classical
  rw [topDiffOn_eq_card_symmDiff, ← maximumElements_eq_maximalElements_of_isPreferenceRel hQ]
  have hsymm : maximalElements S R ∆ maximumElements S Q =
      maximalElements S R \ maximumElements S Q := by
    ext a
    simp only [Finset.mem_symmDiff, Finset.mem_sdiff]
    constructor
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
      · exact ⟨h1, h2⟩
      · exact False.elim (h2 (hsub h1))
    · rintro ⟨h1, h2⟩
      exact Or.inl ⟨h1, h2⟩
  rw [hsymm, Finset.card_sdiff_of_subset hsub]
  have hle := Finset.card_le_card hsub
  omega

private lemma topDiffOn_le_of_sub_eq_insert {R Q₀ Q₁ : X → X → Prop}
    (h0 : Order.IsPreferenceRel Q₀) (h1 : Order.IsPreferenceRel Q₁)
    {S : Finset X} (hsub : maximumElements S Q₁ ⊆ maximalElements S R)
    {y : X} (hy0 : maximumElements S Q₀ = {y}) (hS : y ∈ S) :
    topDiffOn S R Q₁ ≤ topDiffOn S R Q₀ := by
  classical
  have h1_nonempty : (maximumElements S Q₁).Nonempty :=
    maximumElements_nonempty_of_isPreferenceRel h1 ⟨y, hS⟩
  have h1_pos : 1 ≤ (maximumElements S Q₁).card := Finset.card_pos.mpr h1_nonempty
  have heq1 := topDiffOn_eq_card_sdiff h1 hsub
  have h0_eq : topDiffOn S R Q₀ = (maximalElements S R ∆ {y}).card := by
    rw [topDiffOn_eq_card_symmDiff, ← maximumElements_eq_maximalElements_of_isPreferenceRel h0,
      hy0]
  have hle_diff : (maximalElements S R).card ≤ (maximalElements S R ∆ {y}).card + 1 := by
    by_cases hyR : y ∈ maximalElements S R
    · have hsub' : maximalElements S R \ {y} ⊆ maximalElements S R ∆ {y} := by
        intro a ha
        simp only [Finset.mem_sdiff] at ha
        exact Finset.mem_symmDiff.mpr (Or.inl ha)
      have hcard := Finset.card_le_card hsub'
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hyR),
        Finset.card_singleton] at hcard
      omega
    · have hsub' : maximalElements S R ⊆ maximalElements S R ∆ {y} := by
        intro a ha
        refine Finset.mem_symmDiff.mpr (Or.inl ⟨ha, fun hmem ↦ ?_⟩)
        rw [Finset.mem_singleton] at hmem
        exact hyR (hmem ▸ ha)
      have hcard := Finset.card_le_card hsub'
      omega
  omega

private lemma topDiffOn_of_insert_max [DecidableEq X] {R Q₀ Q₁ : X → X → Prop}
    (h0 : Order.IsPreferenceRel Q₀) (h1 : Order.IsPreferenceRel Q₁)
    {S : Finset X} {y : X} (hy1 : y ∉ maximumElements S Q₁)
    (heq : maximumElements S Q₀ = insert y (maximumElements S Q₁)) :
    (y ∈ maximalElements S R → topDiffOn S R Q₁ = topDiffOn S R Q₀ + 1) ∧
    (y ∉ maximalElements S R → topDiffOn S R Q₀ = topDiffOn S R Q₁ + 1) := by
  classical
  have hcard_fn : ∀ Q, Order.IsPreferenceRel Q →
      topDiffOn S R Q = (maximalElements S R ∆ maximumElements S Q).card := by
    intro Q hQ
    rw [topDiffOn_eq_card_symmDiff, ← maximumElements_eq_maximalElements_of_isPreferenceRel hQ]
  rw [hcard_fn Q₀ h0, hcard_fn Q₁ h1, heq]
  constructor
  · intro hyR
    have hy_in : y ∈ maximalElements S R ∆ maximumElements S Q₁ :=
      Finset.mem_symmDiff.mpr (Or.inl ⟨hyR, hy1⟩)
    have hsymm : maximalElements S R ∆ insert y (maximumElements S Q₁) =
        (maximalElements S R ∆ maximumElements S Q₁).erase y := by
      ext a
      simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_erase]
      by_cases hay : a = y
      · subst hay; simp [hyR, hy1]
      · simp [hay]
    rw [hsymm, Finset.card_erase_of_mem hy_in]
    have hpos := Finset.card_pos.mpr ⟨y, hy_in⟩
    omega
  · intro hyR
    have hy_notin : y ∉ maximalElements S R ∆ maximumElements S Q₁ := by
      simp only [Finset.mem_symmDiff]
      tauto
    have hsymm : maximalElements S R ∆ insert y (maximumElements S Q₁) =
        insert y (maximalElements S R ∆ maximumElements S Q₁) := by
      ext a
      simp only [Finset.mem_symmDiff, Finset.mem_insert]
      by_cases hay : a = y
      · subst hay; simp [hyR, hy1]
      · simp [hay]
    rw [hsymm, Finset.card_insert_of_notMem hy_notin]

private noncomputable def pullDownRel (R₀ : X → X → Prop) (x y a b : X) : Prop := by
  classical
  exact if a = y then
    if b = y then True else Order.StrictPart R₀ x b
  else
    if b = y then R₀ a x else R₀ a b

private lemma pullDownRel_isPreferenceRel {R₀ : X → X → Prop} (hR₀ : Order.IsPreferenceRel R₀)
    (x y : X) : Order.IsPreferenceRel (pullDownRel R₀ x y) := by
  classical
  refine ⟨fun a b ↦ ?_, fun a b c hab hbc ↦ ?_⟩
  · by_cases hay : a = y <;> by_cases hby : b = y <;>
      simp only [pullDownRel, hay, hby, ↓reduceIte]
    · exact Or.inl trivial
    · rw [hR₀.strictPart_iff_not]; exact (em (R₀ b x)).symm
    · rw [hR₀.strictPart_iff_not]; exact em (R₀ a x)
    · exact hR₀.complete a b
  · by_cases hay : a = y <;> by_cases hby : b = y <;> by_cases hcy : c = y <;>
      simp only [pullDownRel, hay, hby, hcy, ↓reduceIte] at hab hbc ⊢
    · exact hbc
    · exact hR₀.strictPart_of_strictPart_of_rel hab hbc
    · exact hab
    · exact hR₀.trans hab (Order.strictPart_iff.mp hbc).1
    · exact hR₀.trans hab hbc
    · exact hR₀.trans hab hbc

private lemma mem_pullDownRel_iff_of_ne {R₀ : X → X → Prop} {x y a b : X}
    (ha : a ≠ y) (hb : b ≠ y) : pullDownRel R₀ x y a b ↔ R₀ a b := by
  classical simp only [pullDownRel, ha, hb, ↓reduceIte]

private lemma pullDownRel_strictPart_of_ne {R₀ : X → X → Prop} {x y a : X} (ha : a ≠ y) :
    Order.StrictPart (pullDownRel R₀ x y) a y ↔ R₀ a x := by
  classical
  simp only [Order.strictPart_iff, pullDownRel, ha, ↓reduceIte]
  constructor
  · exact And.left
  · intro hax
    exact ⟨hax, fun hxa ↦ hxa.2 hax⟩

private lemma pullDownRel_strictPart_left_of_ne {R₀ : X → X → Prop} {x y a : X} (ha : a ≠ y) :
    Order.StrictPart (pullDownRel R₀ x y) y a ↔ Order.StrictPart R₀ x a := by
  classical
  simp only [Order.strictPart_iff, pullDownRel, ha, ↓reduceIte]
  constructor
  · exact And.left
  · intro hxa
    exact ⟨hxa, hxa.2⟩

/-- **Lemma A.1** (`main.tex` line 2217): If $R_0$ is a best complete approximation of a preorder
$R$, then $\succ_R \subseteq \succ_{R_0}$. -/
theorem strictPart_le_of_isBestCompleteApprox [Fintype X] {R R₀ : X → X → Prop}
    (hR : IsPreorder X R) (h0 : IsBestCompleteApprox R R₀) :
    Order.StrictPart R ≤ Order.StrictPart R₀ := by
  classical
  by_contra hnot
  have hR₀ := h0.isPreferenceRel
  have hex : ∃ a b : X, Order.StrictPart R a b ∧ R₀ b a := by
    by_contra hall
    push Not at hall
    apply hnot
    intro a b hab
    exact hR₀.strictPart_iff_not.mpr (hall a b hab)
  let B : Finset X := Finset.univ.filter fun b ↦ ∃ a : X, Order.StrictPart R a b ∧ R₀ b a
  have hBne : B.Nonempty := by
    obtain ⟨a, b, hab, hba⟩ := hex
    exact ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, hab, hba⟩⟩
  let flipR₀ : X → X → Prop := flip R₀
  have hflip : IsPreorder X flipR₀ :=
    { refl := fun a ↦ hR₀.isPreorder.refl a
      trans := fun _ _ _ h1 h2 ↦ hR₀.trans h2 h1 }
  obtain ⟨b0, hb0⟩ := hBne
  obtain ⟨y, hyB, hy_min⟩ := exists_mem_maximalElements_rel hflip hb0
  have hyB' := mem_maximalElements_iff.mp hyB
  obtain ⟨x, hxy_strict, hyx₀⟩ : ∃ x : X, Order.StrictPart R x y ∧ R₀ y x := by
    have := (Finset.mem_filter.mp hyB'.1).2
    exact this
  have hxy_ne : x ≠ y := fun heq ↦ Order.strictPart_irrefl R y (heq ▸ hxy_strict)
  have hy_min' : ∀ b ∈ B, R₀ b y := fun b hb ↦ by
    have hns : ¬ Order.StrictPart flipR₀ b y := hyB'.2 b hb
    rw [Order.strictPart_flip] at hns
    exact hR₀.not_strictPart_iff.mp hns
  let R₁ := pullDownRel R₀ x y
  have hR₁ : Order.IsPreferenceRel R₁ := pullDownRel_isPreferenceRel hR₀ x y
  have hR₁_ne : ∀ {a b : X}, a ≠ y → b ≠ y → (R₁ a b ↔ R₀ a b) :=
    fun ha hb ↦ mem_pullDownRel_iff_of_ne ha hb
  let A : Finset (Finset X) := Finset.univ.filter fun S ↦ y ∉ maximumElements S R₀
  let B1 : Finset (Finset X) :=
    Finset.univ.filter fun S ↦ maximumElements S R₀ = {y} ∧ ∃ z ∈ S, z ≠ y ∧ R₀ z x
  let B2 : Finset (Finset X) :=
    Finset.univ.filter fun S ↦ maximumElements S R₀ = {y} ∧ ¬ ∃ z ∈ S, z ≠ y ∧ R₀ z x
  let C1 : Finset (Finset X) :=
    Finset.univ.filter fun S ↦
      y ∈ maximumElements S R₀ ∧ maximumElements S R₀ ≠ {y} ∧ y ∈ maximalElements S R
  let C2 : Finset (Finset X) :=
    Finset.univ.filter fun S ↦
      y ∈ maximumElements S R₀ ∧ maximumElements S R₀ ≠ {y} ∧ y ∉ maximalElements S R
  have hA_eq : ∀ S ∈ A, maximumElements S R₁ = maximumElements S R₀ := by
    intro S hS
    have hy0 : y ∉ maximumElements S R₀ := (Finset.mem_filter.mp hS).2
    ext a
    simp only [mem_maximumElements_iff]
    constructor
    · rintro ⟨haS, ha1⟩
      have hay : a ≠ y := by
        intro hay
        subst a
        apply hy0
        refine mem_maximumElements_iff.mpr ⟨haS, fun z hz ↦ ?_⟩
        by_cases hzy : z = y
        · exact hzy ▸ hR₀.isPreorder.refl y
        · have hz1 := ha1 z hz
          simp only [R₁, pullDownRel, ↓reduceIte, hzy] at hz1
          exact hR₀.trans hyx₀ (Order.strictPart_iff.mp hz1).1
      refine ⟨haS, fun z hz ↦ ?_⟩
      by_cases hzy : z = y
      · subst z
        have hexw : ∃ w ∈ S, ¬ R₀ y w := by
          by_contra hall
          push Not at hall
          exact hy0 (mem_maximumElements_iff.mpr ⟨hz, hall⟩)
        obtain ⟨w, hwS, hw_not⟩ := hexw
        have hwy : w ≠ y := fun heq ↦ hw_not (heq ▸ hR₀.isPreorder.refl y)
        have hlt_wy : Order.StrictPart R₀ w y := hR₀.strictPart_iff_not.mpr hw_not
        have haw : R₀ a w := by
          have ha1w := ha1 w hwS
          rwa [hR₁_ne hay hwy] at ha1w
        exact hR₀.trans haw (Order.strictPart_iff.mp hlt_wy).1
      · have ha1z := ha1 z hz
        rwa [hR₁_ne hay hzy] at ha1z
    · rintro ⟨haS, ha0⟩
      have hay : a ≠ y := fun heq ↦ hy0 (heq ▸ mem_maximumElements_iff.mpr ⟨haS, ha0⟩)
      refine ⟨haS, fun z hz ↦ ?_⟩
      by_cases hzy : z = y
      · subst z
        have hexw : ∃ w ∈ S, ¬ R₀ y w := by
          by_contra hall
          push Not at hall
          exact hy0 (mem_maximumElements_iff.mpr ⟨hz, hall⟩)
        obtain ⟨w, hwS, hw_not⟩ := hexw
        have hlt_wy : Order.StrictPart R₀ w y := hR₀.strictPart_iff_not.mpr hw_not
        have haw : R₀ a w := ha0 w hwS
        have hax : R₀ a x :=
          hR₀.trans (hR₀.trans haw (Order.strictPart_iff.mp hlt_wy).1) hyx₀
        simpa [R₁, pullDownRel, hay] using hax
      · simpa [R₁, pullDownRel, hay, hzy] using ha0 z hz
  have hB2_eq : ∀ S ∈ B2, maximumElements S R₁ = maximumElements S R₀ := by
    intro S hS
    obtain ⟨h0eq, hno⟩ := (Finset.mem_filter.mp hS).2
    rw [h0eq]
    have hyS : y ∈ S := (mem_maximumElements_iff.mp (h0eq ▸ Finset.mem_singleton_self y)).1
    ext a
    simp only [mem_maximumElements_iff, Finset.mem_singleton]
    constructor
    · rintro ⟨haS, ha1⟩
      by_contra hay
      have ha1y := ha1 y hyS
      simp only [R₁, pullDownRel, hay, ↓reduceIte] at ha1y
      exact hno ⟨a, haS, hay, ha1y⟩
    · intro hay
      subst a
      refine ⟨hyS, fun z hz ↦ ?_⟩
      by_cases hzy : z = y
      · simp [R₁, pullDownRel, hzy]
      · simp only [R₁, pullDownRel, ↓reduceIte, hzy]
        exact hR₀.strictPart_iff_not.mpr fun hzx ↦ hno ⟨z, hz, hzy, hzx⟩
  have hB1_le : ∀ S ∈ B1, topDiffOn S R R₁ ≤ topDiffOn S R R₀ := by
    intro S hS
    obtain ⟨h0eq, z₀, hz₀S, hz₀y, hz₀x⟩ := (Finset.mem_filter.mp hS).2
    have hyS : y ∈ S := (mem_maximumElements_iff.mp (h0eq ▸ Finset.mem_singleton_self y)).1
    have hsub : maximumElements S R₁ ⊆ maximalElements S R := by
      intro a ha
      obtain ⟨haS, ha1⟩ := mem_maximumElements_iff.mp ha
      have hay : a ≠ y := by
        rintro rfl
        have hy1z := ha1 z₀ hz₀S
        simp only [R₁, pullDownRel, ↓reduceIte, hz₀y] at hy1z
        exact (Order.strictPart_iff.mp hy1z).2 hz₀x
      have hax : R₀ a x := by
        have ha1y := ha1 y hyS
        simpa [R₁, pullDownRel, hay] using ha1y
      refine mem_maximalElements_iff.mpr ⟨haS, fun b hb hba ↦ ?_⟩
      have haB : a ∈ B := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
        by_cases hby : b = y
        · subst b
          refine ⟨x, Order.strictPart_iff.mpr ⟨hR.trans _ _ _
            (Order.strictPart_iff.mp hxy_strict).1
            (Order.strictPart_iff.mp hba).1, fun haxR ↦ ?_⟩, hax⟩
          exact (Order.strictPart_iff.mp hba).2
            (hR.trans _ _ _ haxR (Order.strictPart_iff.mp hxy_strict).1)
        · have hab0 : R₀ a b := by
            have ha1b := ha1 b hb
            rwa [hR₁_ne hay hby] at ha1b
          exact ⟨b, hba, hab0⟩
      have hay0 : R₀ a y := hy_min' a haB
      have ha0 : a ∈ maximumElements S R₀ := by
        refine mem_maximumElements_iff.mpr ⟨haS, fun w hw ↦ ?_⟩
        by_cases hwy : w = y
        · exact hwy ▸ hay0
        · have ha1w := ha1 w hw
          rwa [hR₁_ne hay hwy] at ha1w
      rw [h0eq, Finset.mem_singleton] at ha0
      exact hay ha0
    exact topDiffOn_le_of_sub_eq_insert hR₀ hR₁ hsub h0eq hyS
  have hC_rel : ∀ S : Finset X, y ∈ maximumElements S R₀ → maximumElements S R₀ ≠ {y} →
      y ∉ maximumElements S R₁ ∧ maximumElements S R₀ = insert y (maximumElements S R₁) := by
    intro S hy0 hne
    have hne_exists : ∃ z ∈ maximumElements S R₀, z ≠ y := by
      by_contra hno
      push Not at hno
      apply hne
      ext z
      simp only [Finset.mem_singleton]
      exact ⟨fun hz ↦ hno z hz, fun hz ↦ hz ▸ hy0⟩
    obtain ⟨z₀, hz₀, hz₀y⟩ := hne_exists
    obtain ⟨hz₀S, hz₀_max⟩ := mem_maximumElements_iff.mp hz₀
    have hyS : y ∈ S := (mem_maximumElements_iff.mp hy0).1
    have hy0_max := (mem_maximumElements_iff.mp hy0).2
    have hz₀x : R₀ z₀ x := hR₀.trans (hz₀_max y hyS) hyx₀
    have hy1_notin : y ∉ maximumElements S R₁ := by
      intro hy1
      have hy1z := (mem_maximumElements_iff.mp hy1).2 z₀ hz₀S
      simp only [R₁, pullDownRel, ↓reduceIte, hz₀y] at hy1z
      exact (Order.strictPart_iff.mp hy1z).2 hz₀x
    refine ⟨hy1_notin, ?_⟩
    ext a
    simp only [Finset.mem_insert, mem_maximumElements_iff]
    constructor
    · rintro ⟨haS, ha0⟩
      by_cases hay : a = y
      · exact Or.inl hay
      · refine Or.inr ⟨haS, fun w hw ↦ ?_⟩
        by_cases hwy : w = y
        · subst w
          have haw : R₀ a y := ha0 y hyS
          have hax : R₀ a x := hR₀.trans haw hyx₀
          simpa [R₁, pullDownRel, hay] using hax
        · simpa [R₁, pullDownRel, hay, hwy] using ha0 w hw
    · rintro (rfl | ⟨haS, ha1⟩)
      · exact ⟨hyS, hy0_max⟩
      · have hay : a ≠ y := fun heq ↦ hy1_notin (heq ▸ mem_maximumElements_iff.mpr ⟨haS, ha1⟩)
        refine ⟨haS, fun w hw ↦ ?_⟩
        have haz₀ : R₀ a z₀ := by
          have ha1z := ha1 z₀ hz₀S
          rwa [hR₁_ne hay hz₀y] at ha1z
        exact hR₀.trans haz₀ (hz₀_max w hw)
  have hC1_eq : ∀ S ∈ C1, topDiffOn S R R₁ = topDiffOn S R R₀ + 1 := by
    intro S hS
    obtain ⟨hy0, hne, hyR⟩ := (Finset.mem_filter.mp hS).2
    obtain ⟨hy1, heq⟩ := hC_rel S hy0 hne
    exact (topDiffOn_of_insert_max hR₀ hR₁ hy1 heq).1 hyR
  have hC2_eq : ∀ S ∈ C2, topDiffOn S R R₀ = topDiffOn S R R₁ + 1 := by
    intro S hS
    obtain ⟨hy0, hne, hyR⟩ := (Finset.mem_filter.mp hS).2
    obtain ⟨hy1, heq⟩ := hC_rel S hy0 hne
    exact (topDiffOn_of_insert_max hR₀ hR₁ hy1 heq).2 hyR
  have hpart_diff : (topDiffDist R R₁ : ℤ) - topDiffDist R R₀ =
      (∑ S ∈ B1, ((topDiffOn S R R₁ : ℤ) - topDiffOn S R R₀)) +
        ((C1.card : ℤ) - C2.card) := by
    have hsplit : ∀ f : Finset X → ℤ,
        (∑ S : Finset X, f S) =
          (∑ S ∈ A, f S) + (∑ S ∈ B1, f S) + (∑ S ∈ B2, f S) +
            (∑ S ∈ C1, f S) + (∑ S ∈ C2, f S) := by
      intro f
      have hdisj : ∀ (U V : Finset (Finset X)),
          (∀ S, ¬ (S ∈ U ∧ S ∈ V)) → Disjoint U V := by
        intro U V huv
        rw [Finset.disjoint_left]
        intro S h1 h2
        exact huv S ⟨h1, h2⟩
      have hunion : A ∪ B1 ∪ B2 ∪ C1 ∪ C2 = Finset.univ := by
        ext S
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
          A, B1, B2, C1, C2]
        by_cases hy0 : y ∈ maximumElements S R₀
        · by_cases hsingle : maximumElements S R₀ = {y}
          · by_cases hexz : ∃ z ∈ S, z ≠ y ∧ R₀ z x
            · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨hsingle, hexz⟩)))
            · exact Or.inl (Or.inl (Or.inr ⟨hsingle, hexz⟩))
          · by_cases hyR : y ∈ maximalElements S R
            · exact Or.inl (Or.inr ⟨hy0, hsingle, hyR⟩)
            · exact Or.inr ⟨hy0, hsingle, hyR⟩
        · exact Or.inl (Or.inl (Or.inl (Or.inl hy0)))
      have hdisj1 : Disjoint A B1 := hdisj _ _ fun S ⟨h1, h2⟩ ↦ by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, A, B1] at h1 h2
        exact h1 (h2.1 ▸ Finset.mem_singleton_self y)
      have hdisj2 : Disjoint (A ∪ B1) B2 := hdisj _ _ fun S ⟨h1, h2⟩ ↦ by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          A, B1, B2] at h1 h2
        rcases h1 with hA | ⟨_, hB1⟩
        · exact hA (h2.1 ▸ Finset.mem_singleton_self y)
        · exact h2.2 hB1
      have hdisj3 : Disjoint (A ∪ B1 ∪ B2) C1 := hdisj _ _ fun S ⟨h1, h2⟩ ↦ by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          A, B1, B2, C1] at h1 h2
        rcases h1 with (hA | ⟨hB1, _⟩) | ⟨hB2, _⟩
        · exact hA h2.1
        · exact h2.2.1 hB1
        · exact h2.2.1 hB2
      have hdisj4 : Disjoint (A ∪ B1 ∪ B2 ∪ C1) C2 := hdisj _ _ fun S ⟨h1, h2⟩ ↦ by
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
          A, B1, B2, C1, C2] at h1 h2
        rcases h1 with ((hA | ⟨hB1, _⟩) | ⟨hB2, _⟩) | ⟨_, _, hC1R⟩
        · exact hA h2.1
        · exact h2.2.1 hB1
        · exact h2.2.1 hB2
        · exact h2.2.2 hC1R
      rw [← hunion, Finset.sum_union hdisj4, Finset.sum_union hdisj3,
        Finset.sum_union hdisj2, Finset.sum_union hdisj1]
    have hcast : ∀ (s : Finset (Finset X)) (g : Finset X → ℕ),
        ((∑ S ∈ s, g S : ℕ) : ℤ) = ∑ S ∈ s, (g S : ℤ) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [topDiffDist_eq_sum, topDiffDist_eq_sum, hcast Finset.univ _, hcast Finset.univ _,
      ← Finset.sum_sub_distrib, hsplit]
    have hA_zero : ∑ S ∈ A, ((topDiffOn S R R₁ : ℤ) - topDiffOn S R R₀) = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      rw [topDiffOn_eq_card_symmDiff, topDiffOn_eq_card_symmDiff,
        ← maximumElements_eq_maximalElements_of_isPreferenceRel hR₁,
        ← maximumElements_eq_maximalElements_of_isPreferenceRel hR₀, hA_eq S hS, sub_self]
    have hB2_zero : ∑ S ∈ B2, ((topDiffOn S R R₁ : ℤ) - topDiffOn S R R₀) = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      rw [topDiffOn_eq_card_symmDiff, topDiffOn_eq_card_symmDiff,
        ← maximumElements_eq_maximalElements_of_isPreferenceRel hR₁,
        ← maximumElements_eq_maximalElements_of_isPreferenceRel hR₀, hB2_eq S hS, sub_self]
    have hC1_sum : ∑ S ∈ C1, ((topDiffOn S R R₁ : ℤ) - topDiffOn S R R₀) = C1.card := by
      calc
        ∑ S ∈ C1, ((topDiffOn S R R₁ : ℤ) - topDiffOn S R R₀)
            = ∑ _S ∈ C1, (1 : ℤ) := Finset.sum_congr rfl fun S hS ↦ by
              have := hC1_eq S hS; omega
        _ = C1.card := by simp
    have hC2_sum : ∑ S ∈ C2, ((topDiffOn S R R₁ : ℤ) - topDiffOn S R R₀) = -C2.card := by
      calc
        ∑ S ∈ C2, ((topDiffOn S R R₁ : ℤ) - topDiffOn S R R₀)
            = ∑ _S ∈ C2, (-1 : ℤ) := Finset.sum_congr rfl fun S hS ↦ by
              have := hC2_eq S hS; omega
        _ = -C2.card := by simp
    rw [hA_zero, hB2_zero, hC1_sum, hC2_sum]
    omega
  have hC1_le_C2 : C1.card ≤ C2.card := by
    refine Finset.card_le_card_of_injOn (insert x) (fun S hS ↦ ?_) (fun S₁ hS₁ S₂ hS₂ heq ↦ ?_)
    · obtain ⟨hy0, hne, hyR⟩ := (Finset.mem_filter.mp hS).2
      have hx_notin : x ∉ S := fun hxS ↦
        (mem_maximalElements_iff.mp hyR).2 x hxS hxy_strict
      have hne_ex : ∃ z ∈ maximumElements S R₀, z ≠ y := by
        by_contra hno
        push Not at hno
        exact hne (Finset.Subset.antisymm (fun z hz ↦ Finset.mem_singleton.mpr (hno z hz))
          (Finset.singleton_subset_iff.mpr hy0))
      obtain ⟨z₀, hz₀, hz₀y⟩ := hne_ex
      have hyS : y ∈ S := (mem_maximumElements_iff.mp hy0).1
      have hy_max : ∀ w ∈ S, R₀ y w := (mem_maximumElements_iff.mp hy0).2
      have hz₀_max : ∀ w ∈ S, R₀ z₀ w := (mem_maximumElements_iff.mp hz₀).2
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩)
      · refine mem_maximumElements_iff.mpr ⟨Finset.mem_insert_of_mem hyS, fun w hw ↦ ?_⟩
        rcases Finset.mem_insert.mp hw with rfl | hwS
        · exact hyx₀
        · exact hy_max w hwS
      · intro heq_sing
        have hz_in : z₀ ∈ maximumElements (insert x S) R₀ := by
          refine mem_maximumElements_iff.mpr ⟨Finset.mem_insert_of_mem
            (mem_maximumElements_iff.mp hz₀).1, fun w hw ↦ ?_⟩
          rcases Finset.mem_insert.mp hw with rfl | hwS
          · exact hR₀.trans (hz₀_max y hyS) hyx₀
          · exact hz₀_max w hwS
        rw [heq_sing, Finset.mem_singleton] at hz_in
        exact hz₀y hz_in
      · intro hyR_ins
        exact (mem_maximalElements_iff.mp hyR_ins).2 x (Finset.mem_insert_self x S) hxy_strict
    · have hx1 : x ∉ S₁ := fun hxS ↦
        (mem_maximalElements_iff.mp (Finset.mem_filter.mp hS₁).2.2.2).2 x hxS hxy_strict
      have hx2 : x ∉ S₂ := fun hxS ↦
        (mem_maximalElements_iff.mp (Finset.mem_filter.mp hS₂).2.2.2).2 x hxS hxy_strict
      have h1 := congrArg (fun T : Finset X ↦ T.erase x) heq
      simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using h1
  have hB1_le_zero : ∑ S ∈ B1, ((topDiffOn S R R₁ : ℤ) - topDiffOn S R R₀) ≤ 0 := by
    refine Finset.sum_nonpos fun S hS ↦ ?_
    have := hB1_le S hS
    omega
  have hlt : topDiffDist R R₁ < topDiffDist R R₀ := by
    by_cases hlt_yx : Order.StrictPart R₀ y x
    · have hxy_B1 : ({x, y} : Finset X) ∈ B1 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, x, Finset.mem_insert_self x {y},
          hxy_ne, hR₀.isPreorder.refl x⟩
        ext a
        simp only [mem_maximumElements_iff, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hax | hay, ha⟩
          · subst a
            exact False.elim ((Order.strictPart_iff.mp hlt_yx).2 (ha y (Or.inr rfl)))
          · exact hay
        · intro hay
          subst a
          refine ⟨Or.inr rfl, ?_⟩
          rintro b (hbx | hby)
          · subst b; exact hyx₀
          · subst b; exact hR₀.isPreorder.refl y
      have h0_xy : topDiffOn ({x, y} : Finset X) R R₀ = 2 := by
        rw [topDiffOn_eq_card_symmDiff,
          ← maximumElements_eq_maximalElements_of_isPreferenceRel hR₀]
        have hM : maximalElements ({x, y} : Finset X) R = {x} := by
          ext a
          simp only [mem_maximalElements_iff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hax | hay, ha⟩
            · exact hax
            · subst a; exact False.elim (ha x (Or.inl rfl) hxy_strict)
          · intro hax
            subst a
            refine ⟨Or.inl rfl, fun z hz hzx ↦ ?_⟩
            rcases hz with hzx' | hzy'
            · subst z; exact Order.strictPart_irrefl R x hzx
            · subst z
              exact (Order.strictPart_iff.mp hxy_strict).2 (Order.strictPart_iff.mp hzx).1
        have hm0 : maximumElements ({x, y} : Finset X) R₀ = {y} := by
          ext a
          simp only [mem_maximumElements_iff, Finset.mem_insert, Finset.mem_singleton]
          constructor
          · rintro ⟨hax | hay, ha⟩
            · subst a
              exact False.elim ((Order.strictPart_iff.mp hlt_yx).2 (ha y (Or.inr rfl)))
            · exact hay
          · intro hay
            subst a
            refine ⟨Or.inr rfl, fun z hz ↦ ?_⟩
            rcases hz with hzx | hzy
            · subst z; exact hyx₀
            · subst z; exact hR₀.isPreorder.refl y
        rw [hM, hm0]
        have hsym : ({x} : Finset X) ∆ {y} = {x, y} := by
          ext a
          simp only [Finset.mem_symmDiff, Finset.mem_insert, Finset.mem_singleton]
          by_cases hax : a = x <;> simp [hax, hxy_ne]
        rw [hsym, Finset.card_pair hxy_ne]
      have h1_xy : topDiffOn ({x, y} : Finset X) R R₁ = 0 := by
        rw [topDiffOn_eq_zero_iff, ← maximumElements_eq_maximalElements_of_isPreferenceRel hR₁]
        ext a
        simp only [mem_maximumElements_iff, mem_maximalElements_iff, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨hax | hay, ha⟩
          · subst a
            refine ⟨Or.inl rfl, fun z hz ↦ ?_⟩
            rcases hz with hzx | hzy
            · subst z; exact hR₁.isPreorder.refl x
            · subst z
              simp only [R₁, pullDownRel, hxy_ne, ↓reduceIte]
              exact hR₀.isPreorder.refl x
          · subst a; exact False.elim (ha x (Or.inl rfl) hxy_strict)
        · rintro ⟨hax | hay, ha⟩
          · subst a
            refine ⟨Or.inl rfl, fun z hz hzx ↦ ?_⟩
            rcases hz with hzx' | hzy'
            · subst z; exact Order.strictPart_irrefl R x hzx
            · subst z
              exact (Order.strictPart_iff.mp hxy_strict).2 (Order.strictPart_iff.mp hzx).1
          · subst a
            exfalso
            have hy1x := ha x (Or.inl rfl)
            simp only [R₁, pullDownRel, ↓reduceIte, hxy_ne] at hy1x
            exact Order.strictPart_irrefl R₀ x hy1x
      have hterm : ((topDiffOn ({x, y} : Finset X) R R₁ : ℤ) -
          topDiffOn ({x, y} : Finset X) R R₀) ≤ -2 := by
        rw [h0_xy, h1_xy]; omega
      have hsum_neg : ∑ S ∈ B1, ((topDiffOn S R R₁ : ℤ) - topDiffOn S R R₀) ≤ -2 := by
        rw [← Finset.add_sum_erase B1 _ hxy_B1]
        have hrest : ∑ S ∈ B1.erase {x, y}, ((topDiffOn S R R₁ : ℤ) - topDiffOn S R R₀) ≤ 0 := by
          refine Finset.sum_nonpos fun S hS ↦ ?_
          have := hB1_le S (Finset.mem_of_mem_erase hS)
          omega
        omega
      omega
    · have hxy₀ : R₀ x y := hR₀.not_strictPart_iff.mp hlt_yx
      have hxy_C2 : ({x, y} : Finset X) ∈ C2 := by
        refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
        · refine mem_maximumElements_iff.mpr
            ⟨Finset.mem_insert_of_mem (Finset.mem_singleton_self y), fun z hz ↦ ?_⟩
          rcases Finset.mem_insert.mp hz with hzx | hz
          · subst z; exact hyx₀
          · rw [Finset.mem_singleton.mp hz]; exact hR₀.isPreorder.refl y
        · intro heq
          have hx_max : x ∈ maximumElements ({x, y} : Finset X) R₀ := by
            refine mem_maximumElements_iff.mpr ⟨Finset.mem_insert_self x {y}, fun z hz ↦ ?_⟩
            rcases Finset.mem_insert.mp hz with hzx | hz
            · subst z; exact hR₀.isPreorder.refl x
            · rw [Finset.mem_singleton.mp hz]; exact hxy₀
          rw [heq, Finset.mem_singleton] at hx_max
          exact hxy_ne hx_max
        · intro hyR
          exact (mem_maximalElements_iff.mp hyR).2 x (Finset.mem_insert_self x {y}) hxy_strict
      have hnot_img : ∀ S ∈ C1, insert x S ≠ ({x, y} : Finset X) := by
        intro S hS heq
        have hy0 := (Finset.mem_filter.mp hS).2.1
        have hne := (Finset.mem_filter.mp hS).2.2.1
        have hyR := (Finset.mem_filter.mp hS).2.2.2
        have hx_notin : x ∉ S := fun hxS ↦
          (mem_maximalElements_iff.mp hyR).2 x hxS hxy_strict
        have hS_eq : S = {y} := by
          have := congrArg (fun T : Finset X ↦ T.erase x) heq
          rw [Finset.erase_insert hx_notin] at this
          simpa [Finset.erase_insert (show x ∉ ({y} : Finset X) by simp [hxy_ne])] using this
        subst hS_eq
        apply hne
        ext z
        simp only [mem_maximumElements_iff, Finset.mem_singleton]
        exact ⟨fun hz ↦ hz.1, fun hz ↦ ⟨hz, fun w hw ↦ by subst z w; exact hR₀.isPreorder.refl y⟩⟩
      have hC1_lt : C1.card < C2.card := by
        let img := C1.image (insert x)
        have himg_sub : img ⊆ C2.erase {x, y} := by
          intro T hT
          obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp hT
          refine Finset.mem_erase.mpr ⟨hnot_img S hS, ?_⟩
          obtain ⟨hy0, hne, hyR⟩ := (Finset.mem_filter.mp hS).2
          have hx_notin : x ∉ S := fun hxS ↦
            (mem_maximalElements_iff.mp hyR).2 x hxS hxy_strict
          have hne_ex : ∃ z ∈ maximumElements S R₀, z ≠ y := by
            by_contra hno
            push Not at hno
            exact hne (Finset.Subset.antisymm (fun z hz ↦ Finset.mem_singleton.mpr (hno z hz))
              (Finset.singleton_subset_iff.mpr hy0))
          obtain ⟨z₀, hz₀, hz₀y⟩ := hne_ex
          have hyS : y ∈ S := (mem_maximumElements_iff.mp hy0).1
          have hy_max : ∀ w ∈ S, R₀ y w := (mem_maximumElements_iff.mp hy0).2
          have hz₀_max : ∀ w ∈ S, R₀ z₀ w := (mem_maximumElements_iff.mp hz₀).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_, ?_⟩
          · refine mem_maximumElements_iff.mpr ⟨Finset.mem_insert_of_mem hyS, fun w hw ↦ ?_⟩
            rcases Finset.mem_insert.mp hw with rfl | hwS
            · exact hyx₀
            · exact hy_max w hwS
          · intro heq_sing
            have hz_in : z₀ ∈ maximumElements (insert x S) R₀ := by
              refine mem_maximumElements_iff.mpr ⟨Finset.mem_insert_of_mem
                (mem_maximumElements_iff.mp hz₀).1, fun w hw ↦ ?_⟩
              rcases Finset.mem_insert.mp hw with rfl | hwS
              · exact hR₀.trans (hz₀_max y hyS) hyx₀
              · exact hz₀_max w hwS
            rw [heq_sing, Finset.mem_singleton] at hz_in
            exact hz₀y hz_in
          · intro hyR_ins
            exact (mem_maximalElements_iff.mp hyR_ins).2 x (Finset.mem_insert_self x S)
              hxy_strict
        have hinj : Set.InjOn (insert x) (C1 : Set (Finset X)) := by
          intro S₁ hS₁ S₂ hS₂ heq
          have hx1 : x ∉ S₁ := fun hxS ↦
            (mem_maximalElements_iff.mp (Finset.mem_filter.mp hS₁).2.2.2).2 x hxS hxy_strict
          have hx2 : x ∉ S₂ := fun hxS ↦
            (mem_maximalElements_iff.mp (Finset.mem_filter.mp hS₂).2.2.2).2 x hxS hxy_strict
          have h1 := congrArg (fun T : Finset X ↦ T.erase x) heq
          simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using h1
        have h1 : C1.card = img.card := (Finset.card_image_of_injOn hinj).symm
        have h2 : img.card ≤ (C2.erase {x, y}).card := Finset.card_le_card himg_sub
        have h3 : (C2.erase {x, y}).card + 1 = C2.card := Finset.card_erase_add_one hxy_C2
        omega
      omega
  have hle : topDiffDist R R₀ ≤ topDiffDist R R₁ := h0.dist_le hR₁
  omega

end MaximalCompletionProof

end Papers.arxiv_2311_06641
