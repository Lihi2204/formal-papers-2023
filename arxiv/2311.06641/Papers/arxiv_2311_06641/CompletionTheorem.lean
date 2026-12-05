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

public import Papers.arxiv_2311_06641.MaximalCompletion

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Powerset

/-!
# Best Complete Approximations are Maximal Completions (Lemma A.2 and Theorem 2)

This module formalizes Lemma A.2 and Theorem 2 of Nishimura and Ok, "Best Complete
Approximations of Preference Relations" (`arXiv:2311.06641v1`, Section 4.1 and Appendix
Section 7.1), proving that every best complete approximation of a finite preorder preserves
indifference and is a maximal completion.

## Main declarations

- `Papers.arxiv_2311_06641.antisymmRel_le_of_isBestCompleteApprox` (Lemma A.2)
- `Papers.arxiv_2311_06641.IsBestCompleteApprox.isCompletion`
- `Papers.arxiv_2311_06641.IsBestCompleteApprox.isMaximalCompletion` (Theorem 2)

## Source correspondence

- `main.tex` (Lemma A.2, lines 2416–2667):
  `antisymmRel_le_of_isBestCompleteApprox`.
- `main.tex` (Theorem 2, lines 1131–1133, 2671–2702):
  `IsBestCompleteApprox.isCompletion`, `IsBestCompleteApprox.isMaximalCompletion`.

## Formalization Notes

None for the declarations in this module (the Appendix typo at `main.tex:2591` writing
$\mathcal{A}$ instead of $\mathcal{A}'$ is harmless in the partition for $\succsim_2$).
-/

public section

namespace Papers.arxiv_2311_06641

open Finset
open scoped symmDiff

section CompletionTheoremProof

private lemma topDiffOn_eq_card_sdiff {X : Type*} {R Q : X → X → Prop}
    (hQ : Order.IsPreferenceRel Q) {S : Finset X}
    (hsub : maximumElements S Q ⊆ maximalElements S R) :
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

private lemma maximumElements_invImage_shift_subset {X : Type*} {R R₀ : X → X → Prop}
    (hR : IsPreorder X R) (hA1 : Order.StrictPart R ≤ Order.StrictPart R₀)
    {u v : X} (huv : AntisymmRel R u v) {f : X → X}
    (hfu : f u = v) (hfne : ∀ a, a ≠ u → f a = a) (S : Finset X) :
    maximumElements S (InvImage R₀ f) ⊆ maximalElements S R := by
  classical
  intro a ha
  obtain ⟨haS, haQ⟩ := mem_maximumElements_iff.mp ha
  refine mem_maximalElements_iff.mpr ⟨haS, fun b hb hba ↦ ?_⟩
  have hfab : R₀ (f a) (f b) := haQ b hb
  by_cases hau : a = u
  · subst a
    have hbu : b ≠ u := fun heq ↦ Order.strictPart_irrefl R u (heq ▸ hba)
    have hba' := Order.strictPart_iff.mp hba
    have hbv : Order.StrictPart R b v :=
      Order.strictPart_iff.mpr
        ⟨hR.trans _ _ _ hba'.1 huv.1, fun hvb ↦ hba'.2 (hR.trans _ _ _ huv.1 hvb)⟩
    have hbv₀ := Order.strictPart_iff.mp (hA1 b v hbv)
    rw [hfu, hfne b hbu] at hfab
    exact hbv₀.2 hfab
  · by_cases hbu : b = u
    · subst b
      have hba' := Order.strictPart_iff.mp hba
      have hva : Order.StrictPart R v a :=
        Order.strictPart_iff.mpr
          ⟨hR.trans _ _ _ huv.2 hba'.1, fun hav ↦ hba'.2 (hR.trans _ _ _ hav huv.2)⟩
      have hva₀ := Order.strictPart_iff.mp (hA1 v a hva)
      rw [hfne a hau, hfu] at hfab
      exact hva₀.2 hfab
    · have hba₀ := Order.strictPart_iff.mp (hA1 b a hba)
      rw [hfne a hau, hfne b hbu] at hfab
      exact hba₀.2 hfab

private lemma maximumElements_eq_of_not_mem_or_singleton {X : Type*}
    {R₀ : X → X → Prop} (hR₀ : Order.IsPreferenceRel R₀) (u v : X)
    {f : X → X} (hfu : f u = v) (hfne : ∀ a, a ≠ u → f a = a)
    {S : Finset X} (hS : u ∉ S ∨ S = {u}) :
    maximumElements S (InvImage R₀ f) = maximumElements S R₀ := by
  classical
  rcases hS with hu | rfl
  · ext a
    simp only [mem_maximumElements_iff]
    constructor <;> rintro ⟨haS, ha⟩ <;> refine ⟨haS, fun w hw ↦ ?_⟩
    · have hau : a ≠ u := fun h ↦ hu (h ▸ haS)
      have hwu : w ≠ u := fun h ↦ hu (h ▸ hw)
      have hraw := ha w hw
      simp only [InvImage] at hraw
      rw [hfne a hau, hfne w hwu] at hraw
      exact hraw
    · have hau : a ≠ u := fun h ↦ hu (h ▸ haS)
      have hwu : w ≠ u := fun h ↦ hu (h ▸ hw)
      simp only [InvImage]
      rw [hfne a hau, hfne w hwu]
      exact ha w hw
  · ext a
    simp only [mem_maximumElements_iff, Finset.mem_singleton]
    constructor <;> rintro ⟨hau, _⟩ <;> subst a <;> refine ⟨rfl, fun w hw ↦ ?_⟩ <;>
      subst w
    · exact hR₀.refl u
    · simp only [InvImage]; rw [hfu]; exact hR₀.refl v

private lemma maximumElements_insert_eq_of_strict {X : Type*} [DecidableEq X]
    {Q : X → X → Prop} (hQ : Order.IsPreferenceRel Q) {S : Finset X} {u m : X}
    (hm : m ∈ maximumElements S Q) (hmu : Order.StrictPart Q m u) :
    maximumElements (insert u S) Q = maximumElements S Q := by
  obtain ⟨hmS, _⟩ := mem_maximumElements_iff.mp hm
  have hmu' := Order.strictPart_iff.mp hmu
  ext a
  simp only [mem_maximumElements_iff, Finset.mem_insert]
  constructor
  · rintro ⟨hau | haS, ha⟩
    · subst a; exact False.elim (hmu'.2 (ha m (Or.inr hmS)))
    · exact ⟨haS, fun w hw ↦ ha w (Or.inr hw)⟩
  · rintro ⟨haS, ha⟩
    refine ⟨Or.inr haS, fun w hw ↦ ?_⟩
    rcases hw with hwu | hwS
    · subst w; exact hQ.trans (ha m hmS) hmu'.1
    · exact ha w hwS

private lemma maximumElements_insert_eq_insert_of_antisymm {X : Type*} [DecidableEq X]
    {Q : X → X → Prop} (hQ : Order.IsPreferenceRel Q) {S : Finset X} {u m : X}
    (hm : m ∈ maximumElements S Q) (hmu : AntisymmRel Q m u) :
    maximumElements (insert u S) Q = insert u (maximumElements S Q) := by
  obtain ⟨hmS, hm_max⟩ := mem_maximumElements_iff.mp hm
  ext a
  simp only [Finset.mem_insert, mem_maximumElements_iff]
  constructor
  · rintro ⟨hau | haS, ha⟩
    · exact Or.inl hau
    · exact Or.inr ⟨haS, fun w hw ↦ ha w (Or.inr hw)⟩
  · rintro (hau | ⟨haS, ha⟩)
    · subst a
      refine ⟨Or.inl rfl, fun w hw ↦ ?_⟩
      rcases hw with hwu | hwS
      · subst w; exact hQ.refl u
      · exact hQ.trans hmu.2 (hm_max w hwS)
    · refine ⟨Or.inr haS, fun w hw ↦ ?_⟩
      rcases hw with hwu | hwS
      · subst w; exact hQ.trans (ha m hmS) hmu.1
      · exact ha w hwS

private lemma maximumElements_insert_eq_singleton_of_strict {X : Type*} [DecidableEq X]
    {Q : X → X → Prop} (hQ : Order.IsPreferenceRel Q) {S : Finset X} {u m : X}
    (hm : m ∈ maximumElements S Q) (hum : Order.StrictPart Q u m) :
    maximumElements (insert u S) Q = {u} := by
  obtain ⟨hmS, hm_max⟩ := mem_maximumElements_iff.mp hm
  have hum' := Order.strictPart_iff.mp hum
  ext a
  simp only [mem_maximumElements_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hau | haS, ha⟩
    · exact hau
    · exact False.elim (hum'.2 (hQ.trans (hm_max a haS) (ha u (Or.inl rfl))))
  · intro hau
    subst a
    refine ⟨Or.inl rfl, fun w hw ↦ ?_⟩
    rcases hw with hwu | hwS
    · subst w; exact hQ.refl u
    · exact hQ.trans hum'.1 (hm_max w hwS)

private lemma sum_univ_eq_add_sum_insert_mem {X : Type*} [Fintype X] [DecidableEq X]
    (u : X) (g : Finset X → ℤ) :
    (∑ S : Finset X, g S) =
      (∑ S ∈ Finset.univ.filter fun S : Finset X ↦ u ∉ S ∨ S = {u}, g S) +
        ∑ S ∈ Finset.univ.filter fun S : Finset X ↦ S.Nonempty ∧ u ∉ S, g (insert u S) := by
  let A : Finset (Finset X) := Finset.univ.filter fun S ↦ u ∉ S ∨ S = {u}
  let B : Finset (Finset X) := Finset.univ.filter fun S ↦ S.Nonempty ∧ u ∉ S
  have hdisj : Disjoint A (B.image (insert u)) := by
    rw [Finset.disjoint_left]
    intro S hSA hSB
    obtain ⟨T, hTB, rfl⟩ := Finset.mem_image.mp hSB
    obtain ⟨⟨z, hz⟩, huT⟩ := (Finset.mem_filter.mp hTB).2
    have hzu : z ≠ u := fun h ↦ huT (h ▸ hz)
    rcases (Finset.mem_filter.mp hSA).2 with hnot | heq
    · exact hnot (Finset.mem_insert_self u T)
    · have hz_in : z ∈ ({u} : Finset X) := heq ▸ Finset.mem_insert_of_mem hz
      exact hzu (Finset.mem_singleton.mp hz_in)
  have hunion : A ∪ B.image (insert u) = Finset.univ := by
    ext S
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true, A, B]
    by_cases huS : u ∈ S
    · by_cases hsingle : S = {u}
      · exact Or.inl (Or.inr hsingle)
      · right
        refine ⟨S.erase u, ⟨?_, Finset.notMem_erase u S⟩, Finset.insert_erase huS⟩
        by_contra hne
        rw [Finset.not_nonempty_iff_eq_empty] at hne
        apply hsingle
        rw [← Finset.insert_erase huS, hne]
        simp
    · exact Or.inl (Or.inl huS)
  have hinj : Set.InjOn (insert u) (B : Set (Finset X)) := by
    intro S₁ hS₁ S₂ hS₂ heq
    have hu1 : u ∉ S₁ := (Finset.mem_filter.mp (Finset.mem_coe.mp hS₁)).2.2
    have hu2 : u ∉ S₂ := (Finset.mem_filter.mp (Finset.mem_coe.mp hS₂)).2.2
    have h1 := congrArg (fun T : Finset X ↦ T.erase u) heq
    simp only [Finset.erase_insert hu1, Finset.erase_insert hu2] at h1
    exact h1
  have hsum : (∑ S : Finset X, g S) = (∑ S ∈ A, g S) + ∑ S ∈ B, g (insert u S) := by
    rw [← hunion, Finset.sum_union hdisj, Finset.sum_image hinj]
  exact hsum

private lemma card_filter_subset_union_inter_nonempty {X : Type*} [Fintype X] [DecidableEq X]
    {U V : Finset X} (hUV : Disjoint U V) :
    (Finset.univ.filter fun S : Finset X ↦ S ⊆ U ∪ V ∧ (S ∩ U).Nonempty).card =
      (2 ^ U.card - 1) * 2 ^ V.card := by
  have hfilt :
      (Finset.univ.filter fun S : Finset X ↦ S ⊆ U ∪ V ∧ (S ∩ U).Nonempty) =
        (U ∪ V).powerset \ V.powerset := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
      Finset.mem_powerset]
    constructor
    · rintro ⟨hsub, a, ha⟩
      rw [Finset.mem_inter] at ha
      exact ⟨hsub, fun hSV ↦ Finset.disjoint_left.mp hUV ha.2 (hSV ha.1)⟩
    · rintro ⟨hsub, hnot⟩
      obtain ⟨a, haS, haV⟩ := Finset.not_subset.mp hnot
      have haU : a ∈ U := (Finset.mem_union.mp (hsub haS)).elim id fun h ↦ False.elim (haV h)
      exact ⟨hsub, a, Finset.mem_inter.mpr ⟨haS, haU⟩⟩
  have hsub : V.powerset ⊆ (U ∪ V).powerset := fun S hS ↦
    Finset.mem_powerset.mpr ((Finset.mem_powerset.mp hS).trans Finset.subset_union_right)
  have hsub_mul : (2 ^ U.card - 1) * 2 ^ V.card = 2 ^ U.card * 2 ^ V.card - 2 ^ V.card := by
    rw [Nat.sub_mul, one_mul]
  rw [hfilt, Finset.card_sdiff_of_subset hsub, Finset.card_powerset, Finset.card_powerset,
    Finset.card_union_of_disjoint hUV, pow_add, hsub_mul]

private lemma partition_five_of_isPreferenceRel {X : Type*} {R₀ : X → X → Prop}
    (hR₀ : Order.IsPreferenceRel R₀) {x y m : X} :
    Order.StrictPart R₀ m x ∨ AntisymmRel R₀ m x ∨
      (Order.StrictPart R₀ x m ∧ Order.StrictPart R₀ m y) ∨
      AntisymmRel R₀ m y ∨ Order.StrictPart R₀ y m := by
  by_cases hmx : Order.StrictPart R₀ m x
  · exact Or.inl hmx
  · by_cases hxm : Order.StrictPart R₀ x m
    · by_cases hmy : Order.StrictPart R₀ m y
      · exact Or.inr (Or.inr (Or.inl ⟨hxm, hmy⟩))
      · by_cases hym : Order.StrictPart R₀ y m
        · exact Or.inr (Or.inr (Or.inr (Or.inr hym)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl
            ⟨hR₀.not_strictPart_iff.mp hym, hR₀.not_strictPart_iff.mp hmy⟩)))
    · exact Or.inr (Or.inl ⟨hR₀.not_strictPart_iff.mp hxm, hR₀.not_strictPart_iff.mp hmx⟩)

private lemma pullDown_insert_card_diff {X : Type*} [DecidableEq X] {R₀ : X → X → Prop}
    (hR₀ : Order.IsPreferenceRel R₀) {x y : X} (hxy : Order.StrictPart R₀ x y)
    {S : Finset X} (hSne : S.Nonempty) (hxS : x ∉ S)
    {p q : Prop} [Decidable p] [Decidable q]
    (hp : p ↔ ∃ m ∈ maximumElements S R₀,
      AntisymmRel R₀ m x ∨ (Order.StrictPart R₀ x m ∧ Order.StrictPart R₀ m y))
    (hq : q ↔ ∃ m ∈ maximumElements S R₀,
      (Order.StrictPart R₀ x m ∧ Order.StrictPart R₀ m y) ∨ AntisymmRel R₀ m y)
    {f : X → X} (hfx : f x = y) (hfne : ∀ a, a ≠ x → f a = a) :
    ((maximumElements (insert x S) R₀).card : ℤ) -
        (maximumElements (insert x S) (InvImage R₀ f)).card =
      (if p then (1 : ℤ) else 0) -
      (if q then ((maximumElements S R₀).card : ℤ) else 0) := by
  classical
  let R₁ : X → X → Prop := InvImage R₀ f
  have hR₁ : Order.IsPreferenceRel R₁ :=
    ⟨fun a b ↦ hR₀.complete (f a) (f b), fun _ _ _ h1 h2 ↦ hR₀.trans h1 h2⟩
  obtain ⟨m, hm⟩ := maximumElements_nonempty_of_isPreferenceRel hR₀ hSne
  have hmS : m ∈ S := (mem_maximumElements_iff.mp hm).1
  have hm_max := (mem_maximumElements_iff.mp hm).2
  have hmx_ne : m ≠ x := fun h ↦ hxS (h ▸ hmS)
  have hm_equiv : ∀ a ∈ maximumElements S R₀, AntisymmRel R₀ a m := fun a ha ↦
    ⟨(mem_maximumElements_iff.mp ha).2 m hmS, hm_max a (mem_maximumElements_iff.mp ha).1⟩
  have hS_eq : maximumElements S R₁ = maximumElements S R₀ :=
    maximumElements_eq_of_not_mem_or_singleton hR₀ x y hfx hfne (Or.inl hxS)
  have hm1 : m ∈ maximumElements S R₁ := hS_eq ▸ hm
  have hx_notin_max : x ∉ maximumElements S R₀ :=
    fun h ↦ hxS (mem_maximumElements_iff.mp h).1
  have hR1_my : Order.StrictPart R₁ m x ↔ Order.StrictPart R₀ m y := by
    rw [Order.strictPart_iff, Order.strictPart_iff]
    simp only [R₁, InvImage]
    rw [hfne m hmx_ne, hfx]
  have hR1_sim : AntisymmRel R₁ m x ↔ AntisymmRel R₀ m y := by
    simp only [AntisymmRel, R₁, InvImage]
    rw [hfne m hmx_ne, hfx]
  have hR1_ym : Order.StrictPart R₁ x m ↔ Order.StrictPart R₀ y m := by
    rw [Order.strictPart_iff, Order.strictPart_iff]
    simp only [R₁, InvImage]
    rw [hfx, hfne m hmx_ne]
  rcases partition_five_of_isPreferenceRel hR₀ (x := x) (y := y) (m := m) with
    h1 | h2 | ⟨h3a, h3b⟩ | h4 | h5
  · have hmy : Order.StrictPart R₀ m y := hR₀.strictPart_trans h1 hxy
    have h0eq := maximumElements_insert_eq_of_strict hR₀ hm h1
    have h1eq := maximumElements_insert_eq_of_strict hR₁ hm1 (hR1_my.mpr hmy)
    have hno1 : ¬ ∃ a ∈ maximumElements S R₀,
        AntisymmRel R₀ a x ∨ (Order.StrictPart R₀ x a ∧ Order.StrictPart R₀ a y) := by
      rintro ⟨a, ha, hax | ⟨hxa, _⟩⟩
      · exact (Order.strictPart_iff.mp h1).2 (hR₀.trans hax.2 (hm_equiv a ha).1)
      · exact (Order.strictPart_iff.mp h1).2
          (hR₀.trans (Order.strictPart_iff.mp hxa).1 (hm_equiv a ha).1)
    have hno2 : ¬ ∃ a ∈ maximumElements S R₀,
        (Order.StrictPart R₀ x a ∧ Order.StrictPart R₀ a y) ∨ AntisymmRel R₀ a y := by
      rintro ⟨a, ha, ⟨hxa, _⟩ | hay⟩
      · exact (Order.strictPart_iff.mp h1).2
          (hR₀.trans (Order.strictPart_iff.mp hxa).1 (hm_equiv a ha).1)
      · exact (Order.strictPart_iff.mp hmy).2 (hR₀.trans hay.2 (hm_equiv a ha).1)
    rw [h0eq, h1eq, hS_eq, ite_eq_right_iff.mpr (absurd · (mt hp.mp hno1)),
      ite_eq_right_iff.mpr (absurd · (mt hq.mp hno2)), sub_self, sub_self]
  · have hmy : Order.StrictPart R₀ m y := hR₀.strictPart_of_rel_of_strictPart h2.1 hxy
    have h0eq := maximumElements_insert_eq_insert_of_antisymm hR₀ hm h2
    have h1eq := maximumElements_insert_eq_of_strict hR₁ hm1 (hR1_my.mpr hmy)
    have hyes1 : ∃ a ∈ maximumElements S R₀,
        AntisymmRel R₀ a x ∨ (Order.StrictPart R₀ x a ∧ Order.StrictPart R₀ a y) :=
      ⟨m, hm, Or.inl h2⟩
    have hno2 : ¬ ∃ a ∈ maximumElements S R₀,
        (Order.StrictPart R₀ x a ∧ Order.StrictPart R₀ a y) ∨ AntisymmRel R₀ a y := by
      rintro ⟨a, ha, ⟨hxa, _⟩ | hay⟩
      · exact (Order.strictPart_iff.mp hxa).2 (hR₀.trans (hm_equiv a ha).1 h2.1)
      · exact (Order.strictPart_iff.mp hmy).2 (hR₀.trans hay.2 (hm_equiv a ha).1)
    rw [h0eq, h1eq, hS_eq, Finset.card_insert_of_notMem hx_notin_max,
      ite_eq_left_iff.mpr (fun hn ↦ absurd (hp.mpr hyes1) hn),
      ite_eq_right_iff.mpr (absurd · (mt hq.mp hno2))]
    omega
  · have h0eq := maximumElements_insert_eq_singleton_of_strict hR₀ hm h3a
    have h1eq := maximumElements_insert_eq_of_strict hR₁ hm1 (hR1_my.mpr h3b)
    have hyes1 : ∃ a ∈ maximumElements S R₀,
        AntisymmRel R₀ a x ∨ (Order.StrictPart R₀ x a ∧ Order.StrictPart R₀ a y) :=
      ⟨m, hm, Or.inr ⟨h3a, h3b⟩⟩
    have hyes2 : ∃ a ∈ maximumElements S R₀,
        (Order.StrictPart R₀ x a ∧ Order.StrictPart R₀ a y) ∨ AntisymmRel R₀ a y :=
      ⟨m, hm, Or.inl ⟨h3a, h3b⟩⟩
    rw [h0eq, h1eq, hS_eq, Finset.card_singleton,
      ite_eq_left_iff.mpr (fun hn ↦ absurd (hp.mpr hyes1) hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd (hq.mpr hyes2) hn)]
    rfl
  · have hxm : Order.StrictPart R₀ x m := hR₀.strictPart_of_strictPart_of_rel hxy h4.2
    have h0eq := maximumElements_insert_eq_singleton_of_strict hR₀ hm hxm
    have h1eq := maximumElements_insert_eq_insert_of_antisymm hR₁ hm1 (hR1_sim.mpr h4)
    have hno1 : ¬ ∃ a ∈ maximumElements S R₀,
        AntisymmRel R₀ a x ∨ (Order.StrictPart R₀ x a ∧ Order.StrictPart R₀ a y) := by
      rintro ⟨a, ha, hax | ⟨_, hay⟩⟩
      · exact (Order.strictPart_iff.mp hxm).2 (hR₀.trans (hm_equiv a ha).2 hax.1)
      · exact (Order.strictPart_iff.mp hay).2 (hR₀.trans h4.2 (hm_equiv a ha).2)
    have hyes2 : ∃ a ∈ maximumElements S R₀,
        (Order.StrictPart R₀ x a ∧ Order.StrictPart R₀ a y) ∨ AntisymmRel R₀ a y :=
      ⟨m, hm, Or.inr h4⟩
    rw [h0eq, h1eq, hS_eq, Finset.card_singleton, Finset.card_insert_of_notMem hx_notin_max,
      ite_eq_right_iff.mpr (absurd · (mt hp.mp hno1)),
      ite_eq_left_iff.mpr (fun hn ↦ absurd (hq.mpr hyes2) hn)]
    omega
  · have hxm : Order.StrictPart R₀ x m := hR₀.strictPart_trans hxy h5
    have h0eq := maximumElements_insert_eq_singleton_of_strict hR₀ hm hxm
    have h1eq := maximumElements_insert_eq_singleton_of_strict hR₁ hm1 (hR1_ym.mpr h5)
    have hno1 : ¬ ∃ a ∈ maximumElements S R₀,
        AntisymmRel R₀ a x ∨ (Order.StrictPart R₀ x a ∧ Order.StrictPart R₀ a y) := by
      rintro ⟨a, ha, hax | ⟨_, hay⟩⟩
      · exact (Order.strictPart_iff.mp hxm).2 (hR₀.trans (hm_equiv a ha).2 hax.1)
      · exact (Order.strictPart_iff.mp h5).2
          (hR₀.trans (hm_equiv a ha).2 (Order.strictPart_iff.mp hay).1)
    have hno2 : ¬ ∃ a ∈ maximumElements S R₀,
        (Order.StrictPart R₀ x a ∧ Order.StrictPart R₀ a y) ∨ AntisymmRel R₀ a y := by
      rintro ⟨a, ha, ⟨_, hay⟩ | hay⟩
      · exact (Order.strictPart_iff.mp h5).2
          (hR₀.trans (hm_equiv a ha).2 (Order.strictPart_iff.mp hay).1)
      · exact (Order.strictPart_iff.mp h5).2 (hR₀.trans (hm_equiv a ha).2 hay.1)
    rw [h0eq, h1eq, Finset.card_singleton, ite_eq_right_iff.mpr (absurd · (mt hp.mp hno1)),
      ite_eq_right_iff.mpr (absurd · (mt hq.mp hno2)), sub_self, sub_self]

private lemma pushUp_insert_card_diff {X : Type*} [DecidableEq X] {R₀ : X → X → Prop}
    (hR₀ : Order.IsPreferenceRel R₀) {x y : X} (hxy : Order.StrictPart R₀ x y)
    {S : Finset X} (hSne : S.Nonempty) (hyS : y ∉ S)
    {p q : Prop} [Decidable p] [Decidable q]
    (hp : p ↔ ∃ m ∈ maximumElements S R₀,
      (Order.StrictPart R₀ x m ∧ Order.StrictPart R₀ m y) ∨ AntisymmRel R₀ m y)
    (hq : q ↔ ∃ m ∈ maximumElements S R₀,
      AntisymmRel R₀ m x ∨ (Order.StrictPart R₀ x m ∧ Order.StrictPart R₀ m y))
    {f : X → X} (hfy : f y = x) (hfne : ∀ a, a ≠ y → f a = a) :
    ((maximumElements (insert y S) R₀).card : ℤ) -
        (maximumElements (insert y S) (InvImage R₀ f)).card =
      (if p then ((maximumElements S R₀).card : ℤ) else 0) -
      (if q then (1 : ℤ) else 0) := by
  classical
  let R₂ : X → X → Prop := InvImage R₀ f
  have hR₂ : Order.IsPreferenceRel R₂ :=
    ⟨fun a b ↦ hR₀.complete (f a) (f b), fun _ _ _ h1 h2 ↦ hR₀.trans h1 h2⟩
  obtain ⟨m, hm⟩ := maximumElements_nonempty_of_isPreferenceRel hR₀ hSne
  have hmS : m ∈ S := (mem_maximumElements_iff.mp hm).1
  have hm_max := (mem_maximumElements_iff.mp hm).2
  have hmy_ne : m ≠ y := fun h ↦ hyS (h ▸ hmS)
  have hm_equiv : ∀ a ∈ maximumElements S R₀, AntisymmRel R₀ a m := fun a ha ↦
    ⟨(mem_maximumElements_iff.mp ha).2 m hmS, hm_max a (mem_maximumElements_iff.mp ha).1⟩
  have hS_eq : maximumElements S R₂ = maximumElements S R₀ :=
    maximumElements_eq_of_not_mem_or_singleton hR₀ y x hfy hfne (Or.inl hyS)
  have hm2 : m ∈ maximumElements S R₂ := hS_eq ▸ hm
  have hy_notin_max : y ∉ maximumElements S R₀ :=
    fun h ↦ hyS (mem_maximumElements_iff.mp h).1
  have hR2_mx : Order.StrictPart R₂ m y ↔ Order.StrictPart R₀ m x := by
    rw [Order.strictPart_iff, Order.strictPart_iff]
    simp only [R₂, InvImage]
    rw [hfne m hmy_ne, hfy]
  have hR2_sim : AntisymmRel R₂ m y ↔ AntisymmRel R₀ m x := by
    simp only [AntisymmRel, R₂, InvImage]
    rw [hfne m hmy_ne, hfy]
  have hR2_xm : Order.StrictPart R₂ y m ↔ Order.StrictPart R₀ x m := by
    rw [Order.strictPart_iff, Order.strictPart_iff]
    simp only [R₂, InvImage]
    rw [hfy, hfne m hmy_ne]
  rcases partition_five_of_isPreferenceRel hR₀ (x := x) (y := y) (m := m) with
    h1 | h2 | ⟨h3a, h3b⟩ | h4 | h5
  · have hmy : Order.StrictPart R₀ m y := hR₀.strictPart_trans h1 hxy
    have h0eq := maximumElements_insert_eq_of_strict hR₀ hm hmy
    have h2eq := maximumElements_insert_eq_of_strict hR₂ hm2 (hR2_mx.mpr h1)
    have hno1 : ¬ ∃ a ∈ maximumElements S R₀,
        (Order.StrictPart R₀ x a ∧ Order.StrictPart R₀ a y) ∨ AntisymmRel R₀ a y := by
      rintro ⟨a, ha, ⟨hxa, _⟩ | hay⟩
      · exact (Order.strictPart_iff.mp h1).2
          (hR₀.trans (Order.strictPart_iff.mp hxa).1 (hm_equiv a ha).1)
      · exact (Order.strictPart_iff.mp hmy).2 (hR₀.trans hay.2 (hm_equiv a ha).1)
    have hno2 : ¬ ∃ a ∈ maximumElements S R₀,
        AntisymmRel R₀ a x ∨ (Order.StrictPart R₀ x a ∧ Order.StrictPart R₀ a y) := by
      rintro ⟨a, ha, hax | ⟨hxa, _⟩⟩
      · exact (Order.strictPart_iff.mp h1).2 (hR₀.trans hax.2 (hm_equiv a ha).1)
      · exact (Order.strictPart_iff.mp h1).2
          (hR₀.trans (Order.strictPart_iff.mp hxa).1 (hm_equiv a ha).1)
    rw [h0eq, h2eq, hS_eq, ite_eq_right_iff.mpr (absurd · (mt hp.mp hno1)),
      ite_eq_right_iff.mpr (absurd · (mt hq.mp hno2)), sub_self, sub_self]
  · have hmy : Order.StrictPart R₀ m y := hR₀.strictPart_of_rel_of_strictPart h2.1 hxy
    have h0eq := maximumElements_insert_eq_of_strict hR₀ hm hmy
    have h2eq := maximumElements_insert_eq_insert_of_antisymm hR₂ hm2 (hR2_sim.mpr h2)
    have hno1 : ¬ ∃ a ∈ maximumElements S R₀,
        (Order.StrictPart R₀ x a ∧ Order.StrictPart R₀ a y) ∨ AntisymmRel R₀ a y := by
      rintro ⟨a, ha, ⟨hxa, _⟩ | hay⟩
      · exact (Order.strictPart_iff.mp hxa).2 (hR₀.trans (hm_equiv a ha).1 h2.1)
      · exact (Order.strictPart_iff.mp hmy).2 (hR₀.trans hay.2 (hm_equiv a ha).1)
    have hyes2 : ∃ a ∈ maximumElements S R₀,
        AntisymmRel R₀ a x ∨ (Order.StrictPart R₀ x a ∧ Order.StrictPart R₀ a y) :=
      ⟨m, hm, Or.inl h2⟩
    rw [h0eq, h2eq, hS_eq, Finset.card_insert_of_notMem hy_notin_max,
      ite_eq_right_iff.mpr (absurd · (mt hp.mp hno1)),
      ite_eq_left_iff.mpr (fun hn ↦ absurd (hq.mpr hyes2) hn)]
    omega
  · have h0eq := maximumElements_insert_eq_of_strict hR₀ hm h3b
    have h2eq := maximumElements_insert_eq_singleton_of_strict hR₂ hm2 (hR2_xm.mpr h3a)
    have hyes1 : ∃ a ∈ maximumElements S R₀,
        (Order.StrictPart R₀ x a ∧ Order.StrictPart R₀ a y) ∨ AntisymmRel R₀ a y :=
      ⟨m, hm, Or.inl ⟨h3a, h3b⟩⟩
    have hyes2 : ∃ a ∈ maximumElements S R₀,
        AntisymmRel R₀ a x ∨ (Order.StrictPart R₀ x a ∧ Order.StrictPart R₀ a y) :=
      ⟨m, hm, Or.inr ⟨h3a, h3b⟩⟩
    rw [h0eq, h2eq, Finset.card_singleton,
      ite_eq_left_iff.mpr (fun hn ↦ absurd (hp.mpr hyes1) hn),
      ite_eq_left_iff.mpr (fun hn ↦ absurd (hq.mpr hyes2) hn)]
    rfl
  · have hxm : Order.StrictPart R₀ x m := hR₀.strictPart_of_strictPart_of_rel hxy h4.2
    have h0eq := maximumElements_insert_eq_insert_of_antisymm hR₀ hm h4
    have h2eq := maximumElements_insert_eq_singleton_of_strict hR₂ hm2 (hR2_xm.mpr hxm)
    have hyes1 : ∃ a ∈ maximumElements S R₀,
        (Order.StrictPart R₀ x a ∧ Order.StrictPart R₀ a y) ∨ AntisymmRel R₀ a y :=
      ⟨m, hm, Or.inr h4⟩
    have hno2 : ¬ ∃ a ∈ maximumElements S R₀,
        AntisymmRel R₀ a x ∨ (Order.StrictPart R₀ x a ∧ Order.StrictPart R₀ a y) := by
      rintro ⟨a, ha, hax | ⟨_, hay⟩⟩
      · exact (Order.strictPart_iff.mp hxm).2 (hR₀.trans (hm_equiv a ha).2 hax.1)
      · exact (Order.strictPart_iff.mp hay).2 (hR₀.trans h4.2 (hm_equiv a ha).2)
    rw [h0eq, h2eq, Finset.card_singleton, Finset.card_insert_of_notMem hy_notin_max,
      ite_eq_left_iff.mpr (fun hn ↦ absurd (hp.mpr hyes1) hn),
      ite_eq_right_iff.mpr (absurd · (mt hq.mp hno2))]
    omega
  · have hxm : Order.StrictPart R₀ x m := hR₀.strictPart_trans hxy h5
    have h0eq := maximumElements_insert_eq_singleton_of_strict hR₀ hm h5
    have h2eq := maximumElements_insert_eq_singleton_of_strict hR₂ hm2 (hR2_xm.mpr hxm)
    have hno1 : ¬ ∃ a ∈ maximumElements S R₀,
        (Order.StrictPart R₀ x a ∧ Order.StrictPart R₀ a y) ∨ AntisymmRel R₀ a y := by
      rintro ⟨a, ha, ⟨_, hay⟩ | hay⟩
      · exact (Order.strictPart_iff.mp h5).2
          (hR₀.trans (hm_equiv a ha).2 (Order.strictPart_iff.mp hay).1)
      · exact (Order.strictPart_iff.mp h5).2 (hR₀.trans (hm_equiv a ha).2 hay.1)
    have hno2 : ¬ ∃ a ∈ maximumElements S R₀,
        AntisymmRel R₀ a x ∨ (Order.StrictPart R₀ x a ∧ Order.StrictPart R₀ a y) := by
      rintro ⟨a, ha, hax | ⟨_, hay⟩⟩
      · exact (Order.strictPart_iff.mp hxm).2 (hR₀.trans (hm_equiv a ha).2 hax.1)
      · exact (Order.strictPart_iff.mp h5).2
          (hR₀.trans (hm_equiv a ha).2 (Order.strictPart_iff.mp hay).1)
    rw [h0eq, h2eq, Finset.card_singleton, ite_eq_right_iff.mpr (absurd · (mt hp.mp hno1)),
      ite_eq_right_iff.mpr (absurd · (mt hq.mp hno2)), sub_self, sub_self]

private lemma card_mid23_filter_left {X : Type*} [Fintype X]
    {R₀ : X → X → Prop} (hR₀ : Order.IsPreferenceRel R₀)
    {x y : X} (hxy : Order.StrictPart R₀ x y)
    (pS : Finset X → Prop) [DecidablePred pS]
    (hpS : ∀ S : Finset X, pS S ↔ S.Nonempty ∧ x ∉ S ∧
      ∃ m ∈ maximumElements S R₀,
        AntisymmRel R₀ m x ∨ (Order.StrictPart R₀ x m ∧ Order.StrictPart R₀ m y))
    (p23 : X → Prop) [DecidablePred p23]
    (hp23 : ∀ a : X, p23 a ↔
      AntisymmRel R₀ a x ∨ (Order.StrictPart R₀ x a ∧ Order.StrictPart R₀ a y))
    (p45 : X → Prop) [DecidablePred p45]
    (hp45 : ∀ a : X, p45 a ↔ AntisymmRel R₀ a y ∨ Order.StrictPart R₀ y a) :
    (Finset.univ.filter pS).card =
      (2 ^ ((Finset.univ.filter p23).card - 1) - 1) * 2 ^ (Finset.univ.filter p45).card := by
  classical
  let X23 : Finset X := Finset.univ.filter fun a ↦
    AntisymmRel R₀ a x ∨ (Order.StrictPart R₀ x a ∧ Order.StrictPart R₀ a y)
  let X45 : Finset X := Finset.univ.filter fun a ↦
    AntisymmRel R₀ a y ∨ Order.StrictPart R₀ y a
  let U : Finset X := X23.erase x
  have hxy' := Order.strictPart_iff.mp hxy
  have hdisj : Disjoint U X45 := by
    rw [Finset.disjoint_left]
    intro a haU ha45
    have ha23 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase haU)).2
    have ha45' := (Finset.mem_filter.mp ha45).2
    have hay : Order.StrictPart R₀ a y := ha23.elim
      (fun h ↦ hR₀.strictPart_of_rel_of_strictPart h.1 hxy) And.right
    have hya : R₀ y a := ha45'.elim And.right fun h ↦ (Order.strictPart_iff.mp h).1
    exact (Order.strictPart_iff.mp hay).2 hya
  have hxU : x ∈ X23 := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Or.inl ⟨hR₀.refl x, hR₀.refl x⟩⟩
  have hx45 : x ∉ X45 := fun hx ↦ by
    rcases (Finset.mem_filter.mp hx).2 with h4 | h5
    · exact hxy'.2 h4.2
    · exact hxy'.2 (Order.strictPart_iff.mp h5).1
  have hX23 : Finset.univ.filter p23 = X23 := by
    ext a
    simp only [X23, Finset.mem_filter, Finset.mem_univ, true_and, hp23]
  have hX45 : Finset.univ.filter p45 = X45 := by
    ext a
    simp only [X45, Finset.mem_filter, Finset.mem_univ, true_and, hp45]
  have hfilt :
      Finset.univ.filter pS =
        Finset.univ.filter fun S : Finset X ↦ S ⊆ U ∪ X45 ∧ (S ∩ U).Nonempty := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpS]
    constructor
    · rintro ⟨hSne, hxS, m, hm, hm23⟩
      have hmS : m ∈ S := (mem_maximumElements_iff.mp hm).1
      have hmU : m ∈ U := Finset.mem_erase.mpr
        ⟨fun h ↦ hxS (h ▸ hmS), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm23⟩⟩
      refine ⟨fun a haS ↦ ?_, m, Finset.mem_inter.mpr ⟨hmS, hmU⟩⟩
      have hxm : R₀ x m := hm23.elim And.right fun h ↦ (Order.strictPart_iff.mp h.1).1
      have hxa : R₀ x a := hR₀.trans hxm ((mem_maximumElements_iff.mp hm).2 a haS)
      rcases partition_five_of_isPreferenceRel hR₀ (x := x) (y := y) (m := a) with
        h1 | h2 | h3 | h4 | h5
      · exact False.elim ((Order.strictPart_iff.mp h1).2 hxa)
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr
          ⟨fun h ↦ hxS (h ▸ haS), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h2⟩⟩)
      · exact Finset.mem_union_left _ (Finset.mem_erase.mpr
          ⟨fun h ↦ hxS (h ▸ haS), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h3⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h4⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h5⟩)
    · rintro ⟨hsub, u, hu⟩
      rw [Finset.mem_inter] at hu
      have hSne : S.Nonempty := ⟨u, hu.1⟩
      have hxS : x ∉ S := fun hx ↦ by
        rcases Finset.mem_union.mp (hsub hx) with hxU' | hxV
        · exact Finset.notMem_erase x _ hxU'
        · exact hx45 hxV
      refine ⟨hSne, hxS, ?_⟩
      obtain ⟨m, hm⟩ := maximumElements_nonempty_of_isPreferenceRel hR₀ hSne
      have hmS : m ∈ S := (mem_maximumElements_iff.mp hm).1
      have hmu : R₀ m u := (mem_maximumElements_iff.mp hm).2 u hu.1
      have hu23 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase hu.2)).2
      have huy : Order.StrictPart R₀ u y := hu23.elim
        (fun h ↦ hR₀.strictPart_of_rel_of_strictPart h.1 hxy) And.right
      have hmy : Order.StrictPart R₀ m y := hR₀.strictPart_of_rel_of_strictPart hmu huy
      have hxm : R₀ x m := by
        rcases Finset.mem_union.mp (hsub hmS) with hmU | hmV
        · rcases (Finset.mem_filter.mp (Finset.mem_of_mem_erase hmU)).2 with hm2 | hm3
          · exact hm2.2
          · exact (Order.strictPart_iff.mp hm3.1).1
        · rcases (Finset.mem_filter.mp hmV).2 with hm4 | hm5
          · exact hR₀.trans hxy'.1 hm4.2
          · exact hR₀.trans hxy'.1 (Order.strictPart_iff.mp hm5).1
      refine ⟨m, hm, ?_⟩
      rcases partition_five_of_isPreferenceRel hR₀ (x := x) (y := y) (m := m) with
        h1 | h2 | h3 | h4 | h5
      · exact False.elim ((Order.strictPart_iff.mp h1).2 hxm)
      · exact Or.inl h2
      · exact Or.inr h3
      · exact False.elim ((Order.strictPart_iff.mp hmy).2 h4.2)
      · exact False.elim ((Order.strictPart_iff.mp hmy).2 (Order.strictPart_iff.mp h5).1)
  rw [hfilt, hX23, hX45, card_filter_subset_union_inter_nonempty hdisj,
    Finset.card_erase_of_mem hxU]

private lemma card_mid23_filter_right {X : Type*} [Fintype X]
    {R₀ : X → X → Prop} (hR₀ : Order.IsPreferenceRel R₀)
    {x y : X} (hxy : Order.StrictPart R₀ x y)
    (pS : Finset X → Prop) [DecidablePred pS]
    (hpS : ∀ S : Finset X, pS S ↔ S.Nonempty ∧ y ∉ S ∧
      ∃ m ∈ maximumElements S R₀,
        AntisymmRel R₀ m x ∨ (Order.StrictPart R₀ x m ∧ Order.StrictPart R₀ m y))
    (p23 : X → Prop) [DecidablePred p23]
    (hp23 : ∀ a : X, p23 a ↔
      AntisymmRel R₀ a x ∨ (Order.StrictPart R₀ x a ∧ Order.StrictPart R₀ a y))
    (p45 : X → Prop) [DecidablePred p45]
    (hp45 : ∀ a : X, p45 a ↔ AntisymmRel R₀ a y ∨ Order.StrictPart R₀ y a) :
    (Finset.univ.filter pS).card =
      (2 ^ (Finset.univ.filter p23).card - 1) * 2 ^ ((Finset.univ.filter p45).card - 1) := by
  classical
  let X23 : Finset X := Finset.univ.filter fun a ↦
    AntisymmRel R₀ a x ∨ (Order.StrictPart R₀ x a ∧ Order.StrictPart R₀ a y)
  let X45 : Finset X := Finset.univ.filter fun a ↦
    AntisymmRel R₀ a y ∨ Order.StrictPart R₀ y a
  let V : Finset X := X45.erase y
  have hxy' := Order.strictPart_iff.mp hxy
  have hdisj : Disjoint X23 V := by
    rw [Finset.disjoint_left]
    intro a ha23 haV
    have ha23' := (Finset.mem_filter.mp ha23).2
    have ha45 := (Finset.mem_filter.mp (Finset.mem_of_mem_erase haV)).2
    have hay : Order.StrictPart R₀ a y := ha23'.elim
      (fun h ↦ hR₀.strictPart_of_rel_of_strictPart h.1 hxy) And.right
    have hya : R₀ y a := ha45.elim And.right fun h ↦ (Order.strictPart_iff.mp h).1
    exact (Order.strictPart_iff.mp hay).2 hya
  have hyV : y ∈ X45 := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Or.inl ⟨hR₀.refl y, hR₀.refl y⟩⟩
  have hy23 : y ∉ X23 := fun hy ↦ by
    rcases (Finset.mem_filter.mp hy).2 with h2 | h3
    · exact hxy'.2 h2.1
    · exact Order.strictPart_irrefl R₀ y h3.2
  have hX23 : Finset.univ.filter p23 = X23 := by
    ext a
    simp only [X23, Finset.mem_filter, Finset.mem_univ, true_and, hp23]
  have hX45 : Finset.univ.filter p45 = X45 := by
    ext a
    simp only [X45, Finset.mem_filter, Finset.mem_univ, true_and, hp45]
  have hfilt :
      Finset.univ.filter pS =
        Finset.univ.filter fun S : Finset X ↦ S ⊆ X23 ∪ V ∧ (S ∩ X23).Nonempty := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, hpS]
    constructor
    · rintro ⟨hSne, hyS, m, hm, hm23⟩
      have hmS : m ∈ S := (mem_maximumElements_iff.mp hm).1
      have hmU : m ∈ X23 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm23⟩
      refine ⟨fun a haS ↦ ?_, m, Finset.mem_inter.mpr ⟨hmS, hmU⟩⟩
      have hxm : R₀ x m := hm23.elim And.right fun h ↦ (Order.strictPart_iff.mp h.1).1
      have hxa : R₀ x a := hR₀.trans hxm ((mem_maximumElements_iff.mp hm).2 a haS)
      rcases partition_five_of_isPreferenceRel hR₀ (x := x) (y := y) (m := a) with
        h1 | h2 | h3 | h4 | h5
      · exact False.elim ((Order.strictPart_iff.mp h1).2 hxa)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h2⟩)
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h3⟩)
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
          ⟨fun h ↦ hyS (h ▸ haS), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inl h4⟩⟩)
      · exact Finset.mem_union_right _ (Finset.mem_erase.mpr
          ⟨fun h ↦ hyS (h ▸ haS), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Or.inr h5⟩⟩)
    · rintro ⟨hsub, u, hu⟩
      rw [Finset.mem_inter] at hu
      have hSne : S.Nonempty := ⟨u, hu.1⟩
      have hyS : y ∉ S := fun hy ↦ by
        rcases Finset.mem_union.mp (hsub hy) with hyU | hyV'
        · exact hy23 hyU
        · exact Finset.notMem_erase y _ hyV'
      refine ⟨hSne, hyS, ?_⟩
      obtain ⟨m, hm⟩ := maximumElements_nonempty_of_isPreferenceRel hR₀ hSne
      have hmS : m ∈ S := (mem_maximumElements_iff.mp hm).1
      have hmu : R₀ m u := (mem_maximumElements_iff.mp hm).2 u hu.1
      have hu23 := (Finset.mem_filter.mp hu.2).2
      have huy : Order.StrictPart R₀ u y := hu23.elim
        (fun h ↦ hR₀.strictPart_of_rel_of_strictPart h.1 hxy) And.right
      have hmy : Order.StrictPart R₀ m y := hR₀.strictPart_of_rel_of_strictPart hmu huy
      have hxm : R₀ x m := by
        rcases Finset.mem_union.mp (hsub hmS) with hmU | hmV
        · rcases (Finset.mem_filter.mp hmU).2 with hm2 | hm3
          · exact hm2.2
          · exact (Order.strictPart_iff.mp hm3.1).1
        · rcases (Finset.mem_filter.mp (Finset.mem_of_mem_erase hmV)).2 with hm4 | hm5
          · exact hR₀.trans hxy'.1 hm4.2
          · exact hR₀.trans hxy'.1 (Order.strictPart_iff.mp hm5).1
      refine ⟨m, hm, ?_⟩
      rcases partition_five_of_isPreferenceRel hR₀ (x := x) (y := y) (m := m) with
        h1 | h2 | h3 | h4 | h5
      · exact False.elim ((Order.strictPart_iff.mp h1).2 hxm)
      · exact Or.inl h2
      · exact Or.inr h3
      · exact False.elim ((Order.strictPart_iff.mp hmy).2 h4.2)
      · exact False.elim ((Order.strictPart_iff.mp hmy).2 (Order.strictPart_iff.mp h5).1)
  rw [hfilt, hX23, hX45, card_filter_subset_union_inter_nonempty hdisj,
    Finset.card_erase_of_mem hyV]

private lemma int_two_pow_sub_neg (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (((2 ^ (a - 1) - 1) * 2 ^ b : ℕ) : ℤ) - (((2 ^ a - 1) * 2 ^ (b - 1) : ℕ) : ℤ) < 0 := by
  obtain ⟨a', ha'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : a ≠ 0)
  obtain ⟨b', hb'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
  subst a b
  simp only [Nat.succ_sub_one]
  have hpa : (1 : ℕ) ≤ 2 ^ a' := Nat.one_le_two_pow
  have hpa1 : (1 : ℕ) ≤ 2 ^ (a' + 1) := Nat.one_le_two_pow
  have hpb : (1 : ℕ) ≤ 2 ^ b' := Nat.one_le_two_pow
  have h1 : (((2 ^ a' - 1) * 2 ^ (b' + 1) : ℕ) : ℤ) =
      ((2 ^ a' : ℤ) - 1) * (2 * (2 ^ b' : ℤ)) := by
    push_cast [hpa]
    rw [pow_succ']
  have h2 : (((2 ^ (a' + 1) - 1) * 2 ^ b' : ℕ) : ℤ) =
      (2 * (2 ^ a' : ℤ) - 1) * (2 ^ b' : ℤ) := by
    push_cast [hpa1]
    rw [pow_succ']
  rw [h1, h2]
  set u : ℤ := (2 ^ a' : ℤ)
  set v : ℤ := (2 ^ b' : ℤ)
  have hv : (1 : ℤ) ≤ v := by dsimp only [v]; exact_mod_cast hpb
  have hid : (u - 1) * (2 * v) - (2 * u - 1) * v = -v := by
    rw [sub_mul, sub_mul, one_mul, one_mul]
    have : u * (2 * v) = 2 * u * v := by rw [← mul_assoc, mul_comm u 2]
    omega
  omega

/-- **Lemma A.2** (`main.tex` line 2416): If $R_0$ is a best complete approximation of a preorder
$R$ on finite $X$, then $\sim_R \subseteq \sim_{R_0}$. -/
theorem antisymmRel_le_of_isBestCompleteApprox {X : Type*} [Fintype X] {R R₀ : X → X → Prop}
    (hR : IsPreorder X R) (h0 : IsBestCompleteApprox R R₀) :
    AntisymmRel R ≤ AntisymmRel R₀ := by
  classical
  have hR₀ := h0.isPreferenceRel
  have hA1 := strictPart_le_of_isBestCompleteApprox hR h0
  by_contra hnot
  have hex0 : ∃ a b : X, AntisymmRel R a b ∧ ¬ AntisymmRel R₀ a b := by
    by_contra hall
    push Not at hall
    exact hnot hall
  obtain ⟨x, y, hxy_sim, hxy_strict⟩ :
      ∃ x y : X, AntisymmRel R x y ∧ Order.StrictPart R₀ x y := by
    obtain ⟨a, b, hab, hnab⟩ := hex0
    rcases hR₀.complete a b with h1 | h2
    · refine ⟨a, b, hab, Order.strictPart_iff.mpr ⟨h1, fun hba ↦ hnab ⟨h1, hba⟩⟩⟩
    · refine ⟨b, a, ⟨hab.2, hab.1⟩, Order.strictPart_iff.mpr ⟨h2, fun hab0 ↦ hnab ⟨hab0, h2⟩⟩⟩
  let f₁ : X → X := fun a ↦ if a = x then y else a
  let f₂ : X → X := fun a ↦ if a = y then x else a
  have hf1_x : f₁ x = y := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hf1_ne : ∀ a, a ≠ x → f₁ a = a := fun a ha ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ha
  have hf2_y : f₂ y = x := ite_eq_left_iff.mpr fun h ↦ absurd rfl h
  have hf2_ne : ∀ a, a ≠ y → f₂ a = a := fun a ha ↦ ite_eq_right_iff.mpr fun h ↦ absurd h ha
  let R₁ : X → X → Prop := InvImage R₀ f₁
  let R₂ : X → X → Prop := InvImage R₀ f₂
  have hR₁ : Order.IsPreferenceRel R₁ :=
    ⟨fun a b ↦ hR₀.complete (f₁ a) (f₁ b), fun _ _ _ h1 h2 ↦ hR₀.trans h1 h2⟩
  have hR₂ : Order.IsPreferenceRel R₂ :=
    ⟨fun a b ↦ hR₀.complete (f₂ a) (f₂ b), fun _ _ _ h1 h2 ↦ hR₀.trans h1 h2⟩
  have hmax_sub : ∀ S : Finset X,
      maximumElements S R₀ ⊆ maximalElements S R ∧
      maximumElements S R₁ ⊆ maximalElements S R ∧
      maximumElements S R₂ ⊆ maximalElements S R := fun S ↦
    ⟨fun a ha ↦ let ⟨haS, ha0⟩ := mem_maximumElements_iff.mp ha
      mem_maximalElements_iff.mpr
        ⟨haS, fun b hb hba ↦ (Order.strictPart_iff.mp (hA1 b a hba)).2 (ha0 b hb)⟩,
     maximumElements_invImage_shift_subset hR hA1 hxy_sim hf1_x hf1_ne S,
     maximumElements_invImage_shift_subset hR hA1 ⟨hxy_sim.2, hxy_sim.1⟩ hf2_y hf2_ne S⟩
  have hcast : ∀ (s : Finset (Finset X)) (g : Finset X → ℕ),
      ((∑ S ∈ s, g S : ℕ) : ℤ) = ∑ S ∈ s, (g S : ℤ) := by
    intro s g
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih => simp [Finset.sum_insert ha, ih]
  have hD1_sum : (topDiffDist R R₁ : ℤ) - topDiffDist R R₀ =
      ∑ S : Finset X, (((maximumElements S R₀).card : ℤ) - (maximumElements S R₁).card) := by
    rw [topDiffDist_eq_sum, topDiffDist_eq_sum, hcast Finset.univ _, hcast Finset.univ _,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have h0_eq := topDiffOn_eq_card_sdiff hR₀ (hmax_sub S).1
    have h1_eq := topDiffOn_eq_card_sdiff hR₁ (hmax_sub S).2.1
    omega
  have hD2_sum : (topDiffDist R R₂ : ℤ) - topDiffDist R R₀ =
      ∑ S : Finset X, (((maximumElements S R₀).card : ℤ) - (maximumElements S R₂).card) := by
    rw [topDiffDist_eq_sum, topDiffDist_eq_sum, hcast Finset.univ _, hcast Finset.univ _,
      ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    have h0_eq := topDiffOn_eq_card_sdiff hR₀ (hmax_sub S).1
    have h2_eq := topDiffOn_eq_card_sdiff hR₂ (hmax_sub S).2.2
    omega
  let B_all : Finset (Finset X) := Finset.univ.filter fun S ↦ S.Nonempty ∧ x ∉ S
  let C_all : Finset (Finset X) := Finset.univ.filter fun S ↦ S.Nonempty ∧ y ∉ S
  let B23 : Finset (Finset X) := B_all.filter fun S ↦ ∃ m ∈ maximumElements S R₀,
    AntisymmRel R₀ m x ∨ (Order.StrictPart R₀ x m ∧ Order.StrictPart R₀ m y)
  let B34 : Finset (Finset X) := B_all.filter fun S ↦ ∃ m ∈ maximumElements S R₀,
    (Order.StrictPart R₀ x m ∧ Order.StrictPart R₀ m y) ∨ AntisymmRel R₀ m y
  let C23 : Finset (Finset X) := C_all.filter fun S ↦ ∃ m ∈ maximumElements S R₀,
    AntisymmRel R₀ m x ∨ (Order.StrictPart R₀ x m ∧ Order.StrictPart R₀ m y)
  let C34 : Finset (Finset X) := C_all.filter fun S ↦ ∃ m ∈ maximumElements S R₀,
    (Order.StrictPart R₀ x m ∧ Order.StrictPart R₀ m y) ∨ AntisymmRel R₀ m y
  have hD1_eval : (topDiffDist R R₁ : ℤ) - topDiffDist R R₀ =
      (B23.card : ℤ) - ∑ S ∈ B34, ((maximumElements S R₀).card : ℤ) := by
    rw [hD1_sum, sum_univ_eq_add_sum_insert_mem x]
    have hA0 : ∑ S ∈ Finset.univ.filter fun S : Finset X ↦ x ∉ S ∨ S = {x},
        (((maximumElements S R₀).card : ℤ) - (maximumElements S R₁).card) = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      rw [maximumElements_eq_of_not_mem_or_singleton hR₀ x y hf1_x hf1_ne
          (Finset.mem_filter.mp hS).2, sub_self]
    have hB_eq : ∑ S ∈ B_all,
        (((maximumElements (insert x S) R₀).card : ℤ) -
          (maximumElements (insert x S) R₁).card) =
        (B23.card : ℤ) - ∑ S ∈ B34, ((maximumElements S R₀).card : ℤ) := by
      have hcongr : ∑ S ∈ B_all,
          (((maximumElements (insert x S) R₀).card : ℤ) -
            (maximumElements (insert x S) R₁).card) =
          ∑ S ∈ B_all,
            ((if S ∈ B23 then (1 : ℤ) else 0) -
              (if S ∈ B34 then ((maximumElements S R₀).card : ℤ) else 0)) := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        obtain ⟨hSne, hxS⟩ := (Finset.mem_filter.mp hS).2
        have h1_iff : S ∈ B23 ↔ ∃ m ∈ maximumElements S R₀,
            AntisymmRel R₀ m x ∨ (Order.StrictPart R₀ x m ∧ Order.StrictPart R₀ m y) := by
          simp only [B23, Finset.mem_filter, hS, true_and]
        have h2_iff : S ∈ B34 ↔ ∃ m ∈ maximumElements S R₀,
            (Order.StrictPart R₀ x m ∧ Order.StrictPart R₀ m y) ∨ AntisymmRel R₀ m y := by
          simp only [B34, Finset.mem_filter, hS, true_and]
        exact pullDown_insert_card_diff hR₀ hxy_strict hSne hxS h1_iff h2_iff hf1_x hf1_ne
      have hfilt23 : B_all.filter (· ∈ B23) = B23 := by
        ext S
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun h ↦ Finset.filter_subset _ _ h
      have hfilt34 : B_all.filter (· ∈ B34) = B34 := by
        ext S
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun h ↦ Finset.filter_subset _ _ h
      rw [hcongr, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
        hfilt23, hfilt34]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hA0, zero_add]
    exact hB_eq
  have hD2_eval : (topDiffDist R R₂ : ℤ) - topDiffDist R R₀ =
      (∑ S ∈ C34, ((maximumElements S R₀).card : ℤ)) - C23.card := by
    rw [hD2_sum, sum_univ_eq_add_sum_insert_mem y]
    have hA0 : ∑ S ∈ Finset.univ.filter fun S : Finset X ↦ y ∉ S ∨ S = {y},
        (((maximumElements S R₀).card : ℤ) - (maximumElements S R₂).card) = 0 := by
      refine Finset.sum_eq_zero fun S hS ↦ ?_
      rw [maximumElements_eq_of_not_mem_or_singleton hR₀ y x hf2_y hf2_ne
          (Finset.mem_filter.mp hS).2, sub_self]
    have hC_eq : ∑ S ∈ C_all,
        (((maximumElements (insert y S) R₀).card : ℤ) -
          (maximumElements (insert y S) R₂).card) =
        (∑ S ∈ C34, ((maximumElements S R₀).card : ℤ)) - C23.card := by
      have hcongr : ∑ S ∈ C_all,
          (((maximumElements (insert y S) R₀).card : ℤ) -
            (maximumElements (insert y S) R₂).card) =
          ∑ S ∈ C_all,
            ((if S ∈ C34 then ((maximumElements S R₀).card : ℤ) else 0) -
              (if S ∈ C23 then (1 : ℤ) else 0)) := by
        refine Finset.sum_congr rfl fun S hS ↦ ?_
        obtain ⟨hSne, hyS⟩ := (Finset.mem_filter.mp hS).2
        have h1_iff : S ∈ C34 ↔ ∃ m ∈ maximumElements S R₀,
            (Order.StrictPart R₀ x m ∧ Order.StrictPart R₀ m y) ∨ AntisymmRel R₀ m y := by
          simp only [C34, Finset.mem_filter, hS, true_and]
        have h2_iff : S ∈ C23 ↔ ∃ m ∈ maximumElements S R₀,
            AntisymmRel R₀ m x ∨ (Order.StrictPart R₀ x m ∧ Order.StrictPart R₀ m y) := by
          simp only [C23, Finset.mem_filter, hS, true_and]
        exact pushUp_insert_card_diff hR₀ hxy_strict hSne hyS h1_iff h2_iff hf2_y hf2_ne
      have hfilt34 : C_all.filter (· ∈ C34) = C34 := by
        ext S
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun h ↦ Finset.filter_subset _ _ h
      have hfilt23 : C_all.filter (· ∈ C23) = C23 := by
        ext S
        simp only [Finset.mem_filter, and_iff_right_iff_imp]
        exact fun h ↦ Finset.filter_subset _ _ h
      rw [hcongr, Finset.sum_sub_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
        hfilt34, hfilt23]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hA0, zero_add]
    exact hC_eq
  let P23 : X → Prop := fun a ↦
    AntisymmRel R₀ a x ∨ (Order.StrictPart R₀ x a ∧ Order.StrictPart R₀ a y)
  let P45 : X → Prop := fun a ↦ AntisymmRel R₀ a y ∨ Order.StrictPart R₀ y a
  have hB23_eq : B23 = Finset.univ.filter fun S : Finset X ↦ S.Nonempty ∧ x ∉ S ∧
      ∃ m ∈ maximumElements S R₀,
        AntisymmRel R₀ m x ∨ (Order.StrictPart R₀ x m ∧ Order.StrictPart R₀ m y) := by
    ext S
    simp only [B23, B_all, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  have hC23_eq : C23 = Finset.univ.filter fun S : Finset X ↦ S.Nonempty ∧ y ∉ S ∧
      ∃ m ∈ maximumElements S R₀,
        AntisymmRel R₀ m x ∨ (Order.StrictPart R₀ x m ∧ Order.StrictPart R₀ m y) := by
    ext S
    simp only [C23, C_all, Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]
  have ha_pos : 1 ≤ (Finset.univ.filter P23).card :=
    Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Or.inl ⟨hR₀.refl x, hR₀.refl x⟩⟩⟩
  have hb_pos : 1 ≤ (Finset.univ.filter P45).card :=
    Finset.card_pos.mpr ⟨y, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, Or.inl ⟨hR₀.refl y, hR₀.refl y⟩⟩⟩
  have hcard_neg : (B23.card : ℤ) - C23.card < 0 := by
    rw [hB23_eq, hC23_eq,
      card_mid23_filter_left hR₀ hxy_strict _ (fun _ ↦ Iff.rfl) P23 (fun _ ↦ Iff.rfl)
        P45 (fun _ ↦ Iff.rfl),
      card_mid23_filter_right hR₀ hxy_strict _ (fun _ ↦ Iff.rfl) P23 (fun _ ↦ Iff.rfl)
        P45 (fun _ ↦ Iff.rfl)]
    exact int_two_pow_sub_neg _ _ ha_pos hb_pos
  have hC34_sub_B34 : C34 ⊆ B34 := by
    intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, C34, C_all, B34, B_all] at hS ⊢
    obtain ⟨⟨hSne, _⟩, m, hm, hm34⟩ := hS
    refine ⟨⟨hSne, fun hxS ↦ ?_⟩, m, hm, hm34⟩
    have hxm : Order.StrictPart R₀ x m := by
      rcases hm34 with ⟨hxm, _⟩ | hm4
      · exact hxm
      · exact hR₀.strictPart_of_strictPart_of_rel hxy_strict hm4.2
    exact (Order.strictPart_iff.mp hxm).2 ((mem_maximumElements_iff.mp hm).2 x hxS)
  have hsum_le : ∑ S ∈ C34, ((maximumElements S R₀).card : ℤ) ≤
      ∑ S ∈ B34, ((maximumElements S R₀).card : ℤ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hC34_sub_B34 fun _ _ _ ↦ Nat.cast_nonneg _
  have htot : ((topDiffDist R R₁ : ℤ) - topDiffDist R R₀) +
      ((topDiffDist R R₂ : ℤ) - topDiffDist R R₀) < 0 := by
    rw [hD1_eval, hD2_eval]
    have hneg := add_neg_of_neg_of_nonpos hcard_neg (sub_nonpos.mpr hsum_le)
    omega
  have h1' : (topDiffDist R R₀ : ℤ) ≤ topDiffDist R R₁ := Int.ofNat_le.mpr (h0.dist_le hR₁)
  have h2' : (topDiffDist R R₀ : ℤ) ≤ topDiffDist R R₂ := Int.ofNat_le.mpr (h0.dist_le hR₂)
  exact absurd htot (not_lt.mpr (add_nonneg (sub_nonneg.mpr h1') (sub_nonneg.mpr h2')))

/-- Any best complete approximation of a preorder $R$ on finite $X$ is a completion of $R$. -/
theorem IsBestCompleteApprox.isCompletion {X : Type*} [Fintype X] {R R₀ : X → X → Prop}
    (hR : IsPreorder X R) (h0 : IsBestCompleteApprox R R₀) :
    IsCompletion R R₀ := by
  rw [isCompletion_iff]
  refine ⟨h0.isPreferenceRel, fun x y hxy ↦ ?_, strictPart_le_of_isBestCompleteApprox hR h0⟩
  rcases Order.rel_iff_strictPart_or_antisymmRel.mp hxy with hs | ha
  · exact (Order.strictPart_iff.mp (strictPart_le_of_isBestCompleteApprox hR h0 x y hs)).1
  · exact (antisymmRel_le_of_isBestCompleteApprox hR h0 x y ha).1

/-- **Theorem 2** (`main.tex` line 1131): Every best complete approximation of a preorder $R$ on
finite $X$ is a maximal completion of $R$. -/
theorem IsBestCompleteApprox.isMaximalCompletion {X : Type*} [Fintype X] {R R₀ : X → X → Prop}
    (hR : IsPreorder X R) (h0 : IsBestCompleteApprox R R₀) :
    IsMaximalCompletion R R₀ := by
  classical
  have hcomp0 : IsCompletion R R₀ := h0.isCompletion hR
  rw [isMaximalCompletion_iff]
  refine ⟨hcomp0, fun R₁ hcomp1 h01 ↦ ?_⟩
  by_contra hnot
  have hex : ∃ x y : X, R₁ x y ∧ ¬ R₀ x y := by
    by_contra hall
    push Not at hall
    exact hnot hall
  obtain ⟨x, y, hxy1, hnxy0⟩ := hex
  have hR₀ := h0.isPreferenceRel
  have hR₁ := hcomp1.isPreferenceRel
  have hyx0 : Order.StrictPart R₀ y x := hR₀.strictPart_iff_not.mpr hnxy0
  have hyx0' := Order.strictPart_iff.mp hyx0
  have hxy_ne : x ≠ y := fun heq ↦ Order.strictPart_irrefl R₀ y (heq ▸ hyx0)
  have hyx1 : R₁ y x := h01 y x hyx0'.1
  have hm0 : maximumElements ({x, y} : Finset X) R₀ = {y} := by
    ext a
    simp only [mem_maximumElements_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hax | hay, ha⟩
      · subst a; exact False.elim (hyx0'.2 (ha y (Or.inr rfl)))
      · exact hay
    · intro hay
      subst a
      refine ⟨Or.inr rfl, fun z hz ↦ ?_⟩
      rcases hz with hzx | hzy
      · subst z; exact hyx0'.1
      · subst z; exact hR₀.refl y
  have hm1 : maximumElements ({x, y} : Finset X) R₁ = {x, y} := by
    ext a
    simp only [mem_maximumElements_iff, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · exact And.left
    · rintro (hax | hay)
      · subst a
        refine ⟨Or.inl rfl, fun z hz ↦ ?_⟩
        rcases hz with hzx | hzy
        · subst z; exact hR₁.refl x
        · subst z; exact hxy1
      · subst a
        refine ⟨Or.inr rfl, fun z hz ↦ ?_⟩
        rcases hz with hzx | hzy
        · subst z; exact hyx1
        · subst z; exact hR₁.refl y
  have hxy_lt : topDiffOn ({x, y} : Finset X) R R₁ < topDiffOn ({x, y} : Finset X) R R₀ := by
    have h0_eq := topDiffOn_eq_card_sdiff hR₀
      (maximumElements_subset_maximalElements_of_isCompletion hcomp0 (S := {x, y}))
    have h1_eq := topDiffOn_eq_card_sdiff hR₁
      (maximumElements_subset_maximalElements_of_isCompletion hcomp1 (S := {x, y}))
    rw [hm0, Finset.card_singleton] at h0_eq
    rw [hm1, Finset.card_pair hxy_ne] at h1_eq
    omega
  have h_le : ∀ S : Finset X, topDiffOn S R R₁ ≤ topDiffOn S R R₀ := fun S ↦ by
    have h0_eq := topDiffOn_eq_card_sdiff hR₀
      (maximumElements_subset_maximalElements_of_isCompletion hcomp0 (S := S))
    have h1_eq := topDiffOn_eq_card_sdiff hR₁
      (maximumElements_subset_maximalElements_of_isCompletion hcomp1 (S := S))
    have hcard : (maximumElements S R₀).card ≤ (maximumElements S R₁).card :=
      Finset.card_le_card (maximumElements_mono h01)
    omega
  have hdist_lt : topDiffDist R R₁ < topDiffDist R R₀ := by
    rw [topDiffDist_eq_sum, topDiffDist_eq_sum]
    exact Finset.sum_lt_sum (fun S _ ↦ h_le S) ⟨{x, y}, Finset.mem_univ _, hxy_lt⟩
  have hdist_le := h0.dist_le hR₁
  omega

end CompletionTheoremProof

end Papers.arxiv_2311_06641
