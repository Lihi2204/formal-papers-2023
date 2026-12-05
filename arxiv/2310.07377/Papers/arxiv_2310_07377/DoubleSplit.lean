module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rob Silversmith, "Cross‐ratio degrees and
   triangulations", arXiv:2310.07377 (v2), https://arxiv.org/abs/2310.07377v2, DOI:
   https://doi.org/10.1112/blms.13148. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_07377.GoldnerRecursion

/-!
# Split Infrastructure and Two-Stage Surplus Vanishing for Double-Multiplicativity

This module supplies the partition-renaming (`Option`), decomposition context (`DoubleCtx`,
`BalancedCtx`), unbalanced vanishing, Goldner Type I/Type II double sum expansion, and two-stage
surplus vanishing lemmas used in the proof of Lemma 3.1 of
`CrossRatioEmbeddings_v2.tex`.

## Main declarations

* `Papers.arxiv_2310_07377.liftOpt`, `mapToOne_comp_of_mem`, `mapToTwo_comp_of_sdiff`,
  `equivOptionSubtype`, `equivOptionCompl`, `mapToTwo_eq_mapToOne_compl`: nested `Option`
  partition renaming maps and equivalences.
* `Papers.arxiv_2310_07377.DoubleCtx`, `BalancedCtx`, `DoubleCtx.cards`,
  `DoubleCtx.unbalanced`, `BalancedCtx.swap56`, `BalancedCtx.typeOne`,
  `BalancedCtx.typeOne_typeTwo_sum`: three-way core-6 decomposition context and unbalanced
  vanishing.
* `Papers.arxiv_2310_07377.BalancedCtx.typeOneBal`, `innerOne`, `innerTwo`, `lhsTerm`, `lhsSupp`,
  `BalancedCtx.typeOne_double_sum`, `BalancedCtx.lhsSupp_empty_inters`: double Goldner expansion
  and two-stage surplus vanishing on Type I summands.

## Source correspondence

* `CrossRatioEmbeddings_v2.tex`:
  * Section 3, Lemma 3.1: intermediate setup, double expansion, and
    surplus vanishing steps.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_07377

/-! ### 1. `Option` lifting, nested split renaming, and reindexing equivalences -/

section OptionLifting

variable {I : Type*} [DecidableEq I]

/-- Embed the intersection `B ∩ A` into `Option A` via `some`. -/
def liftOpt (A B : Finset I) : Finset (Option A) := (B.subtype (· ∈ A)).image some

theorem liftOpt_def (A B : Finset I) :
    liftOpt A B = (B.subtype (· ∈ A)).image some := rfl

private def projOpt {A : Finset I} (B : Finset (Option A)) : Finset I :=
  B.biUnion fun o ↦ match o with | some a => {a.1} | none => ∅

lemma mem_liftOpt_some {A B : Finset I} (a : A) :
    some a ∈ liftOpt A B ↔ a.1 ∈ B := by simp [liftOpt]

lemma none_notMem_liftOpt (A B : Finset I) : (none : Option A) ∉ liftOpt A B := by
  simp [liftOpt]

private lemma mem_projOpt_iff {A : Finset I} {B : Finset (Option A)} {x : I} :
    x ∈ projOpt B ↔ ∃ (h : x ∈ A), some ⟨x, h⟩ ∈ B := by
  simp only [projOpt, Finset.mem_biUnion]
  refine ⟨?_, fun ⟨h, hm⟩ ↦ ⟨some ⟨x, h⟩, hm, by simp⟩⟩
  rintro ⟨_ | a, hm, hx⟩
  · simp at hx
  · rw [Finset.mem_singleton] at hx; subst hx; exact ⟨a.2, hm⟩

private lemma projOpt_subset {A : Finset I} (B : Finset (Option A)) : projOpt B ⊆ A :=
  fun _ hx ↦ (mem_projOpt_iff.mp hx).1

private lemma projOpt_liftOpt {A B : Finset I} (hBA : B ⊆ A) : projOpt (liftOpt A B) = B := by
  ext x; rw [mem_projOpt_iff]
  exact ⟨fun ⟨_, hm⟩ ↦ (mem_liftOpt_some _).mp hm,
    fun hx ↦ ⟨hBA hx, (mem_liftOpt_some _).mpr hx⟩⟩

private lemma liftOpt_projOpt {A : Finset I} {B : Finset (Option A)} (hnone : none ∉ B) :
    liftOpt A (projOpt B) = B := by
  ext o; cases o with
  | none => simp [none_notMem_liftOpt, hnone]
  | some a =>
    rw [mem_liftOpt_some, mem_projOpt_iff]
    exact ⟨fun ⟨_, hm⟩ ↦ hm, fun hm ↦ ⟨a.2, hm⟩⟩

lemma subtype_injOn_of_subset {A : Finset I} {𝒰 : Finset (Finset I)}
    (h𝒰 : ∀ S ∈ 𝒰, S ⊆ A) : Set.InjOn (Finset.subtype (· ∈ A)) 𝒰 := by
  intro S₁ hS₁ S₂ hS₂ hEq; ext x
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have h : (⟨x, h𝒰 S₁ hS₁ hx⟩ : A) ∈ S₁.subtype (· ∈ A) := Finset.mem_subtype.mpr hx
    rw [hEq] at h; exact Finset.mem_subtype.mp h
  · have h : (⟨x, h𝒰 S₂ hS₂ hx⟩ : A) ∈ S₂.subtype (· ∈ A) := Finset.mem_subtype.mpr hx
    rw [← hEq] at h; exact Finset.mem_subtype.mp h

lemma finset_image_eq_of_injOn {α β : Type*} [DecidableEq β] {f : α → β} {E S T : Finset α}
    (hf : Set.InjOn f E) (hS : S ⊆ E) (hT : T ⊆ E) (hEq : S.image f = T.image f) : S = T := by
  ext x; refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · rcases Finset.mem_image.mp (hEq ▸ Finset.mem_image_of_mem f hx) with ⟨y, hy, hyx⟩
    exact hf (hT hy) (hS hx) hyx ▸ hy
  · rcases Finset.mem_image.mp (hEq.symm ▸ Finset.mem_image_of_mem f hx) with ⟨y, hy, hyx⟩
    exact hf (hS hy) (hT hx) hyx ▸ hy

lemma card_subtype_eq {S A : Finset I} (hSA : S ⊆ A) :
    (S.subtype (· ∈ A)).card = S.card := by
  have himg : (S.subtype (· ∈ A)).image Subtype.val = S := by
    ext x; simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists]
    exact ⟨fun ⟨_, _, ha, hax⟩ ↦ hax ▸ ha, fun hx ↦ ⟨x, hSA hx, hx, rfl⟩⟩
  calc (S.subtype (· ∈ A)).card = ((S.subtype (· ∈ A)).image Subtype.val).card :=
        (Finset.card_image_of_injective _ Subtype.val_injective).symm
    _ = S.card := by rw [himg]

lemma card_inter_subtype_eq {A S P : Finset I} (hSA : S ⊆ A) :
    (S.subtype (· ∈ A) ∩ P.subtype (· ∈ A)).card = (S ∩ P).card := by
  have hEq : S.subtype (· ∈ A) ∩ P.subtype (· ∈ A) = (S ∩ P).subtype (· ∈ A) := by ext a; simp
  rw [hEq, card_subtype_eq (Finset.inter_subset_left.trans hSA)]

lemma card_liftOpt {A B : Finset I} (hBA : B ⊆ A) : (liftOpt A B).card = B.card := by
  rw [liftOpt, Finset.card_image_of_injective _ (Option.some_injective _), card_subtype_eq hBA]

private lemma card_compl_liftOpt {A B : Finset I} (hBA : B ⊆ A) :
    ((liftOpt A B)ᶜ : Finset (Option A)).card = (A \ B).card + 1 := by
  have h1 := Finset.card_add_card_compl (liftOpt A B)
  have h2 := Finset.card_sdiff_add_card_eq_card hBA
  rw [Fintype.card_option, Fintype.card_coe, card_liftOpt hBA] at h1; omega

lemma mapToOne_comp_of_mem {A B : Finset I} (hBA : B ⊆ A) {x : I} (hx : x ∈ B) :
    mapToOne (liftOpt A B) (mapToOne A x) =
      some ⟨some ⟨x, hBA hx⟩, (mem_liftOpt_some _).mpr hx⟩ := by
  rw [mapToOne_of_mem (hBA hx), mapToOne_of_mem ((mem_liftOpt_some _).mpr hx)]

lemma mapToOne_comp_of_notMem {A B : Finset I} {x : I} (hx : x ∉ B) :
    mapToOne (liftOpt A B) (mapToOne A x) = none := by
  by_cases hxA : x ∈ A
  · rw [mapToOne_of_mem hxA, mapToOne_of_notMem (by rwa [mem_liftOpt_some])]
  · rw [mapToOne_of_notMem hxA, mapToOne_of_notMem (none_notMem_liftOpt A B)]

lemma mapToTwo_comp_of_mem {A B : Finset I} (hBA : B ⊆ A) {x : I} (hx : x ∈ B) :
    mapToTwo (liftOpt A B) (mapToOne A x) = none := by
  rw [mapToOne_of_mem (hBA hx), mapToTwo_eq_none_of_mem ((mem_liftOpt_some _).mpr hx)]

lemma mapToTwo_comp_of_sdiff {A B : Finset I} {x : I} (hxA : x ∈ A) (hxB : x ∉ B) :
    mapToTwo (liftOpt A B) (mapToOne A x) =
      some ⟨some ⟨x, hxA⟩, Finset.mem_compl.mpr (by rwa [mem_liftOpt_some])⟩ := by
  rw [mapToOne_of_mem hxA, mapToTwo_of_notMem_left (by rwa [mem_liftOpt_some])]

lemma mapToTwo_comp_of_notMem {A B : Finset I} {x : I} (hxA : x ∉ A) :
    mapToTwo (liftOpt A B) (mapToOne A x) =
      some ⟨none, Finset.mem_compl.mpr (none_notMem_liftOpt A B)⟩ := by
  rw [mapToOne_of_notMem hxA, mapToTwo_of_notMem_left (none_notMem_liftOpt A B)]

lemma card_inter_liftOpt_eq {A B S : Finset I} (hBA : B ⊆ A) :
    (S.image (mapToOne A) ∩ liftOpt A B).card = (S ∩ B).card := by
  have heq : S.image (mapToOne A) ∩ liftOpt A B = (S ∩ B).image (mapToOne A) := by
    ext o; simp only [Finset.mem_inter, Finset.mem_image]
    cases o with
    | none =>
      simp only [none_notMem_liftOpt, and_false, false_iff, not_exists, not_and]
      rintro x ⟨_, hxB⟩ h0; rw [mapToOne_of_mem (hBA hxB)] at h0; exact absurd h0 (by simp)
    | some a =>
      rw [mem_liftOpt_some]
      refine ⟨?_, ?_⟩
      · rintro ⟨⟨x, hxS, hxa⟩, haB⟩
        by_cases hxA : x ∈ A
        · rw [mapToOne_of_mem hxA] at hxa
          have hEq : x = a.1 := congrArg Subtype.val (Option.some.inj hxa)
          exact ⟨a.1, ⟨hEq ▸ hxS, haB⟩, mapToOne_of_mem a.2⟩
        · rw [mapToOne_of_notMem hxA] at hxa; exact absurd hxa (by simp)
      · rintro ⟨x, ⟨hxS, hxB⟩, hxa⟩
        rw [mapToOne_of_mem (hBA hxB)] at hxa
        have hEq : x = a.1 := congrArg Subtype.val (Option.some.inj hxa)
        exact ⟨⟨x, hxS, by rw [mapToOne_of_mem (hBA hxB), hxa]⟩, hEq ▸ hxB⟩
  rw [heq, Finset.card_image_of_injOn]
  intro x hx y hy hEq
  rw [mapToOne_of_mem (hBA (Finset.mem_inter.mp hx).2),
    mapToOne_of_mem (hBA (Finset.mem_inter.mp hy).2)] at hEq
  exact congrArg Subtype.val (Option.some.inj hEq)

private lemma card_le_of_crossRatioDegree_ne_zero {J : Type*} [Fintype J] [DecidableEq J]
    {W W' : Finset (Finset J)} {K : Finset J}
    (hdeg : crossRatioDegree J W ≠ 0) (hsub : W' ⊆ W) (hbi : W'.biUnion id ⊆ K) :
    W' = ∅ ∨ W'.card + 3 ≤ K.card := by
  by_cases hne : W'.Nonempty
  · right; by_contra hlt; push Not at hlt
    exact hdeg (crossRatioDegree_surplus hsub hne ((Finset.card_le_card hbi).trans_lt hlt))
  · left; exact Finset.not_nonempty_iff_eq_empty.mp hne

private lemma biUnion_image_phiOne_subset {A B E : Finset I} (F : Finset (Finset I))
    (hFE : ∀ S ∈ F, S ⊆ E) :
    let φ := mapToOne (liftOpt A B) ∘ mapToOne A
    (F.image (Finset.image φ)).biUnion id ⊆ (B ∩ E).image φ ∪ {none} := by
  intro φ o ho
  rcases Finset.mem_biUnion.mp ho with ⟨s, hs, hos⟩
  rcases Finset.mem_image.mp hs with ⟨S, hSF, rfl⟩
  rcases Finset.mem_image.mp hos with ⟨x, hxS, rfl⟩
  by_cases hxB : x ∈ B
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem φ
      (Finset.mem_inter.mpr ⟨hxB, hFE S hSF hxS⟩))
  · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (mapToOne_comp_of_notMem hxB))

private lemma biUnion_image_phiTwo_subset {A B E : Finset I} (hBA : B ⊆ A)
    (F : Finset (Finset I)) (hFE : ∀ S ∈ F, S ⊆ E) :
    let φ := mapToTwo (liftOpt A B) ∘ mapToOne A
    let star : Option ((liftOpt A B)ᶜ : Finset (Option A)) :=
      some ⟨none, Finset.mem_compl.mpr (none_notMem_liftOpt A B)⟩
    (F.image (Finset.image φ)).biUnion id ⊆ ((A \ B) ∩ E).image φ ∪ {none, star} := by
  intro φ star o ho
  rcases Finset.mem_biUnion.mp ho with ⟨s, hs, hos⟩
  rcases Finset.mem_image.mp hs with ⟨S, hSF, rfl⟩
  rcases Finset.mem_image.mp hos with ⟨x, hxS, rfl⟩
  by_cases hxB : x ∈ B
  · exact Finset.mem_union_right _ (by simp [φ, mapToTwo_comp_of_mem hBA hxB])
  · by_cases hxA : x ∈ A
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem φ
        (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxA, hxB⟩, hFE S hSF hxS⟩))
    · exact Finset.mem_union_right _ (by simp [φ, star, mapToTwo_comp_of_notMem hxA])

private lemma biUnion_image_phiTwo_subset_of_disjoint {A B E : Finset I} (hBE : Disjoint B E)
    (F : Finset (Finset I)) (hFE : ∀ S ∈ F, S ⊆ E) :
    let φ := mapToTwo (liftOpt A B) ∘ mapToOne A
    let star : Option ((liftOpt A B)ᶜ : Finset (Option A)) :=
      some ⟨none, Finset.mem_compl.mpr (none_notMem_liftOpt A B)⟩
    (F.image (Finset.image φ)).biUnion id ⊆ ((A \ B) ∩ E).image φ ∪ {star} := by
  intro φ star o ho
  rcases Finset.mem_biUnion.mp ho with ⟨s, hs, hos⟩
  rcases Finset.mem_image.mp hs with ⟨S, hSF, rfl⟩
  rcases Finset.mem_image.mp hos with ⟨x, hxS, rfl⟩
  have hxB : x ∉ B := Finset.disjoint_right.mp hBE (hFE S hSF hxS)
  by_cases hxA : x ∈ A
  · exact Finset.mem_union_left _ (Finset.mem_image_of_mem φ
      (Finset.mem_inter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxA, hxB⟩, hFE S hSF hxS⟩))
  · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (mapToTwo_comp_of_notMem hxA))

private lemma card_image_union_singleton_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) (b : β) : (s.image f ∪ {b}).card ≤ s.card + 1 :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le (by simp))

private lemma card_image_union_pair_le {α β : Type*} [DecidableEq β]
    (s : Finset α) (f : α → β) (b₁ b₂ : β) : (s.image f ∪ {b₁, b₂}).card ≤ s.card + 2 :=
  (Finset.card_union_le _ _).trans (Nat.add_le_add Finset.card_image_le Finset.card_le_two)

/-- Equivalence identifying `Option T` (where `T ⊆ E`) with the image of `P` plus `none` inside
`Option (liftOpt A B)`. -/
noncomputable def equivOptionSubtype {A B E P : Finset I} (hBA : B ⊆ A) (hPE : P ⊆ E)
    (hPB : P ⊆ B) {T : Finset E} (hT : T = P.subtype (· ∈ E)) :
    let φ := mapToOne (liftOpt A B) ∘ mapToOne A
    (P.image φ ∪ {none} : Finset (Option (liftOpt A B))) ≃ Option T :=
  let φ := mapToOne (liftOpt A B) ∘ mapToOne A
  let f : Option T → (P.image φ ∪ {none} : Finset (Option (liftOpt A B))) := fun o ↦
    match o with
    | none => ⟨none, Finset.mem_union_right _ (Finset.mem_singleton_self none)⟩
    | some t => ⟨φ t.1.1, Finset.mem_union_left _
        (Finset.mem_image_of_mem φ (Finset.mem_subtype.mp (hT ▸ t.2)))⟩
  (Equiv.ofBijective f ⟨by
    intro o₁ o₂ hEq
    rcases o₁ with _ | t₁ <;> rcases o₂ with _ | t₂
    · rfl
    · have h2 : t₂.1.1 ∈ P := by rw [← Finset.mem_subtype (p := (· ∈ E)), ← hT]; exact t₂.2
      have hv := congrArg Subtype.val hEq
      dsimp only [f, φ, Function.comp_apply] at hv
      rw [mapToOne_comp_of_mem hBA (hPB h2)] at hv; exact absurd hv (by simp)
    · have h1 : t₁.1.1 ∈ P := by rw [← Finset.mem_subtype (p := (· ∈ E)), ← hT]; exact t₁.2
      have hv := congrArg Subtype.val hEq
      dsimp only [f, φ, Function.comp_apply] at hv
      rw [mapToOne_comp_of_mem hBA (hPB h1)] at hv; exact absurd hv (by simp)
    · have h1 : t₁.1.1 ∈ P := by rw [← Finset.mem_subtype (p := (· ∈ E)), ← hT]; exact t₁.2
      have h2 : t₂.1.1 ∈ P := by rw [← Finset.mem_subtype (p := (· ∈ E)), ← hT]; exact t₂.2
      have hv := congrArg Subtype.val hEq
      dsimp only [f, φ, Function.comp_apply] at hv
      rw [mapToOne_comp_of_mem hBA (hPB h1), mapToOne_comp_of_mem hBA (hPB h2)] at hv
      have h12 : t₁.1.1 = t₂.1.1 := congrArg Subtype.val
        (Option.some.inj (by simpa using congrArg Subtype.val (Option.some.inj hv)))
      exact congrArg some (Subtype.ext (Subtype.ext h12)),
    by
    rintro ⟨o, ho⟩
    rcases Finset.mem_union.mp ho with himg | hnone
    · rcases Finset.mem_image.mp himg with ⟨x, hxP, rfl⟩
      exact ⟨some ⟨⟨x, hPE hxP⟩, hT ▸ Finset.mem_subtype.mpr hxP⟩, Subtype.ext rfl⟩
    · rw [Finset.mem_singleton] at hnone; exact ⟨none, Subtype.ext hnone.symm⟩⟩).symm

lemma image_equivOptionSubtype_eq {A B E P : Finset I} (hBA : B ⊆ A) (hPE : P ⊆ E)
    (hPB : P ⊆ B) (hBEP : B ∩ E = P) {T : Finset E} (hT : T = P.subtype (· ∈ E))
    {S : Finset I} (hSE : S ⊆ E) :
    let φ := mapToOne (liftOpt A B) ∘ mapToOne A
    let K : Finset (Option (liftOpt A B)) := P.image φ ∪ {none}
    ((S.image φ).subtype (· ∈ K)).image (equivOptionSubtype hBA hPE hPB hT) =
      (S.subtype (· ∈ E)).image (mapToOne T) := by
  intro φ K
  have happly : ∀ {x : I} (hxE : x ∈ E) (hm : φ x ∈ K),
      equivOptionSubtype hBA hPE hPB hT ⟨φ x, hm⟩ = mapToOne T ⟨x, hxE⟩ := fun {x} hxE hm ↦ by
    apply (equivOptionSubtype hBA hPE hPB hT).symm.injective
    rw [Equiv.symm_apply_apply]
    by_cases hxP : x ∈ P
    · rw [mapToOne_of_mem (hT ▸ Finset.mem_subtype.mpr hxP)]; rfl
    · have hxB : x ∉ B := fun h ↦ hxP (hBEP ▸ Finset.mem_inter.mpr ⟨h, hxE⟩)
      rw [mapToOne_of_notMem (by rw [hT, Finset.mem_subtype]; exact hxP)]
      exact Subtype.ext (mapToOne_comp_of_notMem (A := A) hxB)
  have hsub : S.image φ ⊆ K := fun o ho ↦ by
    rcases Finset.mem_image.mp ho with ⟨x, hxS, rfl⟩
    by_cases hxB : x ∈ B
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem φ
        (hBEP ▸ Finset.mem_inter.mpr ⟨hxB, hSE hxS⟩))
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (mapToOne_comp_of_notMem hxB))
  ext o; simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists]
  refine ⟨by rintro ⟨_, hkK, ⟨x, hxS, rfl⟩, rfl⟩
             exact ⟨x, hSE hxS, hxS, (happly (hSE hxS) hkK).symm⟩,
    by rintro ⟨x, hxE, hxS, rfl⟩
       have hkK := hsub (Finset.mem_image_of_mem φ hxS)
       exact ⟨φ x, hkK, ⟨x, hxS, rfl⟩, happly hxE hkK⟩⟩

/-- Equivalence identifying `Option ((liftOpt A B)ᶜ)` with `Option T` when
`T = insert q (A \ B) ⊆ E`. -/
def equivOptionCompl {A B E : Finset I} {q : I} (hqE : q ∈ E) (hqA : q ∉ A)
    (hABE : A \ B ⊆ E) {T : Finset E} (hT : T = (insert q (A \ B)).subtype (· ∈ E)) :
    Option ((liftOpt A B)ᶜ : Finset (Option A)) ≃ Option T where
  toFun o := match o with
    | none => none
    | some c => match hc : c.1 with
      | none => some ⟨⟨q, hqE⟩, hT ▸ Finset.mem_subtype.mpr (Finset.mem_insert_self q _)⟩
      | some a =>
        have haS : a.1 ∈ A \ B := Finset.mem_sdiff.mpr ⟨a.2, fun h ↦
          Finset.mem_compl.mp c.2 (hc.symm ▸ (mem_liftOpt_some a).mpr h)⟩
        some ⟨⟨a.1, hABE haS⟩, hT ▸ Finset.mem_subtype.mpr (Finset.mem_insert_of_mem haS)⟩
  invFun o := match o with
    | none => none
    | some t =>
      if hq : t.1.1 = q then some ⟨none, Finset.mem_compl.mpr (none_notMem_liftOpt A B)⟩
      else
        have hsd : t.1.1 ∈ A \ B :=
          (Finset.mem_insert.mp (Finset.mem_subtype.mp (hT ▸ t.2))).resolve_left hq
        some ⟨some ⟨t.1.1, (Finset.mem_sdiff.mp hsd).1⟩,
          Finset.mem_compl.mpr (by rw [mem_liftOpt_some]; exact (Finset.mem_sdiff.mp hsd).2)⟩
  left_inv o := by
    rcases o with _ | ⟨_ | a, hc⟩
    · rfl
    · simp
    · have hne : a.1 ≠ q := fun h ↦ hqA (h ▸ a.2)
      simp [hne]
  right_inv o := by
    rcases o with _ | t
    · rfl
    · dsimp only; split_ifs with hq
      · dsimp only; congr 1; apply Subtype.ext; apply Subtype.ext; exact hq.symm
      · rfl

lemma image_equivOptionCompl_eq {A B E : Finset I} {q : I} (hBA : B ⊆ A) (hqE : q ∈ E)
    (hqA : q ∉ A) (hABE : A \ B ⊆ E) (hEq : ∀ x ∈ E, x ∉ A → x = q)
    {T : Finset E} (hT : T = (insert q (A \ B)).subtype (· ∈ E))
    {S : Finset I} (hSE : S ⊆ E) :
    let φ := mapToTwo (liftOpt A B) ∘ mapToOne A
    (S.image φ).image (equivOptionCompl hqE hqA hABE hT) =
      (S.subtype (· ∈ E)).image (mapToOne T) := by
  intro φ
  have happly : ∀ {x : I} (hxE : x ∈ E),
      equivOptionCompl hqE hqA hABE hT (φ x) = mapToOne T ⟨x, hxE⟩ := fun {x} hxE ↦ by
    by_cases hxB : x ∈ B
    · have hxt : (⟨x, hxE⟩ : E) ∉ T := by
        rw [hT, Finset.mem_subtype, Finset.mem_insert, Finset.mem_sdiff]
        rintro (rfl | ⟨_, hnb⟩); exacts [hqA (hBA hxB), hnb hxB]
      rw [show φ x = none from mapToTwo_comp_of_mem hBA hxB, mapToOne_of_notMem hxt]; rfl
    · by_cases hxA : x ∈ A
      · have hsd : x ∈ A \ B := Finset.mem_sdiff.mpr ⟨hxA, hxB⟩
        rw [show φ x = _ from mapToTwo_comp_of_sdiff hxA hxB,
          mapToOne_of_mem (hT ▸ Finset.mem_subtype.mpr (Finset.mem_insert_of_mem hsd))]; rfl
      · have hxq : x = q := hEq x hxE hxA; subst hxq
        rw [show φ x = _ from mapToTwo_comp_of_notMem hxA,
          mapToOne_of_mem (hT ▸ Finset.mem_subtype.mpr (Finset.mem_insert_self x _))]; rfl
  ext o; simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists]
  exact ⟨by rintro ⟨_, ⟨x, hxS, rfl⟩, rfl⟩; exact ⟨x, hSE hxS, hxS, (happly (hSE hxS)).symm⟩,
    by rintro ⟨x, hxE, hxS, rfl⟩; exact ⟨φ x, ⟨x, hxS, rfl⟩, happly hxE⟩⟩

lemma crossRatioDegree_subtype_congr {U : Finset (Finset I)} {A B : Finset I}
    (hAB : A = B) :
    crossRatioDegree A ((U.filter (· ⊆ A)).image (Finset.subtype (· ∈ A))) =
      crossRatioDegree B ((U.filter (· ⊆ B)).image (Finset.subtype (· ∈ B))) := by
  subst hAB; rfl

end OptionLifting

/-! ### 2. Decomposition context, unbalanced vanishing, and Type I / Type II split -/

section SetupAndUnbalanced

lemma nodup6_ne {I : Type*} {i₁ i₂ i₃ i₄ i₅ i₆ : I}
    (hnd : [i₁, i₂, i₃, i₄, i₅, i₆].Nodup) :
    (i₁ ≠ i₂ ∧ i₁ ≠ i₃ ∧ i₁ ≠ i₄ ∧ i₁ ≠ i₅ ∧ i₁ ≠ i₆) ∧
    (i₂ ≠ i₃ ∧ i₂ ≠ i₄ ∧ i₂ ≠ i₅ ∧ i₂ ≠ i₆) ∧
    (i₃ ≠ i₄ ∧ i₃ ≠ i₅ ∧ i₃ ≠ i₆) ∧ (i₄ ≠ i₅ ∧ i₄ ≠ i₆) ∧ i₅ ≠ i₆ := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
  tauto

private lemma card_four_of_ne {I : Type*} [DecidableEq I] {a b c d : I}
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ({a, b, c, d} : Finset I).card = 4 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
    Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]

/-- Setup for a three-way cross-ratio decomposition of `I = {i₁, ..., i₆} ⊔ X ⊔ Y ⊔ Z`. -/
structure DoubleCtx (I : Type*) [Fintype I] [DecidableEq I] where
  /-- First distinguished core label. -/
  i₁ : I
  /-- Second distinguished core label. -/
  i₂ : I
  /-- Third distinguished core label. -/
  i₃ : I
  /-- Fourth distinguished core label. -/
  i₄ : I
  /-- Fifth distinguished core label. -/
  i₅ : I
  /-- Sixth distinguished core label. -/
  i₆ : I
  /-- The six core labels are pairwise distinct. -/
  hnd : [i₁, i₂, i₃, i₄, i₅, i₆].Nodup
  /-- First outer region disjoint from the core. -/
  X : Finset I
  /-- Second outer region disjoint from the core. -/
  Y : Finset I
  /-- Third outer region disjoint from the core. -/
  Z : Finset I
  /-- Disjointness of `{i₁, ..., i₆}` and `X`. -/
  hS₀X : Disjoint ({i₁, i₂, i₃, i₄, i₅, i₆} : Finset I) X
  /-- Disjointness of `{i₁, ..., i₆}` and `Y`. -/
  hS₀Y : Disjoint ({i₁, i₂, i₃, i₄, i₅, i₆} : Finset I) Y
  /-- Disjointness of `{i₁, ..., i₆}` and `Z`. -/
  hS₀Z : Disjoint ({i₁, i₂, i₃, i₄, i₅, i₆} : Finset I) Z
  /-- Disjointness of `X` and `Y`. -/
  hXY : Disjoint X Y
  /-- Disjointness of `X` and `Z`. -/
  hXZ : Disjoint X Z
  /-- Disjointness of `Y` and `Z`. -/
  hYZ : Disjoint Y Z
  /-- The core and outer regions cover all of `I`. -/
  hunion : ({i₁, i₂, i₃, i₄, i₅, i₆} : Finset I) ∪ X ∪ Y ∪ Z = Finset.univ
  /-- Family of `|I| - 3` four-element subsets of `I`. -/
  U : Finset (Finset I)
  /-- Dimension-matching subset count `|U| + 3 = |I|`. -/
  hU_card : U.card + 3 = Fintype.card I
  /-- Every subset in `U` has cardinality `4`. -/
  hU_four : ∀ S ∈ U, S.card = 4
  /-- Membership of `S₁ = {i₁, i₂, i₃, i₄}` in `U`. -/
  hS₁ : ({i₁, i₂, i₃, i₄} : Finset I) ∈ U
  /-- Membership of `S₂ = {i₃, i₄, i₅, i₆}` in `U`. -/
  hS₂ : ({i₃, i₄, i₅, i₆} : Finset I) ∈ U
  /-- Membership of `S₃ = {i₁, i₂, i₅, i₆}` in `U`. -/
  hS₃ : ({i₁, i₂, i₅, i₆} : Finset I) ∈ U
  /-- Every `S ∈ U` is supported in `X ∪ S₁`, `Y ∪ S₂`, or `Z ∪ S₃`. -/
  hU : ∀ S ∈ U, S ⊆ X ∪ {i₁, i₂, i₃, i₄} ∨ S ⊆ Y ∪ {i₃, i₄, i₅, i₆} ∨
    S ⊆ Z ∪ {i₁, i₂, i₅, i₆}

/-- A `DoubleCtx` whose three sub-families satisfy the balanced cardinality equations. -/
structure BalancedCtx (I : Type*) [Fintype I] [DecidableEq I] extends DoubleCtx I where
  /-- Balanced cardinality condition for `X ∪ S₁`. -/
  hUX_card : (U.filter (· ⊆ X ∪ {i₁, i₂, i₃, i₄})).card = X.card + 1
  /-- Balanced cardinality condition for `Y ∪ S₂`. -/
  hUY_card : (U.filter (· ⊆ Y ∪ {i₃, i₄, i₅, i₆})).card = Y.card + 1
  /-- Balanced cardinality condition for `Z ∪ S₃`. -/
  hUZ_card : (U.filter (· ⊆ Z ∪ {i₁, i₂, i₅, i₆})).card = Z.card + 1

section CtxDefs

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- The `6`-element core `{i₁, i₂, i₃, i₄, i₅, i₆}`. -/
abbrev DoubleCtx.S₀ (C : DoubleCtx I) : Finset I := {C.i₁, C.i₂, C.i₃, C.i₄, C.i₅, C.i₆}
theorem DoubleCtx.S₀_def (C : DoubleCtx I) :
    C.S₀ = {C.i₁, C.i₂, C.i₃, C.i₄, C.i₅, C.i₆} := rfl
/-- The core quadruple `S₁ = {i₁, i₂, i₃, i₄}`. -/
abbrev DoubleCtx.S₁ (C : DoubleCtx I) : Finset I := {C.i₁, C.i₂, C.i₃, C.i₄}
theorem DoubleCtx.S₁_def (C : DoubleCtx I) : C.S₁ = {C.i₁, C.i₂, C.i₃, C.i₄} := rfl
/-- The core quadruple `S₂ = {i₃, i₄, i₅, i₆}`. -/
abbrev DoubleCtx.S₂ (C : DoubleCtx I) : Finset I := {C.i₃, C.i₄, C.i₅, C.i₆}
theorem DoubleCtx.S₂_def (C : DoubleCtx I) : C.S₂ = {C.i₃, C.i₄, C.i₅, C.i₆} := rfl
/-- The core quadruple `S₃ = {i₁, i₂, i₅, i₆}`. -/
abbrev DoubleCtx.S₃ (C : DoubleCtx I) : Finset I := {C.i₁, C.i₂, C.i₅, C.i₆}
theorem DoubleCtx.S₃_def (C : DoubleCtx I) : C.S₃ = {C.i₁, C.i₂, C.i₅, C.i₆} := rfl
/-- First component index set `AX = X ∪ S₁`. -/
abbrev DoubleCtx.AX (C : DoubleCtx I) : Finset I := C.X ∪ C.S₁
theorem DoubleCtx.AX_def (C : DoubleCtx I) : C.AX = C.X ∪ C.S₁ := rfl
/-- Second component index set `AY = Y ∪ S₂`. -/
abbrev DoubleCtx.AY (C : DoubleCtx I) : Finset I := C.Y ∪ C.S₂
theorem DoubleCtx.AY_def (C : DoubleCtx I) : C.AY = C.Y ∪ C.S₂ := rfl
/-- Third component index set `AZ = Z ∪ S₃`. -/
abbrev DoubleCtx.AZ (C : DoubleCtx I) : Finset I := C.Z ∪ C.S₃
theorem DoubleCtx.AZ_def (C : DoubleCtx I) : C.AZ = C.Z ∪ C.S₃ := rfl
/-- Subset of `U` contained in `AX`. -/
abbrev DoubleCtx.UX₀ (C : DoubleCtx I) : Finset (Finset I) := C.U.filter (· ⊆ C.AX)
/-- Subset of `U` contained in `AY`. -/
abbrev DoubleCtx.UY₀ (C : DoubleCtx I) : Finset (Finset I) := C.U.filter (· ⊆ C.AY)
/-- Subset of `U` contained in `AZ`. -/
abbrev DoubleCtx.UZ₀ (C : DoubleCtx I) : Finset (Finset I) := C.U.filter (· ⊆ C.AZ)
/-- Induced cross-ratio family on `AX`. -/
abbrev DoubleCtx.UX (C : DoubleCtx I) : Finset (Finset C.AX) :=
  C.UX₀.image (Finset.subtype (· ∈ C.AX))
/-- Induced cross-ratio family on `AY`. -/
abbrev DoubleCtx.UY (C : DoubleCtx I) : Finset (Finset C.AY) :=
  C.UY₀.image (Finset.subtype (· ∈ C.AY))
/-- Induced cross-ratio family on `AZ`. -/
abbrev DoubleCtx.UZ (C : DoubleCtx I) : Finset (Finset C.AZ) :=
  C.UZ₀.image (Finset.subtype (· ∈ C.AZ))

lemma DoubleCtx.h12 (C : DoubleCtx I) : C.i₁ ≠ C.i₂ := (nodup6_ne C.hnd).1.1
lemma DoubleCtx.h13 (C : DoubleCtx I) : C.i₁ ≠ C.i₃ := (nodup6_ne C.hnd).1.2.1
lemma DoubleCtx.h14 (C : DoubleCtx I) : C.i₁ ≠ C.i₄ := (nodup6_ne C.hnd).1.2.2.1
lemma DoubleCtx.h15 (C : DoubleCtx I) : C.i₁ ≠ C.i₅ := (nodup6_ne C.hnd).1.2.2.2.1
lemma DoubleCtx.h16 (C : DoubleCtx I) : C.i₁ ≠ C.i₆ := (nodup6_ne C.hnd).1.2.2.2.2
lemma DoubleCtx.h23 (C : DoubleCtx I) : C.i₂ ≠ C.i₃ := (nodup6_ne C.hnd).2.1.1
lemma DoubleCtx.h24 (C : DoubleCtx I) : C.i₂ ≠ C.i₄ := (nodup6_ne C.hnd).2.1.2.1
lemma DoubleCtx.h25 (C : DoubleCtx I) : C.i₂ ≠ C.i₅ := (nodup6_ne C.hnd).2.1.2.2.1
lemma DoubleCtx.h26 (C : DoubleCtx I) : C.i₂ ≠ C.i₆ := (nodup6_ne C.hnd).2.1.2.2.2
lemma DoubleCtx.h34 (C : DoubleCtx I) : C.i₃ ≠ C.i₄ := (nodup6_ne C.hnd).2.2.1.1
lemma DoubleCtx.h35 (C : DoubleCtx I) : C.i₃ ≠ C.i₅ := (nodup6_ne C.hnd).2.2.1.2.1
lemma DoubleCtx.h36 (C : DoubleCtx I) : C.i₃ ≠ C.i₆ := (nodup6_ne C.hnd).2.2.1.2.2
lemma DoubleCtx.h45 (C : DoubleCtx I) : C.i₄ ≠ C.i₅ := (nodup6_ne C.hnd).2.2.2.1.1
lemma DoubleCtx.h46 (C : DoubleCtx I) : C.i₄ ≠ C.i₆ := (nodup6_ne C.hnd).2.2.2.1.2
lemma DoubleCtx.h56 (C : DoubleCtx I) : C.i₅ ≠ C.i₆ := (nodup6_ne C.hnd).2.2.2.2

lemma DoubleCtx.S_subsets (C : DoubleCtx I) :
    C.S₁ ⊆ C.S₀ ∧ C.S₂ ⊆ C.S₀ ∧ C.S₃ ⊆ C.S₀ :=
  ⟨by intro x hx; simp only [DoubleCtx.S₀, DoubleCtx.S₁, Finset.mem_insert,
      Finset.mem_singleton] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> simp,
   by intro x hx; simp only [DoubleCtx.S₀, DoubleCtx.S₂, Finset.mem_insert,
      Finset.mem_singleton] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> simp,
   by intro x hx; simp only [DoubleCtx.S₀, DoubleCtx.S₃, Finset.mem_insert,
      Finset.mem_singleton] at hx ⊢; rcases hx with rfl | rfl | rfl | rfl <;> simp⟩

lemma DoubleCtx.cards (C : DoubleCtx I) :
    Fintype.card I = C.X.card + C.Y.card + C.Z.card + 6 ∧
    C.AX.card = C.X.card + 4 ∧ C.AY.card = C.Y.card + 4 ∧ C.AZ.card = C.Z.card + 4 ∧
    Disjoint C.UX₀ C.UY₀ ∧ Disjoint C.UX₀ C.UZ₀ ∧ Disjoint C.UY₀ C.UZ₀ ∧
    C.UX₀ ∪ C.UY₀ ∪ C.UZ₀ = C.U ∧ C.UX₀.card + C.UY₀.card + C.UZ₀.card = C.U.card := by
  have hS := C.S_subsets
  have hS₀_c : C.S₀.card = 6 := by
    rw [DoubleCtx.S₀, Finset.card_insert_of_notMem (by simp [C.h12, C.h13, C.h14, C.h15, C.h16]),
      Finset.card_insert_of_notMem (by simp [C.h23, C.h24, C.h25, C.h26]),
      card_four_of_ne C.h34 C.h35 C.h36 C.h45 C.h46 C.h56]
  have hI_c : Fintype.card I = C.X.card + C.Y.card + C.Z.card + 6 := by
    have hc : (C.S₀ ∪ C.X ∪ C.Y ∪ C.Z).card = Fintype.card I := by rw [C.hunion, Finset.card_univ]
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
          ⟨Finset.disjoint_union_left.mpr ⟨C.hS₀Z, C.hXZ⟩, C.hYZ⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨C.hS₀Y, C.hXY⟩),
      Finset.card_union_of_disjoint C.hS₀X, hS₀_c] at hc; omega
  have hAX_c : C.AX.card = C.X.card + 4 := by
    rw [Finset.card_union_of_disjoint (C.hS₀X.symm.mono_right hS.1),
      card_four_of_ne C.h12 C.h13 C.h14 C.h23 C.h24 C.h34]
  have hAY_c : C.AY.card = C.Y.card + 4 := by
    rw [Finset.card_union_of_disjoint (C.hS₀Y.symm.mono_right hS.2.1),
      card_four_of_ne C.h34 C.h35 C.h36 C.h45 C.h46 C.h56]
  have hAZ_c : C.AZ.card = C.Z.card + 4 := by
    rw [Finset.card_union_of_disjoint (C.hS₀Z.symm.mono_right hS.2.2),
      card_four_of_ne C.h12 C.h15 C.h16 C.h25 C.h26 C.h56]
  have hdisj_of : ∀ {P₁ P₂ S_a S_b : Finset I} {u v : I}, Disjoint P₁ P₂ → Disjoint C.S₀ P₁ →
      Disjoint C.S₀ P₂ → S_a ⊆ C.S₀ → S_b ⊆ C.S₀ → S_a ∩ S_b ⊆ {u, v} →
      Disjoint (C.U.filter (· ⊆ P₁ ∪ S_a)) (C.U.filter (· ⊆ P₂ ∪ S_b)) :=
    fun {P₁ P₂ S_a S_b u v} hP h1 h2 hs1 hs2 hSS ↦ Finset.disjoint_left.mpr fun S hm1 hm2 ↦ by
      have hinter : (P₁ ∪ S_a) ∩ (P₂ ∪ S_b) ⊆ {u, v} := fun x hx ↦ by
        rcases Finset.mem_inter.mp hx with ⟨hxa, hxb⟩
        rcases Finset.mem_union.mp hxa with hp1 | hsa <;>
          rcases Finset.mem_union.mp hxb with hp2 | hsb
        · exact absurd hp2 (Finset.disjoint_left.mp hP hp1)
        · exact absurd hp1 (Finset.disjoint_left.mp h1 (hs2 hsb))
        · exact absurd hp2 (Finset.disjoint_left.mp h2 (hs1 hsa))
        · exact hSS (Finset.mem_inter.mpr ⟨hsa, hsb⟩)
      have hle := (Finset.card_le_card ((Finset.subset_inter (Finset.mem_filter.mp hm1).2
        (Finset.mem_filter.mp hm2).2).trans hinter)).trans Finset.card_le_two
      have h4 := C.hU_four S (Finset.mem_filter.mp hm1).1; omega
  have hdXY : Disjoint C.UX₀ C.UY₀ := hdisj_of C.hXY C.hS₀X C.hS₀Y hS.1 hS.2.1 (by
    intro x hx; rcases Finset.mem_inter.mp hx with ⟨h1, h2⟩
    simp only [DoubleCtx.S₁, DoubleCtx.S₂, Finset.mem_insert, Finset.mem_singleton] at h1 h2 ⊢
    rcases h1 with rfl | rfl | rfl | rfl
    · exact absurd h2 (by simp [C.h13, C.h14, C.h15, C.h16])
    · exact absurd h2 (by simp [C.h23, C.h24, C.h25, C.h26])
    · exact Or.inl rfl
    · exact Or.inr rfl)
  have hdXZ : Disjoint C.UX₀ C.UZ₀ := hdisj_of C.hXZ C.hS₀X C.hS₀Z hS.1 hS.2.2 (by
    intro x hx; rcases Finset.mem_inter.mp hx with ⟨h1, h3⟩
    simp only [DoubleCtx.S₁, DoubleCtx.S₃, Finset.mem_insert, Finset.mem_singleton] at h1 h3 ⊢
    rcases h1 with rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact absurd h3 (by simp [C.h13.symm, C.h23.symm, C.h35, C.h36])
    · exact absurd h3 (by simp [C.h14.symm, C.h24.symm, C.h45, C.h46]))
  have hdYZ : Disjoint C.UY₀ C.UZ₀ := hdisj_of C.hYZ C.hS₀Y C.hS₀Z hS.2.1 hS.2.2 (by
    intro x hx; rcases Finset.mem_inter.mp hx with ⟨h2, h3⟩
    simp only [DoubleCtx.S₂, DoubleCtx.S₃, Finset.mem_insert, Finset.mem_singleton] at h2 h3 ⊢
    rcases h2 with rfl | rfl | rfl | rfl
    · exact absurd h3 (by simp [C.h13.symm, C.h23.symm, C.h35, C.h36])
    · exact absurd h3 (by simp [C.h14.symm, C.h24.symm, C.h45, C.h46])
    · exact Or.inl rfl
    · exact Or.inr rfl)
  have hU_un : C.UX₀ ∪ C.UY₀ ∪ C.UZ₀ = C.U := by
    ext S; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ by rcases h with (⟨hS, _⟩ | ⟨hS, _⟩) | ⟨hS, _⟩ <;> exact hS,
      fun hS ↦ by rcases C.hU S hS with h | h | h <;> [exact Or.inl (Or.inl ⟨hS, h⟩);
        exact Or.inl (Or.inr ⟨hS, h⟩); exact Or.inr ⟨hS, h⟩]⟩
  have hU_sum : C.UX₀.card + C.UY₀.card + C.UZ₀.card = C.U.card := by
    calc C.UX₀.card + C.UY₀.card + C.UZ₀.card
        = (C.UX₀ ∪ C.UY₀ ∪ C.UZ₀).card := by
          rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdXZ, hdYZ⟩),
            Finset.card_union_of_disjoint hdXY]
      _ = C.U.card := by rw [hU_un]
  exact ⟨hI_c, hAX_c, hAY_c, hAZ_c, hdXY, hdXZ, hdYZ, hU_un, hU_sum⟩

lemma DoubleCtx.unbalanced (C : DoubleCtx I)
    (hnot : ¬ (C.UX₀.card = C.X.card + 1 ∧ C.UY₀.card = C.Y.card + 1 ∧
      C.UZ₀.card = C.Z.card + 1)) :
    crossRatioDegree I C.U =
      2 * crossRatioDegree C.AX C.UX * crossRatioDegree C.AY C.UY * crossRatioDegree C.AZ C.UZ := by
  obtain ⟨hI_c, hAX_c, hAY_c, hAZ_c, -, -, -, -, hU_sum⟩ := C.cards
  have hsurp : ∀ (A : Finset I) {S : Finset I}, S ∈ C.U → S ⊆ A →
      A.card < (C.U.filter (· ⊆ A)).card + 3 → crossRatioDegree I C.U = 0 :=
    fun A {S} hSU hSA hlt ↦
    crossRatioDegree_surplus (U' := C.U.filter (· ⊆ A)) (Finset.filter_subset _ C.U)
      ⟨S, Finset.mem_filter.mpr ⟨hSU, hSA⟩⟩
      ((Finset.card_le_card fun x hx ↦ by
        rcases Finset.mem_biUnion.mp hx with ⟨T, hT, hxT⟩
        exact (Finset.mem_filter.mp hT).2 hxT).trans_lt hlt)
  have hzero : ∀ (A : Finset I), (C.U.filter (· ⊆ A)).card + 3 ≠ A.card →
      crossRatioDegree A ((C.U.filter (· ⊆ A)).image (Finset.subtype (· ∈ A))) = 0 := fun A hne ↦
    crossRatioDegree_eq_zero_of_not_valid fun h ↦ hne <| by
      have hc := h.2.1
      rw [Fintype.card_coe, Finset.card_image_of_injOn
        (subtype_injOn_of_subset fun S hS ↦ (Finset.mem_filter.mp hS).2)] at hc; exact hc
  have hLHS : crossRatioDegree I C.U = 0 := by
    have hgt : C.X.card + 1 < C.UX₀.card ∨ C.Y.card + 1 < C.UY₀.card ∨
        C.Z.card + 1 < C.UZ₀.card := by have := C.hU_card; omega
    rcases hgt with hX | hY | hZ
    · exact hsurp C.AX C.hS₁ Finset.subset_union_right (by dsimp only [DoubleCtx.UX₀] at hX; omega)
    · exact hsurp C.AY C.hS₂ Finset.subset_union_right (by dsimp only [DoubleCtx.UY₀] at hY; omega)
    · exact hsurp C.AZ C.hS₃ Finset.subset_union_right (by dsimp only [DoubleCtx.UZ₀] at hZ; omega)
  have hRHS : 2 * crossRatioDegree C.AX C.UX * crossRatioDegree C.AY C.UY *
      crossRatioDegree C.AZ C.UZ = 0 := by
    have hne : C.UX₀.card ≠ C.X.card + 1 ∨ C.UY₀.card ≠ C.Y.card + 1 ∨
        C.UZ₀.card ≠ C.Z.card + 1 := by by_contra h; push Not at h; exact hnot h
    rcases hne with hX | hY | hZ
    · rw [hzero C.AX (by dsimp only [DoubleCtx.UX₀] at hX; omega)]; simp
    · rw [hzero C.AY (by dsimp only [DoubleCtx.UY₀] at hY; omega)]; simp
    · rw [hzero C.AZ (by dsimp only [DoubleCtx.UZ₀] at hZ; omega)]; simp
  rw [hLHS, hRHS]

/-- Swap the roles of `i₅` and `i₆` (exchanging `Y, S₂` with `Z, S₃` and Type I with Type II). -/
def BalancedCtx.swap56 (C : BalancedCtx I) : BalancedCtx I :=
  have h0 : ({C.i₁, C.i₂, C.i₃, C.i₄, C.i₆, C.i₅} : Finset I) = C.S₀ := by
    simp only [DoubleCtx.S₀, Finset.pair_comm C.i₆ C.i₅]
  have h2 : ({C.i₃, C.i₄, C.i₆, C.i₅} : Finset I) = C.S₂ := by
    simp only [DoubleCtx.S₂, Finset.pair_comm C.i₆ C.i₅]
  have h3 : ({C.i₁, C.i₂, C.i₆, C.i₅} : Finset I) = C.S₃ := by
    simp only [DoubleCtx.S₃, Finset.pair_comm C.i₆ C.i₅]
  { i₁ := C.i₁, i₂ := C.i₂, i₃ := C.i₃, i₄ := C.i₄, i₅ := C.i₆, i₆ := C.i₅
    hnd := by
      have h := nodup6_ne C.hnd
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      exact ⟨⟨h.1.1, h.1.2.1, h.1.2.2.1, h.1.2.2.2.2, h.1.2.2.2.1⟩,
        ⟨h.2.1.1, h.2.1.2.1, h.2.1.2.2.2, h.2.1.2.2.1⟩,
        ⟨h.2.2.1.1, h.2.2.1.2.2, h.2.2.1.2.1⟩, ⟨h.2.2.2.1.2, h.2.2.2.1.1⟩, h.2.2.2.2.symm⟩
    X := C.X, Y := C.Y, Z := C.Z
    hS₀X := h0.symm ▸ C.hS₀X, hS₀Y := h0.symm ▸ C.hS₀Y, hS₀Z := h0.symm ▸ C.hS₀Z
    hXY := C.hXY, hXZ := C.hXZ, hYZ := C.hYZ, hunion := h0.symm ▸ C.hunion
    U := C.U, hU_card := C.hU_card, hU_four := C.hU_four
    hS₁ := C.hS₁, hS₂ := h2.symm ▸ C.hS₂, hS₃ := h3.symm ▸ C.hS₃
    hU := fun S hS ↦ by rw [h2, h3]; exact C.hU S hS
    hUX_card := C.hUX_card, hUY_card := h2.symm ▸ C.hUY_card, hUZ_card := h3.symm ▸ C.hUZ_card }

lemma BalancedCtx.swap56_AY (C : BalancedCtx I) : C.swap56.AY = C.AY := by
  simp [BalancedCtx.swap56, DoubleCtx.AY, DoubleCtx.S₂, Finset.pair_comm]

lemma BalancedCtx.swap56_AZ (C : BalancedCtx I) : C.swap56.AZ = C.AZ := by
  simp [BalancedCtx.swap56, DoubleCtx.AZ, DoubleCtx.S₃, Finset.pair_comm]

/-- Type I Goldner partitions (`i₅ ∈ A₁`, `i₆ ∉ A₁`). -/
abbrev BalancedCtx.typeOne (C : BalancedCtx I) : Finset (Finset I) :=
  (goldnerPartitions C.U C.i₁ C.i₂ C.i₃ C.i₄).filter fun A₁ ↦ C.i₅ ∈ A₁ ∧ C.i₆ ∉ A₁

lemma BalancedCtx.typeOne_typeTwo_sum (C : BalancedCtx I) :
    crossRatioDegree I C.U =
      (∑ A₁ ∈ C.typeOne,
        crossRatioDegree (Option A₁) (splitSubsetsOne C.U C.S₁ A₁) *
        crossRatioDegree (Option (A₁ᶜ : Finset I)) (splitSubsetsTwo C.U C.S₁ A₁)) +
      (∑ A₁ ∈ C.swap56.typeOne,
        crossRatioDegree (Option A₁) (splitSubsetsOne C.U C.S₁ A₁) *
        crossRatioDegree (Option (A₁ᶜ : Finset I)) (splitSubsetsTwo C.U C.S₁ A₁)) := by
  rw [crossRatioDegree_goldner_recursion C.hU_card C.hU_four C.h12 C.h13 C.h14 C.h23 C.h24 C.h34
    C.hS₁]
  have hdisj : Disjoint C.typeOne C.swap56.typeOne :=
    Finset.disjoint_left.mpr fun A₁ h1 h2 ↦
      (Finset.mem_filter.mp h1).2.2 (Finset.mem_filter.mp h2).2.1
  have hunion : C.typeOne ∪ C.swap56.typeOne = goldnerPartitions C.U C.i₁ C.i₂ C.i₃ C.i₄ := by
    ext A₁; rw [Finset.mem_union, Finset.mem_filter, Finset.mem_filter]
    refine ⟨fun h ↦ h.elim And.left And.left, fun hA₁ ↦ ?_⟩
    obtain ⟨hi₁, hi₂, hi₃, hi₄, hno2⟩ := mem_goldnerPartitions_iff.mp hA₁
    have hS₂_er : C.S₂ ∈ C.U.erase C.S₁ := Finset.mem_erase.mpr ⟨fun h ↦ by
      have hm : C.i₅ ∈ C.S₁ := h ▸ (by simp [DoubleCtx.S₂] : C.i₅ ∈ C.S₂)
      simp [DoubleCtx.S₁, C.h15.symm, C.h25.symm, C.h35.symm, C.h45.symm] at hm, C.hS₂⟩
    have hS₃_er : C.S₃ ∈ C.U.erase C.S₁ := Finset.mem_erase.mpr ⟨fun h ↦ by
      have hm : C.i₅ ∈ C.S₁ := h ▸ (by simp [DoubleCtx.S₃] : C.i₅ ∈ C.S₃)
      simp [DoubleCtx.S₁, C.h15.symm, C.h25.symm, C.h35.symm, C.h45.symm] at hm, C.hS₃⟩
    by_cases h5 : C.i₅ ∈ A₁ <;> by_cases h6 : C.i₆ ∈ A₁
    · exfalso; apply hno2 C.S₂ hS₂_er
      have heq : C.S₂ ∩ A₁ = {C.i₅, C.i₆} := by
        ext x; simp only [DoubleCtx.S₂, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro ⟨rfl | rfl | rfl | rfl, hx⟩ <;> [exact absurd hx hi₃;
          exact absurd hx hi₄; exact Or.inl rfl; exact Or.inr rfl],
          by rintro (rfl | rfl) <;> simp [h5, h6]⟩
      rw [heq, Finset.card_pair C.h56]
    · exact Or.inl ⟨hA₁, h5, h6⟩
    · exact Or.inr ⟨hA₁, h6, h5⟩
    · exfalso; apply hno2 C.S₃ hS₃_er
      have heq : C.S₃ ∩ A₁ = {C.i₁, C.i₂} := by
        ext x; simp only [DoubleCtx.S₃, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        exact ⟨by rintro ⟨rfl | rfl | rfl | rfl, hx⟩ <;> [exact Or.inl rfl; exact Or.inr rfl;
          exact absurd hx h5; exact absurd hx h6], by rintro (rfl | rfl) <;> simp [hi₁, hi₂]⟩
      rw [heq, Finset.card_pair C.h12]
  rw [← hunion, Finset.sum_union hdisj]

end CtxDefs

end SetupAndUnbalanced

/-! ### 3. Double expansion of Type I and two-stage surplus vanishing -/

section SurplusHelpers

variable {I : Type*} [DecidableEq I]

private lemma image_four_mapToOne {A : Finset I} {a b c d : I}
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∉ A) :
    ({a, b, c, d} : Finset I).image (mapToOne A) =
      ({some ⟨a, ha⟩, some ⟨b, hb⟩, some ⟨c, hc⟩, none} : Finset (Option A)) := by
  ext o; simp only [Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
  refine ⟨by rintro ⟨x, rfl | rfl | rfl | rfl, rfl⟩ <;> simp [ha, hb, hc, hd], ?_⟩
  rintro (rfl | rfl | rfl | rfl)
  · exact ⟨a, Or.inl rfl, mapToOne_of_mem ha⟩
  · exact ⟨b, Or.inr (Or.inl rfl), mapToOne_of_mem hb⟩
  · exact ⟨c, Or.inr (Or.inr (Or.inl rfl)), mapToOne_of_mem hc⟩
  · exact ⟨d, Or.inr (Or.inr (Or.inr rfl)), mapToOne_of_notMem hd⟩

private lemma card_inter_four_of_three {A : Finset I} {a b c d : I}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∉ A) :
    (({a, b, c, d} : Finset I) ∩ A).card = 3 := by
  have heq : ({a, b, c, d} : Finset I) ∩ A = {a, b, c} := by
    ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro ⟨rfl | rfl | rfl | rfl, hx⟩ <;> [exact Or.inl rfl; exact Or.inr (Or.inl rfl);
      exact Or.inr (Or.inr rfl); exact absurd hx hd],
      by rintro (rfl | rfl | rfl) <;> simp [ha, hb, hc]⟩
  rw [heq, Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]

private lemma card_inter_union_le {K P S : Finset I} :
    (K ∩ (P ∪ S)).card ≤ (K ∩ P).card + (K ∩ S).card := by
  rw [Finset.inter_union_distrib_left]; exact Finset.card_union_le _ _

private lemma card_three_partition_image {α β : Type*} [DecidableEq α] [DecidableEq β]
    {F F₁ F₂ F₃ : Finset α} {g : α → β}
    (hd12 : Disjoint F₁ F₂) (hd13 : Disjoint F₁ F₃) (hd23 : Disjoint F₂ F₃)
    (hu : F₁ ∪ F₂ ∪ F₃ = F) (hg : Set.InjOn g F) :
    (F₁.image g).card + (F₂.image g).card + (F₃.image g).card = (F.image g).card := by
  have hs1 : F₁ ⊆ F := by rw [← hu]; exact Finset.subset_union_left.trans Finset.subset_union_left
  have hs2 : F₂ ⊆ F := by rw [← hu]; exact Finset.subset_union_right.trans Finset.subset_union_left
  have hs3 : F₃ ⊆ F := by rw [← hu]; exact Finset.subset_union_right
  rw [Finset.card_image_of_injOn (hg.mono hs1), Finset.card_image_of_injOn (hg.mono hs2),
    Finset.card_image_of_injOn (hg.mono hs3), Finset.card_image_of_injOn hg, ← hu,
    Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
    Finset.card_union_of_disjoint hd12]

private lemma stage1_surplus {A B E₁ E₂ E₃ P₁ P₂ P₃ : Finset I} (hBA : B ⊆ A)
    {F : Finset (Finset I)}
    (hd12 : Disjoint (F.filter (· ⊆ E₁)) (F.filter (· ⊆ E₂)))
    (hd13 : Disjoint (F.filter (· ⊆ E₁)) (F.filter (· ⊆ E₃)))
    (hd23 : Disjoint (F.filter (· ⊆ E₂)) (F.filter (· ⊆ E₃)))
    (hu : F.filter (· ⊆ E₁) ∪ F.filter (· ⊆ E₂) ∪ F.filter (· ⊆ E₃) = F)
    (hinj : Set.InjOn (Finset.image (mapToOne (liftOpt A B) ∘ mapToOne A)) F)
    (hdeg : crossRatioDegree (Option (liftOpt A B))
      (F.image (Finset.image (mapToOne (liftOpt A B) ∘ mapToOne A))) ≠ 0)
    (hB_card : B.card = (B ∩ P₁).card + (B ∩ P₂).card + (B ∩ P₃).card + 2)
    (hE₁ : (B ∩ E₁).card ≤ (B ∩ P₁).card + 2) (hE₂ : (B ∩ E₂).card ≤ (B ∩ P₂).card)
    (hE₃ : (B ∩ E₃).card ≤ (B ∩ P₃).card + 2) : B ∩ P₂ = ∅ := by
  set φ := mapToOne (liftOpt A B) ∘ mapToOne A
  have hW_c : (F.image (Finset.image φ)).card + 3 = B.card + 1 := by
    by_contra hne; exact hdeg (crossRatioDegree_eq_zero_of_not_valid fun h ↦ hne <| by
      have hc := h.2.1; rw [Fintype.card_option, Fintype.card_coe, card_liftOpt hBA] at hc
      exact hc)
  have hsum := card_three_partition_image hd12 hd13 hd23 hu hinj
  have hbd : ∀ E, ((F.filter (· ⊆ E)).image (Finset.image φ)) = ∅ ∨
      ((F.filter (· ⊆ E)).image (Finset.image φ)).card + 3 ≤ (B ∩ E).card + 1 := fun E ↦ by
    rcases card_le_of_crossRatioDegree_ne_zero hdeg
      (Finset.image_subset_image (Finset.filter_subset _ F))
      (biUnion_image_phiOne_subset (A := A) (B := B) (E := E) (F.filter (· ⊆ E))
        fun _ hS ↦ (Finset.mem_filter.mp hS).2) with h | h
    · exact Or.inl h
    · exact Or.inr (h.trans (card_image_union_singleton_le (B ∩ E) φ none))
  have h1 : ((F.filter (· ⊆ E₁)).image (Finset.image φ)).card ≤ (B ∩ P₁).card := by
    rcases hbd E₁ with h | h; · rw [h]; simp
    · omega
  have h3 : ((F.filter (· ⊆ E₃)).image (Finset.image φ)).card ≤ (B ∩ P₃).card := by
    rcases hbd E₃ with h | h; · rw [h]; simp
    · omega
  have h20 : (B ∩ P₂).card = 0 := by
    rcases hbd E₂ with h | h
    · have h0 : ((F.filter (· ⊆ E₂)).image (Finset.image φ)).card = 0 := by rw [h]; rfl
      omega
    · omega
  exact Finset.card_eq_zero.mp h20

private lemma stage2_surplus {A B E₁ E₂ E₃ P₁ P₂ P₃ : Finset I} (hBA : B ⊆ A)
    (hBE₂ : Disjoint B E₂) {F : Finset (Finset I)}
    (hd12 : Disjoint (F.filter (· ⊆ E₁)) (F.filter (· ⊆ E₂)))
    (hd13 : Disjoint (F.filter (· ⊆ E₁)) (F.filter (· ⊆ E₃)))
    (hd23 : Disjoint (F.filter (· ⊆ E₂)) (F.filter (· ⊆ E₃)))
    (hu : F.filter (· ⊆ E₁) ∪ F.filter (· ⊆ E₂) ∪ F.filter (· ⊆ E₃) = F)
    (hinj : Set.InjOn (Finset.image (mapToTwo (liftOpt A B) ∘ mapToOne A)) F)
    (hdeg : crossRatioDegree (Option ((liftOpt A B)ᶜ : Finset (Option A)))
      (F.image (Finset.image (mapToTwo (liftOpt A B) ∘ mapToOne A))) ≠ 0)
    (hD_card : (A \ B).card = ((A \ B) ∩ P₁).card + ((A \ B) ∩ P₂).card + ((A \ B) ∩ P₃).card + 1)
    (hE₁ : ((A \ B) ∩ E₁).card ≤ ((A \ B) ∩ P₁).card)
    (hE₂ : ((A \ B) ∩ E₂).card ≤ ((A \ B) ∩ P₂).card + 1)
    (hE₃ : ((A \ B) ∩ E₃).card ≤ ((A \ B) ∩ P₃).card + 1) :
    (A \ B) ∩ P₁ = ∅ ∧ (A \ B) ∩ P₂ = ∅ := by
  set φ := mapToTwo (liftOpt A B) ∘ mapToOne A
  have hW_c : (F.image (Finset.image φ)).card + 3 = (A \ B).card + 2 := by
    by_contra hne; exact hdeg (crossRatioDegree_eq_zero_of_not_valid fun h ↦ hne <| by
      have hc := h.2.1; rw [Fintype.card_option, Fintype.card_coe, card_compl_liftOpt hBA] at hc
      exact hc)
  have hsum := card_three_partition_image hd12 hd13 hd23 hu hinj
  have hbd : ∀ E, ((F.filter (· ⊆ E)).image (Finset.image φ)) = ∅ ∨
      ((F.filter (· ⊆ E)).image (Finset.image φ)).card + 3 ≤ ((A \ B) ∩ E).card + 2 := fun E ↦ by
    rcases card_le_of_crossRatioDegree_ne_zero hdeg
      (Finset.image_subset_image (Finset.filter_subset _ F))
      (biUnion_image_phiTwo_subset hBA (E := E) (F.filter (· ⊆ E))
        fun _ hS ↦ (Finset.mem_filter.mp hS).2) with h | h
    · exact Or.inl h
    · exact Or.inr (h.trans (card_image_union_pair_le ((A \ B) ∩ E) φ none _))
  have hb2 : ((F.filter (· ⊆ E₂)).image (Finset.image φ)) = ∅ ∨
      ((F.filter (· ⊆ E₂)).image (Finset.image φ)).card + 3 ≤ ((A \ B) ∩ E₂).card + 1 := by
    rcases card_le_of_crossRatioDegree_ne_zero hdeg
      (Finset.image_subset_image (Finset.filter_subset _ F))
      (biUnion_image_phiTwo_subset_of_disjoint hBE₂ (F.filter (· ⊆ E₂))
        fun _ hS ↦ (Finset.mem_filter.mp hS).2) with h | h
    · exact Or.inl h
    · exact Or.inr (h.trans (card_image_union_singleton_le ((A \ B) ∩ E₂) φ _))
  have h3 : ((F.filter (· ⊆ E₃)).image (Finset.image φ)).card ≤ ((A \ B) ∩ P₃).card := by
    rcases hbd E₃ with h | h; · rw [h]; simp
    · omega
  have h12 : ((A \ B) ∩ P₁).card = 0 ∧ ((A \ B) ∩ P₂).card = 0 := by
    rcases hbd E₁ with h1 | h1 <;> rcases hb2 with h2 | h2
    · have h10 : ((F.filter (· ⊆ E₁)).image (Finset.image φ)).card = 0 := by rw [h1]; rfl
      have h20 : ((F.filter (· ⊆ E₂)).image (Finset.image φ)).card = 0 := by rw [h2]; rfl
      omega
    · have h10 : ((F.filter (· ⊆ E₁)).image (Finset.image φ)).card = 0 := by rw [h1]; rfl
      omega
    · have h20 : ((F.filter (· ⊆ E₂)).image (Finset.image φ)).card = 0 := by rw [h2]; rfl
      omega
    · omega
  exact ⟨Finset.card_eq_zero.mp h12.1, Finset.card_eq_zero.mp h12.2⟩

private lemma nested_injOn_of_ne0 (F : Finset (Finset I)) {A B : Finset I}
    {a b c : I} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (hBA : B ⊆ A) (haB : a ∈ B) (hbB : b ∈ B) (hcB : c ∉ B)
    (S₀' : Finset (Option A)) (hS₀' : S₀' = {some ⟨a, ha⟩, some ⟨b, hb⟩, some ⟨c, hc⟩, none})
    (U₁ : Finset (Finset (Option A))) (hU₁ : U₁ = F.image (Finset.image (mapToOne A)))
    (hU₁_c : U₁.card = A.card - 2) (hU₁_4 : ∀ s ∈ U₁, s.card = 4) (hS_mem : S₀' ∈ U₁)
    (hno2 : ∀ s ∈ U₁.erase S₀', (s ∩ liftOpt A B).card ≠ 2)
    (hInj₁ : Set.InjOn (Finset.image (mapToOne A)) F)
    (hd1 : crossRatioDegree (Option (liftOpt A B)) (splitSubsetsOne U₁ S₀' (liftOpt A B)) ≠ 0)
    (hd2 : crossRatioDegree (Option ((liftOpt A B)ᶜ : Finset (Option A)))
      (splitSubsetsTwo U₁ S₀' (liftOpt A B)) ≠ 0) :
    let F₁ := F.filter fun S ↦ S.image (mapToOne A) ∈ splitFilterOne U₁ S₀' (liftOpt A B)
    let F₂ := F.filter fun S ↦ S.image (mapToOne A) ∈ splitFilterTwo U₁ S₀' (liftOpt A B)
    Set.InjOn (Finset.image (mapToOne (liftOpt A B) ∘ mapToOne A)) F₁ ∧
      F₁.image (Finset.image (mapToOne (liftOpt A B) ∘ mapToOne A)) =
        splitSubsetsOne U₁ S₀' (liftOpt A B) ∧
    Set.InjOn (Finset.image (mapToTwo (liftOpt A B) ∘ mapToOne A)) F₂ ∧
      F₂.image (Finset.image (mapToTwo (liftOpt A B) ∘ mapToOne A)) =
        splitSubsetsTwo U₁ S₀' (liftOpt A B) := by
  have h3A : 3 ≤ A.card := by
    have h := Finset.card_le_card (Finset.insert_subset ha (Finset.insert_subset hb
      (Finset.singleton_subset_iff.mpr hc)))
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc] at h; exact h
  have h2B : 2 ≤ (liftOpt A B).card := by
    rw [card_liftOpt hBA]
    simpa [Finset.card_pair hab] using Finset.card_le_card
      (Finset.insert_subset haB (Finset.singleton_subset_iff.mpr hbB))
  have h2Bc : 2 ≤ ((liftOpt A B)ᶜ : Finset (Option A)).card := by
    rw [card_compl_liftOpt hBA]
    have h1 : 1 ≤ (A \ B).card := Finset.card_pos.mpr ⟨c, Finset.mem_sdiff.mpr ⟨hc, hcB⟩⟩; omega
  have hc1 : (splitSubsetsOne U₁ S₀' (liftOpt A B)).card = (liftOpt A B).card - 2 := by
    by_contra hne; exact hd1 (crossRatioDegree_eq_zero_of_not_valid fun h ↦ hne <| by
      have hk := h.2.1; rw [Fintype.card_option, Fintype.card_coe] at hk; omega)
  have hc2 : (splitSubsetsTwo U₁ S₀' (liftOpt A B)).card =
      ((liftOpt A B)ᶜ : Finset (Option A)).card - 2 := by
    by_contra hne; exact hd2 (crossRatioDegree_eq_zero_of_not_valid fun h ↦ hne <| by
      have hk := h.2.1; rw [Fintype.card_option, Fintype.card_coe] at hk; omega)
  have hsp := split_filter_card_eq_and_injOn
    (i₁ := some ⟨a, ha⟩) (i₂ := some ⟨b, hb⟩) (i₃ := some ⟨c, hc⟩) (i₄ := none)
    (fun h ↦ hab (congrArg Subtype.val (Option.some.inj h))) (Option.some_ne_none _)
    (by rw [Fintype.card_option, Fintype.card_coe]; omega) hU₁_4 (hS₀' ▸ hS_mem)
    ((mem_liftOpt_some _).mpr haB) ((mem_liftOpt_some _).mpr hbB)
    (fun h ↦ hcB ((mem_liftOpt_some _).mp h)) (none_notMem_liftOpt A B)
    (fun s hs ↦ hno2 s (hS₀'.symm ▸ hs)) (hS₀' ▸ hc1) (hS₀' ▸ hc2)
  have hInj₂₁ : Set.InjOn (Finset.image (mapToOne (liftOpt A B)))
      (splitFilterOne U₁ S₀' (liftOpt A B)) := hS₀'.symm ▸ hsp.2.2.1
  have hInj₂₂ : Set.InjOn (Finset.image (mapToTwo (liftOpt A B)))
      (splitFilterTwo U₁ S₀' (liftOpt A B)) := hS₀'.symm ▸ hsp.2.2.2
  dsimp only
  refine ⟨fun S hS T hT hEq ↦ ?_, ?_, fun S hS T hT hEq ↦ ?_, ?_⟩
  · rw [← Finset.image_image, ← Finset.image_image] at hEq
    exact hInj₁ (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hT).1
      (hInj₂₁ (Finset.mem_filter.mp hS).2 (Finset.mem_filter.mp hT).2 hEq)
  · ext s; simp only [splitSubsetsOne_def, Finset.mem_image, Finset.mem_filter]
    exact ⟨by rintro ⟨S, ⟨_, hSF⟩, rfl⟩; exact ⟨S.image (mapToOne A), hSF, Finset.image_image⟩,
      by rintro ⟨s', hs', rfl⟩
         have hm : s' ∈ F.image (Finset.image (mapToOne A)) :=
           hU₁ ▸ Finset.mem_of_mem_erase hs'.1
         rcases Finset.mem_image.mp hm with ⟨S, hSF, rfl⟩
         exact ⟨S, ⟨hSF, hs'⟩, Finset.image_image.symm⟩⟩
  · rw [← Finset.image_image, ← Finset.image_image] at hEq
    exact hInj₁ (Finset.mem_filter.mp hS).1 (Finset.mem_filter.mp hT).1
      (hInj₂₂ (Finset.mem_filter.mp hS).2 (Finset.mem_filter.mp hT).2 hEq)
  · ext s; simp only [splitSubsetsTwo_def, Finset.mem_image, Finset.mem_filter]
    exact ⟨by rintro ⟨S, ⟨_, hSF⟩, rfl⟩; exact ⟨S.image (mapToOne A), hSF, Finset.image_image⟩,
      by rintro ⟨s', hs', rfl⟩
         have hm : s' ∈ F.image (Finset.image (mapToOne A)) :=
           hU₁ ▸ Finset.mem_of_mem_erase hs'.1
         rcases Finset.mem_image.mp hm with ⟨S, hSF, rfl⟩
         exact ⟨S, ⟨hSF, hs'⟩, Finset.image_image.symm⟩⟩

end SurplusHelpers

section DoubleExpansionAndSurplus

variable {I : Type*} [Fintype I] [DecidableEq I]

lemma mapToTwo_eq_mapToOne_compl (A : Finset I) :
    mapToTwo A = mapToOne (Aᶜ : Finset I) := by
  funext x; by_cases hx : x ∈ A
  · rw [mapToTwo_eq_none_of_mem hx, mapToOne_of_notMem (by simpa using hx)]
  · rw [mapToTwo_of_notMem_left hx, mapToOne_of_mem (Finset.mem_compl.mpr hx)]

/-- Type I Goldner partitions satisfying both component subset-count balances. -/
abbrev BalancedCtx.typeOneBal (C : BalancedCtx I) : Finset (Finset I) :=
  C.typeOne.filter fun A₁ ↦
    (splitSubsetsOne C.U C.S₁ A₁).card = A₁.card - 2 ∧
    (splitSubsetsTwo C.U C.S₁ A₁).card = A₁ᶜ.card - 2

/-- Admissible second-stage Goldner subsets `A₁₁ ⊆ A₁` separating `{i₁, i₂}` from `{i₅}`. -/
abbrev BalancedCtx.innerOne (C : BalancedCtx I) (A₁ : Finset I) : Finset (Finset I) :=
  Finset.univ.filter fun A₁₁ ↦
    A₁₁ ⊆ A₁ ∧ C.i₁ ∈ A₁₁ ∧ C.i₂ ∈ A₁₁ ∧ C.i₅ ∉ A₁₁ ∧
    ∀ s ∈ (splitSubsetsOne C.U C.S₁ A₁).erase (C.S₃.image (mapToOne A₁)),
      (s ∩ liftOpt A₁ A₁₁).card ≠ 2

/-- Admissible second-stage Goldner subsets `A₂₁ ⊆ A₁ᶜ` separating `{i₃, i₄}` from `{i₆}`. -/
abbrev BalancedCtx.innerTwo (C : BalancedCtx I) (A₁ : Finset I) : Finset (Finset I) :=
  Finset.univ.filter fun A₂₁ ↦
    A₂₁ ⊆ A₁ᶜ ∧ C.i₃ ∈ A₂₁ ∧ C.i₄ ∈ A₂₁ ∧ C.i₆ ∉ A₂₁ ∧
    ∀ s ∈ (splitSubsetsTwo C.U C.S₁ A₁).erase (C.S₂.image (mapToTwo A₁)),
      (s ∩ liftOpt (A₁ᶜ : Finset I) A₂₁).card ≠ 2

/-- Product of the four vertex cross-ratio degrees in the Type I double Goldner expansion. -/
noncomputable def BalancedCtx.lhsTerm (C : BalancedCtx I)
    (t : Finset I × Finset I × Finset I) : ℕ :=
  let U₁ := splitSubsetsOne C.U C.S₁ t.1
  let U₂ := splitSubsetsTwo C.U C.S₁ t.1
  let B₁ := liftOpt t.1 t.2.1
  let B₂ := liftOpt (t.1ᶜ : Finset I) t.2.2
  crossRatioDegree (Option B₁) (splitSubsetsOne U₁ (C.S₃.image (mapToOne t.1)) B₁) *
    crossRatioDegree (Option (B₁ᶜ : Finset (Option t.1)))
      (splitSubsetsTwo U₁ (C.S₃.image (mapToOne t.1)) B₁) *
    (crossRatioDegree (Option B₂) (splitSubsetsOne U₂ (C.S₂.image (mapToTwo t.1)) B₂) *
      crossRatioDegree (Option (B₂ᶜ : Finset (Option (t.1ᶜ : Finset I))))
        (splitSubsetsTwo U₂ (C.S₂.image (mapToTwo t.1)) B₂))

lemma BalancedCtx.lhsTerm_def (C : BalancedCtx I) (t : Finset I × Finset I × Finset I) :
    C.lhsTerm t =
      let U₁ := splitSubsetsOne C.U C.S₁ t.1
      let U₂ := splitSubsetsTwo C.U C.S₁ t.1
      let B₁ := liftOpt t.1 t.2.1
      let B₂ := liftOpt (t.1ᶜ : Finset I) t.2.2
      crossRatioDegree (Option B₁) (splitSubsetsOne U₁ (C.S₃.image (mapToOne t.1)) B₁) *
        crossRatioDegree (Option (B₁ᶜ : Finset (Option t.1)))
          (splitSubsetsTwo U₁ (C.S₃.image (mapToOne t.1)) B₁) *
        (crossRatioDegree (Option B₂) (splitSubsetsOne U₂ (C.S₂.image (mapToTwo t.1)) B₂) *
          crossRatioDegree (Option (B₂ᶜ : Finset (Option (t.1ᶜ : Finset I))))
            (splitSubsetsTwo U₂ (C.S₂.image (mapToTwo t.1)) B₂)) := rfl

/-- Support of nonzero Type I double Goldner expansion triples `(A₁, A₁₁, A₂₁)`. -/
noncomputable def BalancedCtx.lhsSupp (C : BalancedCtx I) :
    Finset (Finset I × Finset I × Finset I) :=
  Finset.univ.filter fun t ↦
    t.1 ∈ C.typeOneBal ∧ t.2.1 ∈ C.innerOne t.1 ∧ t.2.2 ∈ C.innerTwo t.1 ∧ C.lhsTerm t ≠ 0

lemma BalancedCtx.lhsSupp_def (C : BalancedCtx I) :
    C.lhsSupp = Finset.univ.filter (fun t ↦
      t.1 ∈ C.typeOneBal ∧ t.2.1 ∈ C.innerOne t.1 ∧ t.2.2 ∈ C.innerTwo t.1 ∧ C.lhsTerm t ≠ 0) :=
  rfl

private lemma goldner_recursion_liftOpt {A : Finset I} (W : Finset (Finset (Option A)))
    {a b c : I} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (S₀' : Finset (Option A)) (hS₀' : S₀' = {some ⟨a, ha⟩, some ⟨b, hb⟩, some ⟨c, hc⟩, none})
    (hW_c : W.card = A.card - 2) (hW_4 : ∀ s ∈ W, s.card = 4) (hS_mem : S₀' ∈ W) :
    crossRatioDegree (Option A) W =
      ∑ B ∈ Finset.univ.filter (fun B ↦ B ⊆ A ∧ a ∈ B ∧ b ∈ B ∧ c ∉ B ∧
          ∀ s ∈ W.erase S₀', (s ∩ liftOpt A B).card ≠ 2),
        crossRatioDegree (Option (liftOpt A B)) (splitSubsetsOne W S₀' (liftOpt A B)) *
        crossRatioDegree (Option ((liftOpt A B)ᶜ : Finset (Option A)))
          (splitSubsetsTwo W S₀' (liftOpt A B)) := by
  have h3A : 3 ≤ A.card := by
    have h := Finset.card_le_card (Finset.insert_subset ha (Finset.insert_subset hb
      (Finset.singleton_subset_iff.mpr hc)))
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc] at h; exact h
  have hWc' : W.card + 3 = Fintype.card (Option A) := by
    rw [Fintype.card_option, Fintype.card_coe]; omega
  rw [crossRatioDegree_goldner_recursion (U := W) hWc' hW_4
    (i₁ := some ⟨a, ha⟩) (i₂ := some ⟨b, hb⟩) (i₃ := some ⟨c, hc⟩) (i₄ := none)
    (fun h ↦ hab (congrArg Subtype.val (Option.some.inj h)))
    (fun h ↦ hac (congrArg Subtype.val (Option.some.inj h))) (Option.some_ne_none _)
    (fun h ↦ hbc (congrArg Subtype.val (Option.some.inj h))) (Option.some_ne_none _)
    (Option.some_ne_none _) (hS₀' ▸ hS_mem)]
  refine Finset.sum_nbij' projOpt (liftOpt A) ?_ ?_ ?_ ?_ ?_
  · intro B' hB'
    obtain ⟨h1, h2, h3, hnone, hno2⟩ := mem_goldnerPartitions_iff.mp hB'
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, projOpt_subset B',
      mem_projOpt_iff.mpr ⟨ha, h1⟩, mem_projOpt_iff.mpr ⟨hb, h2⟩,
      fun h ↦ h3 (mem_projOpt_iff.mp h).2, fun s hs ↦ ?_⟩
    rw [liftOpt_projOpt hnone]; exact hno2 s (hS₀' ▸ hs)
  · intro B hB
    obtain ⟨-, _, h1, h2, h3, hno2⟩ := Finset.mem_filter.mp hB
    exact mem_goldnerPartitions_iff.mpr ⟨(mem_liftOpt_some _).mpr h1, (mem_liftOpt_some _).mpr h2,
      fun h ↦ h3 ((mem_liftOpt_some _).mp h), none_notMem_liftOpt A B,
      fun s hs ↦ hno2 s (hS₀'.symm ▸ hs)⟩
  · intro B' hB'; exact liftOpt_projOpt (mem_goldnerPartitions_iff.mp hB').2.2.2.1
  · intro B hB; exact projOpt_liftOpt (Finset.mem_filter.mp hB).2.1
  · intro B' hB'; rw [liftOpt_projOpt (mem_goldnerPartitions_iff.mp hB').2.2.2.1, hS₀']

private lemma BalancedCtx.splitSubsets_aux (C : BalancedCtx I) {A₁ : Finset I}
    (hA₁ : A₁ ∈ C.typeOne) :
    let hgp := (Finset.mem_filter.mp hA₁).1
    let hi := mem_goldnerPartitions_iff.mp hgp
    let hi₅ := (Finset.mem_filter.mp hA₁).2.1
    let hi₆ := (Finset.mem_filter.mp hA₁).2.2
    (∀ s ∈ splitSubsetsOne C.U C.S₁ A₁, s.card = 4) ∧
    (∀ s ∈ splitSubsetsTwo C.U C.S₁ A₁, s.card = 4) ∧
    C.S₃.image (mapToOne A₁) = {some ⟨C.i₁, hi.1⟩, some ⟨C.i₂, hi.2.1⟩, some ⟨C.i₅, hi₅⟩, none} ∧
    C.S₂.image (mapToTwo A₁) = {some ⟨C.i₃, Finset.mem_compl.mpr hi.2.2.1⟩,
      some ⟨C.i₄, Finset.mem_compl.mpr hi.2.2.2.1⟩,
      some ⟨C.i₆, Finset.mem_compl.mpr hi₆⟩, none} ∧
    C.S₃.image (mapToOne A₁) ∈ splitSubsetsOne C.U C.S₁ A₁ ∧
    C.S₂.image (mapToTwo A₁) ∈ splitSubsetsTwo C.U C.S₁ A₁ := by
  obtain ⟨hgp, hi₅, hi₆⟩ := Finset.mem_filter.mp hA₁
  obtain ⟨hi₁, hi₂, hi₃, hi₄, -⟩ := mem_goldnerPartitions_iff.mp hgp
  have hS₃_ne : C.S₃ ≠ C.S₁ := fun h ↦ by
    have hm : C.i₅ ∈ C.S₁ := h ▸ (by simp [DoubleCtx.S₃] : C.i₅ ∈ C.S₃)
    simp [DoubleCtx.S₁, C.h15.symm, C.h25.symm, C.h35.symm, C.h45.symm] at hm
  have hS₂_ne : C.S₂ ≠ C.S₁ := fun h ↦ by
    have hm : C.i₅ ∈ C.S₁ := h ▸ (by simp [DoubleCtx.S₂] : C.i₅ ∈ C.S₂)
    simp [DoubleCtx.S₁, C.h15.symm, C.h25.symm, C.h35.symm, C.h45.symm] at hm
  have hS₂_swap : C.S₂ = ({C.i₃, C.i₄, C.i₆, C.i₅} : Finset I) := by
    simp only [DoubleCtx.S₂, Finset.pair_comm C.i₅ C.i₆]
  have h5c : C.i₅ ∉ A₁ᶜ := by simpa using hi₅
  refine ⟨fun s hs ↦ ?_, fun s hs ↦ ?_, image_four_mapToOne hi₁ hi₂ hi₅ hi₆, ?_, ?_, ?_⟩
  · rcases Finset.mem_image.mp hs with ⟨S, hSF, rfl⟩
    exact card_image_mapToOne_of_card_inter
      (C.hU_four S (Finset.mem_of_mem_erase (Finset.mem_filter.mp hSF).1))
      (Finset.mem_filter.mp hSF).2
  · rcases Finset.mem_image.mp hs with ⟨S, hSF, rfl⟩
    exact card_image_mapToTwo_of_card_inter
      (C.hU_four S (Finset.mem_of_mem_erase (Finset.mem_filter.mp hSF).1))
      (Finset.mem_filter.mp hSF).2
  · rw [mapToTwo_eq_mapToOne_compl, hS₂_swap]
    exact image_four_mapToOne (Finset.mem_compl.mpr hi₃) (Finset.mem_compl.mpr hi₄)
      (Finset.mem_compl.mpr hi₆) h5c
  · exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hS₃_ne, C.hS₃⟩,
      (card_inter_four_of_three C.h12 C.h15 C.h25 hi₁ hi₂ hi₅ hi₆).ge⟩)
  · exact Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨hS₂_ne, C.hS₂⟩, by
      rw [hS₂_swap]; exact (card_inter_four_of_three C.h34 C.h36 C.h46 (Finset.mem_compl.mpr hi₃)
        (Finset.mem_compl.mpr hi₄) (Finset.mem_compl.mpr hi₆) h5c).ge⟩)

lemma BalancedCtx.typeOne_double_sum (C : BalancedCtx I) :
    (∑ A₁ ∈ C.typeOne,
      crossRatioDegree (Option A₁) (splitSubsetsOne C.U C.S₁ A₁) *
      crossRatioDegree (Option (A₁ᶜ : Finset I)) (splitSubsetsTwo C.U C.S₁ A₁)) =
      ∑ t ∈ C.lhsSupp, C.lhsTerm t := by
  have hbal : (∑ A₁ ∈ C.typeOne,
      crossRatioDegree (Option A₁) (splitSubsetsOne C.U C.S₁ A₁) *
      crossRatioDegree (Option (A₁ᶜ : Finset I)) (splitSubsetsTwo C.U C.S₁ A₁)) =
      ∑ A₁ ∈ C.typeOneBal,
        crossRatioDegree (Option A₁) (splitSubsetsOne C.U C.S₁ A₁) *
        crossRatioDegree (Option (A₁ᶜ : Finset I)) (splitSubsetsTwo C.U C.S₁ A₁) := by
    symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun A₁ hA₁ hnot ↦ ?_
    obtain ⟨hi₁, hi₂, hi₃, hi₄, -⟩ := mem_goldnerPartitions_iff.mp (Finset.mem_filter.mp hA₁).1
    have h2_1 : 2 ≤ A₁.card := by
      simpa [Finset.card_pair C.h12] using Finset.card_le_card
        (Finset.insert_subset hi₁ (Finset.singleton_subset_iff.mpr hi₂))
    have h2_2 : 2 ≤ A₁ᶜ.card := by
      simpa [Finset.card_pair C.h34] using Finset.card_le_card
        (Finset.insert_subset (Finset.mem_compl.mpr hi₃)
          (Finset.singleton_subset_iff.mpr (Finset.mem_compl.mpr hi₄)))
    have hfail : (splitSubsetsOne C.U C.S₁ A₁).card ≠ A₁.card - 2 ∨
        (splitSubsetsTwo C.U C.S₁ A₁).card ≠ A₁ᶜ.card - 2 := by
      by_contra h; push Not at h; exact hnot (Finset.mem_filter.mpr ⟨hA₁, h⟩)
    rcases hfail with h1 | h2
    · rw [crossRatioDegree_eq_zero_of_not_valid (I := Option A₁) fun h ↦ by
        have hc := h.2.1; rw [Fintype.card_option, Fintype.card_coe] at hc; omega, zero_mul]
    · rw [crossRatioDegree_eq_zero_of_not_valid (I := Option (A₁ᶜ : Finset I)) fun h ↦ by
        have hc := h.2.1; rw [Fintype.card_option, Fintype.card_coe] at hc; omega, mul_zero]
  have hexp : ∀ A₁ ∈ C.typeOneBal,
      crossRatioDegree (Option A₁) (splitSubsetsOne C.U C.S₁ A₁) *
        crossRatioDegree (Option (A₁ᶜ : Finset I)) (splitSubsetsTwo C.U C.S₁ A₁) =
      ∑ A₁₁ ∈ C.innerOne A₁, ∑ A₂₁ ∈ C.innerTwo A₁, C.lhsTerm (A₁, A₁₁, A₂₁) := by
    intro A₁ hA₁
    obtain ⟨hT1, hU₁_c, hU₂_c⟩ := Finset.mem_filter.mp hA₁
    obtain ⟨hgp, hi₅, hi₆⟩ := Finset.mem_filter.mp hT1
    obtain ⟨hi₁, hi₂, hi₃, hi₄, -⟩ := mem_goldnerPartitions_iff.mp hgp
    obtain ⟨hU₁_4, hU₂_4, hS₃_im, hS₂_im, hS₃_m, hS₂_m⟩ := C.splitSubsets_aux hT1
    have hd1 := goldner_recursion_liftOpt (splitSubsetsOne C.U C.S₁ A₁) C.h12 C.h15 C.h25
      hi₁ hi₂ hi₅ (C.S₃.image (mapToOne A₁)) hS₃_im hU₁_c hU₁_4 hS₃_m
    have hd2 := goldner_recursion_liftOpt (splitSubsetsTwo C.U C.S₁ A₁) C.h34 C.h36 C.h46
      (Finset.mem_compl.mpr hi₃) (Finset.mem_compl.mpr hi₄) (Finset.mem_compl.mpr hi₆)
      (C.S₂.image (mapToTwo A₁)) hS₂_im hU₂_c hU₂_4 hS₂_m
    rw [hd1, hd2, Finset.sum_mul_sum]; rfl
  rw [hbal, Finset.sum_congr rfl hexp]; symm
  rw [BalancedCtx.lhsSupp, Finset.sum_filter, Fintype.sum_prod_type]
  conv_lhs => arg 2; ext A₁; rw [Fintype.sum_prod_type]
  have hinner : ∀ A₁ : Finset I,
      (∑ A₁₁ : Finset I, ∑ A₂₁ : Finset I,
        if A₁ ∈ C.typeOneBal ∧ A₁₁ ∈ C.innerOne A₁ ∧ A₂₁ ∈ C.innerTwo A₁ ∧
          C.lhsTerm (A₁, A₁₁, A₂₁) ≠ 0 then C.lhsTerm (A₁, A₁₁, A₂₁) else 0) =
      if A₁ ∈ C.typeOneBal then
        ∑ A₁₁ ∈ C.innerOne A₁, ∑ A₂₁ ∈ C.innerTwo A₁, C.lhsTerm (A₁, A₁₁, A₂₁) else 0 := by
    intro A₁; by_cases hA₁ : A₁ ∈ C.typeOneBal
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hA₁ h]
      trans ∑ A₁₁ : Finset I, if A₁₁ ∈ C.innerOne A₁ then
          ∑ A₂₁ ∈ C.innerTwo A₁, C.lhsTerm (A₁, A₁₁, A₂₁) else 0
      · refine Finset.sum_congr rfl fun A₁₁ _ ↦ ?_
        by_cases h11 : A₁₁ ∈ C.innerOne A₁
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd h11 h]
          trans ∑ A₂₁ : Finset I, if A₂₁ ∈ C.innerTwo A₁ then C.lhsTerm (A₁, A₁₁, A₂₁) else 0
          · refine Finset.sum_congr rfl fun A₂₁ _ ↦ ?_
            by_cases h21 : A₂₁ ∈ C.innerTwo A₁ <;> by_cases h0 : C.lhsTerm (A₁, A₁₁, A₂₁) = 0 <;>
              simp [hA₁, h11, h21, h0]
          · simp only [Finset.sum_ite_mem, Finset.univ_inter]
        · simp [h11]
      · simp only [Finset.sum_ite_mem, Finset.univ_inter]
    · simp [hA₁]
  simp_rw [hinner]; simp only [Finset.sum_ite_mem, Finset.univ_inter]

private lemma BalancedCtx.card_four_blocks (C : BalancedCtx I) (K : Finset I) :
    K.card = (K ∩ C.S₀).card + (K ∩ C.X).card + (K ∩ C.Y).card + (K ∩ C.Z).card := by
  have hd : ∀ {P Q : Finset I}, Disjoint P Q → Disjoint (K ∩ P) (K ∩ Q) := fun h ↦
    h.mono Finset.inter_subset_right Finset.inter_subset_right
  have hu : K ∩ C.S₀ ∪ K ∩ C.X ∪ K ∩ C.Y ∪ K ∩ C.Z = K := by
    rw [← Finset.inter_union_distrib_left, ← Finset.inter_union_distrib_left,
      ← Finset.inter_union_distrib_left, C.hunion, Finset.inter_univ]
  calc K.card = (K ∩ C.S₀ ∪ K ∩ C.X ∪ K ∩ C.Y ∪ K ∩ C.Z).card := by rw [hu]
    _ = (K ∩ C.S₀).card + (K ∩ C.X).card + (K ∩ C.Y).card + (K ∩ C.Z).card := by
      rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
            ⟨Finset.disjoint_union_left.mpr ⟨hd C.hS₀Z, hd C.hXZ⟩, hd C.hYZ⟩),
        Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd C.hS₀Y, hd C.hXY⟩),
        Finset.card_union_of_disjoint (hd C.hS₀X)]

lemma BalancedCtx.lhsSupp_empty_inters (C : BalancedCtx I)
    {t : Finset I × Finset I × Finset I} (ht : t ∈ C.lhsSupp) :
    t.2.1 ∩ C.Y = ∅ ∧ (t.1 \ t.2.1) ∩ C.X = ∅ ∧ (t.1 \ t.2.1) ∩ C.Y = ∅ ∧
    t.2.2 ∩ C.Z = ∅ ∧ (t.1ᶜ \ t.2.2) ∩ C.X = ∅ ∧ (t.1ᶜ \ t.2.2) ∩ C.Z = ∅ := by
  rcases t with ⟨A₁, A₁₁, A₂₁⟩
  obtain ⟨-, hBal, hIn1, hIn2, hTerm⟩ := Finset.mem_filter.mp ht
  dsimp only at hBal hIn1 hIn2 hTerm
  obtain ⟨hT1, hU₁_c, hU₂_c⟩ := Finset.mem_filter.mp hBal
  obtain ⟨hgp, hi₅, hi₆⟩ := Finset.mem_filter.mp hT1
  obtain ⟨hi₁, hi₂, hi₃, hi₄, hno2⟩ := mem_goldnerPartitions_iff.mp hgp
  obtain ⟨-, hA₁₁_sub, h1_11, h2_11, h5_11, hno2_1⟩ := Finset.mem_filter.mp hIn1
  obtain ⟨-, hA₂₁_sub, h3_21, h4_21, h6_21, hno2_2⟩ := Finset.mem_filter.mp hIn2
  simp only [BalancedCtx.lhsTerm, mul_ne_zero_iff] at hTerm
  obtain ⟨⟨hd11, hd12⟩, ⟨hd21, hd22⟩⟩ := hTerm
  obtain ⟨hU₁_4, hU₂_4, hS₃_im, hS₂_im, hS₃_m, hS₂_m⟩ := C.splitSubsets_aux hT1
  have hsp0 := split_filter_card_eq_and_injOn C.h12 C.h34 C.hU_card C.hU_four C.hS₁
    hi₁ hi₂ hi₃ hi₄ hno2 hU₁_c hU₂_c
  obtain ⟨hinj11, himg11, hinj12, himg12⟩ := nested_injOn_of_ne0 (splitFilterOne C.U C.S₁ A₁)
    C.h12 C.h15 C.h25 hi₁ hi₂ hi₅ hA₁₁_sub h1_11 h2_11 h5_11 (C.S₃.image (mapToOne A₁)) hS₃_im
    (splitSubsetsOne C.U C.S₁ A₁) rfl hU₁_c hU₁_4 hS₃_m hno2_1 hsp0.2.2.1 hd11 hd12
  obtain ⟨hinj21, himg21, hinj22, himg22⟩ := nested_injOn_of_ne0 (splitFilterTwo C.U C.S₁ A₁)
    (A := A₁ᶜ) C.h34 C.h36 C.h46 (Finset.mem_compl.mpr hi₃) (Finset.mem_compl.mpr hi₄)
    (Finset.mem_compl.mpr hi₆) hA₂₁_sub h3_21 h4_21 h6_21 (C.S₂.image (mapToTwo A₁)) hS₂_im
    (splitSubsetsTwo C.U C.S₁ A₁) (by rw [splitSubsetsTwo_def, mapToTwo_eq_mapToOne_compl])
    hU₂_c hU₂_4 hS₂_m hno2_2 (mapToTwo_eq_mapToOne_compl A₁ ▸ hsp0.2.2.2) hd21 hd22
  have hpartU : ∀ {F : Finset (Finset I)}, F ⊆ C.U →
      Disjoint (F.filter (· ⊆ C.AX)) (F.filter (· ⊆ C.AY)) ∧
      Disjoint (F.filter (· ⊆ C.AX)) (F.filter (· ⊆ C.AZ)) ∧
      Disjoint (F.filter (· ⊆ C.AY)) (F.filter (· ⊆ C.AZ)) ∧
      F.filter (· ⊆ C.AX) ∪ F.filter (· ⊆ C.AY) ∪ F.filter (· ⊆ C.AZ) = F := fun {F} hFU ↦ by
    obtain ⟨-, -, -, -, hdXY, hdXZ, hdYZ, -, -⟩ := C.cards
    refine ⟨hdXY.mono (Finset.filter_subset_filter _ hFU) (Finset.filter_subset_filter _ hFU),
      hdXZ.mono (Finset.filter_subset_filter _ hFU) (Finset.filter_subset_filter _ hFU),
      hdYZ.mono (Finset.filter_subset_filter _ hFU) (Finset.filter_subset_filter _ hFU), ?_⟩
    ext S; simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h ↦ by rcases h with (⟨hS, _⟩ | ⟨hS, _⟩) | ⟨hS, _⟩ <;> exact hS,
      fun hSF ↦ by rcases C.hU S (hFU hSF) with h | h | h <;>
        [exact Or.inl (Or.inl ⟨hSF, h⟩); exact Or.inl (Or.inr ⟨hSF, h⟩); exact Or.inr ⟨hSF, h⟩]⟩
  have hF1_sub : splitFilterOne C.U C.S₁ A₁ ⊆ C.U := fun _ hS ↦
    Finset.mem_of_mem_erase (Finset.mem_filter.mp hS).1
  have hF2_sub : splitFilterTwo C.U C.S₁ A₁ ⊆ C.U := fun _ hS ↦
    Finset.mem_of_mem_erase (Finset.mem_filter.mp hS).1
  have hA11_S0 : A₁₁ ∩ C.S₀ = {C.i₁, C.i₂} := by
    ext x; simp only [DoubleCtx.S₀, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro ⟨hx, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
      [exact Or.inl rfl; exact Or.inr rfl; exact absurd (hA₁₁_sub hx) hi₃;
       exact absurd (hA₁₁_sub hx) hi₄; exact absurd hx h5_11; exact absurd (hA₁₁_sub hx) hi₆],
      by rintro (rfl | rfl) <;> simp [h1_11, h2_11]⟩
  have hA12_S0 : (A₁ \ A₁₁) ∩ C.S₀ = {C.i₅} := by
    ext x; simp only [DoubleCtx.S₀, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨by rintro ⟨⟨hxA, hxn⟩, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
      [exact absurd h1_11 hxn; exact absurd h2_11 hxn; exact absurd hxA hi₃;
       exact absurd hxA hi₄; rfl; exact absurd hxA hi₆], by rintro rfl; simp [hi₅, h5_11]⟩
  have hA21_S0 : A₂₁ ∩ C.S₀ = {C.i₃, C.i₄} := by
    ext x; simp only [DoubleCtx.S₀, Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro ⟨hx, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
      [exact absurd hi₁ (Finset.mem_compl.mp (hA₂₁_sub hx));
       exact absurd hi₂ (Finset.mem_compl.mp (hA₂₁_sub hx)); exact Or.inl rfl; exact Or.inr rfl;
       exact absurd hi₅ (Finset.mem_compl.mp (hA₂₁_sub hx)); exact absurd hx h6_21],
      by rintro (rfl | rfl) <;> simp [h3_21, h4_21]⟩
  have hA22_S0 : (A₁ᶜ \ A₂₁) ∩ C.S₀ = {C.i₆} := by
    ext x; simp only [DoubleCtx.S₀, Finset.mem_inter, Finset.mem_sdiff, Finset.mem_compl,
      Finset.mem_insert, Finset.mem_singleton]
    exact ⟨by rintro ⟨⟨hxA, hxn⟩, rfl | rfl | rfl | rfl | rfl | rfl⟩ <;>
      [exact absurd hi₁ hxA; exact absurd hi₂ hxA; exact absurd h3_21 hxn;
       exact absurd h4_21 hxn; exact absurd hi₅ hxA; rfl], by rintro rfl; simp [hi₆, h6_21]⟩
  have hS := C.S_subsets
  have hleS : ∀ {K S : Finset I}, S ⊆ C.S₀ → (K ∩ S).card ≤ (K ∩ C.S₀).card := fun h ↦
    Finset.card_le_card (Finset.inter_subset_inter_left h)
  have hdisjS : ∀ {K S : Finset I}, S ⊆ C.S₀ → Disjoint (K ∩ C.S₀) S → K ∩ S = ∅ := fun hS hd ↦
    Finset.eq_empty_iff_forall_notMem.mpr fun x hx ↦
      Finset.disjoint_left.mp hd (Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
        hS (Finset.mem_inter.mp hx).2⟩) (Finset.mem_inter.mp hx).2
  have h11_S2 : A₁₁ ∩ C.S₂ = ∅ := hdisjS hS.2.1 (by
    rw [hA11_S0]; refine Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_
    simp only [DoubleCtx.S₂, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;>
      simp [C.h13, C.h14, C.h15, C.h16, C.h23, C.h24, C.h25, C.h26] at h2)
  have h21_S3 : A₂₁ ∩ C.S₃ = ∅ := hdisjS hS.2.2 (by
    rw [hA21_S0]; refine Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_
    simp only [DoubleCtx.S₃, Finset.mem_insert, Finset.mem_singleton] at h1 h2
    rcases h1 with rfl | rfl <;> simp [C.h13.symm, C.h23.symm, C.h35, C.h36,
      C.h14.symm, C.h24.symm, C.h45, C.h46] at h2)
  have h12_S1 : (A₁ \ A₁₁) ∩ C.S₁ = ∅ := hdisjS hS.1 (by
    rw [hA12_S0]; refine Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_
    rw [Finset.mem_singleton] at h1; subst h1
    simp [DoubleCtx.S₁, C.h15.symm, C.h25.symm, C.h35.symm, C.h45.symm] at h2)
  have h22_S1 : (A₁ᶜ \ A₂₁) ∩ C.S₁ = ∅ := hdisjS hS.1 (by
    rw [hA22_S0]; refine Finset.disjoint_left.mpr fun x h1 h2 ↦ ?_
    rw [Finset.mem_singleton] at h1; subst h1
    simp [DoubleCtx.S₁, C.h16.symm, C.h26.symm, C.h36.symm, C.h46.symm] at h2)
  have h11Y : A₁₁ ∩ C.Y = ∅ := by
    obtain ⟨hdXY, hdXZ, hdYZ, hu⟩ := hpartU ((Finset.filter_subset _ _).trans hF1_sub)
      (F := (splitFilterOne C.U C.S₁ A₁).filter fun S ↦
        S.image (mapToOne A₁) ∈ splitFilterOne (splitSubsetsOne C.U C.S₁ A₁)
          (C.S₃.image (mapToOne A₁)) (liftOpt A₁ A₁₁))
    refine stage1_surplus hA₁₁_sub hdXY hdXZ hdYZ hu hinj11 (himg11.symm ▸ hd11)
      (by have hc := C.card_four_blocks A₁₁; rw [hA11_S0, Finset.card_pair C.h12] at hc; omega)
      (card_inter_union_le.trans (Nat.add_le_add_left ((hleS hS.1).trans
        (by rw [hA11_S0, Finset.card_pair C.h12])) _))
      (card_inter_union_le.trans (by rw [h11_S2, Finset.card_empty, add_zero]))
      (card_inter_union_le.trans (Nat.add_le_add_left ((hleS hS.2.2).trans
        (by rw [hA11_S0, Finset.card_pair C.h12])) _))
  have h21Z : A₂₁ ∩ C.Z = ∅ := by
    obtain ⟨hdXY, hdXZ, hdYZ, hu⟩ := hpartU ((Finset.filter_subset _ _).trans hF2_sub)
      (F := (splitFilterTwo C.U C.S₁ A₁).filter fun S ↦
        S.image (mapToOne A₁ᶜ) ∈ splitFilterOne (splitSubsetsTwo C.U C.S₁ A₁)
          (C.S₂.image (mapToTwo A₁)) (liftOpt (A₁ᶜ : Finset I) A₂₁))
    refine stage1_surplus hA₂₁_sub hdXZ hdXY hdYZ.symm (by rw [Finset.union_right_comm]; exact hu)
      hinj21 (himg21.symm ▸ hd21)
      (by have hc := C.card_four_blocks A₂₁; rw [hA21_S0, Finset.card_pair C.h34] at hc; omega)
      (card_inter_union_le.trans (Nat.add_le_add_left ((hleS hS.1).trans
        (by rw [hA21_S0, Finset.card_pair C.h34])) _))
      (card_inter_union_le.trans (by rw [h21_S3, Finset.card_empty, add_zero]))
      (card_inter_union_le.trans (Nat.add_le_add_left ((hleS hS.2.1).trans
        (by rw [hA21_S0, Finset.card_pair C.h34])) _))
  have h12XY : (A₁ \ A₁₁) ∩ C.X = ∅ ∧ (A₁ \ A₁₁) ∩ C.Y = ∅ := by
    obtain ⟨hdXY, hdXZ, hdYZ, hu⟩ := hpartU ((Finset.filter_subset _ _).trans hF1_sub)
      (F := (splitFilterOne C.U C.S₁ A₁).filter fun S ↦
        S.image (mapToOne A₁) ∈ splitFilterTwo (splitSubsetsOne C.U C.S₁ A₁)
          (C.S₃.image (mapToOne A₁)) (liftOpt A₁ A₁₁))
    have hdisj : Disjoint A₁₁ C.AY := Finset.disjoint_iff_inter_eq_empty.mpr <| by
      rw [Finset.inter_union_distrib_left, h11Y, h11_S2, Finset.empty_union]
    refine stage2_surplus hA₁₁_sub hdisj hdXY hdXZ hdYZ hu hinj12 (himg12.symm ▸ hd12)
      (by have hc := C.card_four_blocks (A₁ \ A₁₁)
          rw [hA12_S0, Finset.card_singleton] at hc; omega)
      (card_inter_union_le.trans (by rw [h12_S1, Finset.card_empty, add_zero]))
      (card_inter_union_le.trans (Nat.add_le_add_left ((hleS hS.2.1).trans
        (by rw [hA12_S0, Finset.card_singleton])) _))
      (card_inter_union_le.trans (Nat.add_le_add_left ((hleS hS.2.2).trans
        (by rw [hA12_S0, Finset.card_singleton])) _))
  have h22XZ : (A₁ᶜ \ A₂₁) ∩ C.X = ∅ ∧ (A₁ᶜ \ A₂₁) ∩ C.Z = ∅ := by
    obtain ⟨hdXY, hdXZ, hdYZ, hu⟩ := hpartU ((Finset.filter_subset _ _).trans hF2_sub)
      (F := (splitFilterTwo C.U C.S₁ A₁).filter fun S ↦
        S.image (mapToOne A₁ᶜ) ∈ splitFilterTwo (splitSubsetsTwo C.U C.S₁ A₁)
          (C.S₂.image (mapToTwo A₁)) (liftOpt (A₁ᶜ : Finset I) A₂₁))
    have hdisj : Disjoint A₂₁ C.AZ := Finset.disjoint_iff_inter_eq_empty.mpr <| by
      rw [Finset.inter_union_distrib_left, h21Z, h21_S3, Finset.empty_union]
    refine stage2_surplus hA₂₁_sub hdisj hdXZ hdXY hdYZ.symm
      (by rw [Finset.union_right_comm]; exact hu) hinj22 (himg22.symm ▸ hd22)
      (by have hc := C.card_four_blocks (A₁ᶜ \ A₂₁)
          rw [hA22_S0, Finset.card_singleton] at hc; omega)
      (card_inter_union_le.trans (by rw [h22_S1, Finset.card_empty, add_zero]))
      (card_inter_union_le.trans (Nat.add_le_add_left ((hleS hS.2.2).trans
        (by rw [hA22_S0, Finset.card_singleton])) _))
      (card_inter_union_le.trans (Nat.add_le_add_left ((hleS hS.2.1).trans
        (by rw [hA22_S0, Finset.card_singleton])) _))
  exact ⟨h11Y, h12XY.1, h12XY.2, h21Z, h22XZ.1, h22XZ.2⟩

end DoubleExpansionAndSurplus

end Papers.arxiv_2310_07377
