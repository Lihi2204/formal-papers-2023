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

public import Papers.arxiv_2310_07377.DoubleSplit

/-!
# Vertex Factorizations and Canonical Bijection Setup for Double-Multiplicativity

This module proves the three-overlap vertex factorization lemmas (`vertex_three_overlap_eq`,
`vertex_compl_eq`) and sets up the canonical bijection maps (`mkA₁`, `mkA₁₁`, `mkA₂₁`, `mkAX`,
`mkAY`, `mkAZ`, `rhsTerm`, `rhsSupp`, and `mk_goldner_iff`) needed for Lemma 3.1 of
`CrossRatioEmbeddings_v2.tex`.

## Main declarations

* `Papers.arxiv_2310_07377.vertex_three_overlap_eq`, `Papers.arxiv_2310_07377.vertex_compl_eq`:
  factorization of cross-ratio degrees across the inner/outer vertices of the core decomposition.
* `Papers.arxiv_2310_07377.BalancedCtx.mkA₁`, `mkA₁₁`, `mkA₂₁`, `mkAX`, `mkAY`, `mkAZ`, `gpX`,
  `gpY`, `gpZ`, `rhsTerm`, `rhsSupp`: canonical reconstruction maps between LHS and RHS Goldner
  partitions.
* `Papers.arxiv_2310_07377.BalancedCtx.mk_sets`, `mk_inter_and_inj`, `mk_goldner_iff`:
  set-algebraic identities and Goldner admissibility equivalence.

## Source correspondence

* `CrossRatioEmbeddings_v2.tex`:
  * Section 3, Lemma 3.1: vertex factorizations and Goldner-partition
    bijection correspondence.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2310_07377

/-! ### 4. Vertex factorizations and canonical bijection setup -/

section VertexFactorization

variable {I : Type*} [DecidableEq I]

lemma vertex_three_overlap_eq {A B E₁ E₂ Q₁ Q₂ : Finset I} {a b : I} (hab : a ≠ b)
    (hBA : B ⊆ A) (hB : B = {a, b} ∪ Q₁ ∪ Q₂)
    (ha₁ : a ∉ Q₁) (hb₁ : b ∉ Q₁) (ha₂ : a ∉ Q₂) (hb₂ : b ∉ Q₂) (hQ₁₂ : Disjoint Q₁ Q₂)
    (hP₁E₁ : {a, b} ∪ Q₁ ⊆ E₁) (hBE₁ : B ∩ E₁ = {a, b} ∪ Q₁)
    (hP₂E₂ : {a, b} ∪ Q₂ ⊆ E₂) (hBE₂ : B ∩ E₂ = {a, b} ∪ Q₂)
    {T₁ : Finset E₁} (hT₁ : T₁ = ({a, b} ∪ Q₁).subtype (· ∈ E₁))
    {T₂ : Finset E₂} (hT₂ : T₂ = ({a, b} ∪ Q₂).subtype (· ∈ E₂))
    {F₁ F₂ : Finset (Finset I)}
    (hF₁ : ∀ S ∈ F₁, S ⊆ E₁ ∧ (S.image (mapToOne (liftOpt A B) ∘ mapToOne A)).card = 4)
    (hF₂ : ∀ S ∈ F₂, S ⊆ E₂ ∧ (S.image (mapToOne (liftOpt A B) ∘ mapToOne A)).card = 4) :
    let φ := mapToOne (liftOpt A B) ∘ mapToOne A
    crossRatioDegree (Option (liftOpt A B))
        (F₁.image (Finset.image φ) ∪ F₂.image (Finset.image φ)) =
      crossRatioDegree (Option T₁)
        ((F₁.image (Finset.subtype (· ∈ E₁))).image (Finset.image (mapToOne T₁))) *
      crossRatioDegree (Option T₂)
        ((F₂.image (Finset.subtype (· ∈ E₂))).image (Finset.image (mapToOne T₂))) := by
  dsimp only
  set φ := mapToOne (liftOpt A B) ∘ mapToOne A
  set W₁₀ := F₁.image (Finset.image φ)
  set W₂₀ := F₂.image (Finset.image φ)
  set W₁ := (F₁.image (Finset.subtype (· ∈ E₁))).image (Finset.image (mapToOne T₁))
  set W₂ := (F₂.image (Finset.subtype (· ∈ E₂))).image (Finset.image (mapToOne T₂))
  have haB : a ∈ B := hB ▸ by simp
  have hbB : b ∈ B := hB ▸ by simp
  have hP₁B : {a, b} ∪ Q₁ ⊆ B := by rw [hB]; exact Finset.subset_union_left
  have hP₂B : {a, b} ∪ Q₂ ⊆ B := fun x hx ↦ by
    rw [hB]; rcases Finset.mem_union.mp hx with h | h
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ h)
    · exact Finset.mem_union_right _ h
  have hQ₁B : Q₁ ⊆ B := Finset.subset_union_right.trans hP₁B
  have hQ₂B : Q₂ ⊆ B := Finset.subset_union_right.trans hP₂B
  have hφ_inj : Set.InjOn φ B := fun x hx y hy hEq ↦ by
    dsimp only [φ, Function.comp_apply] at hEq
    rw [mapToOne_comp_of_mem hBA hx, mapToOne_comp_of_mem hBA hy] at hEq
    have h1 : (⟨some ⟨x, hBA hx⟩, (mem_liftOpt_some _).mpr hx⟩ : liftOpt A B) =
        ⟨some ⟨y, hBA hy⟩, (mem_liftOpt_some _).mpr hy⟩ := Option.some.inj hEq
    have h2 : (some ⟨x, hBA hx⟩ : Option A) = some ⟨y, hBA hy⟩ := congrArg Subtype.val h1
    exact congrArg Subtype.val (Option.some.inj h2)
  have hφ_ne_none : ∀ {x}, x ∈ B → φ x ≠ none := fun hx ↦ by
    dsimp only [φ, Function.comp_apply]
    rw [mapToOne_comp_of_mem hBA hx]; exact Option.some_ne_none _
  set t₁ := φ a; set t₂ := φ b; set X' := Q₁.image φ; set Y' := Q₂.image φ
  have ht12 : t₁ ≠ t₂ := fun h ↦ hab (hφ_inj haB hbB h)
  have ht1n : t₁ ≠ none := hφ_ne_none haB
  have ht2n : t₂ ≠ none := hφ_ne_none hbB
  have hSX' : Disjoint ({t₁, t₂, none} : Finset _) X' := Finset.disjoint_right.mpr fun o ho hS ↦ by
    rcases Finset.mem_image.mp ho with ⟨x, hx, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with h | h | h
    · exact ha₁ (hφ_inj (hQ₁B hx) haB h ▸ hx)
    · exact hb₁ (hφ_inj (hQ₁B hx) hbB h ▸ hx)
    · exact hφ_ne_none (hQ₁B hx) h
  have hSY' : Disjoint ({t₁, t₂, none} : Finset _) Y' := Finset.disjoint_right.mpr fun o ho hS ↦ by
    rcases Finset.mem_image.mp ho with ⟨x, hx, rfl⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hS
    rcases hS with h | h | h
    · exact ha₂ (hφ_inj (hQ₂B hx) haB h ▸ hx)
    · exact hb₂ (hφ_inj (hQ₂B hx) hbB h ▸ hx)
    · exact hφ_ne_none (hQ₂B hx) h
  have hX'Y' : Disjoint X' Y' := Finset.disjoint_left.mpr fun o h1 h2 ↦ by
    rcases Finset.mem_image.mp h1 with ⟨x, hx, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨y, hy, hyx⟩
    exact Finset.disjoint_left.mp hQ₁₂ hx (hφ_inj (hQ₂B hy) (hQ₁B hx) hyx ▸ hy)
  have huniv : ({t₁, t₂, none} : Finset _) ∪ X' ∪ Y' = Finset.univ := by
    ext o; simp only [Finset.mem_univ, iff_true, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    rcases o with _ | ⟨_ | x, hx⟩
    · exact Or.inl (Or.inl (Or.inr (Or.inr rfl)))
    · exact absurd hx (none_notMem_liftOpt A B)
    · have hxB : x.1 ∈ B := (mem_liftOpt_some x).mp hx
      have hφx : φ x.1 = some ⟨some x, hx⟩ := by
        dsimp only [φ, Function.comp_apply]; rw [mapToOne_comp_of_mem hBA hxB]
      rw [hB] at hxB
      rcases Finset.mem_union.mp hxB with h1 | h2
      · rcases Finset.mem_union.mp h1 with h1a | h1b
        · simp only [Finset.mem_insert, Finset.mem_singleton] at h1a
          rcases h1a with rfl | rfl
          · exact Or.inl (Or.inl (Or.inl hφx.symm))
          · exact Or.inl (Or.inl (Or.inr (Or.inl hφx.symm)))
        · exact Or.inl (Or.inr (Finset.mem_image.mpr ⟨x.1, h1b, hφx⟩))
      · exact Or.inr (Finset.mem_image.mpr ⟨x.1, h2, hφx⟩)
  have hK₁ : ({t₁, t₂, none} : Finset _) ∪ X' = ({a, b} ∪ Q₁).image φ ∪ {none} := by
    rw [Finset.image_union, Finset.image_insert, Finset.image_singleton]
    ext o; simp only [X', t₁, t₂, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ((h | h | h) | h)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    · rintro (((h | h) | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr h
      · exact Or.inl (Or.inr (Or.inr h))
  have hK₂ : ({t₁, t₂, none} : Finset _) ∪ Y' = ({a, b} ∪ Q₂).image φ ∪ {none} := by
    rw [Finset.image_union, Finset.image_insert, Finset.image_singleton]
    ext o; simp only [Y', t₁, t₂, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ((h | h | h) | h)
      · exact Or.inl (Or.inl (Or.inl h))
      · exact Or.inl (Or.inl (Or.inr h))
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    · rintro (((h | h) | h) | h)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl h))
      · exact Or.inr h
      · exact Or.inl (Or.inr (Or.inr h))
  have hsub1 : ∀ s ∈ W₁₀, s ⊆ {t₁, t₂, none} ∪ X' := fun s hs ↦ by
    rw [hK₁]; rcases Finset.mem_image.mp hs with ⟨S, hSF, rfl⟩
    intro o ho; rcases Finset.mem_image.mp ho with ⟨x, hxS, rfl⟩
    by_cases hxB : x ∈ B
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem φ
        (hBE₁ ▸ Finset.mem_inter.mpr ⟨hxB, (hF₁ S hSF).1 hxS⟩))
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (mapToOne_comp_of_notMem hxB))
  have hsub2 : ∀ s ∈ W₂₀, s ⊆ {t₁, t₂, none} ∪ Y' := fun s hs ↦ by
    rw [hK₂]; rcases Finset.mem_image.mp hs with ⟨S, hSF, rfl⟩
    intro o ho; rcases Finset.mem_image.mp ho with ⟨x, hxS, rfl⟩
    by_cases hxB : x ∈ B
    · exact Finset.mem_union_left _ (Finset.mem_image_of_mem φ
        (hBE₂ ▸ Finset.mem_inter.mpr ⟨hxB, (hF₂ S hSF).1 hxS⟩))
    · exact Finset.mem_union_right _ (Finset.mem_singleton.mpr (mapToOne_comp_of_notMem hxB))
  have h4_1 : ∀ s ∈ W₁₀, s.card = 4 := fun s hs ↦ by
    rcases Finset.mem_image.mp hs with ⟨S, hSF, rfl⟩; exact (hF₁ S hSF).2
  have h4_2 : ∀ s ∈ W₂₀, s.card = 4 := fun s hs ↦ by
    rcases Finset.mem_image.mp hs with ⟨S, hSF, rfl⟩; exact (hF₂ S hSF).2
  have hno_both : ∀ s, s.card = 4 → s ⊆ {t₁, t₂, none} ∪ X' → ¬ s ⊆ {t₁, t₂, none} ∪ Y' :=
    fun s hs4 h1 h2 ↦ by
      have hinter : s ⊆ {t₁, t₂, none} := fun o ho ↦ by
        rcases Finset.mem_union.mp (h1 ho) with h | hx
        · exact h
        rcases Finset.mem_union.mp (h2 ho) with h | hy
        · exact h
        exact absurd hy (Finset.disjoint_left.mp hX'Y' hx)
      have hle := (Finset.card_le_card hinter).trans
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right Finset.card_le_two 1))
      omega
  have hfilt1 : (W₁₀ ∪ W₂₀).filter (· ⊆ {t₁, t₂, none} ∪ X') = W₁₀ := by
    ext s; simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨h, hsub⟩ ↦ h.resolve_right fun h2 ↦
      hno_both s (h4_2 s h2) hsub (hsub2 s h2), fun h1 ↦ ⟨Or.inl h1, hsub1 s h1⟩⟩
  have hfilt2 : (W₁₀ ∪ W₂₀).filter (· ⊆ {t₁, t₂, none} ∪ Y') = W₂₀ := by
    ext s; simp only [Finset.mem_filter, Finset.mem_union]
    exact ⟨fun ⟨h, hsub⟩ ↦ h.resolve_left fun h1 ↦
      hno_both s (h4_1 s h1) (hsub1 s h1) hsub, fun h2 ↦ ⟨Or.inr h2, hsub2 s h2⟩⟩
  have hdisjW : Disjoint W₁₀ W₂₀ := Finset.disjoint_left.mpr fun s h1 h2 ↦
    hno_both s (h4_1 s h1) (hsub1 s h1) (hsub2 s h2)
  let e₁ := (Finset.equivOfEq hK₁).trans
    (equivOptionSubtype hBA hP₁E₁ hP₁B hT₁)
  let e₂ := (Finset.equivOfEq hK₂).trans
    (equivOptionSubtype hBA hP₂E₂ hP₂B hT₂)
  have himg1 : (W₁₀.image (Finset.subtype (· ∈ ({t₁, t₂, none} : Finset _) ∪ X'))).image
      (Finset.image e₁) = W₁ := by
    simp only [W₁₀, W₁, Finset.image_image]
    refine Finset.image_congr fun S hSF ↦ ?_
    have h := image_equivOptionSubtype_eq hBA hP₁E₁ hP₁B hBE₁ hT₁ (hF₁ S hSF).1
    dsimp only [Function.comp_apply, e₁, Equiv.trans_apply]
    convert h using 1; ext o; simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists]
    exact ⟨by rintro ⟨x, hxK, hxS, rfl⟩; exact ⟨x, hK₁ ▸ hxK, hxS, rfl⟩,
      by rintro ⟨x, hxK, hxS, rfl⟩; exact ⟨x, hK₁.symm ▸ hxK, hxS, rfl⟩⟩
  have himg2 : (W₂₀.image (Finset.subtype (· ∈ ({t₁, t₂, none} : Finset _) ∪ Y'))).image
      (Finset.image e₂) = W₂ := by
    simp only [W₂₀, W₂, Finset.image_image]
    refine Finset.image_congr fun S hSF ↦ ?_
    have h := image_equivOptionSubtype_eq hBA hP₂E₂ hP₂B hBE₂ hT₂ (hF₂ S hSF).1
    dsimp only [Function.comp_apply, e₂, Equiv.trans_apply]
    convert h using 1; ext o; simp only [Finset.mem_image, Finset.mem_subtype, Subtype.exists]
    exact ⟨by rintro ⟨x, hxK, hxS, rfl⟩; exact ⟨x, hK₂ ▸ hxK, hxS, rfl⟩,
      by rintro ⟨x, hxK, hxS, rfl⟩; exact ⟨x, hK₂.symm ▸ hxK, hxS, rfl⟩⟩
  have hre1 : crossRatioDegree ({t₁, t₂, none} ∪ X' : Finset _)
      (W₁₀.image (Finset.subtype (· ∈ ({t₁, t₂, none} : Finset _) ∪ X'))) =
      crossRatioDegree (Option T₁) W₁ := by
    rw [← crossRatioDegree_reindex e₁, himg1]
  have hre2 : crossRatioDegree ({t₁, t₂, none} ∪ Y' : Finset _)
      (W₂₀.image (Finset.subtype (· ∈ ({t₁, t₂, none} : Finset _) ∪ Y'))) =
      crossRatioDegree (Option T₂) W₂ := by
    rw [← crossRatioDegree_reindex e₂, himg2]
  have hW₁_c : W₁.card = W₁₀.card := by
    rw [← himg1, Finset.card_image_of_injective _ (Finset.image_injective e₁.injective),
      Finset.card_image_of_injOn (subtype_injOn_of_subset hsub1)]
  have hW₂_c : W₂.card = W₂₀.card := by
    rw [← himg2, Finset.card_image_of_injective _ (Finset.image_injective e₂.injective),
      Finset.card_image_of_injOn (subtype_injOn_of_subset hsub2)]
  have hT₁_c : T₁.card = Q₁.card + 2 := by
    rw [hT₁, card_subtype_eq hP₁E₁, Finset.card_union_of_disjoint
      (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with rfl | rfl; exacts [ha₁ h2, hb₁ h2]), Finset.card_pair hab]; omega
  have hT₂_c : T₂.card = Q₂.card + 2 := by
    rw [hT₂, card_subtype_eq hP₂E₂, Finset.card_union_of_disjoint
      (Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with rfl | rfl; exacts [ha₂ h2, hb₂ h2]), Finset.card_pair hab]; omega
  have hB_c : B.card = Q₁.card + Q₂.card + 2 := by
    have hd1 : Disjoint ({a, b} : Finset I) Q₁ := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at h1
      rcases h1 with rfl | rfl; exacts [ha₁ h2, hb₁ h2]
    have hd2 : Disjoint ({a, b} ∪ Q₁) Q₂ := Finset.disjoint_union_left.mpr
      ⟨Finset.disjoint_left.mpr fun x h1 h2 ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at h1
        rcases h1 with rfl | rfl; exacts [ha₂ h2, hb₂ h2], hQ₁₂⟩
    rw [hB, Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
      Finset.card_pair hab]; omega
  have hX'_c : X'.card = Q₁.card := Finset.card_image_of_injOn (hφ_inj.mono hQ₁B)
  by_cases hcard : (W₁₀ ∪ W₂₀).card + 3 = Fintype.card (Option (liftOpt A B))
  · rw [crossRatioDegree_three_overlap ht12 ht1n ht2n hSX' hSY' hX'Y' huniv
      (fun s hs ↦ (Finset.mem_union.mp hs).elim (fun h ↦ Or.inl (hsub1 s h))
        (fun h ↦ Or.inr (hsub2 s h)))]
    rw [hfilt1, hfilt2, hre1, hre2]
    split_ifs with h1
    · rfl
    · symm; rw [crossRatioDegree_eq_zero_of_not_valid (I := Option T₁) fun h ↦ h1 <| by
        have hc := h.2.1; rw [Fintype.card_option, Fintype.card_coe] at hc; omega, zero_mul]
  · rw [crossRatioDegree_eq_zero_of_not_valid fun h ↦ hcard h.2.1]
    have hsum : W₁.card + W₂.card ≠ Q₁.card + Q₂.card := by
      rw [hW₁_c, hW₂_c, ← Finset.card_union_of_disjoint hdisjW]
      rw [Fintype.card_option, Fintype.card_coe, card_liftOpt hBA, hB_c] at hcard; omega
    by_cases h1 : W₁.card = Q₁.card
    · symm; rw [crossRatioDegree_eq_zero_of_not_valid (I := Option T₂) fun h ↦ by
        have hc := h.2.1; rw [Fintype.card_option, Fintype.card_coe] at hc; omega, mul_zero]
    · symm; rw [crossRatioDegree_eq_zero_of_not_valid (I := Option T₁) fun h ↦ by
        have hc := h.2.1; rw [Fintype.card_option, Fintype.card_coe] at hc; omega, zero_mul]

lemma vertex_compl_eq {A B E : Finset I} {q : I} (hBA : B ⊆ A) (hqE : q ∈ E) (hqA : q ∉ A)
    (hABE : A \ B ⊆ E) (hEq : ∀ x ∈ E, x ∉ A → x = q)
    {T : Finset E} (hT : T = (insert q (A \ B)).subtype (· ∈ E))
    {F : Finset (Finset I)} (hFE : ∀ S ∈ F, S ⊆ E) :
    let φ := mapToTwo (liftOpt A B) ∘ mapToOne A
    crossRatioDegree (Option ((liftOpt A B)ᶜ : Finset (Option A))) (F.image (Finset.image φ)) =
      crossRatioDegree (Option T)
        ((F.image (Finset.subtype (· ∈ E))).image (Finset.image (mapToOne T))) := by
  dsimp only
  rw [← crossRatioDegree_reindex (equivOptionCompl hqE hqA hABE hT)]
  congr 1; simp only [Finset.image_image]
  exact Finset.image_congr fun S hSF ↦
    image_equivOptionCompl_eq hBA hqE hqA hABE hEq hT (hFE S hSF)

end VertexFactorization

section BijectionSetup

variable {I : Type*} [Fintype I] [DecidableEq I]

/-- Candidate Type I bipartition subset `A₁ = {i₁, i₂, i₅} ∪ PX ∪ Z` induced by `PX ⊆ X`. -/
abbrev BalancedCtx.mkA₁ (C : BalancedCtx I) (PX : Finset I) : Finset I :=
  {C.i₁, C.i₂, C.i₅} ∪ PX ∪ C.Z
theorem BalancedCtx.mkA₁_def (C : BalancedCtx I) (PX : Finset I) :
    C.mkA₁ PX = {C.i₁, C.i₂, C.i₅} ∪ PX ∪ C.Z := rfl

/-- Candidate first inner-split subset `A₁₁ = {i₁, i₂} ∪ PX ∪ PZ` inside `A₁`. -/
abbrev BalancedCtx.mkA₁₁ (C : BalancedCtx I) (PX PZ : Finset I) : Finset I :=
  {C.i₁, C.i₂} ∪ PX ∪ PZ
theorem BalancedCtx.mkA₁₁_def (C : BalancedCtx I) (PX PZ : Finset I) :
    C.mkA₁₁ PX PZ = {C.i₁, C.i₂} ∪ PX ∪ PZ := rfl

/-- Candidate second inner-split subset `A₂₁ = {i₃, i₄} ∪ (X \ PX) ∪ (Y \ PY)` inside `A₁ᶜ`. -/
abbrev BalancedCtx.mkA₂₁ (C : BalancedCtx I) (PX PY : Finset I) : Finset I :=
  {C.i₃, C.i₄} ∪ (C.X \ PX) ∪ (C.Y \ PY)
theorem BalancedCtx.mkA₂₁_def (C : BalancedCtx I) (PX PY : Finset I) :
    C.mkA₂₁ PX PY = {C.i₃, C.i₄} ∪ (C.X \ PX) ∪ (C.Y \ PY) := rfl

/-- Induced Goldner partition subset `({i₁, i₂} ∪ PX).subtype (· ∈ AX)` for `AX`. -/
abbrev BalancedCtx.mkAX (C : BalancedCtx I) (PX : Finset I) : Finset C.AX :=
  ({C.i₁, C.i₂} ∪ PX).subtype (· ∈ C.AX)
theorem BalancedCtx.mkAX_def (C : BalancedCtx I) (PX : Finset I) :
    C.mkAX PX = ({C.i₁, C.i₂} ∪ PX).subtype (· ∈ C.AX) := rfl

/-- Induced Goldner partition subset `({i₅, i₆} ∪ PY).subtype (· ∈ AY)` for `AY`. -/
abbrev BalancedCtx.mkAY (C : BalancedCtx I) (PY : Finset I) : Finset C.AY :=
  ({C.i₅, C.i₆} ∪ PY).subtype (· ∈ C.AY)
theorem BalancedCtx.mkAY_def (C : BalancedCtx I) (PY : Finset I) :
    C.mkAY PY = ({C.i₅, C.i₆} ∪ PY).subtype (· ∈ C.AY) := rfl

/-- Induced Goldner partition subset `({i₁, i₂} ∪ PZ).subtype (· ∈ AZ)` for `AZ`. -/
abbrev BalancedCtx.mkAZ (C : BalancedCtx I) (PZ : Finset I) : Finset C.AZ :=
  ({C.i₁, C.i₂} ∪ PZ).subtype (· ∈ C.AZ)
theorem BalancedCtx.mkAZ_def (C : BalancedCtx I) (PZ : Finset I) :
    C.mkAZ PZ = ({C.i₁, C.i₂} ∪ PZ).subtype (· ∈ C.AZ) := rfl

/-- Admissible Goldner bipartitions of `AX` with respect to `S₁ = {i₁, i₂, i₃, i₄}`. -/
abbrev BalancedCtx.gpX (C : BalancedCtx I) : Finset (Finset C.AX) :=
  goldnerPartitions C.UX ⟨C.i₁, by simp⟩ ⟨C.i₂, by simp⟩ ⟨C.i₃, by simp⟩ ⟨C.i₄, by simp⟩

/-- Admissible Goldner bipartitions of `AY` with respect to `S₂ = {i₅, i₆, i₃, i₄}`. -/
abbrev BalancedCtx.gpY (C : BalancedCtx I) : Finset (Finset C.AY) :=
  goldnerPartitions C.UY ⟨C.i₅, by simp⟩ ⟨C.i₆, by simp⟩ ⟨C.i₃, by simp⟩ ⟨C.i₄, by simp⟩

/-- Admissible Goldner bipartitions of `AZ` with respect to `S₃ = {i₁, i₂, i₅, i₆}`. -/
abbrev BalancedCtx.gpZ (C : BalancedCtx I) : Finset (Finset C.AZ) :=
  goldnerPartitions C.UZ ⟨C.i₁, by simp⟩ ⟨C.i₂, by simp⟩ ⟨C.i₅, by simp⟩ ⟨C.i₆, by simp⟩

/-- Product of the three Goldner recursion summands on `(AX, AY, AZ)` at `(r.1, r.2.1, r.2.2)`. -/
noncomputable def BalancedCtx.rhsTerm (C : BalancedCtx I)
    (r : Finset C.AX × Finset C.AY × Finset C.AZ) : ℕ :=
  let S₁X := C.S₁.subtype (· ∈ C.AX)
  let S₂Y := C.S₂.subtype (· ∈ C.AY)
  let S₃Z := C.S₃.subtype (· ∈ C.AZ)
  (crossRatioDegree (Option r.1) (splitSubsetsOne C.UX S₁X r.1) *
    crossRatioDegree (Option (r.1ᶜ : Finset C.AX)) (splitSubsetsTwo C.UX S₁X r.1)) *
  (crossRatioDegree (Option r.2.1) (splitSubsetsOne C.UY S₂Y r.2.1) *
    crossRatioDegree (Option (r.2.1ᶜ : Finset C.AY)) (splitSubsetsTwo C.UY S₂Y r.2.1)) *
  (crossRatioDegree (Option r.2.2) (splitSubsetsOne C.UZ S₃Z r.2.2) *
    crossRatioDegree (Option (r.2.2ᶜ : Finset C.AZ)) (splitSubsetsTwo C.UZ S₃Z r.2.2))

lemma BalancedCtx.rhsTerm_def (C : BalancedCtx I)
    (r : Finset C.AX × Finset C.AY × Finset C.AZ) :
    C.rhsTerm r =
      let S₁X := C.S₁.subtype (· ∈ C.AX)
      let S₂Y := C.S₂.subtype (· ∈ C.AY)
      let S₃Z := C.S₃.subtype (· ∈ C.AZ)
      (crossRatioDegree (Option r.1) (splitSubsetsOne C.UX S₁X r.1) *
        crossRatioDegree (Option (r.1ᶜ : Finset C.AX)) (splitSubsetsTwo C.UX S₁X r.1)) *
      (crossRatioDegree (Option r.2.1) (splitSubsetsOne C.UY S₂Y r.2.1) *
        crossRatioDegree (Option (r.2.1ᶜ : Finset C.AY)) (splitSubsetsTwo C.UY S₂Y r.2.1)) *
      (crossRatioDegree (Option r.2.2) (splitSubsetsOne C.UZ S₃Z r.2.2) *
        crossRatioDegree (Option (r.2.2ᶜ : Finset C.AZ)) (splitSubsetsTwo C.UZ S₃Z r.2.2)) := rfl

/-- Support of nonzero triples in `gpX × gpY × gpZ`. -/
noncomputable def BalancedCtx.rhsSupp (C : BalancedCtx I) :
    Finset (Finset C.AX × Finset C.AY × Finset C.AZ) :=
  Finset.univ.filter fun r ↦
    r.1 ∈ C.gpX ∧ r.2.1 ∈ C.gpY ∧ r.2.2 ∈ C.gpZ ∧ C.rhsTerm r ≠ 0

lemma BalancedCtx.rhsSupp_def (C : BalancedCtx I) :
    C.rhsSupp = Finset.univ.filter (fun r ↦
      r.1 ∈ C.gpX ∧ r.2.1 ∈ C.gpY ∧ r.2.2 ∈ C.gpZ ∧ C.rhsTerm r ≠ 0) := rfl

lemma BalancedCtx.mem_blocks (C : BalancedCtx I) (x : I) :
    x ∈ C.S₀ ∨ x ∈ C.X ∨ x ∈ C.Y ∨ x ∈ C.Z := by
  have h : x ∈ C.S₀ ∪ C.X ∪ C.Y ∪ C.Z := by rw [C.hunion]; exact Finset.mem_univ x
  simp only [Finset.mem_union] at h; tauto

lemma BalancedCtx.notMem_of_S₀ (C : BalancedCtx I) {x : I} (hx : x ∈ C.S₀) :
    x ∉ C.X ∧ x ∉ C.Y ∧ x ∉ C.Z :=
  ⟨Finset.disjoint_left.mp C.hS₀X hx, Finset.disjoint_left.mp C.hS₀Y hx,
    Finset.disjoint_left.mp C.hS₀Z hx⟩

lemma BalancedCtx.mk_sets (C : BalancedCtx I) {PX PY PZ : Finset I}
    (hPX : PX ⊆ C.X) (hPY : PY ⊆ C.Y) (hPZ : PZ ⊆ C.Z) :
    C.mkA₁₁ PX PZ ⊆ C.mkA₁ PX ∧
    C.mkA₂₁ PX PY ⊆ (C.mkA₁ PX)ᶜ ∧
    (C.mkA₁ PX)ᶜ = {C.i₃, C.i₄, C.i₆} ∪ (C.X \ PX) ∪ C.Y ∧
    C.mkA₁ PX \ C.mkA₁₁ PX PZ = {C.i₅} ∪ (C.Z \ PZ) ∧
    (C.mkA₁ PX)ᶜ \ C.mkA₂₁ PX PY = {C.i₆} ∪ PY ∧
    ((C.mkAX PX)ᶜ : Finset C.AX) = ({C.i₃, C.i₄} ∪ (C.X \ PX)).subtype (· ∈ C.AX) ∧
    ((C.mkAY PY)ᶜ : Finset C.AY) = ({C.i₃, C.i₄} ∪ (C.Y \ PY)).subtype (· ∈ C.AY) ∧
    ((C.mkAZ PZ)ᶜ : Finset C.AZ) = ({C.i₅, C.i₆} ∪ (C.Z \ PZ)).subtype (· ∈ C.AZ) := by
  have hnd := nodup6_ne C.hnd
  have hnot : ∀ {x}, x ∈ C.S₀ → x ∉ C.X ∧ x ∉ C.Y ∧ x ∉ C.Z := fun hx ↦ C.notMem_of_S₀ hx
  have hnPX : ∀ {y}, y ∉ C.X → y ∉ PX := fun hy h ↦ hy (hPX h)
  have hnPY : ∀ {y}, y ∉ C.Y → y ∉ PY := fun hy h ↦ hy (hPY h)
  have hnPZ : ∀ {y}, y ∉ C.Z → y ∉ PZ := fun hy h ↦ hy (hPZ h)
  have hA₁c : (C.mkA₁ PX)ᶜ = {C.i₃, C.i₄, C.i₆} ∪ (C.X \ PX) ∪ C.Y := by
    ext x; simp only [BalancedCtx.mkA₁, Finset.mem_compl, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton]
    rcases C.mem_blocks x with h0 | hX | hY | hZ
    · obtain ⟨hX, hY, hZ⟩ := hnot h0
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton] at h0
      rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hX, hY, hZ, hnd, Ne.symm, hnPX hX]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀X hX
      have hY : x ∉ C.Y := Finset.disjoint_left.mp C.hXY hX
      have hZ : x ∉ C.Z := Finset.disjoint_left.mp C.hXZ hX
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hX, hY, hZ, h0]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀Y hY
      have hX : x ∉ C.X := Finset.disjoint_right.mp C.hXY hY
      have hZ : x ∉ C.Z := Finset.disjoint_left.mp C.hYZ hY
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hX, hY, hZ, h0, hnPX hX]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀Z hZ
      have hX : x ∉ C.X := Finset.disjoint_right.mp C.hXZ hZ
      have hY : x ∉ C.Y := Finset.disjoint_right.mp C.hYZ hZ
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hX, hY, hZ, h0]
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_, hA₁c, ?_, ?_, ?_, ?_, ?_⟩
  · simp only [BalancedCtx.mkA₁₁, BalancedCtx.mkA₁, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at hx ⊢
    rcases hx with ((rfl | rfl) | hx) | hx
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
    · exact Or.inl (Or.inr hx)
    · exact Or.inr (hPZ hx)
  · rw [hA₁c]; simp only [BalancedCtx.mkA₂₁, Finset.mem_union, Finset.mem_sdiff,
      Finset.mem_insert, Finset.mem_singleton] at hx ⊢
    rcases hx with ((rfl | rfl) | ⟨hX, hn⟩) | ⟨hY, _⟩
    · exact Or.inl (Or.inl (Or.inl rfl))
    · exact Or.inl (Or.inl (Or.inr (Or.inl rfl)))
    · exact Or.inl (Or.inr ⟨hX, hn⟩)
    · exact Or.inr hY
  · ext x; simp only [BalancedCtx.mkA₁, BalancedCtx.mkA₁₁, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    rcases C.mem_blocks x with h0 | hX | hY | hZ
    · obtain ⟨hX, _, hZ⟩ := hnot h0
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton] at h0
      rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hZ, hnd, Ne.symm, hnPX hX, hnPZ hZ]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀X hX
      have hZ : x ∉ C.Z := Finset.disjoint_left.mp C.hXZ hX
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hZ, h0, hnPZ hZ]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀Y hY
      have hX : x ∉ C.X := Finset.disjoint_right.mp C.hXY hY
      have hZ : x ∉ C.Z := Finset.disjoint_left.mp C.hYZ hY
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hZ, h0, hnPX hX, hnPZ hZ]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀Z hZ
      have hX : x ∉ C.X := Finset.disjoint_right.mp C.hXZ hZ
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hZ, h0, hnPX hX]
  · rw [hA₁c]; ext x; simp only [BalancedCtx.mkA₂₁, Finset.mem_sdiff, Finset.mem_union,
      Finset.mem_insert, Finset.mem_singleton]
    rcases C.mem_blocks x with h0 | hX | hY | hZ
    · obtain ⟨hX, hY, _⟩ := hnot h0
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton] at h0
      rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hX, hY, hnd, Ne.symm, hnPY hY]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀X hX
      have hY : x ∉ C.Y := Finset.disjoint_left.mp C.hXY hX
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hX, hY, h0, hnPY hY]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀Y hY
      have hX : x ∉ C.X := Finset.disjoint_right.mp C.hXY hY
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hX, hY, h0]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀Z hZ
      have hX : x ∉ C.X := Finset.disjoint_right.mp C.hXZ hZ
      have hY : x ∉ C.Y := Finset.disjoint_right.mp C.hYZ hZ
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hX, hY, h0, hnPY hY]
  · ext ⟨x, hx⟩; simp only [BalancedCtx.mkAX, Finset.mem_compl, Finset.mem_subtype,
      Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    rcases Finset.mem_union.mp hx with hX | hS
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀X hX
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hX, h0]
    · have hX : x ∉ C.X := Finset.disjoint_left.mp C.hS₀X (C.S_subsets.1 hS)
      simp only [DoubleCtx.S₁_def, Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl | rfl <;> simp [hX, hnd, Ne.symm, hnPX hX]
  · ext ⟨x, hx⟩; simp only [BalancedCtx.mkAY, Finset.mem_compl, Finset.mem_subtype,
      Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    rcases Finset.mem_union.mp hx with hY | hS
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀Y hY
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hY, h0]
    · have hY : x ∉ C.Y := Finset.disjoint_left.mp C.hS₀Y (C.S_subsets.2.1 hS)
      simp only [DoubleCtx.S₂_def, Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl | rfl <;> simp [hY, hnd, Ne.symm, hnPY hY]
  · ext ⟨x, hx⟩; simp only [BalancedCtx.mkAZ, Finset.mem_compl, Finset.mem_subtype,
      Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    rcases Finset.mem_union.mp hx with hZ | hS
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀Z hZ
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hZ, h0]
    · have hZ : x ∉ C.Z := Finset.disjoint_left.mp C.hS₀Z (C.S_subsets.2.2 hS)
      simp only [DoubleCtx.S₃_def, Finset.mem_insert, Finset.mem_singleton] at hS
      rcases hS with rfl | rfl | rfl | rfl <;> simp [hZ, hnd, Ne.symm, hnPZ hZ]

lemma BalancedCtx.mk_inter_and_inj (C : BalancedCtx I) {PX PY PZ : Finset I}
    (hPX : PX ⊆ C.X) (hPY : PY ⊆ C.Y) (hPZ : PZ ⊆ C.Z) :
    C.mkA₁ PX ∩ C.AX = {C.i₁, C.i₂} ∪ PX ∧
    C.mkA₁₁ PX PZ ∩ C.AX = {C.i₁, C.i₂} ∪ PX ∧
    (C.mkA₁ PX)ᶜ ∩ C.AX = {C.i₃, C.i₄} ∪ (C.X \ PX) ∧
    C.mkA₂₁ PX PY ∩ C.AX = {C.i₃, C.i₄} ∪ (C.X \ PX) ∧
    C.mkA₁ PX ∩ C.AY = {C.i₅} ∧
    C.mkA₂₁ PX PY ∩ C.AY = {C.i₃, C.i₄} ∪ (C.Y \ PY) ∧
    (C.mkA₁ PX)ᶜ ∩ C.AZ = {C.i₆} ∧
    C.mkA₁₁ PX PZ ∩ C.AZ = {C.i₁, C.i₂} ∪ PZ ∧
    Set.InjOn (mapToOne (C.mkA₁ PX)) C.AZ ∧
    Set.InjOn (mapToTwo (C.mkA₁ PX)) C.AY := by
  have hnd := nodup6_ne C.hnd
  have hnPX : ∀ {y}, y ∉ C.X → y ∉ PX := fun hy h ↦ hy (hPX h)
  have hnPZ : ∀ {y}, y ∉ C.Z → y ∉ PZ := fun hy h ↦ hy (hPZ h)
  obtain ⟨-, -, hA₁c, -, -, -, -, -⟩ := C.mk_sets hPX hPY hPZ
  have h1 : C.mkA₁ PX ∩ C.AX = {C.i₁, C.i₂} ∪ PX := by
    ext x; simp only [BalancedCtx.mkA₁, DoubleCtx.AX_def, DoubleCtx.S₁_def, Finset.mem_inter,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    rcases C.mem_blocks x with h0 | hX | hY | hZ
    · obtain ⟨hX, _, hZ⟩ := C.notMem_of_S₀ h0
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton] at h0
      rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hX, hZ, hnd, Ne.symm, hnPX hX]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀X hX
      have hZ : x ∉ C.Z := Finset.disjoint_left.mp C.hXZ hX
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hX, hZ, h0]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀Y hY
      have hX : x ∉ C.X := Finset.disjoint_right.mp C.hXY hY
      have hZ : x ∉ C.Z := Finset.disjoint_left.mp C.hYZ hY
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hX, hZ, h0, hnPX hX]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀Z hZ
      have hX : x ∉ C.X := Finset.disjoint_right.mp C.hXZ hZ
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hX, hZ, h0, hnPX hX]
  have h2 : C.mkA₁₁ PX PZ ∩ C.AX = {C.i₁, C.i₂} ∪ PX := by
    ext x; simp only [BalancedCtx.mkA₁₁, DoubleCtx.AX_def, DoubleCtx.S₁_def, Finset.mem_inter,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    rcases C.mem_blocks x with h0 | hX | hY | hZ
    · obtain ⟨hX, _, hZ⟩ := C.notMem_of_S₀ h0
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton] at h0
      rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hX, hnd, Ne.symm, hnPX hX, hnPZ hZ]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀X hX
      have hZ : x ∉ C.Z := Finset.disjoint_left.mp C.hXZ hX
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hX, h0, hnPZ hZ]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀Y hY
      have hX : x ∉ C.X := Finset.disjoint_right.mp C.hXY hY
      have hZ : x ∉ C.Z := Finset.disjoint_left.mp C.hYZ hY
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hX, h0, hnPX hX, hnPZ hZ]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀Z hZ
      have hX : x ∉ C.X := Finset.disjoint_right.mp C.hXZ hZ
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hX, h0, hnPX hX]
  have h3 : (C.mkA₁ PX)ᶜ ∩ C.AX = {C.i₃, C.i₄} ∪ (C.X \ PX) := by
    rw [hA₁c]; ext x
    simp only [DoubleCtx.AX_def, DoubleCtx.S₁_def, Finset.mem_inter, Finset.mem_union,
      Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    rcases C.mem_blocks x with h0 | hX | hY | hZ
    · obtain ⟨hX, hY, _⟩ := C.notMem_of_S₀ h0
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton] at h0
      rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hX, hY, hnd, Ne.symm]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀X hX
      have hY : x ∉ C.Y := Finset.disjoint_left.mp C.hXY hX
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hX, hY, h0]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀Y hY
      have hX : x ∉ C.X := Finset.disjoint_right.mp C.hXY hY
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hX, hY, h0]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀Z hZ
      have hX : x ∉ C.X := Finset.disjoint_right.mp C.hXZ hZ
      have hY : x ∉ C.Y := Finset.disjoint_right.mp C.hYZ hZ
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hX, hY, h0]
  have h4 : C.mkA₂₁ PX PY ∩ C.AX = {C.i₃, C.i₄} ∪ (C.X \ PX) := by
    ext x; simp only [BalancedCtx.mkA₂₁, DoubleCtx.AX_def, DoubleCtx.S₁_def, Finset.mem_inter,
      Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    rcases C.mem_blocks x with h0 | hX | hY | hZ
    · obtain ⟨hX, hY, _⟩ := C.notMem_of_S₀ h0
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton] at h0
      rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hX, hY, hnd, Ne.symm]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀X hX
      have hY : x ∉ C.Y := Finset.disjoint_left.mp C.hXY hX
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hX, hY, h0]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀Y hY
      have hX : x ∉ C.X := Finset.disjoint_right.mp C.hXY hY
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hX, hY, h0]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀Z hZ
      have hX : x ∉ C.X := Finset.disjoint_right.mp C.hXZ hZ
      have hY : x ∉ C.Y := Finset.disjoint_right.mp C.hYZ hZ
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hX, hY, h0]
  have h5 : C.mkA₁ PX ∩ C.AY = {C.i₅} := by
    ext x; simp only [BalancedCtx.mkA₁, DoubleCtx.AY_def, DoubleCtx.S₂_def, Finset.mem_inter,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    rcases C.mem_blocks x with h0 | hX | hY | hZ
    · obtain ⟨hX, hY, hZ⟩ := C.notMem_of_S₀ h0
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton] at h0
      rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hY, hZ, hnd, Ne.symm, hnPX hX]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀X hX
      have hY : x ∉ C.Y := Finset.disjoint_left.mp C.hXY hX
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hY, h0]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀Y hY
      have hX : x ∉ C.X := Finset.disjoint_right.mp C.hXY hY
      have hZ : x ∉ C.Z := Finset.disjoint_left.mp C.hYZ hY
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hZ, h0, hnPX hX]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀Z hZ
      have hY : x ∉ C.Y := Finset.disjoint_right.mp C.hYZ hZ
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hY, h0]
  have h6 : C.mkA₂₁ PX PY ∩ C.AY = {C.i₃, C.i₄} ∪ (C.Y \ PY) := by
    ext x; simp only [BalancedCtx.mkA₂₁, DoubleCtx.AY_def, DoubleCtx.S₂_def, Finset.mem_inter,
      Finset.mem_union, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    rcases C.mem_blocks x with h0 | hX | hY | hZ
    · obtain ⟨hX, hY, _⟩ := C.notMem_of_S₀ h0
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton] at h0
      rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hX, hY, hnd, Ne.symm]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀X hX
      have hY : x ∉ C.Y := Finset.disjoint_left.mp C.hXY hX
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hY, h0]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀Y hY
      have hX : x ∉ C.X := Finset.disjoint_right.mp C.hXY hY
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hX, hY, h0]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀Z hZ
      have hX : x ∉ C.X := Finset.disjoint_right.mp C.hXZ hZ
      have hY : x ∉ C.Y := Finset.disjoint_right.mp C.hYZ hZ
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hX, hY, h0]
  have h7 : (C.mkA₁ PX)ᶜ ∩ C.AZ = {C.i₆} := by
    rw [hA₁c]; ext x
    simp only [DoubleCtx.AZ_def, DoubleCtx.S₃_def, Finset.mem_inter, Finset.mem_union,
      Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
    rcases C.mem_blocks x with h0 | hX | hY | hZ
    · obtain ⟨hX, hY, hZ⟩ := C.notMem_of_S₀ h0
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton] at h0
      rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [hX, hY, hZ, hnd, Ne.symm]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀X hX
      have hZ : x ∉ C.Z := Finset.disjoint_left.mp C.hXZ hX
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hZ, h0]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀Y hY
      have hZ : x ∉ C.Z := Finset.disjoint_left.mp C.hYZ hY
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hZ, h0]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀Z hZ
      have hX : x ∉ C.X := Finset.disjoint_right.mp C.hXZ hZ
      have hY : x ∉ C.Y := Finset.disjoint_right.mp C.hYZ hZ
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hX, hY, h0]
  have h8 : C.mkA₁₁ PX PZ ∩ C.AZ = {C.i₁, C.i₂} ∪ PZ := by
    ext x; simp only [BalancedCtx.mkA₁₁, DoubleCtx.AZ_def, DoubleCtx.S₃_def, Finset.mem_inter,
      Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    rcases C.mem_blocks x with h0 | hX | hY | hZ
    · obtain ⟨hX, _, hZ⟩ := C.notMem_of_S₀ h0
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton] at h0
      rcases h0 with rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [hZ, hnd, Ne.symm, hnPX hX, hnPZ hZ]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀X hX
      have hZ : x ∉ C.Z := Finset.disjoint_left.mp C.hXZ hX
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hZ, h0, hnPZ hZ]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀Y hY
      have hX : x ∉ C.X := Finset.disjoint_right.mp C.hXY hY
      have hZ : x ∉ C.Z := Finset.disjoint_left.mp C.hYZ hY
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hZ, h0, hnPX hX, hnPZ hZ]
    · have h0 : x ∉ C.S₀ := Finset.disjoint_right.mp C.hS₀Z hZ
      have hX : x ∉ C.X := Finset.disjoint_right.mp C.hXZ hZ
      simp only [DoubleCtx.S₀_def, Finset.mem_insert, Finset.mem_singleton, not_or] at h0
      simp [hZ, h0, hnPX hX]
  have hinjZ : Set.InjOn (mapToOne (C.mkA₁ PX)) C.AZ := fun x hx y hy hEq ↦ by
    by_cases hxA : x ∈ C.mkA₁ PX <;> by_cases hyA : y ∈ C.mkA₁ PX
    · rw [mapToOne_of_mem hxA, mapToOne_of_mem hyA] at hEq
      exact congrArg Subtype.val (Option.some.inj hEq)
    · rw [mapToOne_of_mem hxA, mapToOne_of_notMem hyA] at hEq; exact absurd hEq (by simp)
    · rw [mapToOne_of_notMem hxA, mapToOne_of_mem hyA] at hEq; exact absurd hEq (by simp)
    · have hxq : x = C.i₆ := Finset.mem_singleton.mp (h7 ▸ Finset.mem_inter.mpr
        ⟨Finset.mem_compl.mpr hxA, hx⟩)
      have hyq : y = C.i₆ := Finset.mem_singleton.mp (h7 ▸ Finset.mem_inter.mpr
        ⟨Finset.mem_compl.mpr hyA, hy⟩)
      exact hxq.trans hyq.symm
  have hinjY : Set.InjOn (mapToTwo (C.mkA₁ PX)) C.AY := fun x hx y hy hEq ↦ by
    by_cases hxA : x ∈ C.mkA₁ PX <;> by_cases hyA : y ∈ C.mkA₁ PX
    · have hxq : x = C.i₅ := Finset.mem_singleton.mp (h5 ▸ Finset.mem_inter.mpr ⟨hxA, hx⟩)
      have hyq : y = C.i₅ := Finset.mem_singleton.mp (h5 ▸ Finset.mem_inter.mpr ⟨hyA, hy⟩)
      exact hxq.trans hyq.symm
    · rw [mapToTwo_eq_none_of_mem hxA, mapToTwo_of_notMem_left hyA] at hEq
      exact absurd hEq (by simp)
    · rw [mapToTwo_of_notMem_left hxA, mapToTwo_eq_none_of_mem hyA] at hEq
      exact absurd hEq (by simp)
    · rw [mapToTwo_of_notMem_left hxA, mapToTwo_of_notMem_left hyA] at hEq
      exact congrArg Subtype.val (Option.some.inj hEq)
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, hinjZ, hinjY⟩

lemma BalancedCtx.mk_goldner_iff (C : BalancedCtx I) {PX PY PZ : Finset I}
    (hPX : PX ⊆ C.X) (hPY : PY ⊆ C.Y) (hPZ : PZ ⊆ C.Z) :
    (C.mkA₁ PX ∈ C.typeOne ∧ C.mkA₁₁ PX PZ ∈ C.innerOne (C.mkA₁ PX) ∧
      C.mkA₂₁ PX PY ∈ C.innerTwo (C.mkA₁ PX)) ↔
    (C.mkAX PX ∈ C.gpX ∧ C.mkAY PY ∈ C.gpY ∧ C.mkAZ PZ ∈ C.gpZ) := by
  obtain ⟨h11sub, h21sub, _, -, -, _, hAYc, -⟩ := C.mk_sets hPX hPY hPZ
  obtain ⟨h1X, h11X, h1cX, h21X, h1Y, h21Y, h1cZ, h11Z, hinjZ, hinjY⟩ :=
    C.mk_inter_and_inj hPX hPY hPZ
  have hnd := nodup6_ne C.hnd
  have hi_A₁ : C.i₁ ∈ C.mkA₁ PX ∧ C.i₂ ∈ C.mkA₁ PX ∧ C.i₃ ∉ C.mkA₁ PX ∧ C.i₄ ∉ C.mkA₁ PX ∧
      C.i₅ ∈ C.mkA₁ PX ∧ C.i₆ ∉ C.mkA₁ PX := by
    have hnX : ∀ {y}, y ∈ C.S₀ → y ∉ PX := fun hy h ↦ (C.notMem_of_S₀ hy).1 (hPX h)
    have hnZ : ∀ {y}, y ∈ C.S₀ → y ∉ C.Z := fun hy h ↦ (C.notMem_of_S₀ hy).2.2 h
    refine ⟨by simp, by simp, ?_, ?_, by simp, ?_⟩
    · simp [BalancedCtx.mkA₁, hnd, Ne.symm, hnX (y := C.i₃) (by simp), hnZ (y := C.i₃) (by simp)]
    · simp [BalancedCtx.mkA₁, hnd, Ne.symm, hnX (y := C.i₄) (by simp), hnZ (y := C.i₄) (by simp)]
    · simp [BalancedCtx.mkA₁, hnd, Ne.symm, hnX (y := C.i₆) (by simp), hnZ (y := C.i₆) (by simp)]
  have hi_11 : C.i₁ ∈ C.mkA₁₁ PX PZ ∧ C.i₂ ∈ C.mkA₁₁ PX PZ ∧ C.i₅ ∉ C.mkA₁₁ PX PZ := by
    have h5 := C.notMem_of_S₀ (x := C.i₅) (by simp)
    have h5X : C.i₅ ∉ PX := fun h ↦ h5.1 (hPX h)
    have h5Z : C.i₅ ∉ PZ := fun h ↦ h5.2.2 (hPZ h)
    exact ⟨by simp, by simp, by simp [BalancedCtx.mkA₁₁, hnd, Ne.symm, h5X, h5Z]⟩
  have hi_21 : C.i₃ ∈ C.mkA₂₁ PX PY ∧ C.i₄ ∈ C.mkA₂₁ PX PY ∧ C.i₆ ∉ C.mkA₂₁ PX PY := by
    have h6 := C.notMem_of_S₀ (x := C.i₆) (by simp)
    exact ⟨by simp, by simp, by simp [BalancedCtx.mkA₂₁, hnd, Ne.symm, h6.1, h6.2.1]⟩
  have hSX_eq : ({⟨C.i₁, by simp⟩, ⟨C.i₂, by simp⟩, ⟨C.i₃, by simp⟩, ⟨C.i₄, by simp⟩} :
      Finset C.AX) = C.S₁.subtype (· ∈ C.AX) := by
    ext ⟨x, hx⟩
    simp only [DoubleCtx.S₁_def, Finset.mem_subtype, Finset.mem_insert, Finset.mem_singleton,
      Subtype.mk.injEq]
  have hSY_eq : ({⟨C.i₅, by simp⟩, ⟨C.i₆, by simp⟩, ⟨C.i₃, by simp⟩, ⟨C.i₄, by simp⟩} :
      Finset C.AY) = C.S₂.subtype (· ∈ C.AY) := by
    ext ⟨x, hx⟩
    simp only [DoubleCtx.S₂_def, Finset.mem_subtype, Finset.mem_insert, Finset.mem_singleton,
      Subtype.mk.injEq]
    exact ⟨by rintro (rfl | rfl | rfl | rfl) <;> simp, by rintro (rfl | rfl | rfl | rfl) <;> simp⟩
  have hSZ_eq : ({⟨C.i₁, by simp⟩, ⟨C.i₂, by simp⟩, ⟨C.i₅, by simp⟩, ⟨C.i₆, by simp⟩} :
      Finset C.AZ) = C.S₃.subtype (· ∈ C.AZ) := by
    ext ⟨x, hx⟩
    simp only [DoubleCtx.S₃_def, Finset.mem_subtype, Finset.mem_insert, Finset.mem_singleton,
      Subtype.mk.injEq]
  have hno2_X : ∀ S ∈ C.U, S ⊆ C.AX →
      (S ∩ C.mkA₁ PX).card = (S.subtype (· ∈ C.AX) ∩ C.mkAX PX).card :=
    fun S _ hSA ↦ by
      rw [card_inter_subtype_eq hSA, ← h1X, Finset.inter_left_comm,
        Finset.inter_eq_left.mpr hSA, Finset.inter_comm]
  have hno2_Z : ∀ S ∈ C.U, S ⊆ C.AZ →
      (S.image (mapToOne (C.mkA₁ PX)) ∩ liftOpt (C.mkA₁ PX) (C.mkA₁₁ PX PZ)).card =
        (S.subtype (· ∈ C.AZ) ∩ C.mkAZ PZ).card := fun S _ hSA ↦ by
    rw [card_inter_liftOpt_eq h11sub, card_inter_subtype_eq hSA, ← h11Z, Finset.inter_left_comm,
      Finset.inter_eq_left.mpr hSA, Finset.inter_comm]
  have hno2_Y : ∀ S ∈ C.U, S ⊆ C.AY →
      (S.image (mapToTwo (C.mkA₁ PX)) ∩ liftOpt ((C.mkA₁ PX)ᶜ : Finset I) (C.mkA₂₁ PX PY)).card =
        4 - (S.subtype (· ∈ C.AY) ∩ C.mkAY PY).card := fun S hSU hSA ↦ by
    rw [mapToTwo_eq_mapToOne_compl, card_inter_liftOpt_eq h21sub]
    have hc1 : (S ∩ C.mkA₂₁ PX PY).card = (S.subtype (· ∈ C.AY) ∩ (C.mkAY PY)ᶜ).card := by
      rw [hAYc, card_inter_subtype_eq hSA, ← h21Y, Finset.inter_left_comm,
        Finset.inter_eq_left.mpr hSA, Finset.inter_comm]
    have hc2 := card_inter_add_card_inter_compl (S.subtype (· ∈ C.AY)) (C.mkAY PY)
    rw [card_subtype_eq hSA, C.hU_four S hSU] at hc2; omega
  have hAY_gp : ∀ S ∈ C.U, S ⊆ C.AY → (S ∩ C.mkA₁ PX).card ≤ 1 := fun S _ hSA ↦ by
    have hsub : S ∩ C.mkA₁ PX ⊆ {C.i₅} := by
      rw [← h1Y]; exact fun x hx ↦
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2, hSA (Finset.mem_inter.mp hx).1⟩
    exact (Finset.card_le_card hsub).trans (by simp)
  have hAZ_gp : ∀ S ∈ C.U, S ⊆ C.AZ → 3 ≤ (S ∩ C.mkA₁ PX).card := fun S hSU hSA ↦ by
    have hsub : S ∩ (C.mkA₁ PX)ᶜ ⊆ {C.i₆} := by
      rw [← h1cZ]; exact fun x hx ↦ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2,
        hSA (Finset.mem_inter.mp hx).1⟩
    have hc := card_inter_add_card_inter_compl S (C.mkA₁ PX)
    have hle := (Finset.card_le_card hsub).trans (by simp : ({C.i₆} : Finset I).card ≤ 1)
    rw [C.hU_four S hSU] at hc; omega
  have hAY_gp2 : ∀ S ∈ C.U, S ⊆ C.AY → 3 ≤ (S ∩ (C.mkA₁ PX)ᶜ).card := fun S hSU hSA ↦ by
    have hc := card_inter_add_card_inter_compl S (C.mkA₁ PX)
    have hle := hAY_gp S hSU hSA; rw [C.hU_four S hSU] at hc; omega
  have hAZ_gp1 : ∀ S ∈ C.U, S ⊆ C.AZ → (S ∩ C.mkA₁ PX).card ≠ 2 := fun S hSU hSA ↦ by
    have := hAZ_gp S hSU hSA; omega
  have hAX_mem : (⟨C.i₁, by simp⟩ : C.AX) ∈ C.mkAX PX ∧ (⟨C.i₂, by simp⟩ : C.AX) ∈ C.mkAX PX ∧
      (⟨C.i₃, by simp⟩ : C.AX) ∉ C.mkAX PX ∧ (⟨C.i₄, by simp⟩ : C.AX) ∉ C.mkAX PX := by
    have h3 := (C.notMem_of_S₀ (x := C.i₃) (by simp)).1
    have h4 := (C.notMem_of_S₀ (x := C.i₄) (by simp)).1
    refine ⟨by simp, by simp, ?_, ?_⟩
    · simpa [BalancedCtx.mkAX, hnd, Ne.symm] using fun h ↦ h3 (hPX h)
    · simpa [BalancedCtx.mkAX, hnd, Ne.symm] using fun h ↦ h4 (hPX h)
  have hAY_mem : (⟨C.i₅, by simp⟩ : C.AY) ∈ C.mkAY PY ∧ (⟨C.i₆, by simp⟩ : C.AY) ∈ C.mkAY PY ∧
      (⟨C.i₃, by simp⟩ : C.AY) ∉ C.mkAY PY ∧ (⟨C.i₄, by simp⟩ : C.AY) ∉ C.mkAY PY := by
    have h3 := (C.notMem_of_S₀ (x := C.i₃) (by simp)).2.1
    have h4 := (C.notMem_of_S₀ (x := C.i₄) (by simp)).2.1
    refine ⟨by simp, by simp, ?_, ?_⟩
    · simpa [BalancedCtx.mkAY, hnd] using fun h ↦ h3 (hPY h)
    · simpa [BalancedCtx.mkAY, hnd] using fun h ↦ h4 (hPY h)
  have hAZ_mem : (⟨C.i₁, by simp⟩ : C.AZ) ∈ C.mkAZ PZ ∧ (⟨C.i₂, by simp⟩ : C.AZ) ∈ C.mkAZ PZ ∧
      (⟨C.i₅, by simp⟩ : C.AZ) ∉ C.mkAZ PZ ∧ (⟨C.i₆, by simp⟩ : C.AZ) ∉ C.mkAZ PZ := by
    have h5 := (C.notMem_of_S₀ (x := C.i₅) (by simp)).2.2
    have h6 := (C.notMem_of_S₀ (x := C.i₆) (by simp)).2.2
    refine ⟨by simp, by simp, ?_, ?_⟩
    · simpa [BalancedCtx.mkAZ, hnd, Ne.symm] using fun h ↦ h5 (hPZ h)
    · simpa [BalancedCtx.mkAZ, hnd, Ne.symm] using fun h ↦ h6 (hPZ h)
  constructor
  · rintro ⟨hT1, hIn1, hIn2⟩
    have hno2 := (mem_goldnerPartitions_iff.mp (Finset.mem_filter.mp hT1).1).2.2.2.2
    have hno2_1 := (Finset.mem_filter.mp hIn1).2.2.2.2.2
    have hno2_2 := (Finset.mem_filter.mp hIn2).2.2.2.2.2
    refine ⟨mem_goldnerPartitions_iff.mpr ⟨hAX_mem.1, hAX_mem.2.1, hAX_mem.2.2.1, hAX_mem.2.2.2,
      fun s hs ↦ ?_⟩, mem_goldnerPartitions_iff.mpr ⟨hAY_mem.1, hAY_mem.2.1, hAY_mem.2.2.1,
      hAY_mem.2.2.2, fun s hs ↦ ?_⟩, mem_goldnerPartitions_iff.mpr ⟨hAZ_mem.1, hAZ_mem.2.1,
      hAZ_mem.2.2.1, hAZ_mem.2.2.2, fun s hs ↦ ?_⟩⟩
    · rw [hSX_eq] at hs; obtain ⟨hne, hsU⟩ := Finset.mem_erase.mp hs
      rcases Finset.mem_image.mp hsU with ⟨S, hSF, rfl⟩
      obtain ⟨hSU, hSA⟩ := Finset.mem_filter.mp hSF
      rw [← hno2_X S hSU hSA]
      exact hno2 S (Finset.mem_erase.mpr ⟨fun h ↦ hne (by rw [h]), hSU⟩)
    · rw [hSY_eq] at hs; obtain ⟨hne, hsU⟩ := Finset.mem_erase.mp hs
      rcases Finset.mem_image.mp hsU with ⟨S, hSF, rfl⟩
      obtain ⟨hSU, hSA⟩ := Finset.mem_filter.mp hSF
      have hSne1 : S ≠ C.S₁ := fun h ↦ by
        have h1Y' : C.i₁ ∈ C.AY := hSA (h ▸ by simp [DoubleCtx.S₁_def])
        rcases Finset.mem_union.mp h1Y' with hY | hS₂
        · exact (C.notMem_of_S₀ (by simp : C.i₁ ∈ C.S₀)).2.1 hY
        · simp [DoubleCtx.S₂_def, hnd] at hS₂
      have hSne2 : S ≠ C.S₂ := fun h ↦ hne (by rw [h])
      have hmem2 : S.image (mapToTwo (C.mkA₁ PX)) ∈
          (splitSubsetsTwo C.U C.S₁ (C.mkA₁ PX)).erase (C.S₂.image (mapToTwo (C.mkA₁ PX))) :=
        Finset.mem_erase.mpr ⟨fun hEq ↦ hSne2
          (finset_image_eq_of_injOn hinjY hSA Finset.subset_union_right hEq),
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hSne1, hSU⟩, hAY_gp2 S hSU hSA⟩)⟩
      have hne2 := hno2_2 _ hmem2; rw [hno2_Y S hSU hSA] at hne2; omega
    · rw [hSZ_eq] at hs; obtain ⟨hne, hsU⟩ := Finset.mem_erase.mp hs
      rcases Finset.mem_image.mp hsU with ⟨S, hSF, rfl⟩
      obtain ⟨hSU, hSA⟩ := Finset.mem_filter.mp hSF
      have hSne1 : S ≠ C.S₁ := fun h ↦ by
        have h3Z' : C.i₃ ∈ C.AZ := hSA (h ▸ by simp [DoubleCtx.S₁_def])
        rcases Finset.mem_union.mp h3Z' with hZ | hS₃
        · exact (C.notMem_of_S₀ (by simp : C.i₃ ∈ C.S₀)).2.2 hZ
        · simp [DoubleCtx.S₃_def, hnd, Ne.symm] at hS₃
      have hSne3 : S ≠ C.S₃ := fun h ↦ hne (by rw [h])
      have hmem1 : S.image (mapToOne (C.mkA₁ PX)) ∈
          (splitSubsetsOne C.U C.S₁ (C.mkA₁ PX)).erase (C.S₃.image (mapToOne (C.mkA₁ PX))) :=
        Finset.mem_erase.mpr ⟨fun hEq ↦ hSne3
          (finset_image_eq_of_injOn hinjZ hSA Finset.subset_union_right hEq),
          Finset.mem_image_of_mem _ (Finset.mem_filter.mpr
            ⟨Finset.mem_erase.mpr ⟨hSne1, hSU⟩, hAZ_gp S hSU hSA⟩)⟩
      rw [← hno2_Z S hSU hSA]; exact hno2_1 _ hmem1
  · rintro ⟨hX, hY, hZ⟩
    have hnoX := (mem_goldnerPartitions_iff.mp hX).2.2.2.2
    have hnoY := (mem_goldnerPartitions_iff.mp hY).2.2.2.2
    have hnoZ := (mem_goldnerPartitions_iff.mp hZ).2.2.2.2
    refine ⟨Finset.mem_filter.mpr ⟨mem_goldnerPartitions_iff.mpr ⟨hi_A₁.1, hi_A₁.2.1,
      hi_A₁.2.2.1, hi_A₁.2.2.2.1, fun S hS ↦ ?_⟩, hi_A₁.2.2.2.2.1, hi_A₁.2.2.2.2.2⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h11sub, hi_11.1, hi_11.2.1, hi_11.2.2,
        fun s hs ↦ ?_⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, h21sub, hi_21.1, hi_21.2.1, hi_21.2.2,
        fun s hs ↦ ?_⟩⟩
    · obtain ⟨hSne, hSU⟩ := Finset.mem_erase.mp hS
      rcases C.hU S hSU with hSA | hSA | hSA
      · rw [hno2_X S hSU hSA]
        have hmemX : S.subtype (· ∈ C.AX) ∈ C.UX.erase (C.S₁.subtype (· ∈ C.AX)) :=
          Finset.mem_erase.mpr ⟨fun h ↦ hSne (subtype_injOn_of_subset
            (fun _ hT ↦ (Finset.mem_filter.mp hT).2) (Finset.mem_filter.mpr ⟨hSU, hSA⟩)
            (Finset.mem_filter.mpr ⟨C.hS₁, Finset.subset_union_right⟩) h),
            Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hSU, hSA⟩)⟩
        rw [← hSX_eq] at hmemX; exact hnoX _ hmemX
      · have := hAY_gp S hSU hSA; omega
      · exact hAZ_gp1 S hSU hSA
    · obtain ⟨hne, hsU⟩ := Finset.mem_erase.mp hs
      rcases Finset.mem_image.mp hsU with ⟨S, hSF, rfl⟩
      obtain ⟨hSe, h3⟩ := Finset.mem_filter.mp hSF
      have hSU := Finset.mem_of_mem_erase hSe
      rcases C.hU S hSU with hSA | hSA | hSA
      · rw [card_inter_liftOpt_eq h11sub]
        have hEq : S ∩ C.mkA₁₁ PX PZ = S ∩ C.mkA₁ PX := by
          rw [← Finset.inter_eq_left.mpr hSA, Finset.inter_assoc, Finset.inter_comm C.AX, h11X,
            ← h1X, Finset.inter_comm _ C.AX, ← Finset.inter_assoc]
        rw [hEq]; omega
      · have := hAY_gp S hSU hSA; omega
      · rw [hno2_Z S hSU hSA]
        have hmemZ : S.subtype (· ∈ C.AZ) ∈ C.UZ.erase (C.S₃.subtype (· ∈ C.AZ)) :=
          Finset.mem_erase.mpr ⟨fun h ↦ hne (congrArg (Finset.image (mapToOne (C.mkA₁ PX)))
            (subtype_injOn_of_subset (fun _ hT ↦ (Finset.mem_filter.mp hT).2)
              (Finset.mem_filter.mpr ⟨hSU, hSA⟩)
              (Finset.mem_filter.mpr ⟨C.hS₃, Finset.subset_union_right⟩) h)),
            Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hSU, hSA⟩)⟩
        rw [← hSZ_eq] at hmemZ; exact hnoZ _ hmemZ
    · obtain ⟨hne, hsU⟩ := Finset.mem_erase.mp hs
      rcases Finset.mem_image.mp hsU with ⟨S, hSF, rfl⟩
      obtain ⟨hSe, h3⟩ := Finset.mem_filter.mp hSF
      have hSU := Finset.mem_of_mem_erase hSe
      rcases C.hU S hSU with hSA | hSA | hSA
      · rw [mapToTwo_eq_mapToOne_compl, card_inter_liftOpt_eq h21sub]
        have hEq : S ∩ C.mkA₂₁ PX PY = S ∩ (C.mkA₁ PX)ᶜ := by
          rw [← Finset.inter_eq_left.mpr hSA, Finset.inter_assoc, Finset.inter_comm C.AX, h21X,
            ← h1cX, Finset.inter_comm _ C.AX, ← Finset.inter_assoc]
        rw [hEq]; omega
      · rw [hno2_Y S hSU hSA]
        have hmemY : S.subtype (· ∈ C.AY) ∈ C.UY.erase (C.S₂.subtype (· ∈ C.AY)) :=
          Finset.mem_erase.mpr ⟨fun h ↦ hne (congrArg (Finset.image (mapToTwo (C.mkA₁ PX)))
            (subtype_injOn_of_subset (fun _ hT ↦ (Finset.mem_filter.mp hT).2)
              (Finset.mem_filter.mpr ⟨hSU, hSA⟩)
              (Finset.mem_filter.mpr ⟨C.hS₂, Finset.subset_union_right⟩) h)),
            Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hSU, hSA⟩)⟩
        rw [← hSY_eq] at hmemY; have hne2 := hnoY _ hmemY
        have hle : (S.subtype (· ∈ C.AY) ∩ C.mkAY PY).card ≤ 4 := by
          calc (S.subtype (· ∈ C.AY) ∩ C.mkAY PY).card ≤ (S.subtype (· ∈ C.AY)).card :=
                Finset.card_le_card Finset.inter_subset_left
            _ = 4 := by rw [card_subtype_eq hSA, C.hU_four S hSU]
        omega
      · have hc := card_inter_add_card_inter_compl S (C.mkA₁ PX)
        have h3' := hAZ_gp S hSU hSA; rw [C.hU_four S hSU] at hc; omega

end BijectionSetup

end Papers.arxiv_2310_07377
