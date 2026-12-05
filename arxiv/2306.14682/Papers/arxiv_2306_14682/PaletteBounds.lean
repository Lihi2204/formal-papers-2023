module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gennian Ge, Zixiang Xu, Yixuan Zhang, "A
   new variant of the Erd\H{o}s-Gy\'{a}rf\'{a}s problem on $K_{5}$", arXiv:2306.14682 (v1),
   https://arxiv.org/abs/2306.14682. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14682.ForbiddenPatterns

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Minimum Palette Counts on Cliques and Exclusion of Color Type `(2, 2, 2, 4)`

This module establishes Proposition 3.1 (3) (`four_le_card_colors_k5`) and the Figure 3.1
(`fig:4colored`) consequence (`four_color_k5_has_singleton_class` and
`colorType_22222_of_all_even_k5`) from Sections 3.2 and 3.3 of Ge, Xu, and Zhang
(`arXiv:2306.14682v1`):

1. Every copy of $K_4$ receives at least $3$ distinct colors under $\psi_\beta$
   (`three_le_card_colors_k4`).
2. **Proposition 3.1 (3)**: every copy of $K_5$ receives at least $4$ distinct colors under
   $\psi_\beta$ (`four_le_card_colors_k5`).
3. **Figure 3.1 consequence**: every copy of $K_5$ receiving at most $4$ colors under
   $\psi_\beta$ contains at least one singleton color class (`four_color_k5_has_singleton_class`).
4. Consequently, if every color class of a copy of $K_5$ under $\psi_\beta$ has even cardinality,
   then that copy has color type `(2, 2, 2, 2, 2)` (`colorType_22222_of_all_even_k5`).

## Main declarations

- `Papers.«arxiv-2306.14682».three_le_card_colors_k4`: every $K_4$ receives at least $3$ colors.
- `Papers.«arxiv-2306.14682».four_le_card_colors_k5`: Proposition 3.1 (3).
- `Papers.«arxiv-2306.14682».four_color_k5_has_singleton_class`: Figure 3.1 singleton-color
  property excluding color type `(2, 2, 2, 4)`.
- `Papers.«arxiv-2306.14682».colorType_22222_of_all_even_k5`: parity-bad $K_5$ copies have
  color type `(2, 2, 2, 2, 2)`.

## Source correspondence

- `main.tex` (`arXiv:2306.14682v1`, Proposition 3.1 (3),
  Figure 3.1 `fig:4colored`, and Section 3.3 lines 280–282).
-/

public section

namespace Papers.arxiv_2306_14682

open Finset SimpleGraph

section PaletteBounds

private noncomputable def fiberBlocks (β : ℕ) {m : ℕ} (f : Fin m → (Fin (β ^ 3) → Bool))
    (i₀ : Fin β) : Finset (Fin (β ^ 2) → Bool) := by
  classical
  exact Finset.univ.image (fun u : Fin m ↦ blk2 β (f u) i₀)

private lemma mem_fiberBlocks {β m : ℕ} {f : Fin m → (Fin (β ^ 3) → Bool)} {i₀ : Fin β}
    {z : Fin (β ^ 2) → Bool} :
    z ∈ fiberBlocks β f i₀ ↔ ∃ u : Fin m, blk2 β (f u) i₀ = z := by
  classical
  unfold fiberBlocks
  simp

private noncomputable def crossEdges (β : ℕ) {m : ℕ} (f : Fin m → (Fin (β ^ 3) → Bool))
    (i₀ : Fin β) : Finset (⊤ : SimpleGraph (Fin m)).edgeSet := by
  classical
  exact Finset.univ.filter (fun e ↦ ∃ u v : Fin m, ∃ huv : u ≠ v,
    e = ⟨s(u, v), huv⟩ ∧ blk2 β (f u) i₀ ≠ blk2 β (f v) i₀)

private lemma mem_crossEdges {β m : ℕ} {f : Fin m → (Fin (β ^ 3) → Bool)} {i₀ : Fin β}
    {e : (⊤ : SimpleGraph (Fin m)).edgeSet} :
    e ∈ crossEdges β f i₀ ↔
      ∃ u v : Fin m, ∃ huv : u ≠ v,
        e = ⟨s(u, v), huv⟩ ∧ blk2 β (f u) i₀ ≠ blk2 β (f v) i₀ := by
  classical
  unfold crossEdges
  simp

private noncomputable def intraEdges (β : ℕ) {m : ℕ} (f : Fin m → (Fin (β ^ 3) → Bool))
    (i₀ : Fin β) : Finset (⊤ : SimpleGraph (Fin m)).edgeSet := by
  classical
  exact Finset.univ.filter (fun e ↦ ∃ u v : Fin m, ∃ huv : u ≠ v,
    e = ⟨s(u, v), huv⟩ ∧ blk2 β (f u) i₀ = blk2 β (f v) i₀)

private lemma mem_intraEdges {β m : ℕ} {f : Fin m → (Fin (β ^ 3) → Bool)} {i₀ : Fin β}
    {e : (⊤ : SimpleGraph (Fin m)).edgeSet} :
    e ∈ intraEdges β f i₀ ↔
      ∃ u v : Fin m, ∃ huv : u ≠ v,
        e = ⟨s(u, v), huv⟩ ∧ blk2 β (f u) i₀ = blk2 β (f v) i₀ := by
  classical
  unfold intraEdges
  simp

private lemma exists_first_diff_blk2 {β m : ℕ} (hm : 2 ≤ m)
    (f : Fin m → (Fin (β ^ 3) → Bool)) (hf : Function.Injective f) :
    ∃ i₀ : Fin β,
      (∀ j < i₀, ∀ u v : Fin m, blk2 β (f u) j = blk2 β (f v) j) ∧
      2 ≤ (fiberBlocks β f i₀).card := by
  classical
  let u₀ : Fin m := ⟨0, by omega⟩
  let u₁ : Fin m := ⟨1, by omega⟩
  have hne01 : f u₀ ≠ f u₁ := hf.ne (by simp [u₀, u₁])
  have hex_i : ∃ i : Fin β, blk2 β (f u₀) i ≠ blk2 β (f u₁) i := by
    by_contra hall
    push Not at hall
    exact hne01 (eq_of_blk2_eq hall)
  let S : Finset (Fin β) :=
    Finset.univ.filter (fun i ↦ ∃ u v : Fin m, blk2 β (f u) i ≠ blk2 β (f v) i)
  have hS : S.Nonempty := by
    obtain ⟨i, hi⟩ := hex_i
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, u₀, u₁, hi⟩⟩
  let i₀ := S.min' hS
  refine ⟨i₀, ?_, ?_⟩
  · intro j hj u v
    have hnot : j ∉ S := fun hmem ↦ not_le_of_gt hj (Finset.min'_le S j hmem)
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, not_exists, not_not] at hnot
    exact hnot u v
  · obtain ⟨u, v, huv_blk⟩ := (Finset.mem_filter.mp (Finset.min'_mem S hS)).2
    have hsub : ({blk2 β (f u) i₀, blk2 β (f v) i₀} : Finset _) ⊆ fiberBlocks β f i₀ := by
      intro z hz
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · exact mem_fiberBlocks.mpr ⟨u, rfl⟩
      · rw [Finset.mem_singleton.mp hz']
        exact mem_fiberBlocks.mpr ⟨v, rfl⟩
    calc
      2 = ({blk2 β (f u) i₀, blk2 β (f v) i₀} : Finset _).card :=
        (Finset.card_pair huv_blk).symm
      _ ≤ (fiberBlocks β f i₀).card :=
        Finset.card_le_card hsub

private lemma cross_ne_intra_psiVal {β m : ℕ} {f : Fin m → (Fin (β ^ 3) → Bool)}
    (hf : Function.Injective f) {i₀ : Fin β}
    (hprev : ∀ j < i₀, ∀ u v : Fin m, blk2 β (f u) j = blk2 β (f v) j)
    {u v u' v' : Fin m}
    (hcross : blk2 β (f u) i₀ ≠ blk2 β (f v) i₀)
    (huv' : u' ≠ v') (hintra : blk2 β (f u') i₀ = blk2 β (f v') i₀) :
    psiVal β (f u) (f v) ≠ psiVal β (f u') (f v') := by
  intro heq
  have he_cross : eta β 2 (f u) (f v) = some (i₀, s(blk2 β (f u) i₀, blk2 β (f v) i₀)) :=
    eta2_eq_some_iff.mpr ⟨fun j hj ↦ hprev j hj u v, hcross, rfl⟩
  obtain ⟨k, x, y, he_intra, _, hk_ne, _⟩ := exists_eta2_some (hf.ne huv')
  have he_eq : some (i₀, s(blk2 β (f u) i₀, blk2 β (f v) i₀)) = some (k, s(x, y)) :=
    he_cross.symm.trans ((psiVal_eq_eta2 heq).trans he_intra)
  have hik : i₀ = k := (Prod.mk.inj (Option.some.inj he_eq)).1
  subst hik
  exact hk_ne hintra

private lemma choose_two_le_card_cross_colors {β m : ℕ} {f : Fin m → (Fin (β ^ 3) → Bool)}
    (hf : Function.Injective f) {i₀ : Fin β}
    (hprev : ∀ j < i₀, ∀ u v : Fin m, blk2 β (f u) j = blk2 β (f v) j) :
    (fiberBlocks β f i₀).card.choose 2 ≤
      ((crossEdges β f i₀).image (inducedPsiLabeling β f hf)).card := by
  classical
  let B := fiberBlocks β f i₀
  let Ecross := crossEdges β f i₀
  let P2 := B.powersetCard 2
  have hP2_card : P2.card = B.card.choose 2 := Finset.card_powersetCard 2 B
  let pairSetOfOpt : Option (Fin β × Sym2 (Fin (β ^ 2) → Bool)) → Finset (Fin (β ^ 2) → Bool)
    | none => ∅
    | some (_, q) => Sym2.toFinset q
  let g : PsiColor β → Finset (Fin (β ^ 2) → Bool) := fun κ ↦
    pairSetOfOpt (κ.c.1 ⟨0, Nat.zero_lt_one⟩)
  have hg_apply : ∀ u v : Fin m, blk2 β (f u) i₀ ≠ blk2 β (f v) i₀ →
      g (psiVal β (f u) (f v)) = {blk2 β (f u) i₀, blk2 β (f v) i₀} := by
    intro u v hne
    have he : eta β 2 (f u) (f v) = some (i₀, s(blk2 β (f u) i₀, blk2 β (f v) i₀)) :=
      eta2_eq_some_iff.mpr ⟨fun j hj ↦ hprev j hj u v, hne, rfl⟩
    have hc0 : (psiVal β (f u) (f v)).c.1 ⟨0, Nat.zero_lt_one⟩ = eta β 2 (f u) (f v) :=
      psiVal_c_fst_zero β (f u) (f v)
    change pairSetOfOpt ((psiVal β (f u) (f v)).c.1 ⟨0, Nat.zero_lt_one⟩) = _
    rw [hc0, he]
    ext z
    simp [pairSetOfOpt]
  have hsub : P2 ⊆ (Ecross.image (inducedPsiLabeling β f hf)).image g := by
    intro T hT
    obtain ⟨hTB, hTcard⟩ := Finset.mem_powersetCard.mp hT
    obtain ⟨z₁, z₂, hz_ne, rfl⟩ := Finset.card_eq_two.mp hTcard
    have hz₁ : z₁ ∈ B := hTB (Finset.mem_insert_self z₁ {z₂})
    have hz₂ : z₂ ∈ B := hTB (Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂))
    obtain ⟨u, hu_eq⟩ := mem_fiberBlocks.mp hz₁
    obtain ⟨v, hv_eq⟩ := mem_fiberBlocks.mp hz₂
    have hblk_ne : blk2 β (f u) i₀ ≠ blk2 β (f v) i₀ := by
      rw [hu_eq, hv_eq]
      exact hz_ne
    have huv : u ≠ v := fun h ↦ hblk_ne (h ▸ rfl)
    let e : (⊤ : SimpleGraph (Fin m)).edgeSet := ⟨s(u, v), huv⟩
    have he_mem : e ∈ Ecross := mem_crossEdges.mpr ⟨u, v, huv, rfl, hblk_ne⟩
    refine Finset.mem_image.mpr ⟨inducedPsiLabeling β f hf e,
      Finset.mem_image_of_mem _ he_mem, ?_⟩
    rw [inducedPsiLabeling_mk_ne β f hf huv, hg_apply u v hblk_ne, hu_eq, hv_eq]
  rw [← hP2_card]
  exact (Finset.card_le_card hsub).trans Finset.card_image_le

private lemma disjoint_cross_intra_colors {β m : ℕ} {f : Fin m → (Fin (β ^ 3) → Bool)}
    (hf : Function.Injective f) {i₀ : Fin β}
    (hprev : ∀ j < i₀, ∀ u v : Fin m, blk2 β (f u) j = blk2 β (f v) j) :
    Disjoint ((crossEdges β f i₀).image (inducedPsiLabeling β f hf))
      ((intraEdges β f i₀).image (inducedPsiLabeling β f hf)) := by
  refine Finset.disjoint_left.mpr fun κ hκ1 hκ2 ↦ ?_
  obtain ⟨e₁, he₁, rfl⟩ := Finset.mem_image.mp hκ1
  obtain ⟨e₂, he₂, heq⟩ := Finset.mem_image.mp hκ2
  obtain ⟨u, v, huv, rfl, hcross⟩ := mem_crossEdges.mp he₁
  obtain ⟨u', v', huv', rfl, hintra⟩ := mem_intraEdges.mp he₂
  rw [inducedPsiLabeling_mk_ne β f hf huv, inducedPsiLabeling_mk_ne β f hf huv'] at heq
  exact cross_ne_intra_psiVal hf hprev hcross huv' hintra heq.symm

private lemma card_cross_add_intra_colors_le {β m : ℕ} {f : Fin m → (Fin (β ^ 3) → Bool)}
    (hf : Function.Injective f) {i₀ : Fin β}
    (hprev : ∀ j < i₀, ∀ u v : Fin m, blk2 β (f u) j = blk2 β (f v) j) :
    ((crossEdges β f i₀).image (inducedPsiLabeling β f hf)).card +
      ((intraEdges β f i₀).image (inducedPsiLabeling β f hf)).card ≤
      (Finset.univ.image (inducedPsiLabeling β f hf)).card := by
  rw [← Finset.card_union_of_disjoint (disjoint_cross_intra_colors hf hprev)]
  exact Finset.card_le_card (Finset.union_subset
    (Finset.image_subset_image (Finset.subset_univ _))
    (Finset.image_subset_image (Finset.subset_univ _)))

private lemma two_fiber_card_props {β m : ℕ} (f : Fin m → (Fin (β ^ 3) → Bool))
    (i₀ : Fin β) {z₁ z₂ : Fin (β ^ 2) → Bool}
    [DecidablePred (fun u : Fin m ↦ blk2 β (f u) i₀ = z₁)]
    [DecidablePred (fun u : Fin m ↦ blk2 β (f u) i₀ = z₂)]
    (F₁ F₂ : Finset (Fin m))
    (hF₁ : F₁ = Finset.univ.filter (fun u ↦ blk2 β (f u) i₀ = z₁))
    (hF₂ : F₂ = Finset.univ.filter (fun u ↦ blk2 β (f u) i₀ = z₂))
    (hz_ne : z₁ ≠ z₂) (hB_eq : fiberBlocks β f i₀ = {z₁, z₂}) :
    1 ≤ F₁.card ∧ 1 ≤ F₂.card ∧ Disjoint F₁ F₂ ∧ F₁ ∪ F₂ = Finset.univ ∧
      F₁.card + F₂.card = m := by
  subst hF₁ hF₂
  set F₁ := (Finset.univ : Finset (Fin m)).filter (fun u ↦ blk2 β (f u) i₀ = z₁)
  set F₂ := (Finset.univ : Finset (Fin m)).filter (fun u ↦ blk2 β (f u) i₀ = z₂)
  have hF₁_pos : 1 ≤ F₁.card := by
    obtain ⟨u, hu⟩ := mem_fiberBlocks.mp (hB_eq ▸ Finset.mem_insert_self z₁ {z₂})
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  have hF₂_pos : 1 ≤ F₂.card := by
    obtain ⟨u, hu⟩ := mem_fiberBlocks.mp
      (hB_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self z₂))
    exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
  have hF_disj : Disjoint F₁ F₂ := Finset.disjoint_left.mpr fun u hu1 hu2 ↦
    hz_ne ((Finset.mem_filter.mp hu1).2.symm.trans (Finset.mem_filter.mp hu2).2)
  have hF_union : F₁ ∪ F₂ = Finset.univ := by
    ext u
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    have hm : blk2 β (f u) i₀ ∈ fiberBlocks β f i₀ := mem_fiberBlocks.mpr ⟨u, rfl⟩
    rw [hB_eq, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h1 | h2
    · exact Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h1⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h2⟩)
  refine ⟨hF₁_pos, hF₂_pos, hF_disj, hF_union, ?_⟩
  rw [← Finset.card_union_of_disjoint hF_disj, hF_union, Finset.card_univ, Fintype.card_fin]

/-- Every copy of $K_4$ receives at least $3$ distinct colors under $\psi_\beta$. -/
theorem three_le_card_colors_k4 (β : ℕ) (f : Fin 4 → (Fin (β ^ 3) → Bool))
    (hf : Function.Injective f) :
    3 ≤ (Finset.univ.image (inducedPsiLabeling β f hf)).card := by
  classical
  set C := inducedPsiLabeling β f hf
  obtain ⟨i₀, hprev, hB_ge2⟩ := exists_first_diff_blk2 (by decide) f hf
  have hsum_le := card_cross_add_intra_colors_le hf hprev
  have hcross_choose := choose_two_le_card_cross_colors hf hprev
  set B := fiberBlocks β f i₀
  set Ecross := crossEdges β f i₀
  set Eintra := intraEdges β f i₀
  change (Ecross.image C).card + (Eintra.image C).card ≤ (Finset.univ.image C).card at hsum_le
  change B.card.choose 2 ≤ (Ecross.image C).card at hcross_choose
  by_cases hB3 : 3 ≤ B.card
  · have h3 : 3 ≤ B.card.choose 2 := by
      calc
        3 = (3 : ℕ).choose 2 := by decide
        _ ≤ B.card.choose 2 := Nat.choose_le_choose 2 hB3
    omega
  · have hB2 : B.card = 2 := by omega
    obtain ⟨z₁, z₂, hz_ne, hB_eq⟩ := Finset.card_eq_two.mp hB2
    let F₁ := (Finset.univ : Finset (Fin 4)).filter (fun u ↦ blk2 β (f u) i₀ = z₁)
    let F₂ := (Finset.univ : Finset (Fin 4)).filter (fun u ↦ blk2 β (f u) i₀ = z₂)
    obtain ⟨h1_le_F1, h1_le_F2, hF_disj, hF_union, hF_sum⟩ :=
      two_fiber_card_props f i₀ F₁ F₂ rfl rfl hz_ne hB_eq
    have h1_cross : 1 ≤ (Ecross.image C).card := by
      rw [hB2] at hcross_choose
      exact hcross_choose
    have htri_intra : ∀ G : Finset (Fin 4),
        (∀ u ∈ G, ∀ v ∈ G, blk2 β (f u) i₀ = blk2 β (f v) i₀) →
        G.card = 3 → 2 ≤ (Eintra.image C).card := by
      intro G hG_blk hG3
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hG3
      have ha : a ∈ ({a, b, c} : Finset (Fin 4)) := by simp
      have hb : b ∈ ({a, b, c} : Finset (Fin 4)) := by simp
      have hc : c ∈ ({a, b, c} : Finset (Fin 4)) := by simp
      let eab : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(a, b), hab⟩
      let ebc : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(b, c), hbc⟩
      let eca : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(c, a), hac.symm⟩
      have heab_in : eab ∈ Eintra :=
        mem_intraEdges.mpr ⟨a, b, hab, rfl, hG_blk a ha b hb⟩
      have hebc_in : ebc ∈ Eintra :=
        mem_intraEdges.mpr ⟨b, c, hbc, rfl, hG_blk b hb c hc⟩
      have heca_in : eca ∈ Eintra :=
        mem_intraEdges.mpr ⟨c, a, hac.symm, rfl, hG_blk c hc a ha⟩
      by_cases hc1 : C eab = C ebc
      · have hc2 : C ebc ≠ C eca := fun h2 ↦
          no_monochromatic_triangle β (hf.ne hab) (hf.ne hbc) (hf.ne hac.symm)
            ⟨by simpa [C, eab, ebc] using hc1, by simpa [C, ebc, eca] using h2⟩
        have hsub : ({C ebc, C eca} : Finset _) ⊆ Eintra.image C := by
          intro κ hκ
          rcases Finset.mem_insert.mp hκ with rfl | hκ'
          · exact Finset.mem_image_of_mem C hebc_in
          · rw [Finset.mem_singleton.mp hκ']
            exact Finset.mem_image_of_mem C heca_in
        calc
          2 = ({C ebc, C eca} : Finset _).card := (Finset.card_pair hc2).symm
          _ ≤ (Eintra.image C).card := Finset.card_le_card hsub
      · have hsub : ({C eab, C ebc} : Finset _) ⊆ Eintra.image C := by
          intro κ hκ
          rcases Finset.mem_insert.mp hκ with rfl | hκ'
          · exact Finset.mem_image_of_mem C heab_in
          · rw [Finset.mem_singleton.mp hκ']
            exact Finset.mem_image_of_mem C hebc_in
        calc
          2 = ({C eab, C ebc} : Finset _).card := (Finset.card_pair hc1).symm
          _ ≤ (Eintra.image C).card := Finset.card_le_card hsub
    by_cases hF1_eq3 : F₁.card = 3
    · have h2 : 2 ≤ (Eintra.image C).card := htri_intra F₁
        (fun u hu v hv ↦ (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
        hF1_eq3
      omega
    · by_cases hF2_eq3 : F₂.card = 3
      · have h2 : 2 ≤ (Eintra.image C).card := htri_intra F₂
          (fun u hu v hv ↦ (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
          hF2_eq3
        omega
      · have hF1_eq2 : F₁.card = 2 := by omega
        have hF2_eq2 : F₂.card = 2 := by omega
        obtain ⟨u₁, u₂, hu_ne, hF1_pair⟩ := Finset.card_eq_two.mp hF1_eq2
        obtain ⟨w₁, w₂, hw_ne, hF2_pair⟩ := Finset.card_eq_two.mp hF2_eq2
        have hu₁_z : blk2 β (f u₁) i₀ = z₁ := by
          have hm : u₁ ∈ F₁ := hF1_pair ▸ Finset.mem_insert_self u₁ {u₂}
          exact (Finset.mem_filter.mp hm).2
        have hu₂_z : blk2 β (f u₂) i₀ = z₁ := by
          have hm : u₂ ∈ F₁ :=
            hF1_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₂)
          exact (Finset.mem_filter.mp hm).2
        have hw₁_z : blk2 β (f w₁) i₀ = z₂ := by
          have hm : w₁ ∈ F₂ := hF2_pair ▸ Finset.mem_insert_self w₁ {w₂}
          exact (Finset.mem_filter.mp hm).2
        have hw₂_z : blk2 β (f w₂) i₀ = z₂ := by
          have hm : w₂ ∈ F₂ :=
            hF2_pair ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂)
          exact (Finset.mem_filter.mp hm).2
        have hu₁w₁_blk : blk2 β (f u₁) i₀ ≠ blk2 β (f w₁) i₀ := hu₁_z.symm ▸ hw₁_z.symm ▸ hz_ne
        have hu₁w₂_blk : blk2 β (f u₁) i₀ ≠ blk2 β (f w₂) i₀ := hu₁_z.symm ▸ hw₂_z.symm ▸ hz_ne
        have hu₁w₁ : u₁ ≠ w₁ := fun h ↦ hu₁w₁_blk (h ▸ rfl)
        have hu₁w₂ : u₁ ≠ w₂ := fun h ↦ hu₁w₂_blk (h ▸ rfl)
        let eu : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(u₁, u₂), hu_ne⟩
        let ew : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(w₁, w₂), hw_ne⟩
        let ec₁ : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(u₁, w₁), hu₁w₁⟩
        let ec₂ : (⊤ : SimpleGraph (Fin 4)).edgeSet := ⟨s(u₁, w₂), hu₁w₂⟩
        have heu_in : eu ∈ Eintra :=
          mem_intraEdges.mpr ⟨u₁, u₂, hu_ne, rfl, hu₁_z.trans hu₂_z.symm⟩
        have hew_in : ew ∈ Eintra :=
          mem_intraEdges.mpr ⟨w₁, w₂, hw_ne, rfl, hw₁_z.trans hw₂_z.symm⟩
        have hec₁_in : ec₁ ∈ Ecross :=
          mem_crossEdges.mpr ⟨u₁, w₁, hu₁w₁, rfl, hu₁w₁_blk⟩
        have hec₂_in : ec₂ ∈ Ecross :=
          mem_crossEdges.mpr ⟨u₁, w₂, hu₁w₂, rfl, hu₁w₂_blk⟩
        by_cases hcross_eq : C ec₁ = C ec₂
        · have hintra_ne : C eu ≠ C ew := fun h ↦
            forbid_k5_pattern1 β (hf.ne hw_ne)
              ⟨by simpa [C, eu, ew] using h, by simpa [C, ec₁, ec₂] using hcross_eq⟩
          have h2_intra : 2 ≤ (Eintra.image C).card := by
            have hsub : ({C eu, C ew} : Finset _) ⊆ Eintra.image C := by
              intro κ hκ
              rcases Finset.mem_insert.mp hκ with rfl | hκ'
              · exact Finset.mem_image_of_mem C heu_in
              · rw [Finset.mem_singleton.mp hκ']
                exact Finset.mem_image_of_mem C hew_in
            calc
              2 = ({C eu, C ew} : Finset _).card := (Finset.card_pair hintra_ne).symm
              _ ≤ (Eintra.image C).card := Finset.card_le_card hsub
          omega
        · have h2_cross : 2 ≤ (Ecross.image C).card := by
            have hsub : ({C ec₁, C ec₂} : Finset _) ⊆ Ecross.image C := by
              intro κ hκ
              rcases Finset.mem_insert.mp hκ with rfl | hκ'
              · exact Finset.mem_image_of_mem C hec₁_in
              · rw [Finset.mem_singleton.mp hκ']
                exact Finset.mem_image_of_mem C hec₂_in
            calc
              2 = ({C ec₁, C ec₂} : Finset _).card := (Finset.card_pair hcross_eq).symm
              _ ≤ (Ecross.image C).card := Finset.card_le_card hsub
          have h1_intra : 1 ≤ (Eintra.image C).card :=
            Finset.card_pos.mpr ⟨C eu, Finset.mem_image_of_mem C heu_in⟩
          omega

/-- **Proposition 3.1 (3)**: every copy of $K_5$ receives at least $4$ distinct colors under
$\psi_\beta$. -/
theorem four_le_card_colors_k5 (β : ℕ) (f : Fin 5 → (Fin (β ^ 3) → Bool))
    (hf : Function.Injective f) :
    4 ≤ (Finset.univ.image (inducedPsiLabeling β f hf)).card := by
  classical
  set C := inducedPsiLabeling β f hf
  obtain ⟨i₀, hprev, hB_ge2⟩ := exists_first_diff_blk2 (by decide) f hf
  have hsum_le : ((crossEdges β f i₀).image C).card + ((intraEdges β f i₀).image C).card ≤
      (Finset.univ.image C).card := card_cross_add_intra_colors_le hf hprev
  have hcross_choose : (fiberBlocks β f i₀).card.choose 2 ≤
      ((crossEdges β f i₀).image C).card := choose_two_le_card_cross_colors hf hprev
  set B := fiberBlocks β f i₀
  set Ecross := crossEdges β f i₀
  set Eintra := intraEdges β f i₀
  by_cases hB4 : 4 ≤ B.card
  · have h6 : 6 ≤ B.card.choose 2 := by
      calc
        6 = (4 : ℕ).choose 2 := by decide
        _ ≤ B.card.choose 2 := Nat.choose_le_choose 2 hB4
    omega
  · by_cases hB3 : B.card = 3
    · have h3_cross : 3 ≤ (Ecross.image C).card := by
        rw [hB3] at hcross_choose
        exact hcross_choose
      have hcard_lt : B.card < (Finset.univ : Finset (Fin 5)).card := by
        rw [hB3, Finset.card_univ, Fintype.card_fin]
        decide
      obtain ⟨u, _, v, _, huv, hblk_eq⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt
        (fun x _ ↦ mem_fiberBlocks.mpr ⟨x, rfl⟩)
      let euv : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(u, v), huv⟩
      have heuv_in : euv ∈ Eintra :=
        mem_intraEdges.mpr ⟨u, v, huv, rfl, hblk_eq⟩
      have h1_intra : 1 ≤ (Eintra.image C).card :=
        Finset.card_pos.mpr ⟨C euv, Finset.mem_image_of_mem C heuv_in⟩
      omega
    · have hB2 : B.card = 2 := by omega
      obtain ⟨z₁, z₂, hz_ne, hB_eq⟩ := Finset.card_eq_two.mp hB2
      let F₁ := (Finset.univ : Finset (Fin 5)).filter (fun u ↦ blk2 β (f u) i₀ = z₁)
      let F₂ := (Finset.univ : Finset (Fin 5)).filter (fun u ↦ blk2 β (f u) i₀ = z₂)
      obtain ⟨h1_le_F1, h1_le_F2, hF_disj, hF_union, hF_sum⟩ :=
        two_fiber_card_props f i₀ F₁ F₂ rfl rfl hz_ne hB_eq
      have h1_cross : 1 ≤ (Ecross.image C).card := by
        rw [hB2] at hcross_choose
        exact hcross_choose
      have hk4_intra : ∀ G : Finset (Fin 5),
          (∀ u ∈ G, ∀ v ∈ G, blk2 β (f u) i₀ = blk2 β (f v) i₀) →
          G.card = 4 → 3 ≤ (Eintra.image C).card := by
        intro G hG_blk hG4
        let eqG : Fin 4 ≃ G := (Fintype.equivFinOfCardEq (by simp [hG4])).symm
        let g : Fin 4 → (Fin (β ^ 3) → Bool) := fun r ↦ f (eqG r).1
        have hg : Function.Injective g :=
          hf.comp (Subtype.val_injective.comp eqG.injective)
        have h3 := three_le_card_colors_k4 β g hg
        have himg_sub : Finset.univ.image (inducedPsiLabeling β g hg) ⊆ Eintra.image C := by
          intro κ hκ
          obtain ⟨⟨e, he⟩, _, rfl⟩ := Finset.mem_image.mp hκ
          induction e using Sym2.inductionOn with
          | hf r₁ r₂ =>
            have hr_ne : r₁ ≠ r₂ := he
            have hval_ne : (eqG r₁).1 ≠ (eqG r₂).1 :=
              Subtype.val_injective.ne (eqG.injective.ne hr_ne)
            let e5 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s((eqG r₁).1, (eqG r₂).1), hval_ne⟩
            have he5_in : e5 ∈ Eintra := mem_intraEdges.mpr ⟨(eqG r₁).1, (eqG r₂).1, hval_ne, rfl,
                hG_blk _ (eqG r₁).2 _ (eqG r₂).2⟩
            rw [inducedPsiLabeling_mk_ne β g hg hr_ne]
            have hC_eq : C e5 = psiVal β (g r₁) (g r₂) :=
              inducedPsiLabeling_mk_ne β f hf hval_ne
            rw [← hC_eq]
            exact Finset.mem_image_of_mem C he5_in
        exact h3.trans (Finset.card_le_card himg_sub)
      have h32_case : ∀ (G₃ G₂ : Finset (Fin 5)) (z₃ z₂' : Fin (β ^ 2) → Bool),
          z₃ ≠ z₂' →
          (∀ u ∈ G₃, blk2 β (f u) i₀ = z₃) →
          (∀ w ∈ G₂, blk2 β (f w) i₀ = z₂') →
          G₃.card = 3 → G₂.card = 2 →
          4 ≤ (Ecross.image C).card + (Eintra.image C).card := by
        intro G₃ G₂ z₃ z₂' hz_ne' hG₃_blk hG₂_blk hG₃3 hG₂2
        obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, rfl⟩ := Finset.card_eq_three.mp hG₃3
        obtain ⟨w₁, w₂, hw12, rfl⟩ := Finset.card_eq_two.mp hG₂2
        have hu₁_z : blk2 β (f u₁) i₀ = z₃ := hG₃_blk u₁ (by simp)
        have hu₂_z : blk2 β (f u₂) i₀ = z₃ := hG₃_blk u₂ (by simp)
        have hu₃_z : blk2 β (f u₃) i₀ = z₃ := hG₃_blk u₃ (by simp)
        have hw₁_z : blk2 β (f w₁) i₀ = z₂' := hG₂_blk w₁ (by simp)
        have hw₂_z : blk2 β (f w₂) i₀ = z₂' := hG₂_blk w₂ (by simp)
        let eu12 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(u₁, u₂), hu12⟩
        let eu23 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(u₂, u₃), hu23⟩
        let eu31 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(u₃, u₁), hu13.symm⟩
        let ew12 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(w₁, w₂), hw12⟩
        have heu12_in : eu12 ∈ Eintra :=
          mem_intraEdges.mpr ⟨u₁, u₂, hu12, rfl, hu₁_z.trans hu₂_z.symm⟩
        have heu23_in : eu23 ∈ Eintra :=
          mem_intraEdges.mpr ⟨u₂, u₃, hu23, rfl, hu₂_z.trans hu₃_z.symm⟩
        have heu31_in : eu31 ∈ Eintra :=
          mem_intraEdges.mpr ⟨u₃, u₁, hu13.symm, rfl, hu₃_z.trans hu₁_z.symm⟩
        have hew12_in : ew12 ∈ Eintra :=
          mem_intraEdges.mpr ⟨w₁, w₂, hw12, rfl, hw₁_z.trans hw₂_z.symm⟩
        have hex_two_intra : ∃ ea ∈ ({eu12, eu23, eu31} : Finset _),
            ∃ eb ∈ ({eu12, eu23, eu31} : Finset _), C ea ≠ C eb := by
          by_cases hc : C eu12 = C eu23
          · refine ⟨eu23, by simp, eu31, by simp, fun h2 ↦ ?_⟩
            exact no_monochromatic_triangle β (hf.ne hu12) (hf.ne hu23) (hf.ne hu13.symm)
              ⟨by simpa [C, eu12, eu23] using hc, by simpa [C, eu23, eu31] using h2⟩
          · exact ⟨eu12, by simp, eu23, by simp, hc⟩
        obtain ⟨ea, hea_mem, eb, heb_mem, hab_col_ne⟩ := hex_two_intra
        have hea_in : ea ∈ Eintra := by
          rcases Finset.mem_insert.mp hea_mem with rfl | h'
          · exact heu12_in
          · rcases Finset.mem_insert.mp h' with rfl | h''
            · exact heu23_in
            · rw [Finset.mem_singleton.mp h'']
              exact heu31_in
        have heb_in : eb ∈ Eintra := by
          rcases Finset.mem_insert.mp heb_mem with rfl | h'
          · exact heu12_in
          · rcases Finset.mem_insert.mp h' with rfl | h''
            · exact heu23_in
            · rw [Finset.mem_singleton.mp h'']
              exact heu31_in
        have h2_intra : 2 ≤ (Eintra.image C).card := by
          have hsub : ({C ea, C eb} : Finset _) ⊆ Eintra.image C := by
            intro κ hκ
            rcases Finset.mem_insert.mp hκ with rfl | hκ'
            · exact Finset.mem_image_of_mem C hea_in
            · rw [Finset.mem_singleton.mp hκ']
              exact Finset.mem_image_of_mem C heb_in
          calc
            2 = ({C ea, C eb} : Finset _).card := (Finset.card_pair hab_col_ne).symm
            _ ≤ (Eintra.image C).card := Finset.card_le_card hsub
        have huw_ne : ∀ u ∈ ({u₁, u₂, u₃} : Finset (Fin 5)),
            ∀ w ∈ ({w₁, w₂} : Finset (Fin 5)), blk2 β (f u) i₀ ≠ blk2 β (f w) i₀ := by
          intro u hu w hw
          rw [hG₃_blk u hu, hG₂_blk w hw]
          exact hz_ne'
        by_cases hall_cross : ∀ u ∈ ({u₁, u₂, u₃} : Finset (Fin 5)),
            psiVal β (f u) (f w₁) = psiVal β (f u) (f w₂)
        · have hew_ne_tri : ∀ et ∈ ({eu12, eu23, eu31} : Finset _), C ew12 ≠ C et := by
            intro et het hcol_eq
            simp only [Finset.mem_insert, Finset.mem_singleton] at het
            rcases het with rfl | rfl | rfl
            · exact forbid_k5_pattern1 β (hf.ne hw12)
                ⟨by simpa [C, eu12, ew12] using hcol_eq.symm, hall_cross u₁ (by simp)⟩
            · exact forbid_k5_pattern1 β (hf.ne hw12)
                ⟨by simpa [C, eu23, ew12] using hcol_eq.symm, hall_cross u₂ (by simp)⟩
            · exact forbid_k5_pattern1 β (hf.ne hw12)
                ⟨by simpa [C, eu31, ew12] using hcol_eq.symm, hall_cross u₃ (by simp)⟩
          have h3_intra : 3 ≤ (Eintra.image C).card := by
            have hsub : ({C ew12, C ea, C eb} : Finset _) ⊆ Eintra.image C := by
              intro κ hκ
              simp only [Finset.mem_insert, Finset.mem_singleton] at hκ
              rcases hκ with rfl | rfl | rfl
              · exact Finset.mem_image_of_mem C hew12_in
              · exact Finset.mem_image_of_mem C hea_in
              · exact Finset.mem_image_of_mem C heb_in
            have hcard3 : ({C ew12, C ea, C eb} : Finset _).card = 3 := by
              rw [Finset.card_insert_of_notMem
                  (by simp [hew_ne_tri ea hea_mem, hew_ne_tri eb heb_mem]),
                Finset.card_pair hab_col_ne]
            calc
              3 = ({C ew12, C ea, C eb} : Finset _).card := hcard3.symm
              _ ≤ (Eintra.image C).card := Finset.card_le_card hsub
          omega
        · push Not at hall_cross
          obtain ⟨u, hu_mem, hcross_ne⟩ := hall_cross
          have hblk1 : blk2 β (f u) i₀ ≠ blk2 β (f w₁) i₀ := huw_ne u hu_mem w₁ (by simp)
          have hblk2 : blk2 β (f u) i₀ ≠ blk2 β (f w₂) i₀ := huw_ne u hu_mem w₂ (by simp)
          have huv1 : u ≠ w₁ := fun h ↦ hblk1 (h ▸ rfl)
          have huv2 : u ≠ w₂ := fun h ↦ hblk2 (h ▸ rfl)
          let ec1 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(u, w₁), huv1⟩
          let ec2 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(u, w₂), huv2⟩
          have hec1_in : ec1 ∈ Ecross :=
            mem_crossEdges.mpr ⟨u, w₁, huv1, rfl, hblk1⟩
          have hec2_in : ec2 ∈ Ecross :=
            mem_crossEdges.mpr ⟨u, w₂, huv2, rfl, hblk2⟩
          have hC_ne : C ec1 ≠ C ec2 := by
            simpa [C, ec1, ec2] using hcross_ne
          have h2_cross : 2 ≤ (Ecross.image C).card := by
            have hsub : ({C ec1, C ec2} : Finset _) ⊆ Ecross.image C := by
              intro κ hκ
              rcases Finset.mem_insert.mp hκ with rfl | hκ'
              · exact Finset.mem_image_of_mem C hec1_in
              · rw [Finset.mem_singleton.mp hκ']
                exact Finset.mem_image_of_mem C hec2_in
            calc
              2 = ({C ec1, C ec2} : Finset _).card := (Finset.card_pair hC_ne).symm
              _ ≤ (Ecross.image C).card := Finset.card_le_card hsub
          omega
      by_cases hF1_eq4 : F₁.card = 4
      · have h3 := hk4_intra F₁
          (fun u hu v hv ↦ (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
          hF1_eq4
        omega
      · by_cases hF2_eq4 : F₂.card = 4
        · have h3 := hk4_intra F₂
            (fun u hu v hv ↦ (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
            hF2_eq4
          omega
        · by_cases hF1_eq3 : F₁.card = 3
          · have hF2_eq2 : F₂.card = 2 := by omega
            have h4 := h32_case F₁ F₂ z₁ z₂ hz_ne
              (fun u hu ↦ (Finset.mem_filter.mp hu).2)
              (fun w hw ↦ (Finset.mem_filter.mp hw).2) hF1_eq3 hF2_eq2
            omega
          · have hF1_eq2 : F₁.card = 2 := by omega
            have hF2_eq3 : F₂.card = 3 := by omega
            have h4 := h32_case F₂ F₁ z₂ z₁ hz_ne.symm
              (fun u hu ↦ (Finset.mem_filter.mp hu).2)
              (fun w hw ↦ (Finset.mem_filter.mp hw).2) hF2_eq3 hF1_eq2
            omega

/-- **Figure 3.1 (`fig:4colored`) singleton-color consequence**: if a copy of $K_5$ receives
at most $4$ distinct colors under $\psi_\beta$, then at least one edge of $K_5$ forms a
singleton color class of cardinality `1` (in particular, color type `(2, 2, 2, 4)` cannot
occur). -/
theorem four_color_k5_has_singleton_class (β : ℕ) (f : Fin 5 → (Fin (β ^ 3) → Bool))
    (hf : Function.Injective f)
    (h4 : (Finset.univ.image (inducedPsiLabeling β f hf)).card ≤ 4) :
    ∃ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      (Finset.univ.filter (fun e' : (⊤ : SimpleGraph (Fin 5)).edgeSet ↦
        inducedPsiLabeling β f hf e' = inducedPsiLabeling β f hf e)).card = 1 := by
  classical
  by_contra hno1
  push Not at hno1
  set C := inducedPsiLabeling β f hf
  have hge2_edge : ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      2 ≤ (Finset.univ.filter (fun e' ↦ C e' = C e)).card := by
    intro e
    have hpos : 0 < (Finset.univ.filter (fun e' ↦ C e' = C e)).card :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩⟩
    have hne1 := hno1 e
    omega
  have hcard4 : (Finset.univ.image C).card = 4 :=
    le_antisymm h4 (four_le_card_colors_k5 β f hf)
  obtain ⟨i₀, hprev, hB_ge2⟩ := exists_first_diff_blk2 (by decide) f hf
  set B := fiberBlocks β f i₀
  set Ecross := crossEdges β f i₀
  set Eintra := intraEdges β f i₀
  have hdisj : Disjoint (Ecross.image C) (Eintra.image C) := disjoint_cross_intra_colors hf hprev
  have hE_union : Ecross ∪ Eintra = Finset.univ := by
    ext ⟨e, he⟩
    simp only [Finset.mem_union, Finset.mem_univ, iff_true]
    induction e using Sym2.inductionOn with
    | hf u v =>
      by_cases hblk : blk2 β (f u) i₀ = blk2 β (f v) i₀
      · exact Or.inr (mem_intraEdges.mpr ⟨u, v, he, rfl, hblk⟩)
      · exact Or.inl (mem_crossEdges.mpr ⟨u, v, he, rfl, hblk⟩)
  have hsum_eq4 : (Ecross.image C).card + (Eintra.image C).card = 4 := by
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.image_union, hE_union, hcard4]
  have hintra_closed : ∀ e ∈ Eintra,
      Finset.univ.filter (fun e' ↦ C e' = C e) ⊆ Eintra := by
    intro e he e' he'
    have hcol : C e' = C e := (Finset.mem_filter.mp he').2
    have hm : e' ∈ Ecross ∪ Eintra := hE_union.symm ▸ Finset.mem_univ e'
    rcases Finset.mem_union.mp hm with hcr | hin
    · exfalso
      exact Finset.disjoint_left.mp hdisj
        (Finset.mem_image_of_mem C hcr) (hcol ▸ Finset.mem_image_of_mem C he)
    · exact hin
  have hcross_choose : B.card.choose 2 ≤ (Ecross.image C).card :=
    choose_two_le_card_cross_colors hf hprev
  have hB_lt4 : B.card < 4 := by
    by_contra hge4
    push Not at hge4
    have h6 : 6 ≤ B.card.choose 2 := by
      calc
        6 = (4 : ℕ).choose 2 := by decide
        _ ≤ B.card.choose 2 := Nat.choose_le_choose 2 hge4
    omega
  have hB_ne3 : B.card ≠ 3 := by
    intro hB3
    have h3_cross : 3 ≤ (Ecross.image C).card := by
      rw [hB3] at hcross_choose
      exact hcross_choose
    have hcard_lt : B.card < (Finset.univ : Finset (Fin 5)).card := by
      rw [hB3, Finset.card_univ, Fintype.card_fin]
      decide
    obtain ⟨u₀, _, v₀, _, huv₀, hblk₀⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard_lt
      (fun x _ ↦ mem_fiberBlocks.mpr ⟨x, rfl⟩)
    let e₀ : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(u₀, v₀), huv₀⟩
    have he₀_in : e₀ ∈ Eintra :=
      mem_intraEdges.mpr ⟨u₀, v₀, huv₀, rfl, hblk₀⟩
    have h1_intra : 1 ≤ (Eintra.image C).card :=
      Finset.card_pos.mpr ⟨C e₀, Finset.mem_image_of_mem C he₀_in⟩
    have hintra_eq1 : (Eintra.image C).card = 1 := by omega
    have hcross_eq3 : (Ecross.image C).card = 3 := by omega
    obtain ⟨z₁, z₂, z₃, hz12, hz13, hz23, hB_eq3⟩ := Finset.card_eq_three.mp hB3
    let F₁ := (Finset.univ : Finset (Fin 5)).filter (fun u ↦ blk2 β (f u) i₀ = z₁)
    let F₂ := (Finset.univ : Finset (Fin 5)).filter (fun u ↦ blk2 β (f u) i₀ = z₂)
    let F₃ := (Finset.univ : Finset (Fin 5)).filter (fun u ↦ blk2 β (f u) i₀ = z₃)
    have hall_intra_eq : ∀ e ∈ Eintra, C e = C e₀ := by
      obtain ⟨κ₀, hκ₀⟩ := Finset.card_eq_one.mp hintra_eq1
      have he₀_κ : C e₀ = κ₀ := Finset.mem_singleton.mp (hκ₀ ▸ Finset.mem_image_of_mem C he₀_in)
      intro e he
      have he_κ : C e = κ₀ := Finset.mem_singleton.mp (hκ₀ ▸ Finset.mem_image_of_mem C he)
      exact he_κ.trans he₀_κ.symm
    have hF_le2 : ∀ z : Fin (β ^ 2) → Bool,
        ((Finset.univ : Finset (Fin 5)).filter (fun u ↦ blk2 β (f u) i₀ = z)).card ≤ 2 := by
      intro z
      by_contra hgt2
      push Not at hgt2
      obtain ⟨G, hG_sub, hG3⟩ := Finset.exists_subset_card_eq hgt2
      obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := Finset.card_eq_three.mp hG3
      have ha : blk2 β (f a) i₀ = z := (Finset.mem_filter.mp (hG_sub (by simp))).2
      have hb : blk2 β (f b) i₀ = z := (Finset.mem_filter.mp (hG_sub (by simp))).2
      have hc : blk2 β (f c) i₀ = z := (Finset.mem_filter.mp (hG_sub (by simp))).2
      let eab : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(a, b), hab⟩
      let ebc : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(b, c), hbc⟩
      let eca : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(c, a), hac.symm⟩
      have c1 := hall_intra_eq eab
        (mem_intraEdges.mpr ⟨a, b, hab, rfl, ha.trans hb.symm⟩)
      have c2 := hall_intra_eq ebc
        (mem_intraEdges.mpr ⟨b, c, hbc, rfl, hb.trans hc.symm⟩)
      have c3 := hall_intra_eq eca
        (mem_intraEdges.mpr ⟨c, a, hac.symm, rfl, hc.trans ha.symm⟩)
      exact no_monochromatic_triangle β (hf.ne hab) (hf.ne hbc) (hf.ne hac.symm)
        ⟨by simpa [C, eab, ebc] using c1.trans c2.symm,
         by simpa [C, ebc, eca] using c2.trans c3.symm⟩
    have hF1_le2 : F₁.card ≤ 2 := hF_le2 z₁
    have hF2_le2 : F₂.card ≤ 2 := hF_le2 z₂
    have hF3_le2 : F₃.card ≤ 2 := hF_le2 z₃
    have hF1_pos : 1 ≤ F₁.card := by
      have hz : z₁ ∈ B := hB_eq3 ▸ by simp
      obtain ⟨u, hu⟩ := mem_fiberBlocks.mp hz
      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
    have hF2_pos : 1 ≤ F₂.card := by
      have hz : z₂ ∈ B := hB_eq3 ▸ by simp
      obtain ⟨u, hu⟩ := mem_fiberBlocks.mp hz
      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
    have hF3_pos : 1 ≤ F₃.card := by
      have hz : z₃ ∈ B := hB_eq3 ▸ by simp
      obtain ⟨u, hu⟩ := mem_fiberBlocks.mp hz
      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩⟩
    have hF_sum5 : F₁.card + F₂.card + F₃.card = 5 := by
      have hd12 : Disjoint F₁ F₂ := Finset.disjoint_left.mpr fun u h1 h2 ↦
        hz12 ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      have hd13 : Disjoint F₁ F₃ := Finset.disjoint_left.mpr fun u h1 h3 ↦
        hz13 ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h3).2)
      have hd23 : Disjoint F₂ F₃ := Finset.disjoint_left.mpr fun u h2 h3 ↦
        hz23 ((Finset.mem_filter.mp h2).2.symm.trans (Finset.mem_filter.mp h3).2)
      have hun : F₁ ∪ F₂ ∪ F₃ = Finset.univ := by
        ext u
        simp only [Finset.mem_union, Finset.mem_univ, iff_true]
        have hm : blk2 β (f u) i₀ ∈ B := mem_fiberBlocks.mpr ⟨u, rfl⟩
        rw [hB_eq3] at hm
        simp only [Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with h1 | h2 | h3
        · exact Or.inl (Or.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h1⟩))
        · exact Or.inl (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h2⟩))
        · exact Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ u, h3⟩)
      rw [← Finset.card_union_of_disjoint hd12,
        ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hd13, hd23⟩),
        hun, Finset.card_univ, Fintype.card_fin]
    have h221_refute : ∀ (G₁ G₂ G₃ : Finset (Fin 5)) (a₁ a₂ a₃ : Fin (β ^ 2) → Bool),
        a₁ ≠ a₂ → a₂ ≠ a₃ → a₁ ≠ a₃ →
        (∀ u ∈ G₁, blk2 β (f u) i₀ = a₁) →
        (∀ u ∈ G₂, blk2 β (f u) i₀ = a₂) →
        (∀ u ∈ G₃, blk2 β (f u) i₀ = a₃) →
        G₁.card = 2 → G₂.card = 2 → G₃.Nonempty → False := by
      intro G₁ G₂ G₃ a₁ a₂ a₃ ha12 ha23 ha13 hG₁ hG₂ hG₃ hG₁2 hG₂2 ⟨q, hq⟩
      obtain ⟨u₁, u₂, hu_ne, rfl⟩ := Finset.card_eq_two.mp hG₁2
      obtain ⟨w₁, w₂, hw_ne, rfl⟩ := Finset.card_eq_two.mp hG₂2
      have hu₁a : blk2 β (f u₁) i₀ = a₁ := hG₁ u₁ (by simp)
      have hu₂a : blk2 β (f u₂) i₀ = a₁ := hG₁ u₂ (by simp)
      have hw₁a : blk2 β (f w₁) i₀ = a₂ := hG₂ w₁ (by simp)
      have hw₂a : blk2 β (f w₂) i₀ = a₂ := hG₂ w₂ (by simp)
      have hqa : blk2 β (f q) i₀ = a₃ := hG₃ q hq
      let eu : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(u₁, u₂), hu_ne⟩
      let ew : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(w₁, w₂), hw_ne⟩
      have heu_in : eu ∈ Eintra :=
        mem_intraEdges.mpr ⟨u₁, u₂, hu_ne, rfl, hu₁a.trans hu₂a.symm⟩
      have hew_in : ew ∈ Eintra :=
        mem_intraEdges.mpr ⟨w₁, w₂, hw_ne, rfl, hw₁a.trans hw₂a.symm⟩
      have heu_ew : C eu = C ew :=
        (hall_intra_eq eu heu_in).trans (hall_intra_eq ew hew_in).symm
      have hu₁w₁_blk : blk2 β (f u₁) i₀ ≠ blk2 β (f w₁) i₀ := hu₁a.symm ▸ hw₁a.symm ▸ ha12
      have hu₁w₂_blk : blk2 β (f u₁) i₀ ≠ blk2 β (f w₂) i₀ := hu₁a.symm ▸ hw₂a.symm ▸ ha12
      have hu₁q_blk : blk2 β (f u₁) i₀ ≠ blk2 β (f q) i₀ := hu₁a.symm ▸ hqa.symm ▸ ha13
      have hw₁q_blk : blk2 β (f w₁) i₀ ≠ blk2 β (f q) i₀ := hw₁a.symm ▸ hqa.symm ▸ ha23
      have hu₁w₁ : u₁ ≠ w₁ := fun h ↦ hu₁w₁_blk (h ▸ rfl)
      have hu₁w₂ : u₁ ≠ w₂ := fun h ↦ hu₁w₂_blk (h ▸ rfl)
      have hu₁q : u₁ ≠ q := fun h ↦ hu₁q_blk (h ▸ rfl)
      have hw₁q : w₁ ≠ q := fun h ↦ hw₁q_blk (h ▸ rfl)
      let ec1 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(u₁, w₁), hu₁w₁⟩
      let ec2 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(u₁, w₂), hu₁w₂⟩
      let ec3 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(u₁, q), hu₁q⟩
      let ec4 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(w₁, q), hw₁q⟩
      have hc12_ne : C ec1 ≠ C ec2 := fun h ↦
        forbid_k5_pattern1 β (hf.ne hw_ne)
          ⟨by simpa [C, eu, ew] using heu_ew, by simpa [C, ec1, ec2] using h⟩
      have he_pair : ∀ (x y : Fin 5) (hx : blk2 β (f x) i₀ ≠ blk2 β (f y) i₀),
          eta β 2 (f x) (f y) = some (i₀, s(blk2 β (f x) i₀, blk2 β (f y) i₀)) :=
        fun x y hx ↦ eta2_eq_some_iff.mpr ⟨fun j hj ↦ hprev j hj x y, hx, rfl⟩
      have hpair_ne_col : ∀ (x₁ y₁ x₂ y₂ : Fin 5) (h₁ : x₁ ≠ y₁) (h₂ : x₂ ≠ y₂),
          blk2 β (f x₁) i₀ ≠ blk2 β (f y₁) i₀ →
          blk2 β (f x₂) i₀ ≠ blk2 β (f y₂) i₀ →
          (s(blk2 β (f x₁) i₀, blk2 β (f y₁) i₀) : Sym2 _) ≠
            s(blk2 β (f x₂) i₀, blk2 β (f y₂) i₀) →
          C ⟨s(x₁, y₁), h₁⟩ ≠ C ⟨s(x₂, y₂), h₂⟩ := by
        intro x₁ y₁ x₂ y₂ h₁ h₂ hb₁ hb₂ hp_ne hc_eq
        dsimp only [C] at hc_eq
        rw [inducedPsiLabeling_mk_ne β f hf h₁, inducedPsiLabeling_mk_ne β f hf h₂] at hc_eq
        have heq := (he_pair x₁ y₁ hb₁).symm.trans
          ((psiVal_eq_eta2 hc_eq).trans (he_pair x₂ y₂ hb₂))
        exact hp_ne (Prod.mk.inj (Option.some.inj heq)).2
      have hsym_ne13 : (s(a₁, a₂) : Sym2 _) ≠ s(a₁, a₃) := by
        rw [ne_eq, Sym2.eq_iff]
        simp [ha23, ha13]
      have hsym_ne14 : (s(a₁, a₂) : Sym2 _) ≠ s(a₂, a₃) := by
        rw [ne_eq, Sym2.eq_iff]
        simp [ha12, ha23, ha13]
      have hsym_ne34 : (s(a₁, a₃) : Sym2 _) ≠ s(a₂, a₃) := by
        rw [ne_eq, Sym2.eq_iff]
        simp [ha12, ha13]
      have hc13_ne : C ec1 ≠ C ec3 := hpair_ne_col u₁ w₁ u₁ q hu₁w₁ hu₁q hu₁w₁_blk hu₁q_blk
        (by rwa [hu₁a, hw₁a, hqa])
      have hc14_ne : C ec1 ≠ C ec4 := hpair_ne_col u₁ w₁ w₁ q hu₁w₁ hw₁q hu₁w₁_blk hw₁q_blk
        (by rwa [hu₁a, hw₁a, hqa])
      have hc23_ne : C ec2 ≠ C ec3 := hpair_ne_col u₁ w₂ u₁ q hu₁w₂ hu₁q hu₁w₂_blk hu₁q_blk
        (by rwa [hu₁a, hw₂a, hqa])
      have hc24_ne : C ec2 ≠ C ec4 := hpair_ne_col u₁ w₂ w₁ q hu₁w₂ hw₁q hu₁w₂_blk hw₁q_blk
        (by rwa [hu₁a, hw₂a, hw₁a, hqa])
      have hc34_ne : C ec3 ≠ C ec4 := hpair_ne_col u₁ q w₁ q hu₁q hw₁q hu₁q_blk hw₁q_blk
        (by rwa [hu₁a, hw₁a, hqa])
      have hsub4 : ({C ec1, C ec2, C ec3, C ec4} : Finset _) ⊆ Ecross.image C := by
        intro κ hκ
        simp only [Finset.mem_insert, Finset.mem_singleton] at hκ
        rcases hκ with rfl | rfl | rfl | rfl
        · exact Finset.mem_image_of_mem C
            (mem_crossEdges.mpr ⟨u₁, w₁, hu₁w₁, rfl, hu₁w₁_blk⟩)
        · exact Finset.mem_image_of_mem C
            (mem_crossEdges.mpr ⟨u₁, w₂, hu₁w₂, rfl, hu₁w₂_blk⟩)
        · exact Finset.mem_image_of_mem C
            (mem_crossEdges.mpr ⟨u₁, q, hu₁q, rfl, hu₁q_blk⟩)
        · exact Finset.mem_image_of_mem C
            (mem_crossEdges.mpr ⟨w₁, q, hw₁q, rfl, hw₁q_blk⟩)
      have hcard_4 : ({C ec1, C ec2, C ec3, C ec4} : Finset _).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hc12_ne, hc13_ne, hc14_ne]),
          Finset.card_insert_of_notMem (by simp [hc23_ne, hc24_ne]),
          Finset.card_pair hc34_ne]
      have hle := Finset.card_le_card hsub4
      rw [hcard_4, hcross_eq3] at hle
      omega
    by_cases hF1_1 : F₁.card = 1
    · exact h221_refute F₂ F₃ F₁ z₂ z₃ z₁ hz23 hz13.symm hz12.symm
        (fun u hu ↦ (Finset.mem_filter.mp hu).2)
        (fun u hu ↦ (Finset.mem_filter.mp hu).2)
        (fun u hu ↦ (Finset.mem_filter.mp hu).2)
        (by omega) (by omega) (Finset.card_pos.mp hF1_pos)
    · by_cases hF2_1 : F₂.card = 1
      · exact h221_refute F₁ F₃ F₂ z₁ z₃ z₂ hz13 hz23.symm hz12
          (fun u hu ↦ (Finset.mem_filter.mp hu).2)
          (fun u hu ↦ (Finset.mem_filter.mp hu).2)
          (fun u hu ↦ (Finset.mem_filter.mp hu).2)
          (by omega) (by omega) (Finset.card_pos.mp hF2_pos)
      · exact h221_refute F₁ F₂ F₃ z₁ z₂ z₃ hz12 hz23 hz13
          (fun u hu ↦ (Finset.mem_filter.mp hu).2)
          (fun u hu ↦ (Finset.mem_filter.mp hu).2)
          (fun u hu ↦ (Finset.mem_filter.mp hu).2)
          (by omega) (by omega) (Finset.card_pos.mp hF3_pos)
  have hB2 : B.card = 2 := by omega
  obtain ⟨z₁, z₂, hz_ne, hB_eq⟩ := Finset.card_eq_two.mp hB2
  let F₁ := (Finset.univ : Finset (Fin 5)).filter (fun u ↦ blk2 β (f u) i₀ = z₁)
  let F₂ := (Finset.univ : Finset (Fin 5)).filter (fun u ↦ blk2 β (f u) i₀ = z₂)
  obtain ⟨hF₁_pos, hF₂_pos, hF_disj, hF_union, hF_sum⟩ :=
    two_fiber_card_props f i₀ F₁ F₂ rfl rfl hz_ne hB_eq
  have h1_cross : 1 ≤ (Ecross.image C).card := by
    rw [hB2] at hcross_choose
    exact hcross_choose
  have hk4_refute : ∀ G : Finset (Fin 5),
      (∀ u ∈ G, ∀ v ∈ G, blk2 β (f u) i₀ = blk2 β (f v) i₀) →
      G.card = 4 → False := by
    intro G hG_blk hG4
    let eqG : Fin 4 ≃ G := (Fintype.equivFinOfCardEq (by simp [hG4])).symm
    let g : Fin 4 → (Fin (β ^ 3) → Bool) := fun r ↦ f (eqG r).1
    have hg : Function.Injective g := hf.comp (Subtype.val_injective.comp eqG.injective)
    set Cg := inducedPsiLabeling β g hg
    let embV : Fin 4 ↪ Fin 5 :=
      ⟨fun r ↦ (eqG r).1, Subtype.val_injective.comp eqG.injective⟩
    let embE : (⊤ : SimpleGraph (Fin 4)).edgeSet ↪ (⊤ : SimpleGraph (Fin 5)).edgeSet :=
      { toFun := fun e ↦ (SimpleGraph.Embedding.completeGraph embV).toHom.mapEdgeSet e
        inj' := by
          rintro ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h
          have hv : ((SimpleGraph.Embedding.completeGraph embV).toHom.mapEdgeSet ⟨e₁, he₁⟩).1 = _ :=
            congrArg Subtype.val h
          induction e₁ using Sym2.inductionOn with
          | hf a₁ b₁ =>
            induction e₂ using Sym2.inductionOn with
            | hf a₂ b₂ =>
              change s(embV a₁, embV b₁) = s(embV a₂, embV b₂) at hv
              rw [Sym2.eq_iff] at hv
              apply Subtype.ext
              rcases hv with ⟨h1, h2⟩ | ⟨h1, h2⟩
              · simp [embV.injective h1, embV.injective h2]
              · simp [embV.injective h1, embV.injective h2, Sym2.eq_swap] }
    have hCg_eq : ∀ e : (⊤ : SimpleGraph (Fin 4)).edgeSet, C (embE e) = Cg e := by
      rintro ⟨e, he⟩
      induction e using Sym2.inductionOn with
      | hf r₁ r₂ =>
        have hne : (eqG r₁).1 ≠ (eqG r₂).1 := embV.injective.ne he
        have h1 : embE ⟨s(r₁, r₂), he⟩ = ⟨s((eqG r₁).1, (eqG r₂).1), hne⟩ := Subtype.ext rfl
        dsimp only [C, Cg]
        rw [h1, inducedPsiLabeling_mk_ne β f hf hne, inducedPsiLabeling_mk β g hg he]
    have hmap_eq_eintra :
        (Finset.univ : Finset (⊤ : SimpleGraph (Fin 4)).edgeSet).map embE = Eintra := by
      have hsub : (Finset.univ : Finset (⊤ : SimpleGraph (Fin 4)).edgeSet).map embE ⊆ Eintra := by
        intro e5 he5
        obtain ⟨⟨e4, he4⟩, _, rfl⟩ := Finset.mem_map.mp he5
        induction e4 using Sym2.inductionOn with
        | hf r₁ r₂ =>
          have hne : (eqG r₁).1 ≠ (eqG r₂).1 := embV.injective.ne he4
          exact mem_intraEdges.mpr ⟨(eqG r₁).1, (eqG r₂).1, hne,
            Subtype.ext rfl, hG_blk _ (eqG r₁).2 _ (eqG r₂).2⟩
      have heintra_sub :
          Eintra ⊆ (Finset.univ : Finset (⊤ : SimpleGraph (Fin 4)).edgeSet).map embE := by
        intro e5 he5
        obtain ⟨u, v, huv, rfl, hblk_uv⟩ := mem_intraEdges.mp he5
        have huv_in_G : u ∈ G ∧ v ∈ G := by
          by_contra hnot
          have hcomp_card : ((Finset.univ : Finset (Fin 5)) \ G).card = 1 := by
            rw [Finset.card_sdiff_of_subset (Finset.subset_univ G),
              Finset.card_univ, Fintype.card_fin, hG4]
          obtain ⟨q, hq_eq⟩ := Finset.card_eq_one.mp hcomp_card
          have hG_ne_q : ∀ x ∈ G, blk2 β (f x) i₀ ≠ blk2 β (f q) i₀ := by
            intro x hx hxq
            have hall_eq : ∀ y : Fin 5, blk2 β (f y) i₀ = blk2 β (f q) i₀ := by
              intro y
              by_cases hyG : y ∈ G
              · exact (hG_blk y hyG x hx).trans hxq
              · have hyq : y ∈ ({q} : Finset (Fin 5)) :=
                  hq_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ y, hyG⟩
                rw [Finset.mem_singleton.mp hyq]
            have hB_sub : B ⊆ {blk2 β (f q) i₀} := by
              intro b hb
              obtain ⟨y, rfl⟩ := mem_fiberBlocks.mp hb
              exact Finset.mem_singleton.mpr (hall_eq y)
            have hle1 : B.card ≤ 1 := (Finset.card_le_card hB_sub).trans (by simp)
            omega
          by_cases huG : u ∈ G
          · have hvG : v ∉ G := fun hv ↦ hnot ⟨huG, hv⟩
            have hvq : v = q := Finset.mem_singleton.mp
              (hq_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvG⟩)
            exact hG_ne_q u huG (hvq ▸ hblk_uv)
          · have huq : u = q := Finset.mem_singleton.mp
              (hq_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ u, huG⟩)
            by_cases hvG : v ∈ G
            · exact hG_ne_q v hvG (huq ▸ hblk_uv.symm)
            · have hvq : v = q := Finset.mem_singleton.mp
                (hq_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ v, hvG⟩)
              exact huv (huq.trans hvq.symm)
        let r₁ : Fin 4 := eqG.symm ⟨u, huv_in_G.1⟩
        let r₂ : Fin 4 := eqG.symm ⟨v, huv_in_G.2⟩
        have hr_ne : r₁ ≠ r₂ := fun h ↦
          huv (congrArg Subtype.val (eqG.symm.injective h))
        refine Finset.mem_map.mpr ⟨⟨s(r₁, r₂), hr_ne⟩, Finset.mem_univ _, ?_⟩
        apply Subtype.ext
        change s((eqG r₁).1, (eqG r₂).1) = s(u, v)
        simp [r₁, r₂]
      exact Finset.Subset.antisymm hsub heintra_sub
    have himg_eq : Finset.univ.image Cg = Eintra.image C := by
      rw [← hmap_eq_eintra, Finset.map_eq_image, Finset.image_image]
      ext κ
      simp [Function.comp, hCg_eq]
    have h3_ge : 3 ≤ (Finset.univ.image Cg).card := three_le_card_colors_k4 β g hg
    have hCg_card3 : (Finset.univ.image Cg).card = 3 := by
      rw [← himg_eq] at hsum_eq4
      omega
    have hCg_ge2 : ∀ κ ∈ Finset.univ.image Cg,
        2 ≤ (Finset.univ.filter (fun e ↦ Cg e = κ)).card := by
      intro κ hκ
      obtain ⟨e4, _, rfl⟩ := Finset.mem_image.mp hκ
      have he5_in : embE e4 ∈ Eintra :=
        hmap_eq_eintra ▸ Finset.mem_map_of_mem embE (Finset.mem_univ e4)
      have hfib_sub : Finset.univ.filter (fun e' ↦ C e' = C (embE e4)) ⊆
          (Finset.univ.filter (fun e4' ↦ Cg e4' = Cg e4)).map embE := by
        intro e5 he5
        have he5_intra : e5 ∈ Eintra := hintra_closed (embE e4) he5_in he5
        rw [← hmap_eq_eintra] at he5_intra
        obtain ⟨e4', _, rfl⟩ := Finset.mem_map.mp he5_intra
        refine Finset.mem_map.mpr ⟨e4', Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, rfl⟩
        have hc := (Finset.mem_filter.mp he5).2
        rwa [hCg_eq e4', hCg_eq e4] at hc
      calc
        2 ≤ (Finset.univ.filter (fun e' ↦ C e' = C (embE e4))).card := hge2_edge (embE e4)
        _ ≤ ((Finset.univ.filter (fun e4' ↦ Cg e4' = Cg e4)).map embE).card :=
          Finset.card_le_card hfib_sub
        _ = (Finset.univ.filter (fun e4' ↦ Cg e4' = Cg e4)).card := Finset.card_map embE
    have hsum6 : ∑ κ ∈ Finset.univ.image Cg,
        (Finset.univ.filter (fun e ↦ Cg e = κ)).card = 6 := by
      rw [← Finset.card_eq_sum_card_image Cg Finset.univ, Finset.card_univ,
        ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
      decide
    apply no_k4_colorType_222 β g hg
    intro e
    have he_img : Cg e ∈ Finset.univ.image Cg := Finset.mem_image_of_mem Cg (Finset.mem_univ e)
    by_contra hne2
    change ¬ (Finset.univ.filter (fun e' ↦ Cg e' = Cg e)).card = 2 at hne2
    have hgt2 : 3 ≤ (Finset.univ.filter (fun e' ↦ Cg e' = Cg e)).card := by
      have hge2 := hCg_ge2 (Cg e) he_img
      omega
    have hsum_gt : 6 < ∑ κ ∈ Finset.univ.image Cg,
        (Finset.univ.filter (fun e' ↦ Cg e' = κ)).card := by
      rw [← Finset.add_sum_erase _ _ he_img]
      have herase_card : ((Finset.univ.image Cg).erase (Cg e)).card = 2 := by
        rw [Finset.card_erase_of_mem he_img, hCg_card3]
      have herase_ge : 4 ≤ ∑ κ ∈ (Finset.univ.image Cg).erase (Cg e),
          (Finset.univ.filter (fun e' ↦ Cg e' = κ)).card := by
        calc
          4 = ∑ _κ ∈ (Finset.univ.image Cg).erase (Cg e), 2 := by
            rw [Finset.sum_const, herase_card]
            rfl
          _ ≤ ∑ κ ∈ (Finset.univ.image Cg).erase (Cg e),
              (Finset.univ.filter (fun e' ↦ Cg e' = κ)).card :=
            Finset.sum_le_sum fun κ hκ ↦ hCg_ge2 κ (Finset.mem_of_mem_erase hκ)
      omega
    omega
  have h32_refute : ∀ (G₃ G₂ : Finset (Fin 5)) (z₃ z₂' : Fin (β ^ 2) → Bool),
      z₃ ≠ z₂' →
      (∀ u ∈ G₃, blk2 β (f u) i₀ = z₃) →
      (∀ w ∈ G₂, blk2 β (f w) i₀ = z₂') →
      G₃.card = 3 → G₂.card = 2 → False := by
    intro G₃ G₂ z₃ z₂' hz_ne' hG₃_blk hG₂_blk hG₃3 hG₂2
    obtain ⟨u₁, u₂, u₃, hu12, hu13, hu23, rfl⟩ := Finset.card_eq_three.mp hG₃3
    obtain ⟨w₁, w₂, hw12, rfl⟩ := Finset.card_eq_two.mp hG₂2
    have hw₁_z : blk2 β (f w₁) i₀ = z₂' := hG₂_blk w₁ (by simp)
    have hw₂_z : blk2 β (f w₂) i₀ = z₂' := hG₂_blk w₂ (by simp)
    let eu12 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(u₁, u₂), hu12⟩
    let eu23 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(u₂, u₃), hu23⟩
    let eu31 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(u₃, u₁), hu13.symm⟩
    let ew12 : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(w₁, w₂), hw12⟩
    have hew12_in : ew12 ∈ Eintra :=
      mem_intraEdges.mpr ⟨w₁, w₂, hw12, rfl, hw₁_z.trans hw₂_z.symm⟩
    have heintra_sub4 : Eintra ⊆ {eu12, eu23, eu31, ew12} := by
      have huniv5 : ({u₁, u₂, u₃} : Finset (Fin 5)) ∪ {w₁, w₂} = Finset.univ := by
        refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
        have hd : Disjoint ({u₁, u₂, u₃} : Finset (Fin 5)) {w₁, w₂} :=
          Finset.disjoint_left.mpr fun x hx1 hx2 ↦
            hz_ne' ((hG₃_blk x hx1).symm.trans (hG₂_blk x hx2))
        rw [Finset.card_union_of_disjoint hd, Finset.card_univ, Fintype.card_fin]
        have hc3 : ({u₁, u₂, u₃} : Finset (Fin 5)).card = 3 := by
          rw [Finset.card_insert_of_notMem (by simp [hu12, hu13]), Finset.card_pair hu23]
        rw [hc3, Finset.card_pair hw12]
      intro e he
      obtain ⟨a, b, hab, rfl, hblk_ab⟩ := mem_intraEdges.mp he
      have ha : a ∈ ({u₁, u₂, u₃} : Finset (Fin 5)) ∪ {w₁, w₂} := huniv5.symm ▸ Finset.mem_univ a
      have hb : b ∈ ({u₁, u₂, u₃} : Finset (Fin 5)) ∪ {w₁, w₂} := huniv5.symm ▸ Finset.mem_univ b
      rcases Finset.mem_union.mp ha with ha3 | ha2
      · rcases Finset.mem_union.mp hb with hb3 | hb2
        · simp only [Finset.mem_insert, Finset.mem_singleton] at ha3 hb3 ⊢
          rcases ha3 with rfl | rfl | rfl
          · rcases hb3 with rfl | rfl | rfl
            · exact absurd rfl hab
            · exact Or.inl rfl
            · exact Or.inr (Or.inr (Or.inl (Subtype.ext Sym2.eq_swap)))
          · rcases hb3 with rfl | rfl | rfl
            · exact Or.inl (Subtype.ext Sym2.eq_swap)
            · exact absurd rfl hab
            · exact Or.inr (Or.inl rfl)
          · rcases hb3 with rfl | rfl | rfl
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inl (Subtype.ext Sym2.eq_swap))
            · exact absurd rfl hab
        · exfalso
          exact hz_ne' ((hG₃_blk a ha3).symm.trans (hblk_ab.trans (hG₂_blk b hb2)))
      · rcases Finset.mem_union.mp hb with hb3 | hb2
        · exfalso
          exact hz_ne' ((hG₃_blk b hb3).symm.trans (hblk_ab.symm.trans (hG₂_blk a ha2)))
        · simp only [Finset.mem_insert, Finset.mem_singleton] at ha2 hb2 ⊢
          rcases ha2 with rfl | rfl
          · rcases hb2 with rfl | rfl
            · exact absurd rfl hab
            · exact Or.inr (Or.inr (Or.inr rfl))
          · rcases hb2 with rfl | rfl
            · exact Or.inr (Or.inr (Or.inr (Subtype.ext Sym2.eq_swap)))
            · exact absurd rfl hab
    obtain ⟨et, het_mem, het_ne⟩ := Finset.exists_mem_ne
      (s := Finset.univ.filter (fun e' ↦ C e' = C ew12))
      (by
        have h := hge2_edge ew12
        omega) ew12
    have het_col : C et = C ew12 := (Finset.mem_filter.mp het_mem).2
    have het_in4 : et ∈ ({eu12, eu23, eu31, ew12} : Finset _) :=
      heintra_sub4 (hintra_closed ew12 hew12_in het_mem)
    have hk4_from_shared : ∀ (p q r : Fin 5) (hpq : p ≠ q),
        p ∈ ({u₁, u₂, u₃} : Finset (Fin 5)) →
        q ∈ ({u₁, u₂, u₃} : Finset (Fin 5)) →
        r ∈ ({u₁, u₂, u₃} : Finset (Fin 5)) →
        r ≠ p → r ≠ q →
        C ⟨s(p, q), hpq⟩ = C ew12 → False := by
      intro p q r hpq hp3 hq3 hr3 hrp hrq hpq_col
      have hpz : blk2 β (f p) i₀ = z₃ := hG₃_blk p hp3
      have hqz : blk2 β (f q) i₀ = z₃ := hG₃_blk q hq3
      have hrz : blk2 β (f r) i₀ = z₃ := hG₃_blk r hr3
      have hpw₁_blk : blk2 β (f p) i₀ ≠ blk2 β (f w₁) i₀ := hpz.symm ▸ hw₁_z.symm ▸ hz_ne'
      have hpw₂_blk : blk2 β (f p) i₀ ≠ blk2 β (f w₂) i₀ := hpz.symm ▸ hw₂_z.symm ▸ hz_ne'
      have hqw₁_blk : blk2 β (f q) i₀ ≠ blk2 β (f w₁) i₀ := hqz.symm ▸ hw₁_z.symm ▸ hz_ne'
      have hqw₂_blk : blk2 β (f q) i₀ ≠ blk2 β (f w₂) i₀ := hqz.symm ▸ hw₂_z.symm ▸ hz_ne'
      have hpw₁ : p ≠ w₁ := fun h ↦ hpw₁_blk (h ▸ rfl)
      have hpw₂ : p ≠ w₂ := fun h ↦ hpw₂_blk (h ▸ rfl)
      have hqw₁ : q ≠ w₁ := fun h ↦ hqw₁_blk (h ▸ rfl)
      have hqw₂ : q ≠ w₂ := fun h ↦ hqw₂_blk (h ▸ rfl)
      let epw₁ : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(p, w₁), hpw₁⟩
      let epw₂ : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(p, w₂), hpw₂⟩
      let eqw₁ : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(q, w₁), hqw₁⟩
      let eqw₂ : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(q, w₂), hqw₂⟩
      have hcp_ne : C epw₁ ≠ C epw₂ := fun h ↦
        forbid_k5_pattern1 β (hf.ne hw12)
          ⟨by simpa [C, ew12] using hpq_col, by simpa [C, epw₁, epw₂] using h⟩
      have hcq_ne : C eqw₁ ≠ C eqw₂ := fun h ↦
        forbid_k5_pattern1 β (hf.ne hw12)
          ⟨(psiVal_symm β (f q) (f p)).trans (by simpa [C, ew12] using hpq_col),
           by simpa [C, eqw₁, eqw₂] using h⟩
      have hepw₁_in : epw₁ ∈ Ecross :=
        mem_crossEdges.mpr ⟨p, w₁, hpw₁, rfl, hpw₁_blk⟩
      have hepw₂_in : epw₂ ∈ Ecross :=
        mem_crossEdges.mpr ⟨p, w₂, hpw₂, rfl, hpw₂_blk⟩
      have heqw₁_in : eqw₁ ∈ Ecross :=
        mem_crossEdges.mpr ⟨q, w₁, hqw₁, rfl, hqw₁_blk⟩
      have heqw₂_in : eqw₂ ∈ Ecross :=
        mem_crossEdges.mpr ⟨q, w₂, hqw₂, rfl, hqw₂_blk⟩
      let epr : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(p, r), hrp.symm⟩
      let eqr : (⊤ : SimpleGraph (Fin 5)).edgeSet := ⟨s(q, r), hrq.symm⟩
      have hepq_in : (⟨s(p, q), hpq⟩ : (⊤ : SimpleGraph (Fin 5)).edgeSet) ∈ Eintra :=
        mem_intraEdges.mpr ⟨p, q, hpq, rfl, hpz.trans hqz.symm⟩
      have hepr_in : epr ∈ Eintra :=
        mem_intraEdges.mpr ⟨p, r, hrp.symm, rfl, hpz.trans hrz.symm⟩
      have heqr_in : eqr ∈ Eintra :=
        mem_intraEdges.mpr ⟨q, r, hrq.symm, rfl, hqz.trans hrz.symm⟩
      have h2_intra : 2 ≤ (Eintra.image C).card := by
        by_cases hc1 : C ⟨s(p, q), hpq⟩ = C epr
        · have hc2 : C epr ≠ C eqr := fun h2 ↦
            no_monochromatic_triangle β (hf.ne hpq.symm) (hf.ne hrp.symm) (hf.ne hrq)
              ⟨(psiVal_symm β (f q) (f p)).trans (by simpa [C, epr] using hc1),
               Eq.trans (by simpa [C, epr, eqr] using h2 :
                 psiVal β (f p) (f r) = psiVal β (f q) (f r))
                 (psiVal_symm β (f q) (f r))⟩
          have hs : ({C epr, C eqr} : Finset _) ⊆ Eintra.image C := by
            intro κ hκ
            rcases Finset.mem_insert.mp hκ with rfl | hκ'
            · exact Finset.mem_image_of_mem C hepr_in
            · rw [Finset.mem_singleton.mp hκ']
              exact Finset.mem_image_of_mem C heqr_in
          exact (Finset.card_pair hc2).symm.le.trans (Finset.card_le_card hs)
        · have hs : ({C ⟨s(p, q), hpq⟩, C epr} : Finset _) ⊆ Eintra.image C := by
            intro κ hκ
            rcases Finset.mem_insert.mp hκ with rfl | hκ'
            · exact Finset.mem_image_of_mem C hepq_in
            · rw [Finset.mem_singleton.mp hκ']
              exact Finset.mem_image_of_mem C hepr_in
          exact (Finset.card_pair hc1).symm.le.trans (Finset.card_le_card hs)
      have hsub_cross2 : ({C epw₁, C epw₂} : Finset _) ⊆ Ecross.image C := by
        intro κ hκ
        rcases Finset.mem_insert.mp hκ with rfl | hκ'
        · exact Finset.mem_image_of_mem C hepw₁_in
        · rw [Finset.mem_singleton.mp hκ']
          exact Finset.mem_image_of_mem C hepw₂_in
      have hcross_ge2 : 2 ≤ (Ecross.image C).card :=
        (Finset.card_pair hcp_ne).symm.le.trans (Finset.card_le_card hsub_cross2)
      have hcross_eq2 : (Ecross.image C).card = 2 := by omega
      have hcross_pair_eq : ({C epw₁, C epw₂} : Finset _) = Ecross.image C :=
        Finset.eq_of_subset_of_card_le hsub_cross2 (by rw [Finset.card_pair hcp_ne, hcross_eq2])
      have hq1_in : C eqw₁ ∈ ({C epw₁, C epw₂} : Finset _) :=
        hcross_pair_eq.symm ▸ Finset.mem_image_of_mem C heqw₁_in
      have hq2_in : C eqw₂ ∈ ({C epw₁, C epw₂} : Finset _) :=
        hcross_pair_eq.symm ▸ Finset.mem_image_of_mem C heqw₂_in
      have hew_ne_c1 : C ew12 ≠ C epw₁ := fun h ↦
        Finset.disjoint_left.mp hdisj
          (Finset.mem_image_of_mem C hepw₁_in) (h ▸ Finset.mem_image_of_mem C hew12_in)
      have hew_ne_c2 : C ew12 ≠ C epw₂ := fun h ↦
        Finset.disjoint_left.mp hdisj
          (Finset.mem_image_of_mem C hepw₂_in) (h ▸ Finset.mem_image_of_mem C hew12_in)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq1_in hq2_in
      rcases hq1_in with hq1_1 | hq1_2
      · exact forbid_k5_pattern1 β (hf.ne hpq)
          ⟨by simpa [C, ew12, psiVal_symm] using hpq_col.symm,
           by simpa [C, epw₁, eqw₁, psiVal_symm] using hq1_1.symm⟩
      · rcases hq2_in with hq2_1 | hq2_2
        · exact no_striped_k4 β (hf.ne hpq) (hf.ne hpw₁) (hf.ne hpw₂)
            ⟨by simpa [C, ew12] using hpq_col,
             by simpa [C, epw₁, eqw₂] using hq2_1.symm,
             by simpa [C, epw₂, eqw₁] using hq1_2.symm,
             by simpa [C, ew12, epw₁] using hpq_col.trans_ne hew_ne_c1,
             by simpa [C, ew12, epw₂] using hpq_col.trans_ne hew_ne_c2,
             by simpa [C, epw₁, epw₂] using hcp_ne⟩
        · exact absurd (hq1_2.trans hq2_2.symm) hcq_ne
    simp only [Finset.mem_insert, Finset.mem_singleton] at het_in4
    rcases het_in4 with rfl | rfl | rfl | rfl
    · exact hk4_from_shared u₁ u₂ u₃ hu12 (by simp) (by simp) (by simp) hu13.symm hu23.symm het_col
    · exact hk4_from_shared u₂ u₃ u₁ hu23 (by simp) (by simp) (by simp) hu12 hu13 het_col
    · exact hk4_from_shared u₃ u₁ u₂ hu13.symm (by simp) (by simp) (by simp) hu23 hu12.symm het_col
    · exact het_ne rfl
  by_cases hF1_4 : F₁.card = 4
  · exact hk4_refute F₁
      (fun u hu v hv ↦ (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm) hF1_4
  · by_cases hF2_4 : F₂.card = 4
    · exact hk4_refute F₂
        (fun u hu v hv ↦ (Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm) hF2_4
    · by_cases hF1_3 : F₁.card = 3
      · exact h32_refute F₁ F₂ z₁ z₂ hz_ne
          (fun u hu ↦ (Finset.mem_filter.mp hu).2)
          (fun w hw ↦ (Finset.mem_filter.mp hw).2) hF1_3 (by omega)
      · exact h32_refute F₂ F₁ z₂ z₁ hz_ne.symm
          (fun u hu ↦ (Finset.mem_filter.mp hu).2)
          (fun w hw ↦ (Finset.mem_filter.mp hw).2) (by omega) (by omega)

/-- **Reduction of parity-bad $K_5$ copies to color type `(2, 2, 2, 2, 2)`**: if every color
class on a copy of $K_5$ under $\psi_\beta$ has even cardinality, then every edge of that $K_5$
belongs to a color class of cardinality exactly `2`. -/
theorem colorType_22222_of_all_even_k5 (β : ℕ) (f : Fin 5 → (Fin (β ^ 3) → Bool))
    (hf : Function.Injective f)
    (heven : ∀ κ : PsiColor β,
      Even (Finset.univ.filter (fun e : (⊤ : SimpleGraph (Fin 5)).edgeSet ↦
        inducedPsiLabeling β f hf e = κ)).card) :
    ∀ e : (⊤ : SimpleGraph (Fin 5)).edgeSet,
      (Finset.univ.filter (fun e' : (⊤ : SimpleGraph (Fin 5)).edgeSet ↦
        inducedPsiLabeling β f hf e' = inducedPsiLabeling β f hf e)).card = 2 := by
  set C := inducedPsiLabeling β f hf
  set U := Finset.univ.image C
  have hge2 : ∀ κ ∈ U, 2 ≤ (Finset.univ.filter (fun e ↦ C e = κ)).card := by
    intro κ hκ
    obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp hκ
    have hpos : 0 < (Finset.univ.filter (fun e' ↦ C e' = C e)).card :=
      Finset.card_pos.mpr ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ e, rfl⟩⟩
    obtain ⟨m, hm⟩ := heven (C e)
    omega
  have hsum10 : ∑ κ ∈ U, (Finset.univ.filter (fun e ↦ C e = κ)).card = 10 := by
    rw [← Finset.card_eq_sum_card_image C Finset.univ, Finset.card_univ,
      ← edgeFinset_card, card_edgeFinset_top_eq_card_choose_two, Fintype.card_fin]
    decide
  have hU_le5 : U.card ≤ 5 := by
    have h2U : 2 * U.card ≤ ∑ κ ∈ U, (Finset.univ.filter (fun e ↦ C e = κ)).card := by
      calc
        2 * U.card = ∑ _κ ∈ U, 2 := by
          rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ κ ∈ U, (Finset.univ.filter (fun e ↦ C e = κ)).card :=
          Finset.sum_le_sum hge2
    omega
  have hU_gt4 : 4 < U.card := by
    by_contra hle4
    push Not at hle4
    obtain ⟨e, he1⟩ := four_color_k5_has_singleton_class β f hf hle4
    change (Finset.univ.filter (fun e' ↦ C e' = C e)).card = 1 at he1
    have h2 := hge2 (C e) (Finset.mem_image_of_mem C (Finset.mem_univ e))
    omega
  have hU_eq5 : U.card = 5 := by omega
  intro e
  have he_in : C e ∈ U := Finset.mem_image_of_mem C (Finset.mem_univ e)
  by_contra hne2
  have hgt2 : 3 ≤ (Finset.univ.filter (fun e' ↦ C e' = C e)).card := by
    have h2 := hge2 (C e) he_in
    omega
  have hsum_gt : 10 < ∑ κ ∈ U, (Finset.univ.filter (fun e' ↦ C e' = κ)).card := by
    rw [← Finset.add_sum_erase _ _ he_in]
    have herase_card : (U.erase (C e)).card = 4 := by
      rw [Finset.card_erase_of_mem he_in, hU_eq5]
    have herase_ge8 : 8 ≤ ∑ κ ∈ U.erase (C e),
        (Finset.univ.filter (fun e' ↦ C e' = κ)).card := by
      calc
        8 = ∑ _κ ∈ U.erase (C e), 2 := by
          rw [Finset.sum_const, herase_card]
          rfl
        _ ≤ ∑ κ ∈ U.erase (C e), (Finset.univ.filter (fun e' ↦ C e' = κ)).card :=
          Finset.sum_le_sum fun κ hκ ↦ hge2 κ (Finset.mem_of_mem_erase hκ)
    omega
  omega

end PaletteBounds

end Papers.arxiv_2306_14682
