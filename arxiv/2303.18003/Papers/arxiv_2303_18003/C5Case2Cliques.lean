module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiao Ju, Shenwei Huang, "Near Optimal
   Colourability on Hereditary Graph Families", arXiv:2303.18003,
   https://arxiv.org/abs/2303.18003, DOI: https://doi.org/10.1016/j.tcs.2024.114465. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_18003.C5Case2

import Mathlib.Data.ZMod.Basic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Case 2 Overlap-Clique Matching and Maximal Core
  (`arXiv:2303.18003`, `\label{clm:case2_3p+3}`–`\label{clm:case2_klcomplete}`)

Formalization under standard Lean axioms of Claims 17–20 and the conclusion of Case 2 of
Theorem 8 (`\label{clm:case2_3p+3}`–`\label{clm:case2_klcomplete}`,
`chromaticNumber_eq_cliqueNum_case2`)
from Yiao Ju and Shenwei Huang, *Near Optimal Colourability on Hereditary Graph Families*
(`arXiv:2303.18003v2`, `main.tex` lines 542–596).

## Main declarations

- `case2X0`, `clm_case2_3p_add_3`, `clm_case2_4p_add_2`, `clm_case2_1diff`, `clm_case2_klcomplete`
- `chromaticNumber_eq_cliqueNum_case2`

## Source correspondence

All references are to `main.tex` (`arXiv:2303.18003v2`):
- `\label{clm:case2_3p+3}` (lines 542–567): `clm_case2_3p_add_3`.
- `\label{clm:case2_4p+2}` (lines 569–574): `clm_case2_4p_add_2`.
- `\label{clm:case2_1diff}` (lines 578–585): `clm_case2_1diff`.
- `\label{clm:case2_klcomplete}` (lines 587–593): `clm_case2_klcomplete`.
- `\label{thm:c5}` Case 2 completion (lines 595–596): `chromaticNumber_eq_cliqueNum_case2`.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_18003

open SimpleGraph

/-! ### 3. Overlap-Clique Matching (`\label{clm:case2_3p+3}`, `\label{clm:case2_4p+2}`) -/

section OverlapCliques

variable {V : Type*} {G : SimpleGraph V}

private lemma exists_pivot_common_nbrs_ge [DecidableEq V] [DecidableRel G.Adj] {n : ℕ} (hn : 1 ≤ n)
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    {L₁ L₂ : Finset V}
    (hL₁ : G.IsClique (L₁ : Set V)) (hL₂ : G.IsClique (L₂ : Set V))
    (hcard_eq : L₁.card = L₂.card) (hcard_ge : 3 * n + 3 ≤ L₁.card) :
    ∃ s₁ ∈ L₁,
      (∀ t₁ ∈ L₁.erase s₁, ∀ t₂ ∈ L₁.erase s₁,
        n ≤ (L₂.filter fun w ↦ G.Adj t₁ w ∧ G.Adj t₂ w).card) ∧
      (∀ t₁ ∈ L₁.erase s₁,
        (L₂.filter fun w ↦ G.Adj t₁ w ∧ G.Adj s₁ w).card ≤ n - 1 →
        n + 2 ≤ (L₂.filter fun w ↦ ¬ G.Adj s₁ w).card) := by
  classical
  by_cases hall : ∀ r₁ ∈ L₁, ∀ r₂ ∈ L₁,
      n ≤ (L₂.filter fun w ↦ G.Adj r₁ w ∧ G.Adj r₂ w).card
  · obtain ⟨s₁, hs₁⟩ := Finset.card_pos.mp (by omega : 0 < L₁.card)
    exact ⟨s₁, hs₁,
      fun t₁ ht₁ t₂ ht₂ ↦ hall t₁ (Finset.mem_of_mem_erase ht₁) t₂ (Finset.mem_of_mem_erase ht₂),
      fun t₁ ht₁ hle ↦ by
        have hge := hall t₁ (Finset.mem_of_mem_erase ht₁) s₁ hs₁
        omega⟩
  · push Not at hall
    obtain ⟨a₁, ha₁, a₂, ha₂, hlt⟩ := hall
    let N₁ := L₂.filter fun w ↦ G.Adj a₁ w
    let N₂ := L₂.filter fun w ↦ G.Adj a₂ w
    have hinter : N₁ ∩ N₂ = L₂.filter fun w ↦ G.Adj a₁ w ∧ G.Adj a₂ w := by
      ext w
      simp only [N₁, N₂, Finset.mem_inter, Finset.mem_filter]
      tauto
    have hunion_sub : N₁ ∪ N₂ ⊆ L₂ := Finset.union_subset (Finset.filter_subset _ _)
      (Finset.filter_subset _ _)
    have hsum := Finset.card_union_add_card_inter N₁ N₂
    rw [hinter] at hsum
    have hunion_le : (N₁ ∪ N₂).card ≤ L₂.card := Finset.card_le_card hunion_sub
    have hmin_le : min N₁.card N₂.card ≤ (L₁.card + n - 1) / 2 := by omega
    have hex_r₁ : ∃ r₁ ∈ L₁, (L₂.filter fun w ↦ G.Adj r₁ w).card ≤ (L₁.card + n - 1) / 2 := by
      rcases le_total N₁.card N₂.card with h12 | h21
      · exact ⟨a₁, ha₁, (min_eq_left h12) ▸ hmin_le⟩
      · exact ⟨a₂, ha₂, (min_eq_right h21) ▸ hmin_le⟩
    obtain ⟨r₁, hr₁, hr₁_le⟩ := hex_r₁
    let M₂ := L₂.filter fun w ↦ ¬ G.Adj r₁ w
    have hM₂_card : n + 2 ≤ M₂.card := by
      have hcov : L₂ ⊆ (L₂.filter fun w ↦ G.Adj r₁ w) ∪ M₂ := fun w hw ↦ by
        by_cases h : G.Adj r₁ w <;> simp [M₂, hw, h]
      have hsum₂ := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      omega
    refine ⟨r₁, hr₁, fun t₁ ht₁ t₂ ht₂ ↦ ?_, fun _ _ _ ↦ hM₂_card⟩
    obtain ⟨ht₁_ne, ht₁L⟩ := Finset.mem_erase.mp ht₁
    obtain ⟨ht₂_ne, ht₂L⟩ := Finset.mem_erase.mp ht₂
    have hnon_le (t : V) (htL : t ∈ L₁) (ht_ne : t ≠ r₁) :
        (M₂.filter fun w ↦ ¬ G.Adj t w).card ≤ 1 := by
      refine Finset.card_le_one.mpr fun w₁ hw₁ w₂ hw₂ ↦ ?_
      by_contra hw₁₂
      obtain ⟨hw₁L₂, hw₁r₁⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hw₁).1
      obtain ⟨hw₂L₂, hw₂r₁⟩ := Finset.mem_filter.mp (Finset.mem_filter.mp hw₂).1
      have hw₁t : ¬ G.Adj t w₁ := (Finset.mem_filter.mp hw₁).2
      have hw₂t : ¬ G.Adj t w₂ := (Finset.mem_filter.mp hw₂).2
      exact h2k2 ⟨twoK2GraphEmbedding (hL₁ hr₁ htL ht_ne.symm) (hL₂ hw₁L₂ hw₂L₂ hw₁₂)
        hw₁r₁ hw₂r₁ hw₁t hw₂t⟩
    let common := M₂.filter fun w ↦ G.Adj t₁ w ∧ G.Adj t₂ w
    have hcov : M₂ ⊆ common ∪ (M₂.filter fun w ↦ ¬ G.Adj t₁ w) ∪
        (M₂.filter fun w ↦ ¬ G.Adj t₂ w) := fun w hw ↦ by
      by_cases h1 : G.Adj t₁ w <;> by_cases h2 : G.Adj t₂ w <;> simp [common, hw, h1, h2]
    have hsum₃ := (Finset.card_le_card hcov).trans
      ((Finset.card_union_le _ _).trans (add_le_add (Finset.card_union_le _ _) le_rfl))
    have h1 := hnon_le t₁ ht₁L ht₁_ne
    have h2 := hnon_le t₂ ht₂L ht₂_ne
    have hcommon_sub : common ⊆ L₂.filter fun w ↦ G.Adj t₁ w ∧ G.Adj t₂ w := fun w hw ↦ by
      obtain ⟨hwM, h12⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hwM).1, h12⟩
    exact (by omega : n ≤ common.card).trans (Finset.card_le_card hcommon_sub)

private lemma clm_case2_3p_add_3_one [DecidableRel G.Adj] [Finite V] {n : ℕ}
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n))
    {L₁ L₂ : Finset V} (hdisj : Disjoint L₁ L₂)
    (hL₁ : G.IsClique (L₁ : Set V)) (hL₂ : G.IsClique (L₂ : Set V))
    (hcard_eq : L₁.card = L₂.card)
    (homega : (G.induce (L₁ ∪ L₂ : Set V)).cliqueNum = L₁.card)
    (hcard_ge : 3 * n + 3 ≤ L₁.card) :
    ∀ u ∈ L₁, (L₂.filter fun w ↦ ¬ G.Adj u w).card = 1 := by
  classical
  have hge1 : ∀ u ∈ L₁, 1 ≤ (L₂.filter fun w ↦ ¬ G.Adj u w).card := by
    intro u hu
    by_contra! h0
    have hall_adj : ∀ w ∈ L₂, G.Adj u w := fun w hw ↦ by
      by_contra hna
      have hm : w ∈ L₂.filter fun w ↦ ¬ G.Adj u w := Finset.mem_filter.mpr ⟨hw, hna⟩
      have := Finset.card_pos.mpr ⟨w, hm⟩; omega
    have hu_not_L₂ : u ∉ L₂ := Finset.disjoint_left.mp hdisj hu
    have hcl : (G.induce (L₁ ∪ L₂ : Set V)).IsClique
        (((insert u L₂).attach.map ⟨fun x ↦ ⟨x.1, by
            rcases Finset.mem_insert.mp x.2 with h | hx
            exacts [Or.inl (h.symm ▸ hu), Or.inr hx]⟩,
          fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩ : Finset (L₁ ∪ L₂ : Set V)) :
          Set (L₁ ∪ L₂ : Set V)) := by
      rintro _ ha _ hb hab
      obtain ⟨xa, _, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨xb, _, rfl⟩ := Finset.mem_map.mp hb
      have hne : xa.1 ≠ xb.1 := fun h ↦ hab (Subtype.ext h)
      rcases Finset.mem_insert.mp xa.2 with hxa | hxa <;>
        rcases Finset.mem_insert.mp xb.2 with hxb | hxb
      · exact absurd (hxa.trans hxb.symm) hne
      · change G.Adj xa.1 xb.1; rw [hxa]; exact hall_adj xb.1 hxb
      · change G.Adj xa.1 xb.1; rw [hxb]; exact (hall_adj xa.1 hxa).symm
      · exact hL₂ hxa hxb hne
    have hle := hcl.card_le_cliqueNum
    simp only [Finset.card_map, Finset.card_attach, Finset.card_insert_of_notMem hu_not_L₂,
      homega, hcard_eq] at hle
    omega
  have step_pair : ∀ {u₁ u₃ u₄ : V}, u₁ ∈ L₁ → u₃ ∈ L₂ → u₄ ∈ L₂ → u₃ ≠ u₄ →
      ¬ G.Adj u₁ u₃ → ¬ G.Adj u₁ u₄ →
      ∃ u₂ ∈ L₁.erase u₁,
        (G.Adj u₂ u₃ ∧ ¬ G.Adj u₂ u₄) ∨ (G.Adj u₂ u₄ ∧ ¬ G.Adj u₂ u₃) := by
    intro u₁ u₃ u₄ hu₁ hu₃ hu₄ hu₃₄ hna₁₃ hna₁₄
    have hor : ∀ w ∈ L₁.erase u₁, G.Adj w u₃ ∨ G.Adj w u₄ := fun w hw ↦ by
      by_contra! hboth
      obtain ⟨hw_ne, hwL₁⟩ := Finset.mem_erase.mp hw
      exact h2k2 ⟨twoK2GraphEmbedding (hL₁ hu₁ hwL₁ hw_ne.symm) (hL₂ hu₃ hu₄ hu₃₄)
        hna₁₃ hna₁₄ hboth.1 hboth.2⟩
    by_contra! hnot_xor
    have hboth_all : ∀ w ∈ L₁.erase u₁, G.Adj w u₃ ∧ G.Adj w u₄ := fun w hw ↦ by
      rcases hor w hw with h3 | h4
      · exact ⟨h3, (hnot_xor w hw).1 h3⟩
      · exact ⟨(hnot_xor w hw).2 h4, h4⟩
    let S_big : Finset V := (L₁.erase u₁) ∪ {u₃, u₄}
    have hdisj_big : Disjoint (L₁.erase u₁) {u₃, u₄} := Finset.disjoint_left.mpr fun w hw h34 ↦ by
      have hwL₁ := Finset.mem_of_mem_erase hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at h34
      rcases h34 with rfl | rfl
      exacts [Finset.disjoint_left.mp hdisj hwL₁ hu₃, Finset.disjoint_left.mp hdisj hwL₁ hu₄]
    have hS_big_card : S_big.card = L₁.card + 1 := by
      rw [Finset.card_union_of_disjoint hdisj_big, Finset.card_erase_of_mem hu₁,
        Finset.card_pair hu₃₄]
      omega
    have hcl : (G.induce (L₁ ∪ L₂ : Set V)).IsClique
        ((S_big.attach.map ⟨fun x ↦ ⟨x.1, by
            rcases Finset.mem_union.mp x.2 with hx1 | hx2
            · exact Or.inl (Finset.mem_of_mem_erase hx1)
            · simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
              rcases hx2 with h | h <;> rw [h]
              exacts [Or.inr hu₃, Or.inr hu₄]⟩,
          fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩ : Finset (L₁ ∪ L₂ : Set V)) :
          Set (L₁ ∪ L₂ : Set V)) := by
      rintro _ ha _ hb hab
      obtain ⟨xa, _, rfl⟩ := Finset.mem_map.mp ha
      obtain ⟨xb, _, rfl⟩ := Finset.mem_map.mp hb
      have hne : xa.1 ≠ xb.1 := fun h ↦ hab (Subtype.ext h)
      rcases Finset.mem_union.mp xa.2 with hxa1 | hxa2 <;>
        rcases Finset.mem_union.mp xb.2 with hxb1 | hxb2
      · exact hL₁ (Finset.mem_of_mem_erase hxa1) (Finset.mem_of_mem_erase hxb1) hne
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxb2
        change G.Adj xa.1 xb.1
        rcases hxb2 with h | h <;> rw [h]
        exacts [(hboth_all xa.1 hxa1).1, (hboth_all xa.1 hxa1).2]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxa2
        change G.Adj xa.1 xb.1
        rcases hxa2 with h | h <;> rw [h]
        exacts [(hboth_all xb.1 hxb1).1.symm, (hboth_all xb.1 hxb1).2.symm]
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hxa2 hxb2
        change G.Adj xa.1 xb.1
        rcases hxa2 with ha | ha <;> rcases hxb2 with hb | hb
        · exact absurd (ha.trans hb.symm) hne
        · rw [ha, hb]; exact hL₂ hu₃ hu₄ hu₃₄
        · rw [ha, hb]; exact hL₂ hu₄ hu₃ hu₃₄.symm
        · exact absurd (ha.trans hb.symm) hne
    have hle := hcl.card_le_cliqueNum
    simp only [Finset.card_map, Finset.card_attach, hS_big_card, homega] at hle
    omega
  intro u₁ hu₁
  have h1 := hge1 u₁ hu₁
  suffices hle1 : (L₂.filter fun w ↦ ¬ G.Adj u₁ w).card ≤ 1 by omega
  by_contra! hge2
  by_cases hn0 : n = 0
  · subst hn0
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hge2
    obtain ⟨u₃, u₄, hu₃₄, hT_eq⟩ := Finset.card_eq_two.mp hT_card
    have hu₃F := hT_sub (hT_eq ▸ Finset.mem_insert_self u₃ {u₄})
    have hu₄F := hT_sub (hT_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₄))
    obtain ⟨u₂, hu₂, hxor⟩ := step_pair hu₁ (Finset.mem_filter.mp hu₃F).1
      (Finset.mem_filter.mp hu₄F).1 hu₃₄ (Finset.mem_filter.mp hu₃F).2
      (Finset.mem_filter.mp hu₄F).2
    have hK0 : G.IsNClique 0 (∅ : Finset V) := ⟨by simp, by simp⟩
    rcases hxor with ⟨h23, hna24⟩ | ⟨h24, hna23⟩
    · let p := inducedPathFourOfFour (hL₂ (Finset.mem_filter.mp hu₄F).1
          (Finset.mem_filter.mp hu₃F).1 hu₃₄.symm)
        h23.symm (hL₁ (Finset.mem_of_mem_erase hu₂) hu₁ (Finset.mem_erase.mp hu₂).1)
        (fun h ↦ hna24 h.symm) (fun h ↦ (Finset.mem_filter.mp hu₄F).2 h.symm)
        (fun h ↦ (Finset.mem_filter.mp hu₃F).2 h.symm)
      exact not_isNClique_complete_pathGraph_four hp4k p hK0 fun _ w hw ↦
        absurd hw (Finset.notMem_empty w)
    · let p := inducedPathFourOfFour (hL₂ (Finset.mem_filter.mp hu₃F).1
          (Finset.mem_filter.mp hu₄F).1 hu₃₄)
        h24.symm (hL₁ (Finset.mem_of_mem_erase hu₂) hu₁ (Finset.mem_erase.mp hu₂).1)
        (fun h ↦ hna23 h.symm) (fun h ↦ (Finset.mem_filter.mp hu₃F).2 h.symm)
        (fun h ↦ (Finset.mem_filter.mp hu₄F).2 h.symm)
      exact not_isNClique_complete_pathGraph_four hp4k p hK0 fun _ w hw ↦
        absurd hw (Finset.notMem_empty w)
  · have hn1 : 1 ≤ n := by omega
    obtain ⟨s₁, hs₁, hs₁_prop, hs₁_non⟩ :=
      exists_pivot_common_nbrs_ge hn1 h2k2 hL₁ hL₂ hcard_eq hcard_ge
    obtain ⟨s₂, hs₂, hs₂_prop, _⟩ :=
      exists_pivot_common_nbrs_ge hn1 h2k2 hL₂ hL₁ hcard_eq.symm (hcard_eq ▸ hcard_ge)
    have hs₁_big : n + 2 ≤ (L₂.filter fun w ↦ ¬ G.Adj s₁ w).card := by
      obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hge2
      obtain ⟨u₃, u₄, hu₃₄, hT_eq⟩ := Finset.card_eq_two.mp hT_card
      have hu₃F := hT_sub (hT_eq ▸ Finset.mem_insert_self u₃ {u₄})
      have hu₄F := hT_sub (hT_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₄))
      obtain ⟨u₂, hu₂, hxor⟩ := step_pair hu₁ (Finset.mem_filter.mp hu₃F).1
        (Finset.mem_filter.mp hu₄F).1 hu₃₄ (Finset.mem_filter.mp hu₃F).2
        (Finset.mem_filter.mp hu₄F).2
      have hcomm_le : (L₂.filter fun w ↦ G.Adj u₁ w ∧ G.Adj u₂ w).card ≤ n - 1 := by
        by_contra! hcomm_ge
        have hcomm_ge' : n ≤ (L₂.filter fun w ↦ G.Adj u₁ w ∧ G.Adj u₂ w).card := by omega
        obtain ⟨K, hK_sub, hK_card⟩ := Finset.exists_subset_card_eq hcomm_ge'
        have hK_cl : G.IsNClique n K :=
          ⟨fun x hx y hy hxy ↦
            hL₂ (Finset.mem_filter.mp (hK_sub hx)).1 (Finset.mem_filter.mp (hK_sub hy)).1 hxy,
          hK_card⟩
        rcases hxor with ⟨h23, hna24⟩ | ⟨h24, hna23⟩
        · let p := inducedPathFourOfFour (hL₂ (Finset.mem_filter.mp hu₄F).1
              (Finset.mem_filter.mp hu₃F).1 hu₃₄.symm)
            h23.symm (hL₁ (Finset.mem_of_mem_erase hu₂) hu₁ (Finset.mem_erase.mp hu₂).1)
            (fun h ↦ hna24 h.symm) (fun h ↦ (Finset.mem_filter.mp hu₄F).2 h.symm)
            (fun h ↦ (Finset.mem_filter.mp hu₃F).2 h.symm)
          refine not_isNClique_complete_pathGraph_four hp4k p hK_cl fun k w hwK ↦ ?_
          obtain ⟨hwL₂, h1w, h2w⟩ := Finset.mem_filter.mp (hK_sub hwK)
          fin_cases k
          exacts [hL₂ (Finset.mem_filter.mp hu₄F).1 hwL₂
              (fun h ↦ (Finset.mem_filter.mp hu₄F).2 (h ▸ h1w)),
            hL₂ (Finset.mem_filter.mp hu₃F).1 hwL₂
              (fun h ↦ (Finset.mem_filter.mp hu₃F).2 (h ▸ h1w)),
            h2w, h1w]
        · let p := inducedPathFourOfFour (hL₂ (Finset.mem_filter.mp hu₃F).1
              (Finset.mem_filter.mp hu₄F).1 hu₃₄)
            h24.symm (hL₁ (Finset.mem_of_mem_erase hu₂) hu₁ (Finset.mem_erase.mp hu₂).1)
            (fun h ↦ hna23 h.symm) (fun h ↦ (Finset.mem_filter.mp hu₃F).2 h.symm)
            (fun h ↦ (Finset.mem_filter.mp hu₄F).2 h.symm)
          refine not_isNClique_complete_pathGraph_four hp4k p hK_cl fun k w hwK ↦ ?_
          obtain ⟨hwL₂, h1w, h2w⟩ := Finset.mem_filter.mp (hK_sub hwK)
          fin_cases k
          exacts [hL₂ (Finset.mem_filter.mp hu₃F).1 hwL₂
              (fun h ↦ (Finset.mem_filter.mp hu₃F).2 (h ▸ h1w)),
            hL₂ (Finset.mem_filter.mp hu₄F).1 hwL₂
              (fun h ↦ (Finset.mem_filter.mp hu₄F).2 (h ▸ h1w)),
            h2w, h1w]
      by_cases hu₁_s₁ : u₁ = s₁
      · rw [hu₁_s₁] at hcomm_le
        have hcomm_symm : (L₂.filter fun w ↦ G.Adj u₂ w ∧ G.Adj s₁ w).card ≤ n - 1 := by
          convert hcomm_le using 2
          ext w; simp [and_comm]
        exact hs₁_non u₂ (hu₁_s₁ ▸ hu₂) hcomm_symm
      · have hu₂_s₁ : u₂ = s₁ := by
          by_contra hu₂_ne
          have := hs₁_prop u₁ (Finset.mem_erase.mpr ⟨hu₁_s₁, hu₁⟩) u₂
            (Finset.mem_erase.mpr ⟨hu₂_ne, Finset.mem_of_mem_erase hu₂⟩)
          omega
        subst hu₂_s₁
        exact hs₁_non u₁ (Finset.mem_erase.mpr ⟨hu₁_s₁, hu₁⟩) hcomm_le
    let M := L₂.filter fun w ↦ ¬ G.Adj s₁ w
    change n + 2 ≤ M.card at hs₁_big
    have hM_erase_ge2 : 2 ≤ (M.erase s₂).card := by
      have := Finset.card_erase_le (a := s₂) (s := M)
      by_cases hs₂M : s₂ ∈ M
      · rw [Finset.card_erase_of_mem hs₂M]; omega
      · rw [Finset.erase_eq_of_notMem hs₂M]; omega
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hM_erase_ge2
    obtain ⟨u₃, u₄, hu₃₄, hT_eq⟩ := Finset.card_eq_two.mp hT_card
    have hu₃_er : u₃ ∈ M.erase s₂ := hT_sub (hT_eq ▸ Finset.mem_insert_self u₃ {u₄})
    have hu₄_er : u₄ ∈ M.erase s₂ :=
      hT_sub (hT_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₄))
    obtain ⟨hu₃_ne_s₂, hu₃M⟩ := Finset.mem_erase.mp hu₃_er
    obtain ⟨hu₄_ne_s₂, hu₄M⟩ := Finset.mem_erase.mp hu₄_er
    obtain ⟨u₂, hu₂, hxor⟩ := step_pair hs₁ (Finset.mem_filter.mp hu₃M).1
      (Finset.mem_filter.mp hu₄M).1 hu₃₄ (Finset.mem_filter.mp hu₃M).2
      (Finset.mem_filter.mp hu₄M).2
    have hcomm₂ := hs₂_prop u₃ (Finset.mem_erase.mpr ⟨hu₃_ne_s₂, (Finset.mem_filter.mp hu₃M).1⟩)
      u₄ (Finset.mem_erase.mpr ⟨hu₄_ne_s₂, (Finset.mem_filter.mp hu₄M).1⟩)
    obtain ⟨K, hK_sub, hK_card⟩ := Finset.exists_subset_card_eq hcomm₂
    have hK_cl : G.IsNClique n K := ⟨fun x hx y hy hxy ↦
      hL₁ (Finset.mem_filter.mp (hK_sub hx)).1 (Finset.mem_filter.mp (hK_sub hy)).1 hxy, hK_card⟩
    rcases hxor with ⟨h23, hna24⟩ | ⟨h24, hna23⟩
    · let p := inducedPathFourOfFour (hL₂ (Finset.mem_filter.mp hu₄M).1
          (Finset.mem_filter.mp hu₃M).1 hu₃₄.symm)
        h23.symm (hL₁ (Finset.mem_of_mem_erase hu₂) hs₁ (Finset.mem_erase.mp hu₂).1)
        (fun h ↦ hna24 h.symm) (fun h ↦ (Finset.mem_filter.mp hu₄M).2 h.symm)
        (fun h ↦ (Finset.mem_filter.mp hu₃M).2 h.symm)
      refine not_isNClique_complete_pathGraph_four hp4k p hK_cl fun k w hwK ↦ ?_
      obtain ⟨hwL₁, h3w, h4w⟩ := Finset.mem_filter.mp (hK_sub hwK)
      fin_cases k
      exacts [h4w, h3w,
        hL₁ (Finset.mem_of_mem_erase hu₂) hwL₁ (fun h ↦ hna24 (h.symm ▸ h4w).symm),
        hL₁ hs₁ hwL₁ (fun h ↦ (Finset.mem_filter.mp hu₃M).2 (h.symm ▸ h3w).symm)]
    · let p := inducedPathFourOfFour (hL₂ (Finset.mem_filter.mp hu₃M).1
          (Finset.mem_filter.mp hu₄M).1 hu₃₄)
        h24.symm (hL₁ (Finset.mem_of_mem_erase hu₂) hs₁ (Finset.mem_erase.mp hu₂).1)
        (fun h ↦ hna23 h.symm) (fun h ↦ (Finset.mem_filter.mp hu₃M).2 h.symm)
        (fun h ↦ (Finset.mem_filter.mp hu₄M).2 h.symm)
      refine not_isNClique_complete_pathGraph_four hp4k p hK_cl fun k w hwK ↦ ?_
      obtain ⟨hwL₁, h3w, h4w⟩ := Finset.mem_filter.mp (hK_sub hwK)
      fin_cases k
      exacts [h3w, h4w,
        hL₁ (Finset.mem_of_mem_erase hu₂) hwL₁ (fun h ↦ hna23 (h.symm ▸ h3w).symm),
        hL₁ hs₁ hwL₁ (fun h ↦ (Finset.mem_filter.mp hu₃M).2 (h.symm ▸ h3w).symm)]

/-- **Claim 17 (`\label{clm:case2_3p+3}`)**: Suppose `L₁, L₂` are disjoint cliques in `G` with
`|L₁| = |L₂| = ω(L₁ ∪ L₂) ≥ 3n + 3`. Then every vertex in `L₁` (`L₂`) has exactly one
non-neighbor in `L₂` (`L₁`). -/
theorem clm_case2_3p_add_3 [DecidableRel G.Adj] [Finite V] {n : ℕ}
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n))
    {L₁ L₂ : Finset V} (hdisj : Disjoint L₁ L₂)
    (hL₁ : G.IsClique (L₁ : Set V)) (hL₂ : G.IsClique (L₂ : Set V))
    (hcard_eq : L₁.card = L₂.card)
    (homega : (G.induce (L₁ ∪ L₂ : Set V)).cliqueNum = L₁.card)
    (hcard_ge : 3 * n + 3 ≤ L₁.card) :
    (∀ u ∈ L₁, (L₂.filter fun w ↦ ¬ G.Adj u w).card = 1) ∧
      (∀ u ∈ L₂, (L₁.filter fun w ↦ ¬ G.Adj u w).card = 1) :=
  ⟨clm_case2_3p_add_3_one h2k2 hp4k hdisj hL₁ hL₂ hcard_eq homega hcard_ge,
   clm_case2_3p_add_3_one h2k2 hp4k hdisj.symm hL₂ hL₁ hcard_eq.symm
     (by rwa [Set.union_comm, ← hcard_eq]) (hcard_eq ▸ hcard_ge)⟩

private lemma clm_case2_4p_add_2_one [DecidableEq V] [DecidableRel G.Adj] [Finite V] {n : ℕ}
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n))
    {L₁ L₂ : Finset V}
    (hL₁ : G.IsClique (L₁ : Set V)) (hL₂ : G.IsClique (L₂ : Set V))
    (hcard_eq : L₁.card = L₂.card)
    (homega : (G.induce (L₁ ∪ L₂ : Set V)).cliqueNum = L₁.card)
    (hcard_ge : 4 * n + 2 ≤ L₁.card) :
    ∀ u ∈ L₁ \ L₂, ((L₂ \ L₁).filter fun w ↦ ¬ G.Adj u w).card = 1 := by
  classical
  let I := L₁ ∩ L₂
  let L₁' := L₁ \ L₂
  let L₂' := L₂ \ L₁
  by_cases hI_ge_n : n ≤ I.card
  · intro u₁ hu₁
    obtain ⟨hu₁L₁, hu₁_not_L₂⟩ := Finset.mem_sdiff.mp hu₁
    have hge1 : 1 ≤ (L₂'.filter fun w ↦ ¬ G.Adj u₁ w).card := by
      by_contra! h0
      have hall_adj : ∀ w ∈ L₂, G.Adj u₁ w := fun w hwL₂ ↦ by
        by_cases hwL₁ : w ∈ L₁
        · exact hL₁ hu₁L₁ hwL₁ fun h ↦ hu₁_not_L₂ (h ▸ hwL₂)
        · by_contra hna
          have hm : w ∈ L₂'.filter fun w ↦ ¬ G.Adj u₁ w :=
            Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwL₂, hwL₁⟩, hna⟩
          have := Finset.card_pos.mpr ⟨w, hm⟩; omega
      have hcl : (G.induce (L₁ ∪ L₂ : Set V)).IsClique
          (((insert u₁ L₂).attach.map ⟨fun x ↦ ⟨x.1, by
              rcases Finset.mem_insert.mp x.2 with h | hx
              exacts [Or.inl (h.symm ▸ hu₁L₁), Or.inr hx]⟩,
            fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩ : Finset (L₁ ∪ L₂ : Set V)) :
            Set (L₁ ∪ L₂ : Set V)) := by
        rintro _ ha _ hb hab
        obtain ⟨xa, _, rfl⟩ := Finset.mem_map.mp ha
        obtain ⟨xb, _, rfl⟩ := Finset.mem_map.mp hb
        have hne : xa.1 ≠ xb.1 := fun h ↦ hab (Subtype.ext h)
        rcases Finset.mem_insert.mp xa.2 with hxa | hxa <;>
          rcases Finset.mem_insert.mp xb.2 with hxb | hxb
        · exact absurd (hxa.trans hxb.symm) hne
        · change G.Adj xa.1 xb.1; rw [hxa]; exact hall_adj xb.1 hxb
        · change G.Adj xa.1 xb.1; rw [hxb]; exact (hall_adj xa.1 hxa).symm
        · exact hL₂ hxa hxb hne
      have hle := hcl.card_le_cliqueNum
      simp only [Finset.card_map, Finset.card_attach, Finset.card_insert_of_notMem hu₁_not_L₂,
        homega, hcard_eq] at hle
      omega
    suffices hle1 : (L₂'.filter fun w ↦ ¬ G.Adj u₁ w).card ≤ 1 from le_antisymm hle1 hge1
    by_contra! hge2
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hge2
    obtain ⟨u₃, u₄, hu₃₄, hT_eq⟩ := Finset.card_eq_two.mp hT_card
    have hu₃F := hT_sub (hT_eq ▸ Finset.mem_insert_self u₃ {u₄})
    have hu₄F := hT_sub (hT_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self u₄))
    obtain ⟨hu₃L₂', hna₁₃⟩ := Finset.mem_filter.mp hu₃F
    obtain ⟨hu₄L₂', hna₁₄⟩ := Finset.mem_filter.mp hu₄F
    obtain ⟨hu₃L₂, hu₃_not_L₁⟩ := Finset.mem_sdiff.mp hu₃L₂'
    obtain ⟨hu₄L₂, hu₄_not_L₁⟩ := Finset.mem_sdiff.mp hu₄L₂'
    have hor : ∀ w ∈ L₁'.erase u₁, G.Adj w u₃ ∨ G.Adj w u₄ := fun w hw ↦ by
      by_contra! hboth
      obtain ⟨hw_ne, hwL₁'⟩ := Finset.mem_erase.mp hw
      exact h2k2 ⟨twoK2GraphEmbedding (hL₁ hu₁L₁ (Finset.mem_sdiff.mp hwL₁').1 hw_ne.symm)
        (hL₂ hu₃L₂ hu₄L₂ hu₃₄) hna₁₃ hna₁₄ hboth.1 hboth.2⟩
    have hex_u₂ : ∃ u₂ ∈ L₁'.erase u₁,
        (G.Adj u₂ u₃ ∧ ¬ G.Adj u₂ u₄) ∨ (G.Adj u₂ u₄ ∧ ¬ G.Adj u₂ u₃) := by
      by_contra! hnot_xor
      have hboth_all : ∀ w ∈ L₁'.erase u₁, G.Adj w u₃ ∧ G.Adj w u₄ := fun w hw ↦ by
        rcases hor w hw with h3 | h4
        · exact ⟨h3, (hnot_xor w hw).1 h3⟩
        · exact ⟨(hnot_xor w hw).2 h4, h4⟩
      let S_big : Finset V := (L₁.erase u₁) ∪ {u₃, u₄}
      have hdisj_big : Disjoint (L₁.erase u₁) {u₃, u₄} := Finset.disjoint_left.mpr fun w hw h34 ↦ by
        have hwL₁ := Finset.mem_of_mem_erase hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at h34
        rcases h34 with rfl | rfl
        exacts [hu₃_not_L₁ hwL₁, hu₄_not_L₁ hwL₁]
      have hS_big_card : S_big.card = L₁.card + 1 := by
        rw [Finset.card_union_of_disjoint hdisj_big, Finset.card_erase_of_mem hu₁L₁,
          Finset.card_pair hu₃₄]
        omega
      have hcl : (G.induce (L₁ ∪ L₂ : Set V)).IsClique
          ((S_big.attach.map ⟨fun x ↦ ⟨x.1, by
              rcases Finset.mem_union.mp x.2 with hx1 | hx2
              · exact Or.inl (Finset.mem_of_mem_erase hx1)
              · simp only [Finset.mem_insert, Finset.mem_singleton] at hx2
                rcases hx2 with h | h <;> rw [h]
                exacts [Or.inr hu₃L₂, Or.inr hu₄L₂]⟩,
            fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩ : Finset (L₁ ∪ L₂ : Set V)) :
            Set (L₁ ∪ L₂ : Set V)) := by
        rintro _ ha _ hb hab
        obtain ⟨xa, _, rfl⟩ := Finset.mem_map.mp ha
        obtain ⟨xb, _, rfl⟩ := Finset.mem_map.mp hb
        have hne : xa.1 ≠ xb.1 := fun h ↦ hab (Subtype.ext h)
        rcases Finset.mem_union.mp xa.2 with hxa1 | hxa2 <;>
          rcases Finset.mem_union.mp xb.2 with hxb1 | hxb2
        · exact hL₁ (Finset.mem_of_mem_erase hxa1) (Finset.mem_of_mem_erase hxb1) hne
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxb2
          have hxaL₁ := Finset.mem_of_mem_erase hxa1
          by_cases hxaL₂ : xa.1 ∈ L₂
          · change G.Adj xa.1 xb.1
            rcases hxb2 with h | h <;> rw [h] at hne ⊢
            exacts [hL₂ hxaL₂ hu₃L₂ hne, hL₂ hxaL₂ hu₄L₂ hne]
          · have hxa' : xa.1 ∈ L₁'.erase u₁ := Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hxa1).1, Finset.mem_sdiff.mpr ⟨hxaL₁, hxaL₂⟩⟩
            change G.Adj xa.1 xb.1
            rcases hxb2 with h | h <;> rw [h]
            exacts [(hboth_all xa.1 hxa').1, (hboth_all xa.1 hxa').2]
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxa2
          have hxbL₁ := Finset.mem_of_mem_erase hxb1
          by_cases hxbL₂ : xb.1 ∈ L₂
          · change G.Adj xa.1 xb.1
            rcases hxa2 with h | h <;> rw [h] at hne ⊢
            exacts [hL₂ hu₃L₂ hxbL₂ hne, hL₂ hu₄L₂ hxbL₂ hne]
          · have hxb' : xb.1 ∈ L₁'.erase u₁ := Finset.mem_erase.mpr
              ⟨(Finset.mem_erase.mp hxb1).1, Finset.mem_sdiff.mpr ⟨hxbL₁, hxbL₂⟩⟩
            change G.Adj xa.1 xb.1
            rcases hxa2 with h | h <;> rw [h]
            exacts [(hboth_all xb.1 hxb').1.symm, (hboth_all xb.1 hxb').2.symm]
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hxa2 hxb2
          change G.Adj xa.1 xb.1
          rcases hxa2 with ha | ha <;> rcases hxb2 with hb | hb <;> rw [ha, hb] at hne ⊢
          exacts [absurd rfl hne, hL₂ hu₃L₂ hu₄L₂ hu₃₄, hL₂ hu₄L₂ hu₃L₂ hu₃₄.symm, absurd rfl hne]
      have hle := hcl.card_le_cliqueNum
      simp only [Finset.card_map, Finset.card_attach, hS_big_card, homega] at hle
      omega
    obtain ⟨u₂, hu₂, hxor⟩ := hex_u₂
    obtain ⟨hu₂_ne, hu₂L₁'⟩ := Finset.mem_erase.mp hu₂
    obtain ⟨hu₂L₁, hu₂_not_L₂⟩ := Finset.mem_sdiff.mp hu₂L₁'
    obtain ⟨K, hK_sub, hK_card⟩ := Finset.exists_subset_card_eq hI_ge_n
    have hK_cl : G.IsNClique n K := ⟨fun x hx y hy hxy ↦
      hL₁ (Finset.mem_inter.mp (hK_sub hx)).1 (Finset.mem_inter.mp (hK_sub hy)).1 hxy, hK_card⟩
    rcases hxor with ⟨h23, hna24⟩ | ⟨h24, hna23⟩
    · let p := inducedPathFourOfFour (hL₂ hu₄L₂ hu₃L₂ hu₃₄.symm)
        h23.symm (hL₁ hu₂L₁ hu₁L₁ hu₂_ne)
        (fun h ↦ hna24 h.symm) (fun h ↦ hna₁₄ h.symm) (fun h ↦ hna₁₃ h.symm)
      refine not_isNClique_complete_pathGraph_four hp4k p hK_cl fun k w hwK ↦ ?_
      obtain ⟨hwL₁, hwL₂⟩ := Finset.mem_inter.mp (hK_sub hwK)
      fin_cases k
      exacts [hL₂ hu₄L₂ hwL₂ (fun h ↦ hu₄_not_L₁ (h ▸ hwL₁)),
        hL₂ hu₃L₂ hwL₂ (fun h ↦ hu₃_not_L₁ (h ▸ hwL₁)),
        hL₁ hu₂L₁ hwL₁ (fun h ↦ hu₂_not_L₂ (h ▸ hwL₂)),
        hL₁ hu₁L₁ hwL₁ (fun h ↦ hu₁_not_L₂ (h ▸ hwL₂))]
    · let p := inducedPathFourOfFour (hL₂ hu₃L₂ hu₄L₂ hu₃₄)
        h24.symm (hL₁ hu₂L₁ hu₁L₁ hu₂_ne)
        (fun h ↦ hna23 h.symm) (fun h ↦ hna₁₃ h.symm) (fun h ↦ hna₁₄ h.symm)
      refine not_isNClique_complete_pathGraph_four hp4k p hK_cl fun k w hwK ↦ ?_
      obtain ⟨hwL₁, hwL₂⟩ := Finset.mem_inter.mp (hK_sub hwK)
      fin_cases k
      exacts [hL₂ hu₃L₂ hwL₂ (fun h ↦ hu₃_not_L₁ (h ▸ hwL₁)),
        hL₂ hu₄L₂ hwL₂ (fun h ↦ hu₄_not_L₁ (h ▸ hwL₁)),
        hL₁ hu₂L₁ hwL₁ (fun h ↦ hu₂_not_L₂ (h ▸ hwL₂)),
        hL₁ hu₁L₁ hwL₁ (fun h ↦ hu₁_not_L₂ (h ▸ hwL₂))]
  · have hdisj' : Disjoint L₁' L₂' := Finset.disjoint_left.mpr fun x hx1 hx2 ↦
      (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
    have hL₁'_card : L₁'.card = L₁.card - I.card := by
      have := Finset.card_sdiff_add_card_inter L₁ L₂
      change L₁'.card + I.card = L₁.card at this
      omega
    have hL₂'_card : L₂'.card = L₂.card - I.card := by
      have := Finset.card_sdiff_add_card_inter L₂ L₁
      rw [Finset.inter_comm] at this
      change L₂'.card + I.card = L₂.card at this
      omega
    have hcard'_eq : L₁'.card = L₂'.card := by omega
    have hcard'_ge : 3 * n + 3 ≤ L₁'.card := by omega
    have homega' : (G.induce (L₁' ∪ L₂' : Set V)).cliqueNum = L₁'.card := by
      refine le_antisymm ?_ ?_
      · obtain ⟨K', hK'_sub, hK'⟩ := exists_isNClique_subset_of_le_cliqueNum
          (le_rfl : (G.induce (L₁' ∪ L₂' : Set V)).cliqueNum ≤ _)
        have hdisj_KI : Disjoint K' I := Finset.disjoint_left.mpr fun x hxK hxI ↦ by
          rcases hK'_sub hxK with hx1 | hx2
          · exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_inter.mp hxI).2
          · exact (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hxI).1
        have hcl : (G.induce (L₁ ∪ L₂ : Set V)).IsClique
            (((K' ∪ I).attach.map ⟨fun x ↦ ⟨x.1, by
                rcases Finset.mem_union.mp x.2 with hxK | hxI
                · rcases hK'_sub hxK with hx1 | hx2
                  exacts [Or.inl (Finset.mem_sdiff.mp hx1).1, Or.inr (Finset.mem_sdiff.mp hx2).1]
                · exact Or.inl (Finset.mem_inter.mp hxI).1⟩,
              fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩ : Finset (L₁ ∪ L₂ : Set V)) :
              Set (L₁ ∪ L₂ : Set V)) := by
          rintro _ ha _ hb hab
          obtain ⟨xa, _, rfl⟩ := Finset.mem_map.mp ha
          obtain ⟨xb, _, rfl⟩ := Finset.mem_map.mp hb
          have hne : xa.1 ≠ xb.1 := fun h ↦ hab (Subtype.ext h)
          rcases Finset.mem_union.mp xa.2 with hxaK | hxaI <;>
            rcases Finset.mem_union.mp xb.2 with hxbK | hxbI
          · exact hK'.isClique hxaK hxbK hne
          · rcases hK'_sub hxaK with hx1 | hx2
            exacts [hL₁ (Finset.mem_sdiff.mp hx1).1 (Finset.mem_inter.mp hxbI).1 hne,
              hL₂ (Finset.mem_sdiff.mp hx2).1 (Finset.mem_inter.mp hxbI).2 hne]
          · rcases hK'_sub hxbK with hx1 | hx2
            exacts [hL₁ (Finset.mem_inter.mp hxaI).1 (Finset.mem_sdiff.mp hx1).1 hne,
              hL₂ (Finset.mem_inter.mp hxaI).2 (Finset.mem_sdiff.mp hx2).1 hne]
          · exact hL₁ (Finset.mem_inter.mp hxaI).1 (Finset.mem_inter.mp hxbI).1 hne
        have hle := hcl.card_le_cliqueNum
        simp only [Finset.card_map, Finset.card_attach, Finset.card_union_of_disjoint hdisj_KI,
          hK'.card_eq, homega] at hle
        omega
      · have hle := card_filter_le_cliqueNum_induce (K := L₁')
          (fun x hx y hy hxy ↦ hL₁ (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hxy)
          (fun x ↦ x ∈ (L₁' ∪ L₂' : Set V)) (fun _ _ h ↦ h)
        rwa [Finset.filter_true_of_mem fun x hx ↦ Set.mem_union_left _ hx] at hle
    exact (clm_case2_3p_add_3 h2k2 hp4k hdisj'
      (fun x hx y hy hxy ↦ hL₁ (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hxy)
      (fun x hx y hy hxy ↦ hL₂ (Finset.mem_sdiff.mp hx).1 (Finset.mem_sdiff.mp hy).1 hxy)
      hcard'_eq homega' hcard'_ge).1

/-- **Claim 18 (`\label{clm:case2_4p+2}`)**: Suppose `L₁, L₂` are cliques in `G` with
`|L₁| = |L₂| = ω(L₁ ∪ L₂) ≥ 4n + 2`. Then every vertex in `L₁ \ L₂` (`L₂ \ L₁`) has
exactly one non-neighbor in `L₂ \ L₁` (`L₁ \ L₂`). -/
theorem clm_case2_4p_add_2 [DecidableEq V] [DecidableRel G.Adj] [Finite V] {n : ℕ}
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n))
    {L₁ L₂ : Finset V}
    (hL₁ : G.IsClique (L₁ : Set V)) (hL₂ : G.IsClique (L₂ : Set V))
    (hcard_eq : L₁.card = L₂.card)
    (homega : (G.induce (L₁ ∪ L₂ : Set V)).cliqueNum = L₁.card)
    (hcard_ge : 4 * n + 2 ≤ L₁.card) :
    (∀ u ∈ L₁ \ L₂, ((L₂ \ L₁).filter fun w ↦ ¬ G.Adj u w).card = 1) ∧
      (∀ u ∈ L₂ \ L₁, ((L₁ \ L₂).filter fun w ↦ ¬ G.Adj u w).card = 1) :=
  ⟨clm_case2_4p_add_2_one h2k2 hp4k hL₁ hL₂ hcard_eq homega hcard_ge,
   clm_case2_4p_add_2_one h2k2 hp4k hL₂ hL₁ hcard_eq.symm
     (by rwa [Set.union_comm, ← hcard_eq]) (hcard_eq ▸ hcard_ge)⟩

end OverlapCliques

/-! ### 4. Maximal Core `X`, `Y = H \ X`, and Completion of Case 2 -/

section CaseTwoCompletion

variable {V : Type*} {G : SimpleGraph V}

/-- Initial complete core `X₀ = {u ∈ B₀ | u is complete to H \ B₀}` in Case 2. -/
def case2X0 (q : cycleGraph 5 ↪g G) : Set V :=
  {u ∈ partB q 0 | ∀ w ∈ case2H q \ partB q 0, G.Adj u w}

lemma case2X0_def (q : cycleGraph 5 ↪g G) :
    case2X0 q = {u ∈ partB q 0 | ∀ w ∈ case2H q \ partB q 0, G.Adj u w} := rfl

/-- Existence of a cardinality-maximal set `X` with `X₀ ⊆ X ⊆ B₀` and `ω(X) = ω(X₀)`, so that
every `u ∈ B₀ \ X` satisfies `ω(N_X(u)) = ω(X)`. -/
theorem exists_maximal_case2X [Finite V] (q : cycleGraph 5 ↪g G) :
    ∃ X : Set V,
      case2X0 q ⊆ X ∧ X ⊆ partB q 0 ∧
        (G.induce X).cliqueNum = (G.induce (case2X0 q)).cliqueNum ∧
        ∀ u ∈ partB q 0 \ X,
          (G.induce {x ∈ X | G.Adj u x}).cliqueNum = (G.induce X).cliqueNum := by
  classical
  cases nonempty_fintype V
  let ℱ : Finset (Finset V) := Finset.univ.filter fun S ↦
    case2X0 q ⊆ (S : Set V) ∧ (S : Set V) ⊆ partB q 0 ∧
      (G.induce (S : Set V)).cliqueNum = (G.induce (case2X0 q)).cliqueNum
  have hX0_coe : ((case2X0 q).toFinset : Set V) = case2X0 q := by ext x; simp
  have hX0_mem : (case2X0 q).toFinset ∈ ℱ := by
    simp only [ℱ, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [hX0_coe]
    exact ⟨Set.Subset.rfl, fun _ h ↦ h.1, rfl⟩
  have hℱ_ne : ℱ.Nonempty := ⟨_, hX0_mem⟩
  obtain ⟨Smax, hSmax_mem, hSmax_max⟩ := Finset.exists_max_image ℱ Finset.card hℱ_ne
  obtain ⟨_, h1, h2, h3⟩ := Finset.mem_filter.mp hSmax_mem
  refine ⟨(Smax : Set V), h1, h2, h3, fun u ⟨huB0, huSmax⟩ ↦ ?_⟩
  have hu_not_S : u ∉ Smax := huSmax
  refine le_antisymm (cliqueNum_induce_mono fun _ h ↦ h.1) ?_
  have hins_not : insert u Smax ∉ ℱ := fun hins ↦ by
    have hle := hSmax_max (insert u Smax) hins
    rw [Finset.card_insert_of_notMem hu_not_S] at hle
    omega
  have hins_omega_ne :
      (G.induce ((insert u Smax : Finset V) : Set V)).cliqueNum ≠
        (G.induce (case2X0 q)).cliqueNum := by
    intro heq
    apply hins_not
    simp only [ℱ, Finset.mem_filter, Finset.mem_univ, Finset.coe_insert, true_and]
    exact ⟨h1.trans (Set.subset_insert u _), Set.insert_subset huB0 h2, heq⟩
  have hins_gt : (G.induce (Smax : Set V)).cliqueNum <
      (G.induce ((insert u Smax : Finset V) : Set V)).cliqueNum := by
    have hle := cliqueNum_induce_mono (G := G) (Set.subset_insert u (Smax : Set V))
    rw [Finset.coe_insert] at hins_omega_ne ⊢
    omega
  obtain ⟨K, hK_sub, hK⟩ := exists_isNClique_subset_of_le_cliqueNum
    (S := ((insert u Smax : Finset V) : Set V)) (Nat.succ_le_of_lt hins_gt)
  let K' := K.erase u
  have huK : u ∈ K := by
    by_contra hu_not_K
    have hK_sub_S : (K : Set V) ⊆ (Smax : Set V) := fun x hx ↦ by
      have hx' := hK_sub hx
      rw [Finset.coe_insert, Set.mem_insert_iff] at hx'
      rcases hx' with rfl | hxS
      · exact absurd hx hu_not_K
      · exact hxS
    have hle := card_filter_le_cliqueNum_induce hK.isClique (fun x ↦ x ∈ (Smax : Set V))
      (fun _ _ h ↦ h)
    rw [Finset.filter_true_of_mem hK_sub_S, hK.card_eq] at hle
    omega
  have hK'_sub : (K' : Set V) ⊆ {x ∈ (Smax : Set V) | G.Adj u x} := by
    intro x hx
    obtain ⟨hx_ne, hxK⟩ := Finset.mem_erase.mp hx
    have hxS : x ∈ (Smax : Set V) := by
      have hx' := hK_sub hxK
      rw [Finset.coe_insert, Set.mem_insert_iff] at hx'
      rcases hx' with rfl | hxS
      · exact absurd rfl hx_ne
      · exact hxS
    exact ⟨hxS, hK.isClique huK hxK hx_ne.symm⟩
  have hle := card_filter_le_cliqueNum_induce hK.isClique
    (fun x ↦ x ∈ {x ∈ (Smax : Set V) | G.Adj u x}) (fun _ _ h ↦ h)
  have hfilter_eq : (K.filter fun x ↦ x ∈ {x ∈ (Smax : Set V) | G.Adj u x}) = K' := by
    ext x
    simp only [Finset.mem_filter, K', Finset.mem_erase]
    refine ⟨fun ⟨hxK, hxS, _⟩ ↦ ⟨fun h ↦ hu_not_S (h ▸ hxS), hxK⟩,
      fun ⟨hx_ne, hxK⟩ ↦ ⟨hxK, hK'_sub (Finset.mem_erase.mpr ⟨hx_ne, hxK⟩)⟩⟩
  rw [hfilter_eq, Finset.card_erase_of_mem huK, hK.card_eq] at hle
  omega

/-- Every `u ∈ case2H q \ X` has at most one non-neighbor in any clique `L₁ ⊆ X` (`X ⊆ B₀`). -/
theorem case2_card_nonadj_in_X_clique_le_one [DecidableRel G.Adj] [Finite V] {n : ℕ}
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n)) (q : cycleGraph 5 ↪g G)
    (hb0 : n + 1 ≤ (G.induce (partB q 0)).cliqueNum)
    {X : Set V} (hX_sub : X ⊆ partB q 0)
    (hX_nbr : ∀ u ∈ partB q 0 \ X,
      (G.induce {x ∈ X | G.Adj u x}).cliqueNum = (G.induce X).cliqueNum)
    (hX_ge : 4 * n + 2 ≤ (G.induce X).cliqueNum)
    {L₁ : Finset V} (hL₁_sub : (L₁ : Set V) ⊆ X)
    (hL₁ : G.IsNClique (G.induce X).cliqueNum L₁)
    {u : V} (huY : u ∈ case2H q \ X) :
    (L₁.filter fun x ↦ ¬ G.Adj u x).card ≤ 1 := by
  classical
  by_cases huB0 : u ∈ partB q 0
  · obtain ⟨L₃, hL₃_sub, hL₃⟩ := exists_isNClique_subset_of_le_cliqueNum
      (S := {x ∈ X | G.Adj u x})
      ((hX_nbr u ⟨huB0, huY.2⟩).symm.le)
    have hL₃_sub_X : (L₃ : Set V) ⊆ X := fun x hx ↦ (hL₃_sub hx).1
    have hcard_eq : L₁.card = L₃.card := hL₁.card_eq.trans hL₃.card_eq.symm
    have homega : (G.induce (L₁ ∪ L₃ : Set V)).cliqueNum = L₁.card := by
      refine le_antisymm ?_ ?_
      · exact (cliqueNum_induce_mono (Set.union_subset hL₁_sub hL₃_sub_X)).trans hL₁.card_eq.symm.le
      · have hle := card_filter_le_cliqueNum_induce hL₁.isClique
          (fun x ↦ x ∈ (L₁ ∪ L₃ : Set V)) (fun _ _ h ↦ h)
        have hsub13 : ∀ x ∈ L₁, x ∈ (L₁ ∪ L₃ : Set V) := fun x hx ↦ Or.inl hx
        rw [Finset.filter_true_of_mem hsub13] at hle
        exact hle
    by_contra! hge2
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hge2
    obtain ⟨a₁, a₂, ha₁₂, hT_eq⟩ := Finset.card_eq_two.mp hT_card
    have ha₁F := hT_sub (hT_eq ▸ Finset.mem_insert_self a₁ {a₂})
    have ha₂F := hT_sub (hT_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self a₂))
    obtain ⟨ha₁L₁, hna_ua₁⟩ := Finset.mem_filter.mp ha₁F
    obtain ⟨ha₂L₁, hna_ua₂⟩ := Finset.mem_filter.mp ha₂F
    have ha₁_not_L₃ : a₁ ∉ L₃ := fun ha₁L₃ ↦ hna_ua₁ (hL₃_sub ha₁L₃).2
    have ha₂_not_L₃ : a₂ ∉ L₃ := fun ha₂L₃ ↦ hna_ua₂ (hL₃_sub ha₂L₃).2
    have h4p2 := (clm_case2_4p_add_2 h2k2 hp4k hL₁.isClique hL₃.isClique hcard_eq homega
      (hL₁.card_eq ▸ hX_ge)).1
    have h1 := h4p2 a₁ (Finset.mem_sdiff.mpr ⟨ha₁L₁, ha₁_not_L₃⟩)
    have h2 := h4p2 a₂ (Finset.mem_sdiff.mpr ⟨ha₂L₁, ha₂_not_L₃⟩)
    obtain ⟨a₃, ha₃F⟩ := Finset.card_eq_one.mp h1
    obtain ⟨a₄, ha₄F⟩ := Finset.card_eq_one.mp h2
    have ha₃_mem : a₃ ∈ (L₃ \ L₁).filter fun w ↦ ¬ G.Adj a₁ w := by
      rw [ha₃F]; exact Finset.mem_singleton_self a₃
    have ha₄_mem : a₄ ∈ (L₃ \ L₁).filter fun w ↦ ¬ G.Adj a₂ w := by
      rw [ha₄F]; exact Finset.mem_singleton_self a₄
    obtain ⟨ha₃_diff, hna₁₃⟩ := Finset.mem_filter.mp ha₃_mem
    obtain ⟨ha₄_diff, hna₂₄⟩ := Finset.mem_filter.mp ha₄_mem
    obtain ⟨ha₃L₃, ha₃_not_L₁⟩ := Finset.mem_sdiff.mp ha₃_diff
    obtain ⟨ha₄L₃, _⟩ := Finset.mem_sdiff.mp ha₄_diff
    have ha₂₃ : G.Adj a₂ a₃ := by
      by_contra hna₂₃
      have hm : a₃ ∈ (L₃ \ L₁).filter fun w ↦ ¬ G.Adj a₂ w :=
        Finset.mem_filter.mpr ⟨ha₃_diff, hna₂₃⟩
      rw [ha₄F, Finset.mem_singleton] at hm
      subst hm
      have hadj := (clm_case2_4p_add_2 h2k2 hp4k hL₁.isClique hL₃.isClique hcard_eq homega
        (hL₁.card_eq ▸ hX_ge)).2 a₃ ha₃_diff
      have hsub2 : ({a₁, a₂} : Finset V) ⊆ (L₁ \ L₃).filter fun w ↦ ¬ G.Adj a₃ w := fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha₁L₁, ha₁_not_L₃⟩,
            fun h ↦ hna₁₃ h.symm⟩
        · exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha₂L₁, ha₂_not_L₃⟩,
            fun h ↦ hna₂₄ h.symm⟩
      have := (Finset.card_pair ha₁₂).symm.trans_le (Finset.card_le_card hsub2)
      omega
    have ha₃₄_ne : a₃ ≠ a₄ := fun h ↦ by subst h; exact hna₂₄ ha₂₃
    have hL₃_sdiff_ge : n ≤ (L₃ \ {a₃, a₄}).card := by
      have hsub2 : ({a₃, a₄} : Finset V) ⊆ L₃ := fun w hw ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl <;> assumption
      rw [Finset.card_sdiff_of_subset hsub2, Finset.card_pair ha₃₄_ne, hL₃.card_eq]
      omega
    obtain ⟨K, hK_sub, hK_card⟩ := Finset.exists_subset_card_eq hL₃_sdiff_ge
    have hK_cl : G.IsNClique n K := ⟨fun x hx y hy hxy ↦
      hL₃.isClique (Finset.mem_sdiff.mp (hK_sub hx)).1
        (Finset.mem_sdiff.mp (hK_sub hy)).1 hxy, hK_card⟩
    let p := inducedPathFourOfFour (hL₃_sub ha₃L₃).2 ha₂₃.symm (hL₁.isClique ha₂L₁ ha₁L₁ ha₁₂.symm)
      hna_ua₂ hna_ua₁ (fun h ↦ hna₁₃ h.symm)
    refine not_isNClique_complete_pathGraph_four hp4k p hK_cl fun k w hwK ↦ ?_
    obtain ⟨hwL₃, hw_not_34⟩ := Finset.mem_sdiff.mp (hK_sub hwK)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hw_not_34
    have ha₁w : G.Adj a₁ w := by
      by_contra hna₁w
      by_cases hwL₁ : w ∈ L₁
      · exact hna₁w (hL₁.isClique ha₁L₁ hwL₁ (fun h ↦ ha₁_not_L₃ (h ▸ hwL₃)))
      · have hm : w ∈ (L₃ \ L₁).filter fun z ↦ ¬ G.Adj a₁ z :=
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwL₃, hwL₁⟩, hna₁w⟩
        rw [ha₃F, Finset.mem_singleton] at hm
        exact hw_not_34.1 hm
    have ha₂w : G.Adj a₂ w := by
      by_contra hna₂w
      by_cases hwL₁ : w ∈ L₁
      · exact hna₂w (hL₁.isClique ha₂L₁ hwL₁ (fun h ↦ ha₂_not_L₃ (h ▸ hwL₃)))
      · have hm : w ∈ (L₃ \ L₁).filter fun z ↦ ¬ G.Adj a₂ z :=
          Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hwL₃, hwL₁⟩, hna₂w⟩
        rw [ha₄F, Finset.mem_singleton] at hm
        exact hw_not_34.2 hm
    fin_cases k
    exacts [(hL₃_sub hwL₃).2, hL₃.isClique ha₃L₃ hwL₃ (Ne.symm hw_not_34.1), ha₂w, ha₁w]
  · rcases case2H_sdiff_partB0_subset h2k2 hp4k q hb0 ⟨huY.1, huB0⟩ with hu_comp | hu_rest
    · have hall : ∀ x ∈ L₁, G.Adj u x := fun x hx ↦ by
        have hxB := hX_sub (hL₁_sub hx)
        rcases hu_comp with (huS0 | huB1) | huB4
        · exact (clm_bb_succ h2k2 q 0 hxB (Or.inr huS0)).symm
        · exact (clm_bb_succ h2k2 q 0 hxB (Or.inl (Or.inr huB1))).symm
        · exact (clm_bb_succ h2k2 q 0 hxB
            (Or.inl (Or.inl (by convert huB4 using 2; decide)))).symm
      rw [Finset.filter_false_of_mem fun x hx ↦ not_not.mpr (hall x hx), Finset.card_empty]
      omega
    · have hindep : G.IsIndepSet {w ∈ partB q 0 | ¬ G.Adj u w} := by
        rcases hu_rest with (((hS2 | hS3) | hD) | hF)
        · rcases hS2 with hA2 | rfl
          · exact clm_nonneighbourhoodstable h2k2 q 0
              (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hA2)))))
          · exact fun w hw ↦ False.elim (hw.2 ((hw.1.2 2).mpr (by decide)).symm)
        · rcases hS3 with hA3 | rfl
          · exact clm_nonneighbourhoodstable h2k2 q 0
              (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hA3)))))
          · exact fun w hw ↦ False.elim (hw.2 ((hw.1.2 3).mpr (by decide)).symm)
        · exact clm_nonneighbourhoodstable h2k2 q 0 (Or.inl (Or.inr hD))
        · exact clm_nonneighbourhoodstable h2k2 q 0 (Or.inr hF)
      refine Finset.card_le_one.mpr fun a ha b hb ↦ ?_
      by_contra hab
      obtain ⟨haL₁, hnaa⟩ := Finset.mem_filter.mp ha
      obtain ⟨hbL₁, hnab⟩ := Finset.mem_filter.mp hb
      exact hindep ⟨hX_sub (hL₁_sub haL₁), hnaa⟩ ⟨hX_sub (hL₁_sub hbL₁), hnab⟩ hab
        (hL₁.isClique haL₁ hbL₁ hab)

/-- **Claim 19 (`\label{clm:case2_1diff}`)**: Let `L₁ ⊆ X` be a clique on `ω(X)` vertices and
`u ∈ Y ∩ B₀`. Then there is a clique `L₂ ⊆ N_X(u)` on `ω(X)` vertices with
`|L₁ ∩ L₂| ≥ ω(X) - 1`. -/
theorem clm_case2_1diff [DecidableEq V] [Finite V] {n : ℕ}
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n)) (q : cycleGraph 5 ↪g G)
    (hb0 : n + 1 ≤ (G.induce (partB q 0)).cliqueNum)
    {X : Set V} (hX_sub : X ⊆ partB q 0)
    (hX_nbr : ∀ u ∈ partB q 0 \ X,
      (G.induce {x ∈ X | G.Adj u x}).cliqueNum = (G.induce X).cliqueNum)
    (hX_ge : 4 * n + 2 ≤ (G.induce X).cliqueNum)
    {L₁ : Finset V} (hL₁_sub : (L₁ : Set V) ⊆ X)
    (hL₁ : G.IsNClique (G.induce X).cliqueNum L₁)
    {u : V} (huY : u ∈ case2H q \ X) (huB0 : u ∈ partB q 0) :
    ∃ L₂ : Finset V, (L₂ : Set V) ⊆ {x ∈ X | G.Adj u x} ∧
      G.IsNClique (G.induce X).cliqueNum L₂ ∧
      (G.induce X).cliqueNum - 1 ≤ (L₁ ∩ L₂).card := by
  classical
  by_cases hcomp : ∀ x ∈ L₁, G.Adj u x
  · refine ⟨L₁, fun x hx ↦ ⟨hL₁_sub hx, hcomp x hx⟩, hL₁, ?_⟩
    rw [Finset.inter_self, hL₁.card_eq]
    omega
  · push Not at hcomp
    obtain ⟨a₁, ha₁L₁, hna₁⟩ := hcomp
    have hnon_le := case2_card_nonadj_in_X_clique_le_one h2k2 hp4k q hb0 hX_sub hX_nbr hX_ge
      hL₁_sub hL₁ huY
    have hnon_eq : (L₁.filter fun x ↦ ¬ G.Adj u x) = {a₁} := by
      have hm : a₁ ∈ L₁.filter fun x ↦ ¬ G.Adj u x := Finset.mem_filter.mpr ⟨ha₁L₁, hna₁⟩
      have hcard1 : (L₁.filter fun x ↦ ¬ G.Adj u x).card = 1 :=
        le_antisymm hnon_le (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨a₁, hm⟩))
      obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hcard1
      rw [hz] at hm ⊢
      rw [Finset.mem_singleton.mp hm]
    obtain ⟨L₃, hL₃_sub, hL₃⟩ := exists_isNClique_subset_of_le_cliqueNum
      (S := {x ∈ X | G.Adj u x}) ((hX_nbr u ⟨huB0, huY.2⟩).symm.le)
    have hL₃_sub_X : (L₃ : Set V) ⊆ X := fun x hx ↦ (hL₃_sub hx).1
    have hcard_eq : L₁.card = L₃.card := hL₁.card_eq.trans hL₃.card_eq.symm
    have homega : (G.induce (L₁ ∪ L₃ : Set V)).cliqueNum = L₁.card := by
      refine le_antisymm ?_ ?_
      · exact (cliqueNum_induce_mono (Set.union_subset hL₁_sub hL₃_sub_X)).trans hL₁.card_eq.symm.le
      · have hle := card_filter_le_cliqueNum_induce hL₁.isClique
          (fun x ↦ x ∈ (L₁ ∪ L₃ : Set V)) (fun _ _ h ↦ h)
        have hsub13 : ∀ x ∈ L₁, x ∈ (L₁ ∪ L₃ : Set V) := fun x hx ↦ Or.inl hx
        rw [Finset.filter_true_of_mem hsub13] at hle
        exact hle
    have ha₁_not_L₃ : a₁ ∉ L₃ := fun h ↦ hna₁ (hL₃_sub h).2
    have h4p2 := (clm_case2_4p_add_2 h2k2 hp4k hL₁.isClique hL₃.isClique hcard_eq homega
      (hL₁.card_eq ▸ hX_ge)).1 a₁ (Finset.mem_sdiff.mpr ⟨ha₁L₁, ha₁_not_L₃⟩)
    have ha₃_ex : ∃ a₃, ((L₃ \ L₁).filter fun w ↦ ¬ G.Adj a₁ w) = {a₃} :=
      Finset.card_eq_one.mp h4p2
    obtain ⟨a₃, ha₃F⟩ := ha₃_ex
    have ha₃_mem : a₃ ∈ (L₃ \ L₁).filter fun w ↦ ¬ G.Adj a₁ w := by
      rw [ha₃F]; exact Finset.mem_singleton_self a₃
    obtain ⟨ha₃_diff, hna₁₃⟩ := Finset.mem_filter.mp ha₃_mem
    obtain ⟨ha₃L₃, ha₃_not_L₁⟩ := Finset.mem_sdiff.mp ha₃_diff
    let L₂ : Finset V := insert a₃ (L₁.erase a₁)
    refine ⟨L₂, fun x hx ↦ ?_, ⟨fun x hx y hy hxy ↦ ?_, ?_⟩, ?_⟩
    · change x ∈ insert a₃ (L₁.erase a₁) at hx
      simp only [Finset.mem_insert, Finset.mem_erase] at hx
      rcases hx with rfl | ⟨hx_ne, hxL₁⟩
      · exact hL₃_sub ha₃L₃
      · refine ⟨hL₁_sub hxL₁, ?_⟩
        by_contra hna
        have hm : x ∈ L₁.filter fun z ↦ ¬ G.Adj u z := Finset.mem_filter.mpr ⟨hxL₁, hna⟩
        rw [hnon_eq, Finset.mem_singleton] at hm
        exact hx_ne hm
    · change x ∈ insert a₃ (L₁.erase a₁) at hx
      change y ∈ insert a₃ (L₁.erase a₁) at hy
      simp only [Finset.mem_insert, Finset.mem_erase] at hx hy
      rcases hx with hx_eq | ⟨hx_ne, hxL₁⟩ <;> rcases hy with hy_eq | ⟨hy_ne, hyL₁⟩
      · exact absurd (hx_eq.trans hy_eq.symm) hxy
      · rw [hx_eq]
        by_contra hna₃y
        by_cases hyL₃ : y ∈ L₃
        · exact hy_ne (by
            by_contra hne_y1
            exact hna₃y (hL₃.isClique ha₃L₃ hyL₃ (fun h ↦ ha₃_not_L₁ (h ▸ hyL₁))))
        · exfalso
          have h4p2_r := (clm_case2_4p_add_2 h2k2 hp4k hL₁.isClique hL₃.isClique
            hcard_eq homega (hL₁.card_eq ▸ hX_ge)).2 a₃ ha₃_diff
          have hsub2 : ({a₁, y} : Finset V) ⊆ (L₁ \ L₃).filter fun w ↦ ¬ G.Adj a₃ w := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha₁L₁, ha₁_not_L₃⟩,
                fun h ↦ hna₁₃ h.symm⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hyL₁, hyL₃⟩, hna₃y⟩
          have := (Finset.card_pair (Ne.symm hy_ne)).symm.trans_le (Finset.card_le_card hsub2)
          omega
      · rw [hy_eq]
        by_contra hnay₃
        by_cases hxL₃ : x ∈ L₃
        · exact hnay₃ (hL₃.isClique hxL₃ ha₃L₃ (fun h ↦ ha₃_not_L₁ (h.symm ▸ hxL₁)))
        · have h4p2_r := (clm_case2_4p_add_2 h2k2 hp4k hL₁.isClique hL₃.isClique
            hcard_eq homega (hL₁.card_eq ▸ hX_ge)).2 a₃ ha₃_diff
          have hsub2 : ({a₁, x} : Finset V) ⊆ (L₁ \ L₃).filter fun w ↦ ¬ G.Adj a₃ w := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl
            · exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨ha₁L₁, ha₁_not_L₃⟩,
                fun h ↦ hna₁₃ h.symm⟩
            · exact Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hxL₁, hxL₃⟩,
                fun h ↦ hnay₃ h.symm⟩
          have := (Finset.card_pair (Ne.symm hx_ne)).symm.trans_le (Finset.card_le_card hsub2)
          omega
      · exact hL₁.isClique hxL₁ hyL₁ hxy
    · dsimp [L₂]
      rw [Finset.card_insert_of_notMem (fun h ↦ ha₃_not_L₁ (Finset.mem_of_mem_erase h)),
        Finset.card_erase_of_mem ha₁L₁, hL₁.card_eq]
      omega
    · have hsub : L₁.erase a₁ ⊆ L₁ ∩ L₂ := fun x hx ↦ by
        change x ∈ L₁ ∩ insert a₃ (L₁.erase a₁)
        exact Finset.mem_inter.mpr ⟨Finset.mem_of_mem_erase hx, Finset.mem_insert_of_mem hx⟩
      calc (G.induce X).cliqueNum - 1
          = (L₁.erase a₁).card := by rw [Finset.card_erase_of_mem ha₁L₁, hL₁.card_eq]
        _ ≤ (L₁ ∩ L₂).card := Finset.card_le_card hsub

/-- **Claim 20 (`\label{clm:case2_klcomplete}`)**: Let `L ⊆ Y` (`Y = H \ X`) be a clique. Then
there is a clique `K ⊆ X` on `ω(X)` vertices which is complete to `L`. -/
theorem clm_case2_klcomplete [Finite V] {n : ℕ}
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n)) (q : cycleGraph 5 ↪g G)
    (hb0 : n + 1 ≤ (G.induce (partB q 0)).cliqueNum)
    {X : Set V} (hX0 : case2X0 q ⊆ X) (hX_sub : X ⊆ partB q 0)
    (hX_omega : (G.induce X).cliqueNum = (G.induce (case2X0 q)).cliqueNum)
    (hX_nbr : ∀ u ∈ partB q 0 \ X,
      (G.induce {x ∈ X | G.Adj u x}).cliqueNum = (G.induce X).cliqueNum)
    (hX_ge : 4 * n + 2 ≤ (G.induce X).cliqueNum)
    {L : Finset V} (hL_sub : (L : Set V) ⊆ case2H q \ X) (hL : G.IsClique (L : Set V)) :
    ∃ K : Finset V, (K : Set V) ⊆ X ∧ G.IsNClique (G.induce X).cliqueNum K ∧
      ∀ x ∈ K, ∀ y ∈ L, G.Adj x y := by
  classical
  suffices hind : ∀ (m : ℕ) (L : Finset V), L.card = m →
      (L : Set V) ⊆ case2H q \ X → G.IsClique (L : Set V) →
      ∃ K : Finset V, (K : Set V) ⊆ X ∧ G.IsNClique (G.induce X).cliqueNum K ∧
        ∀ x ∈ K, ∀ y ∈ L, G.Adj x y from
    hind L.card L rfl hL_sub hL
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro L rfl hL_sub hL
    by_cases hLB0 : ∀ y ∈ L, y ∉ partB q 0
    · obtain ⟨K, hK_sub, hK⟩ := exists_isNClique_subset_of_le_cliqueNum
        (S := case2X0 q) hX_omega.le
      refine ⟨K, hK_sub.trans hX0, hK, fun x hxK y hyL ↦ ?_⟩
      exact (hK_sub hxK).2 y ⟨(hL_sub hyL).1, hLB0 y hyL⟩
    · push Not at hLB0
      obtain ⟨u₁, hu₁L, hu₁B0⟩ := hLB0
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt (Finset.card_pos.mpr ⟨u₁, hu₁L⟩)) with h1 | hge2
      · obtain ⟨L', hL'_sub, hL'⟩ := exists_isNClique_subset_of_le_cliqueNum
          (S := {x ∈ X | G.Adj u₁ x})
          ((hX_nbr u₁ ⟨hu₁B0, (hL_sub hu₁L).2⟩).symm.le)
        refine ⟨L', fun x hx ↦ (hL'_sub hx).1, hL', fun x hxK y hyL ↦ ?_⟩
        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp h1.symm
        rw [hz, Finset.mem_singleton] at hu₁L hyL
        subst hu₁L; subst hyL
        exact (hL'_sub hxK).2.symm
      · let L_rem := L.erase u₁
        have hrem_card : L_rem.card < L.card := Finset.card_erase_lt_of_mem hu₁L
        obtain ⟨L₁, hL₁_sub, hL₁, hL₁_comp⟩ := ih L_rem.card hrem_card L_rem rfl
          (fun x hx ↦ hL_sub (Finset.mem_of_mem_erase hx))
          (fun x hx y hy hxy ↦ hL (Finset.mem_of_mem_erase hx) (Finset.mem_of_mem_erase hy) hxy)
        by_cases hu₁_L₁ : ∀ x ∈ L₁, G.Adj x u₁
        · refine ⟨L₁, hL₁_sub, hL₁, fun x hxK y hyL ↦ ?_⟩
          by_cases hy_eq : y = u₁
          · subst hy_eq; exact hu₁_L₁ x hxK
          · exact hL₁_comp x hxK y (Finset.mem_erase.mpr ⟨hy_eq, hyL⟩)
        · obtain ⟨L₂, hL₂_sub, hL₂, hinter_ge⟩ := clm_case2_1diff h2k2 hp4k q hb0 hX_sub hX_nbr
            hX_ge hL₁_sub hL₁ (hL_sub hu₁L) hu₁B0
          by_cases hL₂_comp : ∀ x ∈ L₂, ∀ y ∈ L_rem, G.Adj x y
          · refine ⟨L₂, fun x hx ↦ (hL₂_sub hx).1, hL₂, fun x hxK y hyL ↦ ?_⟩
            by_cases hy_eq : y = u₁
            · subst hy_eq; exact (hL₂_sub hxK).2.symm
            · exact hL₂_comp x hxK y (Finset.mem_erase.mpr ⟨hy_eq, hyL⟩)
          · push Not at hu₁_L₁ hL₂_comp
            obtain ⟨r₁', hr₁'L₁, hna_r₁'u₁⟩ := hu₁_L₁
            obtain ⟨r₂, hr₂L₂, u₂, hu₂_rem, hna_r₂u₂⟩ := hL₂_comp
            have hL₁_card := hL₁.card_eq
            have hL₂_card := hL₂.card_eq
            have hinter_eq : (L₁ ∩ L₂).card = (G.induce X).cliqueNum - 1 := by
              have hne : L₁ ≠ L₂ := fun h ↦ by
                subst h; exact hna_r₁'u₁ (hL₂_sub hr₁'L₁).2.symm
              have hle : (L₁ ∩ L₂).card ≤ L₁.card - 1 := by
                by_contra! hge
                have heq1 : L₁ ∩ L₂ = L₁ := Finset.eq_of_subset_of_card_le
                  Finset.inter_subset_left (by omega)
                have heq2 : L₁ ∩ L₂ = L₂ := Finset.eq_of_subset_of_card_le
                  Finset.inter_subset_right (by omega)
                exact hne (heq1.symm.trans heq2)
              omega
            have hdiff₁_card : (L₁ \ L₂).card = 1 := by
              have := Finset.card_sdiff_add_card_inter L₁ L₂
              omega
            have hdiff₂_card : (L₂ \ L₁).card = 1 := by
              have := Finset.card_sdiff_add_card_inter L₂ L₁
              rw [Finset.inter_comm] at this; omega
            have hr₁'_diff : r₁' ∈ L₁ \ L₂ := Finset.mem_sdiff.mpr ⟨hr₁'L₁, fun h ↦
              hna_r₁'u₁ (hL₂_sub h).2.symm⟩
            have hr₂_diff : r₂ ∈ L₂ \ L₁ := Finset.mem_sdiff.mpr ⟨hr₂L₂, fun h ↦
              hna_r₂u₂ (hL₁_comp r₂ h u₂ hu₂_rem)⟩
            have hna_r₁'r₂ : ¬ G.Adj r₁' r₂ := by
              intro hadj
              have hcl : G.IsNClique ((G.induce X).cliqueNum + 1) (insert r₂ L₁) := by
                refine ⟨fun a ha b hb hab ↦ ?_, ?_⟩
                · rw [Finset.coe_insert, Set.mem_insert_iff] at ha hb
                  rcases ha with rfl | haL₁ <;> rcases hb with rfl | hbL₁
                  · exact absurd rfl hab
                  · by_cases hb_eq : b = r₁'
                    · subst hb_eq; exact hadj.symm
                    · have hb_in : b ∈ L₁ ∩ L₂ := by
                        by_contra hnot
                        have hm : b ∈ L₁ \ L₂ := Finset.mem_sdiff.mpr ⟨hbL₁, fun h ↦ hnot
                          (Finset.mem_inter.mpr ⟨hbL₁, h⟩)⟩
                        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hdiff₁_card
                        have h1 : b = z := by rw [hz, Finset.mem_singleton] at hm; exact hm
                        have h2 : r₁' = z := by
                          rw [hz, Finset.mem_singleton] at hr₁'_diff; exact hr₁'_diff
                        exact hb_eq (h1.trans h2.symm)
                      exact hL₂.isClique hr₂L₂ (Finset.mem_inter.mp hb_in).2 hab
                  · by_cases ha_eq : a = r₁'
                    · subst ha_eq; exact hadj
                    · have ha_in : a ∈ L₁ ∩ L₂ := by
                        by_contra hnot
                        have hm : a ∈ L₁ \ L₂ := Finset.mem_sdiff.mpr ⟨haL₁, fun h ↦ hnot
                          (Finset.mem_inter.mpr ⟨haL₁, h⟩)⟩
                        obtain ⟨z, hz⟩ := Finset.card_eq_one.mp hdiff₁_card
                        have h1 : a = z := by rw [hz, Finset.mem_singleton] at hm; exact hm
                        have h2 : r₁' = z := by
                          rw [hz, Finset.mem_singleton] at hr₁'_diff; exact hr₁'_diff
                        exact ha_eq (h1.trans h2.symm)
                      exact hL₂.isClique (Finset.mem_inter.mp ha_in).2 hr₂L₂ hab
                  · exact hL₁.isClique haL₁ hbL₁ hab
                · rw [Finset.card_insert_of_notMem (Finset.mem_sdiff.mp hr₂_diff).2, hL₁_card]
              have hle := card_filter_le_cliqueNum_induce hcl.isClique (fun x ↦ x ∈ X)
                (fun _ _ h ↦ h)
              have hsubX : ∀ x ∈ insert r₂ L₁, x ∈ X := fun x hx ↦ by
                rw [Finset.mem_insert] at hx
                rcases hx with rfl | hxL₁
                exacts [(hL₂_sub hr₂L₂).1, hL₁_sub hxL₁]
              rw [Finset.filter_true_of_mem hsubX, hcl.card_eq] at hle
              omega
            obtain ⟨hu₂_ne_u₁, hu₂L⟩ := Finset.mem_erase.mp hu₂_rem
            obtain ⟨K_int, hK_int_sub, hK_int_card⟩ := Finset.exists_subset_card_eq
              (s := L₁ ∩ L₂) (by omega : n ≤ (L₁ ∩ L₂).card)
            have hK_int_cl : G.IsNClique n K_int := ⟨fun x hx y hy hxy ↦
              hL₁.isClique (Finset.mem_inter.mp (hK_int_sub hx)).1
                (Finset.mem_inter.mp (hK_int_sub hy)).1 hxy, hK_int_card⟩
            let p := inducedPathFourOfFour (hL₂_sub hr₂L₂).2.symm
              (hL hu₁L hu₂L hu₂_ne_u₁.symm) (hL₁_comp r₁' hr₁'L₁ u₂ hu₂_rem).symm
              hna_r₂u₂ (fun h ↦ hna_r₁'r₂ h.symm) (fun h ↦ hna_r₁'u₁ h.symm)
            exfalso
            refine not_isNClique_complete_pathGraph_four hp4k p hK_int_cl fun k w hwK ↦ ?_
            obtain ⟨hwL₁, hwL₂⟩ := Finset.mem_inter.mp (hK_int_sub hwK)
            have hwr₂ : r₂ ≠ w := fun h ↦ (Finset.mem_sdiff.mp hr₂_diff).2 (h ▸ hwL₁)
            have hwr₁ : r₁' ≠ w := fun h ↦ (Finset.mem_sdiff.mp hr₁'_diff).2 (h ▸ hwL₂)
            fin_cases k
            exacts [hL₂.isClique hr₂L₂ hwL₂ hwr₂, (hL₂_sub hwL₂).2,
              (hL₁_comp w hwL₁ u₂ hu₂_rem).symm, hL₁.isClique hr₁'L₁ hwL₁ hwr₁]

/-- **Case 2 of Theorem 8 (`\label{thm:c5}`)**: If `G` is finite and `(2K₂, P₄ ∨ Kₙ)`-free
(`n ≥ 2`) with no comparable vertices and no antihole on `6` or more vertices, and
`ω(B₀) ≥ n + 1` while `ω(B₁), ω(B₄) ≤ n` around an induced `5`-cycle `q`, then
`χ(G) = ω(G)` whenever `ω(G) ≥ max g_{n-1} (4n + 2) + 10n`. -/
theorem chromaticNumber_eq_cliqueNum_case2.{u} {V : Type u} [Finite V] {G : SimpleGraph V}
    {n g_prev : ℕ} (hn : 2 ≤ n)
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (hp4k : G.IsInducedSubgraphFree (p4JoinClique n))
    (hno_ah : ¬ HasAntiholeGe G 6)
    (hno_comp : ∀ x y : V, x ≠ y → ¬ G.AreComparable x y)
    (q : cycleGraph 5 ↪g G)
    (hb0 : n + 1 ≤ (G.induce (partB q 0)).cliqueNum)
    (hb1 : (G.induce (partB q 1)).cliqueNum ≤ n)
    (hb4 : (G.induce (partB q 4)).cliqueNum ≤ n)
    (homega : max g_prev (4 * n + 2) + 10 * n ≤ G.cliqueNum)
    (ih : ∀ (W : Type u) [Finite W] (H' : SimpleGraph W),
      H'.IsInducedSubgraphFree twoK2Graph →
      H'.IsInducedSubgraphFree (p4JoinClique (n - 1)) →
      ¬ HasAntiholeGe H' 6 →
      g_prev ≤ H'.cliqueNum →
      H'.chromaticNumber = (H'.cliqueNum : ℕ∞)) :
    G.chromaticNumber = (G.cliqueNum : ℕ∞) := by
  classical
  have hn1 : 1 ≤ n := by omega
  have hG_le_B0 : G.cliqueNum ≤ (G.induce (partB q 0)).cliqueNum + (6 * n + 2) := by
    obtain ⟨K, hK⟩ := G.exists_isNClique_cliqueNum
    have h1 := card_filter_le_cliqueNum_induce hK.isClique (fun x ↦ x ∈ partB q 0)
      (fun _ _ h ↦ h)
    have h2 := (card_filter_le_cliqueNum_induce hK.isClique (fun x ↦ x ∈ (partB q 0)ᶜ)
      (fun _ _ h ↦ h)).trans (case2_cliqueNum_compl_partB0_le hn1 h2k2 hp4k q hb0 hb1 hb4)
    have hcov : K ⊆ (K.filter fun x ↦ x ∈ partB q 0) ∪ (K.filter fun x ↦ x ∈ (partB q 0)ᶜ) :=
      fun x hx ↦ by by_cases h : x ∈ partB q 0 <;> simp [hx, h]
    have hsum := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
    rw [hK.card_eq] at hsum; omega
  set t : ℕ := max g_prev (4 * n + 2)
  have ht_ge_g : g_prev ≤ t := le_max_left _ _
  have ht_ge_4n2 : 4 * n + 2 ≤ t := le_max_right _ _
  have ht_omega : t + 10 * n ≤ G.cliqueNum := homega
  have ht_le_B0' := ht_omega.trans hG_le_B0
  have ht_le_B0 : t + (4 * n - 2) ≤ (G.induce (partB q 0)).cliqueNum := by omega
  have hX0_ge : t ≤ (G.induce (case2X0 q)).cliqueNum := by
    obtain ⟨K₀, hK₀_sub, hK₀⟩ := exists_isNClique_subset_of_le_cliqueNum ht_le_B0
    have hclm := clm_case2_omegaofcomplete hn1 h2k2 hp4k q hb0 hK₀_sub hK₀
      (by omega : 4 * n - 1 ≤ t + (4 * n - 2))
    rw [Nat.add_sub_cancel] at hclm
    have hle := card_filter_le_cliqueNum_induce (S := case2X0 q) hK₀.isClique
      (fun b ↦ b ∈ partB q 0 ∧ ∀ w ∈ case2H q \ partB q 0, G.Adj b w)
      (fun _ _ h ↦ h)
    have hfilter_sub : (K₀.filter fun b ↦ ∀ w ∈ case2H q \ partB q 0, G.Adj b w) ⊆
        (K₀.filter fun b ↦ b ∈ partB q 0 ∧ ∀ w ∈ case2H q \ partB q 0, G.Adj b w) := fun b hb ↦ by
      obtain ⟨hbK, hcomp⟩ := Finset.mem_filter.mp hb
      exact Finset.mem_filter.mpr ⟨hbK, hK₀_sub hbK, hcomp⟩
    have := (Finset.card_le_card hfilter_sub).trans hle
    omega
  obtain ⟨X, hX0, hX_sub, hX_omega, hX_nbr⟩ := exists_maximal_case2X q
  have hX_ge_t : t ≤ (G.induce X).cliqueNum := hX_omega ▸ hX0_ge
  have hX_ge_4n2 : 4 * n + 2 ≤ (G.induce X).cliqueNum := ht_ge_4n2.trans hX_ge_t
  let Y : Set V := case2H q \ X
  have hY_omega : (G.induce (case2H q)).cliqueNum =
      (G.induce X).cliqueNum + (G.induce Y).cliqueNum := by
    refine le_antisymm ?_ ?_
    · obtain ⟨C, hC_sub, hC⟩ := exists_isNClique_subset_of_le_cliqueNum
        (le_rfl : (G.induce (case2H q)).cliqueNum ≤ _)
      have hCX_le : (C.filter fun x ↦ x ∈ X).card ≤ (G.induce X).cliqueNum :=
        card_filter_le_cliqueNum_induce hC.isClique (fun x ↦ x ∈ X) (fun _ _ h ↦ h)
      have hCY_le : (C.filter fun x ↦ x ∈ Y).card ≤ (G.induce Y).cliqueNum :=
        card_filter_le_cliqueNum_induce hC.isClique (fun x ↦ x ∈ Y) (fun _ _ h ↦ h)
      have hcov : C ⊆ (C.filter fun x ↦ x ∈ X) ∪ (C.filter fun x ↦ x ∈ Y) := fun x hx ↦ by
        by_cases hxX : x ∈ X
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hx, hxX⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hx, hC_sub hx, hxX⟩)
      have hsum := (Finset.card_le_card hcov).trans (Finset.card_union_le _ _)
      rw [hC.card_eq] at hsum
      omega
    · obtain ⟨KX, hKX_sub, hKX⟩ := exists_isNClique_subset_of_le_cliqueNum
        (le_rfl : (G.induce X).cliqueNum ≤ _)
      obtain ⟨KY, hKY_sub, hKY⟩ := exists_isNClique_subset_of_le_cliqueNum
        (le_rfl : (G.induce Y).cliqueNum ≤ _)
      obtain ⟨K, hK_sub, hK, hK_comp⟩ := clm_case2_klcomplete h2k2 hp4k q hb0 hX0 hX_sub
        hX_omega hX_nbr hX_ge_4n2 hKY_sub hKY.isClique
      have hdisj : Disjoint K KY := Finset.disjoint_left.mpr fun x hxK hxKY ↦
        (hKY_sub hxKY).2 (hK_sub hxK)
      have hcl : (G.induce (case2H q)).IsClique
          (((K ∪ KY).attach.map ⟨fun x ↦ ⟨x.1, by
              rcases Finset.mem_union.mp x.2 with hxK | hxKY
              · exact (hX_sub (hK_sub hxK)) |> fun hxB0 ↦ by
                  rw [mem_case2H_iff]
                  refine ⟨?_, ?_, ?_⟩
                  · rintro (hA1 | h1)
                    · have h3 := (hA1.2 3).mp ((hxB0.2 3).mpr (by decide)); revert h3; decide
                    · exact hxB0.1 (h1 ▸ qZMod_mem_qRange q 1)
                  · rintro (hA4 | h4)
                    · have h2 := (hA4.2 2).mp ((hxB0.2 2).mpr (by decide)); revert h2; decide
                    · exact hxB0.1 (h4 ▸ qZMod_mem_qRange q 4)
                  · intro hZ; exact hZ.2 0 ((hxB0.2 0).mpr (by decide))
              · exact (hKY_sub hxKY).1⟩,
            fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩ : Finset (case2H q)) :
            Set (case2H q)) := by
        rintro _ ha _ hb hab
        obtain ⟨xa, _, rfl⟩ := Finset.mem_map.mp ha
        obtain ⟨xb, _, rfl⟩ := Finset.mem_map.mp hb
        have hne : xa.1 ≠ xb.1 := fun h ↦ hab (Subtype.ext h)
        rcases Finset.mem_union.mp xa.2 with hxaK | hxaKY <;>
          rcases Finset.mem_union.mp xb.2 with hxbK | hxbKY
        exacts [hK.isClique hxaK hxbK hne, hK_comp xa.1 hxaK xb.1 hxbKY,
          (hK_comp xb.1 hxbK xa.1 hxaKY).symm, hKY.isClique hxaKY hxbKY hne]
      have hle := hcl.card_le_cliqueNum
      simp only [Finset.card_map, Finset.card_attach, Finset.card_union_of_disjoint hdisj,
        hK.card_eq, hKY.card_eq] at hle
      exact hle
  have hY_p4 : (G.induce Y).IsInducedSubgraphFree (pathGraph 4) := by
    rintro ⟨f⟩
    obtain ⟨L₀, hL₀_sub, hL₀⟩ := exists_isNClique_subset_of_le_cliqueNum
      (le_rfl : (G.induce X).cliqueNum ≤ _)
    have hL₀_card := hL₀.card_eq
    let bad := (Finset.univ : Finset (Fin 4)).biUnion fun k ↦
      L₀.filter fun x ↦ ¬ G.Adj (f k).1 x
    have hbad_le : bad.card ≤ 4 := by
      calc bad.card
          ≤ ∑ k ∈ (Finset.univ : Finset (Fin 4)), (L₀.filter fun x ↦ ¬ G.Adj (f k).1 x).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _k ∈ (Finset.univ : Finset (Fin 4)), 1 :=
            Finset.sum_le_sum fun k _ ↦ case2_card_nonadj_in_X_clique_le_one h2k2 hp4k q hb0
              hX_sub hX_nbr hX_ge_4n2 hL₀_sub hL₀ (f k).2
        _ = 4 := by simp
    have hbad_le_L₀ : bad.card ≤ L₀.card := by omega
    have hrem_ge : n ≤ (L₀ \ bad).card := by
      rw [Finset.card_sdiff_of_subset
          (Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _)]
      change n ≤ L₀.card - bad.card
      omega
    obtain ⟨K, hK_sub, hK_card⟩ := Finset.exists_subset_card_eq hrem_ge
    have hK_cl : G.IsNClique n K := ⟨fun x hx y hy hxy ↦
      hL₀.isClique (Finset.mem_sdiff.mp (hK_sub hx)).1
        (Finset.mem_sdiff.mp (hK_sub hy)).1 hxy, hK_card⟩
    let p := (Embedding.induce Y).comp f
    refine not_isNClique_complete_pathGraph_four hp4k p hK_cl fun k w hwK ↦ ?_
    obtain ⟨hwL₀, hw_not_bad⟩ := Finset.mem_sdiff.mp (hK_sub hwK)
    by_contra hna
    exact hw_not_bad (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k,
      Finset.mem_filter.mpr ⟨hwL₀, hna⟩⟩)
  have hY_cog : (G.induce Y).IsCograph := (isCograph_iff_isInducedSubgraphFree _).mpr hY_p4
  have hY_col : (G.induce Y).Colorable (G.induce Y).cliqueNum :=
    chromaticNumber_le_iff_colorable.mp hY_cog.chromaticNumber_eq_cliqueNum.le
  have hX_p4k : (G.induce X).IsInducedSubgraphFree (p4JoinClique (n - 1)) := by
    intro hnot
    exact not_isInducedSubgraphFree_p4JoinClique_of_nbr hn (qZMod q 0)
      (fun w hw ↦ ((hX_sub hw).2 0).mpr (by decide) |>.symm) (not_not.mpr hnot) hp4k
  have hX_chi := ih (X : Type u) (G.induce X) (h2k2.induce X) hX_p4k
    (not_hasAntiholeGe_induce hno_ah X) (hX_ge_t.trans' ht_ge_g)
  have hX_col : (G.induce X).Colorable (G.induce X).cliqueNum :=
    chromaticNumber_le_iff_colorable.mp hX_chi.le
  have hH_sub_XY : case2H q ⊆ X ∪ Y := fun u hu ↦ by
    by_cases huX : u ∈ X
    · exact Or.inl huX
    · exact Or.inr ⟨hu, huX⟩
  have hH_col : (G.induce (case2H q)).Colorable (G.induce (case2H q)).cliqueNum := by
    rw [hY_omega]
    exact (colorable_induce_union hX_col hY_col).induce_mono hH_sub_XY
  have hchiH : (G.induce (case2H q)).chromaticNumber =
      ((G.induce (case2H q)).cliqueNum : ℕ∞) :=
    le_antisymm (chromaticNumber_le_iff_colorable.mpr hH_col)
      (G.induce (case2H q)).cliqueNum_le_chromaticNumber
  exact clm_case2_htog hn h2k2 hp4k hno_ah hno_comp q hb0 hb1 hb4 homega ih hchiH

end CaseTwoCompletion

end Papers.arxiv_2303_18003
