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

public import Papers.arxiv_2303_18003.TwoK2GemAntihole

import Mathlib.Data.ZMod.Basic
import TauCeti.Combinatorics.SimpleGraph.CycleGraph

/-!
# Chromatic Number Bound for `(2K₂, gem)`-Free Graphs (`arXiv:2303.18003`, `\label{thm:2k2gem}`)

Formalization of Brause–Randerath–Schiermeyer–Vumar's theorem (Theorem 6, `\label{thm:2k2gem}` in
`main.tex`, line 235): every finite `(2K₂, gem)`-free graph `G` satisfies `χ(G) ≤ max(3, ω(G))`,
which serves as the `n = 1` base case of Theorem 8 (`\label{thm:c5}`).

## Main declarations

- `chromaticNumber_le_max_three_cliqueNum_of_twoK2_gem_free`

## Source correspondence

All references are to `main.tex` (`arXiv:2303.18003v2`):
- Theorem 6 (`\label{thm:2k2gem}`, line 235, cited from Brause–Randerath–Schiermeyer–Vumar 2019
  and used as the `n = 1` base case at line 364):
  `chromaticNumber_le_max_three_cliqueNum_of_twoK2_gem_free`.

## Formalization notes

Invokes the Strong Perfect Graph Theorem (`PaperLib.SimpleGraph.IsBerge.isPerfect_of_finite`,
Theorem 4 `\label{thm:SPGT}`) in the `C₅`-free, `≥ 6`-antihole-free branch.
-/

@[expose] public section

namespace Papers.arxiv_2303_18003

open SimpleGraph

section TwoK2Gem

variable {V : Type*} {G : SimpleGraph V}

private lemma partA_succ_complete (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (q : cycleGraph 5 ↪g G) (i : ZMod 5) :
    G.IsCompleteBetween (partA q i) (partA q (i + 1)) := by
  suffices h0 : ∀ q0 : cycleGraph 5 ↪g G, G.IsCompleteBetween (partA q0 0) (partA q0 1) by
    have h := h0 (dihedralCycleFiveEmbedding q false i)
    simpa [add_comm] using h
  intro q0 u hu v hv; by_contra hnadj
  exact h2k2 ⟨twoK2GraphEmbedding ((hu.2 4).mpr (by decide)) ((hv.2 2).mpr (by decide))
    (fun h ↦ hnadj h)
    (fun h ↦ by have h' := (hu.2 2).mp h; revert h'; decide)
    (fun h ↦ by have h' := (hv.2 4).mp h.symm; revert h'; decide)
    (by rw [qZMod_adj_iff]; decide)⟩

private lemma not_adj_of_adj_add_two (hgem : G.IsInducedSubgraphFree (p4JoinClique 1))
    (q : cycleGraph 5 ↪g G) (i : ZMod 5) {u₀ u₂ u₃ : V}
    (hu₀ : u₀ ∈ partA q i) (hu₂ : u₂ ∈ partA q (i + 2)) (hu₃ : u₃ ∈ partA q (i + 3))
    (h02 : G.Adj u₀ u₂) (h23 : G.Adj u₂ u₃) : ¬ G.Adj u₀ u₃ := by
  suffices h0 : ∀ q0 : cycleGraph 5 ↪g G, ∀ {u₀ u₂ u₃ : V},
      u₀ ∈ partA q0 0 → u₂ ∈ partA q0 2 → u₃ ∈ partA q0 3 →
      G.Adj u₀ u₂ → G.Adj u₂ u₃ → ¬ G.Adj u₀ u₃ by
    have h2' : (2 : ZMod 5) + i = i + 2 := by ring
    have h3' : (3 : ZMod 5) + i = i + 3 := by ring
    exact h0 (dihedralCycleFiveEmbedding q false i)
      (by rw [partA_dihedralCycleFiveEmbedding]; simpa [zero_add] using hu₀)
      (by rw [partA_dihedralCycleFiveEmbedding]; simpa [h2'] using hu₂)
      (by rw [partA_dihedralCycleFiveEmbedding]; simpa [h3'] using hu₃) h02 h23
  intro q0 u₀ u₂ u₃ hu₀ hu₂ hu₃ h02 h23 h03
  let p := inducedPathFourOfFour ((hu₂.2 1).mpr (by decide)).symm h23
    ((hu₃.2 4).mpr (by decide)) (by rw [G.adj_comm, hu₃.2]; decide)
    (by rw [qZMod_adj_iff]; decide) (by rw [hu₂.2]; decide)
  refine not_isNClique_complete_pathGraph_four hgem p (K := {u₀})
    (isNClique_singleton.mpr rfl) ?_
  intro k w hw; rw [Finset.mem_singleton] at hw; subst hw; fin_cases k
  exacts [((hu₀.2 1).mpr (by decide)).symm, h02.symm, h03.symm, ((hu₀.2 4).mpr (by decide)).symm]

private lemma colorable_of_cycleFive.{u} {V : Type u} {G : SimpleGraph V} [Finite V]
    (h2k2 : G.IsInducedSubgraphFree twoK2Graph) (hgem : G.IsInducedSubgraphFree (p4JoinClique 1))
    (hno_comp : ∀ x y : V, x ≠ y → ¬ G.AreComparable x y) (q : cycleGraph 5 ↪g G)
    (ih : ∀ {W : Type u} [Finite W] (H : SimpleGraph W), Nat.card W < Nat.card V →
      H.IsInducedSubgraphFree twoK2Graph → H.IsInducedSubgraphFree (p4JoinClique 1) →
      H.Colorable (max 3 H.cliqueNum)) :
    G.Colorable (max 3 G.cliqueNum) := by
  have empty_df {q' : cycleGraph 5 ↪g G} {i : ZMod 5} : partD q' i = ∅ ∧ partF q' = ∅ := by
    have hle := clm_dfomega (n := 1) le_rfl hgem q' i
    have hDF : partD q' i ∪ partF q' = ∅ := by
      ext x; simp only [Set.mem_empty_iff_false, iff_false]; intro hx
      have hcl : (G.induce (partD q' i ∪ partF q')).IsClique
          (({⟨x, hx⟩} : Finset (partD q' i ∪ partF q' : Set V)) : Set _) := by simp
      have h1 := hcl.card_le_cliqueNum; simp at h1; omega
    exact ⟨Set.eq_empty_of_subset_empty (Set.subset_union_left.trans hDF.subset),
      Set.eq_empty_of_subset_empty (Set.subset_union_right.trans hDF.subset)⟩
  have hconsec (i : ZMod 5) : partB q i = ∅ ∨ partB q (i + 1) = ∅ := by
    suffices h0 : ∀ q0 : cycleGraph 5 ↪g G, partB q0 0 = ∅ ∨ partB q0 1 = ∅ by
      have h := h0 (dihedralCycleFiveEmbedding q false i)
      simpa [add_comm] using h
    intro q0; by_contra! hne; obtain ⟨b₀, hb₀⟩ := hne.1; obtain ⟨b₁, hb₁⟩ := hne.2
    let p := inducedPathFourOfFour ((hb₁.2 4).mpr (by decide)).symm
      (clm_bb_succ h2k2 q0 0 hb₀ (Or.inl (Or.inr hb₁))).symm ((hb₀.2 2).mpr (by decide))
      (by rw [G.adj_comm, hb₀.2]; decide) (by rw [qZMod_adj_iff]; decide) (by rw [hb₁.2]; decide)
    refine not_isNClique_complete_pathGraph_four hgem p (K := {qZMod q0 3})
      (isNClique_singleton.mpr rfl) ?_
    intro k w hw; rw [Finset.mem_singleton] at hw; subst hw; fin_cases k
    exacts [(qZMod_adj_iff q0 4 3).mpr (by decide), (hb₁.2 3).mpr (by decide),
      (hb₀.2 3).mpr (by decide), (qZMod_adj_iff q0 2 3).mpr (by decide)]
  have hex_empty3 : ∃ i : ZMod 5, partB q (i + 1) = ∅ ∧ partB q (i - 1) = ∅ ∧
      (partB q (i + 2) = ∅ ∨ partB q (i - 2) = ∅) := by
    by_cases h0 : partB q 0 = ∅
    · rcases hconsec 2 with h2 | h3
      · refine ⟨1, h2, by rw [show (1 : ZMod 5) - 1 = 0 by decide]; exact h0, ?_⟩
        rcases hconsec 3 with h3 | h4
        exacts [Or.inl h3, Or.inr (by rw [show (1 : ZMod 5) - 2 = 4 by decide]; exact h4)]
      · refine ⟨4, by rw [show (4 : ZMod 5) + 1 = 0 by decide]; exact h0,
          by rw [show (4 : ZMod 5) - 1 = 3 by decide]; exact h3, ?_⟩
        rcases hconsec 1 with h1 | h2
        exacts [Or.inl (by rw [show (4 : ZMod 5) + 2 = 1 by decide]; exact h1),
          Or.inr (by rw [show (4 : ZMod 5) - 2 = 2 by decide]; exact h2)]
    · have h1 := (hconsec 0).resolve_left h0
      have h4 := (hconsec 4).resolve_right (by rw [show (4 : ZMod 5) + 1 = 0 by decide]; exact h0)
      rcases hconsec 2 with h2 | h3
      exacts [⟨0, by rw [zero_add]; exact h1,
          by rw [show (0 : ZMod 5) - 1 = 4 by decide]; exact h4,
          Or.inl (by rw [zero_add]; exact h2)⟩,
        ⟨2, by rw [show (2 : ZMod 5) + 1 = 3 by decide]; exact h3,
          by rw [show (2 : ZMod 5) - 1 = 1 by decide]; exact h1,
          Or.inl (by rw [show (2 : ZMod 5) + 2 = 4 by decide]; exact h4)⟩]
  obtain ⟨i₀, hi_p1, hi_m1, hi_2⟩ := hex_empty3
  have hz_empty : partZ q = ∅ := by
    ext z; simp only [Set.mem_empty_iff_false, iff_false]; intro hz
    refine hno_comp z (qZMod q i₀) (fun h ↦ hz.1 (h ▸ qZMod_mem_qRange q i₀)) (Or.inl fun w hw ↦ ?_)
    have hw_u : w ∈ (Set.univ : Set V) := trivial; rw [clm_whole h2k2 q] at hw_u
    rcases hw_u with ((((hwQ | hwA) | hwB) | hwD) | hwF) | hwZ
    · obtain ⟨j, rfl⟩ := hwQ; exact absurd hw (hz.2 j)
    · obtain ⟨j, hjA⟩ := Set.mem_iUnion.mp hwA
      exact absurd hw (isAntiCompleteBetween_partZ_partS h2k2 q j hz (Or.inl hjA))
    · obtain ⟨j, hjB⟩ := Set.mem_iUnion.mp hwB
      have hne1 : j ≠ i₀ + 1 := fun h ↦ by rw [h, hi_p1] at hjB; exact hjB.elim
      have hne4 : j ≠ i₀ - 1 := fun h ↦ by rw [h, hi_m1] at hjB; exact hjB.elim
      have hmem_idx : i₀ = j ∨ i₀ = j - 2 ∨ i₀ = j + 2 := by
        rcases zmod5_eq_cases i₀ with rfl | rfl | rfl | rfl | rfl <;>
          rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl <;>
          revert hne1 hne4 <;> decide
      exact ((hjB.2 i₀).mpr hmem_idx).symm
    · obtain ⟨j, hjD⟩ := Set.mem_iUnion.mp hwD; rw [(empty_df (i := j)).1] at hjD; exact hjD.elim
    · rw [(empty_df (i := 0)).2] at hwF; exact hwF.elim
    · exact absurd hw (isIndepSet_partZ h2k2 q hz hwZ (G.ne_of_adj hw))
  suffices h0 : ∀ q0 : cycleGraph 5 ↪g G,
      partB q0 1 = ∅ → partB q0 3 = ∅ → partB q0 4 = ∅ → partZ q0 = ∅ →
      G.Colorable (max 3 G.cliqueNum) by
    suffices h0' : ∀ q0 : cycleGraph 5 ↪g G,
        partB q0 1 = ∅ → partB q0 2 = ∅ → partB q0 4 = ∅ → partZ q0 = ∅ →
        G.Colorable (max 3 G.cliqueNum) by
      rcases hi_2 with h2 | h3
      · let q0 := dihedralCycleFiveEmbedding q false i₀
        have h1' : (1 : ZMod 5) + i₀ = i₀ + 1 := by ring
        have h2' : (2 : ZMod 5) + i₀ = i₀ + 2 := by ring
        have h4' : (4 : ZMod 5) + i₀ = i₀ - 1 := by
          have : (4 : ZMod 5) = -1 := by decide
          rw [this]; ring
        exact h0' q0
          (by simp only [q0, partB_dihedralCycleFiveEmbedding, Bool.false_eq_true, ↓reduceIte, h1']
              exact hi_p1)
          (by simp only [q0, partB_dihedralCycleFiveEmbedding, Bool.false_eq_true, ↓reduceIte, h2']
              exact h2)
          (by simp only [q0, partB_dihedralCycleFiveEmbedding, Bool.false_eq_true, ↓reduceIte, h4']
              exact hi_m1)
          (by simp only [q0, partZ_dihedralCycleFiveEmbedding]; exact hz_empty)
      · let q0 := dihedralCycleFiveEmbedding q true i₀
        have h1' : -(1 : ZMod 5) + i₀ = i₀ - 1 := by ring
        have h2' : -(2 : ZMod 5) + i₀ = i₀ - 2 := by ring
        have h4' : -(4 : ZMod 5) + i₀ = i₀ + 1 := by
          have : -(4 : ZMod 5) = 1 := by decide
          rw [this]; ring
        exact h0' q0
          (by simp only [q0, partB_dihedralCycleFiveEmbedding, ↓reduceIte, h1']; exact hi_m1)
          (by simp only [q0, partB_dihedralCycleFiveEmbedding, ↓reduceIte, h2']; exact h3)
          (by simp only [q0, partB_dihedralCycleFiveEmbedding, ↓reduceIte, h4']; exact hi_p1)
          (by simp only [q0, partZ_dihedralCycleFiveEmbedding]; exact hz_empty)
    intro q0 hb1 hb2 hb4 hz0
    let q0' := dihedralCycleFiveEmbedding q0 true 0
    exact h0 q0'
      (by simp only [q0', partB_dihedralCycleFiveEmbedding, ↓reduceIte,
        show -(1 : ZMod 5) + 0 = 4 by decide]; exact hb4)
      (by simp only [q0', partB_dihedralCycleFiveEmbedding, ↓reduceIte,
        show -(3 : ZMod 5) + 0 = 2 by decide]; exact hb2)
      (by simp only [q0', partB_dihedralCycleFiveEmbedding, ↓reduceIte,
        show -(4 : ZMod 5) + 0 = 1 by decide]; exact hb1)
      (by simp only [q0', partZ_dihedralCycleFiveEmbedding]; exact hz0)
  intro q0 hb1 hb3 hb4 hz0
  have h2_le_case (q' : cycleGraph 5 ↪g G) (hb1' : partB q' 1 = ∅) (hb2' : partB q' 2 = ∅)
      (hb3' : partB q' 3 = ∅) (hb4' : partB q' 4 = ∅) (hz' : partZ q' = ∅)
      (hb0_2 : 2 ≤ (G.induce (partB q' 0)).cliqueNum) : G.Colorable (max 3 G.cliqueNum) := by
    obtain ⟨K2, hK2_sub, hK2⟩ := exists_isNClique_subset_of_le_cliqueNum (S := partB q' 0) hb0_2
    obtain ⟨b₀, hb₀K, b₁, hb₁K, hb01⟩ := Finset.one_lt_card.mp (hK2.card_eq ▸ (by omega : 1 < 2))
    have hb₀ := hK2_sub hb₀K; have hb₁ := hK2_sub hb₁K; have hadj01 := hK2.isClique hb₀K hb₁K hb01
    have hex_bstar : ∃ bs ∈ partB q' 0, ∀ u ∈ partA q' 3, G.Adj bs u := by
      by_cases h0u : ∀ u ∈ partA q' 3, G.Adj b₀ u
      · exact ⟨b₀, hb₀, h0u⟩
      · by_cases h1u : ∀ u ∈ partA q' 3, G.Adj b₁ u
        · exact ⟨b₁, hb₁, h1u⟩
        · push Not at h0u h1u; obtain ⟨u₀, hu₀, h0u₀⟩ := h0u; obtain ⟨u₁, hu₁, h1u₁⟩ := h1u
          by_cases h1u₀ : G.Adj b₁ u₀
          · by_cases h0u₁ : G.Adj b₀ u₁
            · have hu01_ne : u₀ ≠ u₁ := fun h ↦ h0u₀ (h ▸ h0u₁)
              let p := inducedPathFourOfFour h1u₀.symm hadj01.symm h0u₁
                (fun h ↦ h0u₀ h.symm)
                (fun h ↦ isIndepSet_partS h2k2 q' 3 (Or.inl hu₀) (Or.inl hu₁) hu01_ne h)
                h1u₁
              refine absurd (not_isNClique_complete_pathGraph_four hgem p (K := {qZMod q' 2})
                (isNClique_singleton.mpr rfl) ?_) id
              intro k u' hu'; rw [Finset.mem_singleton] at hu'; subst hu'; fin_cases k
              exacts [(hu₀.2 2).mpr (by decide), (hb₁.2 2).mpr (by decide),
                (hb₀.2 2).mpr (by decide), (hu₁.2 2).mpr (by decide)]
            · exact absurd ⟨twoK2GraphEmbedding hadj01 ((hu₁.2 4).mpr (by decide))
                h0u₁ (by rw [hb₀.2]; decide) h1u₁ (by rw [hb₁.2]; decide)⟩ h2k2
          · exact absurd ⟨twoK2GraphEmbedding hadj01.symm ((hu₀.2 4).mpr (by decide))
              h1u₀ (by rw [hb₁.2]; decide) h0u₀ (by rw [hb₀.2]; decide)⟩ h2k2
    obtain ⟨bs, hbs, hbs_A3⟩ := hex_bstar
    let H : Set V := ({qZMod q' 4})ᶜ
    have hcard_lt : Nat.card H < Nat.card V := by
      rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
      exact Set.ncard_lt_ncard (Set.compl_ssubset_univ.mpr ⟨qZMod q' 4, Set.mem_singleton _⟩)
        (Set.toFinite Set.univ)
    have hbsH : bs ∈ H := fun h ↦ hbs.1 (h ▸ qZMod_mem_qRange q' 4)
    obtain ⟨cH⟩ := ih (G.induce H) hcard_lt (h2k2.induce H) (hgem.induce H)
    have hmax_le : max 3 (G.induce H).cliqueNum ≤ max 3 G.cliqueNum :=
      max_le (le_max_left _ _)
        (((cliqueNum_induce_mono (Set.subset_univ H)).trans
          (by rw [cliqueNum_congr G.induceUnivIso])).trans (le_max_right 3 G.cliqueNum))
    let cH' : (G.induce H).Coloring (Fin (max 3 G.cliqueNum)) :=
      Coloring.mk (fun v ↦ Fin.castLE hmax_le (cH v)) fun hadj ↦
        (Fin.castLE_injective hmax_le).ne (cH.valid hadj)
    refine ⟨Coloring.mk
      (fun v ↦ by classical exact if hv : v ∈ H then cH' ⟨v, hv⟩ else cH' ⟨bs, hbsH⟩) ?_⟩
    intro x y hxy heq
    by_cases hx : x ∈ H <;> by_cases hy : y ∈ H <;> simp only [hx, hy, ↓reduceDIte] at heq
    · exact @Coloring.valid _ _ _ cH' ⟨x, hx⟩ ⟨y, hy⟩ hxy heq
    · obtain rfl : y = qZMod q' 4 := not_not.mp hy
      have hx_u : x ∈ (Set.univ : Set V) := trivial; rw [clm_whole h2k2 q'] at hx_u
      have hadj_bs : G.Adj bs x := by
        rcases hx_u with ((((hxQ | hxA) | hxB) | hxD) | hxF) | hxZ
        · obtain ⟨j, rfl⟩ := hxQ; rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl
          · exact (hbs.2 0).mpr (by decide)
          · exact absurd ((qZMod_adj_iff q' 1 4).mp hxy) (by decide)
          · exact (hbs.2 2).mpr (by decide)
          · exact (hbs.2 3).mpr (by decide)
          · exact absurd rfl hx
        · obtain ⟨j, hjA⟩ := Set.mem_iUnion.mp hxA
          rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl
          · exact clm_bb_succ h2k2 q' 0 hbs (Or.inr (Or.inl hjA))
          · exact absurd ((hjA.2 4).mp hxy) (by decide)
          · exact absurd ((hjA.2 4).mp hxy) (by decide)
          · exact hbs_A3 x hjA
          · exact absurd ((hjA.2 4).mp hxy) (by decide)
        · obtain ⟨j, hjB⟩ := Set.mem_iUnion.mp hxB
          rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl
          · exact absurd ((hjB.2 4).mp hxy) (by decide)
          · rw [hb1'] at hjB; exact hjB.elim
          · rw [hb2'] at hjB; exact hjB.elim
          · rw [hb3'] at hjB; exact hjB.elim
          · rw [hb4'] at hjB; exact hjB.elim
        · obtain ⟨j, hjD⟩ := Set.mem_iUnion.mp hxD
          rw [(empty_df (i := j)).1] at hjD; exact hjD.elim
        · rw [(empty_df (i := 0)).2] at hxF; exact hxF.elim
        · rw [hz'] at hxZ; exact hxZ.elim
      exact @Coloring.valid _ _ _ cH' ⟨bs, hbsH⟩ ⟨x, hx⟩ hadj_bs heq.symm
    · obtain rfl : x = qZMod q' 4 := not_not.mp hx
      have hy_u : y ∈ (Set.univ : Set V) := trivial; rw [clm_whole h2k2 q'] at hy_u
      have hadj_bs : G.Adj bs y := by
        rcases hy_u with ((((hyQ | hyA) | hyB) | hyD) | hyF) | hyZ
        · obtain ⟨j, rfl⟩ := hyQ; rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl
          · exact (hbs.2 0).mpr (by decide)
          · exact absurd ((qZMod_adj_iff q' 4 1).mp hxy) (by decide)
          · exact (hbs.2 2).mpr (by decide)
          · exact (hbs.2 3).mpr (by decide)
          · exact absurd rfl hy
        · obtain ⟨j, hjA⟩ := Set.mem_iUnion.mp hyA
          rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl
          · exact clm_bb_succ h2k2 q' 0 hbs (Or.inr (Or.inl hjA))
          · exact absurd ((hjA.2 4).mp hxy.symm) (by decide)
          · exact absurd ((hjA.2 4).mp hxy.symm) (by decide)
          · exact hbs_A3 y hjA
          · exact absurd ((hjA.2 4).mp hxy.symm) (by decide)
        · obtain ⟨j, hjB⟩ := Set.mem_iUnion.mp hyB
          rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl
          · exact absurd ((hjB.2 4).mp hxy.symm) (by decide)
          · rw [hb1'] at hjB; exact hjB.elim
          · rw [hb2'] at hjB; exact hjB.elim
          · rw [hb3'] at hjB; exact hjB.elim
          · rw [hb4'] at hjB; exact hjB.elim
        · obtain ⟨j, hjD⟩ := Set.mem_iUnion.mp hyD
          rw [(empty_df (i := j)).1] at hjD; exact hjD.elim
        · rw [(empty_df (i := 0)).2] at hyF; exact hyF.elim
        · rw [hz'] at hyZ; exact hyZ.elim
      exact @Coloring.valid _ _ _ cH' ⟨bs, hbsH⟩ ⟨y, hy⟩ hadj_bs heq
    · obtain rfl : x = qZMod q' 4 := not_not.mp hx; obtain rfl : y = qZMod q' 4 := not_not.mp hy
      exact absurd rfl (G.ne_of_adj hxy)
  by_cases hb0_2 : 2 ≤ (G.induce (partB q0 0)).cliqueNum
  · exact h2_le_case q0 hb1
      (Set.eq_empty_of_subset_empty fun _ hx ↦
        (clm_2b2dempty h2k2 hgem q0 0 hb0_2).subset (Or.inl (Or.inl (Or.inl hx))))
      hb3 hb4 hz0 hb0_2
  · by_cases hb2_2 : 2 ≤ (G.induce (partB q0 2)).cliqueNum
    · have hb0_0 : partB q0 0 = ∅ := Set.eq_empty_of_subset_empty fun _ hx ↦
        (clm_2b2dempty h2k2 hgem q0 2 hb2_2).subset (Or.inl (Or.inl (Or.inr hx)))
      exact h2_le_case (dihedralCycleFiveEmbedding q0 false 2)
        (by simp only [partB_dihedralCycleFiveEmbedding, Bool.false_eq_true, ↓reduceIte,
          show (1 : ZMod 5) + 2 = 3 by decide]; exact hb3)
        (by simp only [partB_dihedralCycleFiveEmbedding, Bool.false_eq_true, ↓reduceIte,
          show (2 : ZMod 5) + 2 = 4 by decide]; exact hb4)
        (by simp only [partB_dihedralCycleFiveEmbedding, Bool.false_eq_true, ↓reduceIte,
          show (3 : ZMod 5) + 2 = 0 by decide]; exact hb0_0)
        (by simp only [partB_dihedralCycleFiveEmbedding, Bool.false_eq_true, ↓reduceIte,
          show (4 : ZMod 5) + 2 = 1 by decide]; exact hb1)
        (by simp only [partZ_dihedralCycleFiveEmbedding]; exact hz0)
        (by rw [partB_dihedralCycleFiveEmbedding]; exact hb2_2)
    · push Not at hb0_2 hb2_2
      have hB_indep (k : ZMod 5) (hk : (G.induce (partB q0 k)).cliqueNum ≤ 1) :
          G.IsIndepSet (partB q0 k) := fun u hu v hv huv hadj ↦ by
        classical
        let s : Finset (partB q0 k) := {⟨u, hu⟩, ⟨v, hv⟩}
        have hcl : (G.induce (partB q0 k)).IsClique (s : Set (partB q0 k)) := by
          intro a ha b hb hab
          simp only [s, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
            Set.mem_singleton_iff] at ha hb
          rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
          exacts [absurd rfl hab, hadj, hadj.symm, absurd rfl hab]
        have hle := hcl.card_le_cliqueNum
        rw [Finset.card_pair (by simp [Subtype.ext_iff, huv])] at hle; omega
      have hB0_S14 {i : ZMod 5} (hi : i = 1 ∨ i = 4) :
          G.IsAntiCompleteBetween (partB q0 0) (partS q0 i) := by
        intro b hb u hu hadj; rcases hu with huA | rfl
        · have h4' : (0 : ZMod 5) - 1 = 4 := by decide
          have hle := clm_neighbourhoodclique hgem q0 0 (u := u)
            (hi.elim (fun h ↦ Or.inl (by simpa [h] using huA))
              (fun h ↦ Or.inr (by rw [h4', ← h]; exact huA)))
          have hcl : (G.induce {w ∈ partB q0 0 | G.Adj u w}).IsClique
              (({⟨b, hb, hadj.symm⟩} : Finset {w ∈ partB q0 0 | G.Adj u w}) : Set _) := by simp
          have h1 := hcl.card_le_cliqueNum; simp at h1; omega
        · rw [hb.2] at hadj; rcases hi with rfl | rfl <;> revert hadj <;> decide
      have hB2_S13 {i : ZMod 5} (hi : i = 1 ∨ i = 3) :
          G.IsAntiCompleteBetween (partB q0 2) (partS q0 i) := by
        intro b hb u hu hadj; rcases hu with huA | rfl
        · have hle := clm_neighbourhoodclique hgem
              (dihedralCycleFiveEmbedding q0 false 2) 0 (u := u)
            (hi.elim
              (fun h ↦ Or.inr (by
                subst h; simp only [partA_dihedralCycleFiveEmbedding, Bool.false_eq_true,
                  ↓reduceIte, show (0 : ZMod 5) - 1 + 2 = 1 by decide]; exact huA))
              (fun h ↦ Or.inl (by
                subst h; simp only [partA_dihedralCycleFiveEmbedding, Bool.false_eq_true,
                  ↓reduceIte, show (0 : ZMod 5) + 1 + 2 = 3 by decide]; exact huA)))
          have hcl :
              (G.induce {w ∈ partB (dihedralCycleFiveEmbedding q0 false 2) 0 | G.Adj u w}).IsClique
              (({⟨b, by simp only [partB_dihedralCycleFiveEmbedding, Bool.false_eq_true,
                  ↓reduceIte, show (0 : ZMod 5) + 2 = 2 by decide]; exact hb, hadj.symm⟩} :
                Finset {w ∈ partB (dihedralCycleFiveEmbedding q0 false 2) 0 | G.Adj u w}) :
                Set _) := by simp
          have h1 := hcl.card_le_cliqueNum; simp at h1; omega
        · rw [hb.2] at hadj; rcases hi with rfl | rfl <;> revert hadj <;> decide
      have hB0_B2 : G.IsAntiCompleteBetween (partB q0 0) (partB q0 2) := by
        intro b0 hb0 b2 hb2 hadj
        let p := inducedPathFourOfFour ((hb2.2 0).mpr (by decide)).symm
          ((hb2.2 2).mpr (by decide)) ((qZMod_adj_iff q0 2 3).mpr (by decide))
          (by rw [qZMod_adj_iff]; decide) (by rw [qZMod_adj_iff]; decide) (by rw [hb2.2]; decide)
        refine not_isNClique_complete_pathGraph_four hgem p (K := {b0})
          (isNClique_singleton.mpr rfl) ?_
        intro k u' hu'; rw [Finset.mem_singleton] at hu'; subst hu'
        fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
        exacts [((hb0.2 0).mpr (by decide)).symm, hadj.symm,
          ((hb0.2 2).mpr (by decide)).symm, ((hb0.2 3).mpr (by decide)).symm]
      have hA_indep (k : ZMod 5) : G.IsIndepSet (partA q0 k) :=
        (isIndepSet_partS h2k2 q0 k).mono Set.subset_union_left
      have hq_A {j k : ZMod 5} (hj : j ≠ k - 1 ∧ j ≠ k + 1) {u : V} (hu : u ∈ partA q0 k) :
          ¬ G.Adj (qZMod q0 j) u := fun h ↦ by
        have h' := (hu.2 j).mp h.symm; tauto
      have huniv0 : ∀ x : V, x ∈ partB q0 0 ∪ partB q0 2 ∪ qRange q0 ∪
          partA q0 0 ∪ partA q0 1 ∪ partA q0 2 ∪ partA q0 3 ∪ partA q0 4 := by
        intro x; have hx : x ∈ (Set.univ : Set V) := trivial; rw [clm_whole h2k2 q0] at hx
        rcases hx with ((((hxQ | hxA) | hxB) | hxD) | hxF) | hxZ
        · simp [hxQ]
        · obtain ⟨j, hjA⟩ := Set.mem_iUnion.mp hxA
          rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl <;> simp [hjA]
        · obtain ⟨j, hjB⟩ := Set.mem_iUnion.mp hxB
          rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl
          exacts [by simp [hjB], absurd hjB (hb1 ▸ Set.notMem_empty _),
            by simp [hjB], absurd hjB (hb3 ▸ Set.notMem_empty _),
            absurd hjB (hb4 ▸ Set.notMem_empty _)]
        · obtain ⟨j, hjD⟩ := Set.mem_iUnion.mp hxD
          rw [(empty_df (i := j)).1] at hjD; exact hjD.elim
        · rw [(empty_df (i := 0)).2] at hxF; exact hxF.elim
        · rw [hz0] at hxZ; exact hxZ.elim
      have hE0 : G.IsIndepSet (partB q0 0 ∪ partA q0 1 ∪ {qZMod q0 1, qZMod q0 4}) := by
        rintro x ((hxB | hxA) | rfl | rfl) y ((hyB | hyA) | rfl | rfl) hne hadj
        all_goals first
          | exact absurd rfl hne
          | exact hB_indep 0 (by omega) hxB hyB hne hadj
          | exact hA_indep 1 hxA hyA hne hadj
          | exact hB0_S14 (Or.inl rfl) hxB (Or.inl hyA) hadj
          | exact hB0_S14 (Or.inl rfl) hyB (Or.inl hxA) hadj.symm
          | exact hB0_S14 (Or.inl rfl) hxB (Or.inr rfl) hadj
          | exact hB0_S14 (Or.inl rfl) hyB (Or.inr rfl) hadj.symm
          | exact hB0_S14 (Or.inr rfl) hxB (Or.inr rfl) hadj
          | exact hB0_S14 (Or.inr rfl) hyB (Or.inr rfl) hadj.symm
          | exact hq_A (by decide) hyA hadj
          | exact hq_A (by decide) hxA hadj.symm
          | (rw [qZMod_adj_iff] at hadj; revert hadj; decide)
      have hE1 : G.IsIndepSet (partB q0 2 ∪ partA q0 3 ∪ {qZMod q0 1, qZMod q0 3}) := by
        rintro x ((hxB | hxA) | rfl | rfl) y ((hyB | hyA) | rfl | rfl) hne hadj
        all_goals first
          | exact absurd rfl hne
          | exact hB_indep 2 (by omega) hxB hyB hne hadj
          | exact hA_indep 3 hxA hyA hne hadj
          | exact hB2_S13 (Or.inr rfl) hxB (Or.inl hyA) hadj
          | exact hB2_S13 (Or.inr rfl) hyB (Or.inl hxA) hadj.symm
          | exact hB2_S13 (Or.inl rfl) hxB (Or.inr rfl) hadj
          | exact hB2_S13 (Or.inl rfl) hyB (Or.inr rfl) hadj.symm
          | exact hB2_S13 (Or.inr rfl) hxB (Or.inr rfl) hadj
          | exact hB2_S13 (Or.inr rfl) hyB (Or.inr rfl) hadj.symm
          | exact hq_A (by decide) hyA hadj
          | exact hq_A (by decide) hxA hadj.symm
          | (rw [qZMod_adj_iff] at hadj; revert hadj; decide)
      have hB02_S1 : G.IsIndepSet (partB q0 0 ∪ partB q0 2 ∪ partA q0 1 ∪ {qZMod q0 1}) := by
        rintro x (((hxB0 | hxB2) | hxA1) | rfl) y (((hyB0 | hyB2) | hyA1) | rfl) hne hadj
        all_goals first
          | exact absurd rfl hne
          | exact hB_indep 0 (by omega) hxB0 hyB0 hne hadj
          | exact hB_indep 2 (by omega) hxB2 hyB2 hne hadj
          | exact hA_indep 1 hxA1 hyA1 hne hadj
          | exact hB0_B2 hxB0 hyB2 hadj
          | exact hB0_B2 hyB0 hxB2 hadj.symm
          | exact hB0_S14 (Or.inl rfl) hxB0 (Or.inl hyA1) hadj
          | exact hB0_S14 (Or.inl rfl) hyB0 (Or.inl hxA1) hadj.symm
          | exact hB0_S14 (Or.inl rfl) hxB0 (Or.inr rfl) hadj
          | exact hB0_S14 (Or.inl rfl) hyB0 (Or.inr rfl) hadj.symm
          | exact hB2_S13 (Or.inl rfl) hxB2 (Or.inl hyA1) hadj
          | exact hB2_S13 (Or.inl rfl) hyB2 (Or.inl hxA1) hadj.symm
          | exact hB2_S13 (Or.inl rfl) hxB2 (Or.inr rfl) hadj
          | exact hB2_S13 (Or.inl rfl) hyB2 (Or.inr rfl) hadj.symm
          | exact hq_A (by decide) hyA1 hadj
          | exact hq_A (by decide) hxA1 hadj.symm
      by_cases h5 : 5 ≤ G.cliqueNum
      · let F5 : Fin 5 → Set V := ![partB q0 0 ∪ partA q0 1 ∪ {qZMod q0 1, qZMod q0 4},
          partB q0 2 ∪ partA q0 3 ∪ {qZMod q0 1, qZMod q0 3},
          partA q0 2 ∪ {qZMod q0 0, qZMod q0 2}, partA q0 0, partA q0 4]
        have hc5 := colorable_of_indep_cover Finset.univ F5 (fun i _ ↦ by
          fin_cases i
          exacts [hE0, hE1,
            by rintro x (hxA | rfl | rfl) y (hyA | rfl | rfl) hne hadj
               all_goals first
                 | exact absurd rfl hne
                 | exact hA_indep 2 hxA hyA hne hadj
                 | exact hq_A (by decide) hxA hadj.symm
                 | exact hq_A (by decide) hyA hadj
                 | (rw [qZMod_adj_iff] at hadj; revert hadj; decide),
            hA_indep 0, hA_indep 4]) (by
          rw [Set.eq_univ_iff_forall]; intro x
          simp only [Finset.mem_univ, Set.mem_iUnion, exists_prop, true_and]
          have hx := huniv0 x; simp only [Set.mem_union] at hx
          rcases hx with ((((((hx | hx) | ⟨j, rfl⟩) | hx) | hx) | hx) | hx) | hx
          · exact ⟨0, Or.inl (Or.inl hx)⟩
          · exact ⟨1, Or.inl (Or.inl hx)⟩
          · rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl
            exacts [⟨2, Or.inr (Or.inl rfl)⟩, ⟨0, Or.inr (Or.inl rfl)⟩,
              ⟨2, Or.inr (Or.inr rfl)⟩, ⟨1, Or.inr (Or.inr rfl)⟩, ⟨0, Or.inr (Or.inr rfl)⟩]
          · exact ⟨3, hx⟩
          · exact ⟨0, Or.inl (Or.inr hx)⟩
          · exact ⟨2, Or.inl hx⟩
          · exact ⟨1, Or.inl (Or.inr hx)⟩
          · exact ⟨4, hx⟩)
        simpa using hc5.mono (le_trans h5 (le_max_right 3 G.cliqueNum))
      · push Not at h5
        have h24_case : (∃ u₂ ∈ partA q0 2, ∃ u₄ ∈ partA q0 4, G.Adj u₂ u₄) →
            G.Colorable (max 3 G.cliqueNum) := by
          rintro ⟨u₂, hu₂, u₄, hu₄, h24⟩
          have hB0_empty : partB q0 0 = ∅ := by
            ext b₀; simp only [Set.mem_empty_iff_false, iff_false]; intro hb₀
            by_cases hb0u2 : G.Adj b₀ u₂
            · let p := inducedPathFourOfFour ((hb₀.2 2).mpr (by decide)).symm hb0u2 h24
                (by rw [G.adj_comm, hu₂.2]; decide) (by rw [G.adj_comm, hu₄.2]; decide)
                (fun h ↦ hB0_S14 (Or.inr rfl) hb₀ (Or.inl hu₄) h)
              refine not_isNClique_complete_pathGraph_four hgem p (K := {qZMod q0 3})
                (isNClique_singleton.mpr rfl) ?_
              intro k w hw; rw [Finset.mem_singleton] at hw; subst hw
              fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
              exacts [(qZMod_adj_iff q0 2 3).mpr (by decide), (hb₀.2 3).mpr (by decide),
                (hu₂.2 3).mpr (by decide), (hu₄.2 3).mpr (by decide)]
            · exact h2k2 ⟨twoK2GraphEmbedding h24 ((hb₀.2 2).mpr (by decide))
                (fun h ↦ hb0u2 h.symm) (by rw [hu₂.2]; decide)
                (fun h ↦ hB0_S14 (Or.inr rfl) hb₀ (Or.inl hu₄) h.symm) (by rw [hu₄.2]; decide)⟩
          have hA2'_A0 : ∀ {a₂ : V}, a₂ ∈ partA q0 2 → G.Adj u₄ a₂ →
              ∀ {a₀ : V}, a₀ ∈ partA q0 0 → ¬ G.Adj a₂ a₀ := by
            intro a₂ ha₂ ha2u4 a₀ ha₀
            exact not_adj_of_adj_add_two hgem q0 2 ha₂
              (by rw [show (2 : ZMod 5) + 2 = 4 by decide]; exact hu₄)
              (by rw [show (2 : ZMod 5) + 3 = 0 by decide]; exact ha₀) ha2u4.symm
              (partA_succ_complete h2k2 q0 4 hu₄
                (by rw [show (4 : ZMod 5) + 1 = 0 by decide]; exact ha₀))
          have hA2''_A4 : ∀ {a₂ : V}, a₂ ∈ partA q0 2 → ¬ G.Adj u₄ a₂ →
              ∀ {a₄ : V}, a₄ ∈ partA q0 4 → ¬ G.Adj a₂ a₄ := by
            intro a₂ ha₂ hna2u4 a₄ ha₄ ha2a4
            by_cases hu2a4 : G.Adj u₂ a₄
            · let p := inducedPathFourOfFour ha2a4 hu2a4.symm h24
                (fun h ↦ hA_indep 2 ha₂ hu₂ (G.ne_of_adj h) h) (fun h ↦ hna2u4 h.symm)
                (fun h ↦ hA_indep 4 ha₄ hu₄ (G.ne_of_adj h) h)
              refine not_isNClique_complete_pathGraph_four hgem p (K := {qZMod q0 3})
                (isNClique_singleton.mpr rfl) ?_
              intro k w hw; rw [Finset.mem_singleton] at hw; subst hw
              fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
              exacts [(ha₂.2 3).mpr (by decide), (ha₄.2 3).mpr (by decide),
                (hu₂.2 3).mpr (by decide), (hu₄.2 3).mpr (by decide)]
            · exact h2k2 ⟨twoK2GraphEmbedding ha2a4 h24
                (fun h ↦ hA_indep 2 ha₂ hu₂ (G.ne_of_adj h) h) (fun h ↦ hna2u4 h.symm)
                (fun h ↦ hu2a4 h.symm)
                (fun h ↦ hA_indep 4 ha₄ hu₄ (G.ne_of_adj h) h)⟩
          have hA1_A3 : G.IsAntiCompleteBetween (partA q0 1) (partA q0 3) := by
            intro a₁ ha₁ a₃ ha₃ h13
            have ha3_adj : G.Adj a₃ u₄ :=
              partA_succ_complete h2k2 q0 3 ha₃
                (by rw [show (3 : ZMod 5) + 1 = 4 by decide]; exact hu₄)
            have hn14 : ¬ G.Adj a₁ u₄ := not_adj_of_adj_add_two hgem q0 1 ha₁
              (by rw [show (1 : ZMod 5) + 2 = 3 by decide]; exact ha₃)
              (by rw [show (1 : ZMod 5) + 3 = 4 by decide]; exact hu₄) h13 ha3_adj
            let p := inducedPathFourOfFour h13 ha3_adj ((hu₄.2 3).mpr (by decide))
              hn14 (by rw [ha₁.2]; decide) (by rw [ha₃.2]; decide)
            refine not_isNClique_complete_pathGraph_four hgem p (K := {u₂})
              (isNClique_singleton.mpr rfl) ?_
            intro k w hw; rw [Finset.mem_singleton] at hw; subst hw
            fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
            exacts [partA_succ_complete h2k2 q0 1 ha₁
                (by rw [show (1 : ZMod 5) + 1 = 2 by decide]; exact hu₂),
              (partA_succ_complete h2k2 q0 2 hu₂
                (by rw [show (2 : ZMod 5) + 1 = 3 by decide]; exact ha₃)).symm,
              h24.symm, ((hu₂.2 3).mpr (by decide)).symm]
          let F3 : Fin 3 → Set V := ![
            partA q0 0 ∪ {a₂ ∈ partA q0 2 | G.Adj u₄ a₂} ∪ {qZMod q0 0},
            partB q0 2 ∪ partA q0 1 ∪ partA q0 3 ∪ {qZMod q0 1, qZMod q0 3},
            {a₂ ∈ partA q0 2 | ¬ G.Adj u₄ a₂} ∪ partA q0 4 ∪ {qZMod q0 2, qZMod q0 4}]
          have hc3 := colorable_of_indep_cover Finset.univ F3 (fun i _ ↦ by
            fin_cases i
            · rintro a ((ha0 | ha2) | rfl) b ((hb0 | hb2) | rfl) hne h
              all_goals first
                | exact absurd rfl hne
                | exact hA_indep 0 ha0 hb0 hne h
                | exact hA_indep 2 ha2.1 hb2.1 hne h
                | exact hA2'_A0 hb2.1 hb2.2 ha0 h.symm
                | exact hA2'_A0 ha2.1 ha2.2 hb0 h
                | exact hq_A (by decide) hb0 h
                | exact hq_A (by decide) ha0 h.symm
                | exact hq_A (by decide) hb2.1 h
                | exact hq_A (by decide) ha2.1 h.symm
            · rintro a (((haB | ha1) | ha3) | rfl | rfl) b (((hbB | hb1) | hb3) | rfl | rfl) hne h
              all_goals first
                | exact absurd rfl hne
                | exact hB_indep 2 (by omega) haB hbB hne h
                | exact hA_indep 1 ha1 hb1 hne h
                | exact hA_indep 3 ha3 hb3 hne h
                | exact hA1_A3 ha1 hb3 h
                | exact hA1_A3 hb1 ha3 h.symm
                | exact hB2_S13 (Or.inl rfl) haB (Or.inl hb1) h
                | exact hB2_S13 (Or.inl rfl) hbB (Or.inl ha1) h.symm
                | exact hB2_S13 (Or.inr rfl) haB (Or.inl hb3) h
                | exact hB2_S13 (Or.inr rfl) hbB (Or.inl ha3) h.symm
                | exact hB2_S13 (Or.inl rfl) haB (Or.inr rfl) h
                | exact hB2_S13 (Or.inl rfl) hbB (Or.inr rfl) h.symm
                | exact hB2_S13 (Or.inr rfl) haB (Or.inr rfl) h
                | exact hB2_S13 (Or.inr rfl) hbB (Or.inr rfl) h.symm
                | exact hq_A (by decide) hb1 h
                | exact hq_A (by decide) ha1 h.symm
                | exact hq_A (by decide) hb3 h
                | exact hq_A (by decide) ha3 h.symm
                | (rw [qZMod_adj_iff] at h; revert h; decide)
            · rintro a ((ha2 | ha4) | rfl | rfl) b ((hb2 | hb4) | rfl | rfl) hne h
              all_goals first
                | exact absurd rfl hne
                | exact hA_indep 2 ha2.1 hb2.1 hne h
                | exact hA_indep 4 ha4 hb4 hne h
                | exact hA2''_A4 ha2.1 ha2.2 hb4 h
                | exact hA2''_A4 hb2.1 hb2.2 ha4 h.symm
                | exact hq_A (by decide) hb2.1 h
                | exact hq_A (by decide) ha2.1 h.symm
                | exact hq_A (by decide) hb4 h
                | exact hq_A (by decide) ha4 h.symm
                | (rw [qZMod_adj_iff] at h; revert h; decide)) (by
            rw [Set.eq_univ_iff_forall]; intro z
            simp only [Finset.mem_univ, Set.mem_iUnion, exists_prop, true_and]
            have hz := huniv0 z; simp only [Set.mem_union] at hz
            rcases hz with ((((((hz | hz) | ⟨j, rfl⟩) | hz) | hz) | hz) | hz) | hz
            · rw [hB0_empty] at hz; exact hz.elim
            · exact ⟨1, Or.inl (Or.inl (Or.inl hz))⟩
            · rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl
              exacts [⟨0, Or.inr rfl⟩, ⟨1, Or.inr (Or.inl rfl)⟩,
                ⟨2, Or.inr (Or.inl rfl)⟩, ⟨1, Or.inr (Or.inr rfl)⟩, ⟨2, Or.inr (Or.inr rfl)⟩]
            · exact ⟨0, Or.inl (Or.inl hz)⟩
            · exact ⟨1, Or.inl (Or.inl (Or.inr hz))⟩
            · by_cases hzu4 : G.Adj u₄ z
              · exact ⟨0, Or.inl (Or.inr ⟨hz, hzu4⟩)⟩
              · exact ⟨2, Or.inl (Or.inl ⟨hz, hzu4⟩)⟩
            · exact ⟨1, Or.inl (Or.inr hz)⟩
            · exact ⟨2, Or.inl (Or.inr hz)⟩)
          simpa using hc3.mono (le_max_left 3 G.cliqueNum)
        by_cases hA24 : G.IsAntiCompleteBetween (partA q0 2) (partA q0 4)
        · by_cases hA02 : G.IsAntiCompleteBetween (partA q0 0) (partA q0 2)
          · by_cases hA03 : G.IsAntiCompleteBetween (partA q0 0) (partA q0 3)
            · let F3 : Fin 3 → Set V := ![partB q0 0 ∪ partB q0 2 ∪ partA q0 1 ∪ {qZMod q0 1},
                partA q0 0 ∪ partA q0 3 ∪ {qZMod q0 0, qZMod q0 3},
                partA q0 2 ∪ partA q0 4 ∪ {qZMod q0 2, qZMod q0 4}]
              have hc3 := colorable_of_indep_cover Finset.univ F3 (fun i _ ↦ by
                fin_cases i
                · exact hB02_S1
                · rintro a ((ha0 | ha3) | rfl | rfl) b ((hb0 | hb3) | rfl | rfl) hne h
                  all_goals first
                    | exact absurd rfl hne
                    | exact hA_indep 0 ha0 hb0 hne h
                    | exact hA_indep 3 ha3 hb3 hne h
                    | exact hA03 ha0 hb3 h
                    | exact hA03 hb0 ha3 h.symm
                    | exact hq_A (by decide) hb0 h
                    | exact hq_A (by decide) ha0 h.symm
                    | exact hq_A (by decide) hb3 h
                    | exact hq_A (by decide) ha3 h.symm
                    | (rw [qZMod_adj_iff] at h; revert h; decide)
                · rintro a ((ha2 | ha4) | rfl | rfl) b ((hb2 | hb4) | rfl | rfl) hne h
                  all_goals first
                    | exact absurd rfl hne
                    | exact hA_indep 2 ha2 hb2 hne h
                    | exact hA_indep 4 ha4 hb4 hne h
                    | exact hA24 ha2 hb4 h
                    | exact hA24 hb2 ha4 h.symm
                    | exact hq_A (by decide) hb2 h
                    | exact hq_A (by decide) ha2 h.symm
                    | exact hq_A (by decide) hb4 h
                    | exact hq_A (by decide) ha4 h.symm
                    | (rw [qZMod_adj_iff] at h; revert h; decide)) (by
                rw [Set.eq_univ_iff_forall]; intro z
                simp only [Finset.mem_univ, Set.mem_iUnion, exists_prop, true_and]
                have hz := huniv0 z; simp only [Set.mem_union] at hz
                rcases hz with ((((((hz | hz) | ⟨j, rfl⟩) | hz) | hz) | hz) | hz) | hz
                · exact ⟨0, Or.inl (Or.inl (Or.inl hz))⟩
                · exact ⟨0, Or.inl (Or.inl (Or.inr hz))⟩
                · rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl
                  exacts [⟨1, Or.inr (Or.inl rfl)⟩, ⟨0, Or.inr rfl⟩,
                    ⟨2, Or.inr (Or.inl rfl)⟩, ⟨1, Or.inr (Or.inr rfl)⟩, ⟨2, Or.inr (Or.inr rfl)⟩]
                · exact ⟨1, Or.inl (Or.inl hz)⟩
                · exact ⟨0, Or.inl (Or.inr hz)⟩
                · exact ⟨2, Or.inl (Or.inl hz)⟩
                · exact ⟨1, Or.inl (Or.inr hz)⟩
                · exact ⟨2, Or.inl (Or.inr hz)⟩)
              simpa using hc3.mono (le_max_left 3 G.cliqueNum)
            · rw [SimpleGraph.isAntiCompleteBetween_def] at hA03; push Not at hA03
              obtain ⟨a₀, ha₀, a₃, ha₃, h03⟩ := hA03
              have hA1_A4 : G.IsAntiCompleteBetween (partA q0 1) (partA q0 4) := by
                intro a₁ ha₁ a₄ ha₄ h14
                have ha0_1 : G.Adj a₀ a₁ :=
                  partA_succ_complete h2k2 q0 0 ha₀ (by rw [zero_add]; exact ha₁)
                have hn13 : ¬ G.Adj a₁ a₃ := fun h ↦ not_adj_of_adj_add_two hgem q0 3 ha₃
                  (by rw [show (3 : ZMod 5) + 2 = 0 by decide]; exact ha₀)
                  (by rw [show (3 : ZMod 5) + 3 = 1 by decide]; exact ha₁) h03.symm ha0_1 h.symm
                let p := inducedPathFourOfFour ((ha₁.2 0).mpr (by decide)).symm
                  ha0_1.symm h03
                  (by rw [G.adj_comm, ha₀.2]; decide) (by rw [G.adj_comm, ha₃.2]; decide)
                  hn13
                refine not_isNClique_complete_pathGraph_four hgem p (K := {a₄})
                  (isNClique_singleton.mpr rfl) ?_
                intro k w hw; rw [Finset.mem_singleton] at hw; subst hw
                fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
                exacts [((ha₄.2 0).mpr (by decide)).symm, h14,
                  (partA_succ_complete h2k2 q0 4 ha₄
                    (by rw [show (4 : ZMod 5) + 1 = 0 by decide]; exact ha₀)).symm,
                  partA_succ_complete h2k2 q0 3 ha₃
                    (by rw [show (3 : ZMod 5) + 1 = 4 by decide]; exact ha₄)]
              let F3 : Fin 3 → Set V := ![
                partB q0 2 ∪ partA q0 3 ∪ {qZMod q0 3},
                partB q0 0 ∪ partA q0 1 ∪ partA q0 4 ∪ {qZMod q0 1, qZMod q0 4},
                partA q0 0 ∪ partA q0 2 ∪ {qZMod q0 0, qZMod q0 2}]
              have hc3 := colorable_of_indep_cover Finset.univ F3 (fun i _ ↦ by
                fin_cases i
                · rintro a ((haB | ha3) | rfl) b ((hbB | hb3) | rfl) hne h
                  all_goals first
                    | exact absurd rfl hne
                    | exact hB_indep 2 (by omega) haB hbB hne h
                    | exact hA_indep 3 ha3 hb3 hne h
                    | exact hB2_S13 (Or.inr rfl) haB (Or.inl hb3) h
                    | exact hB2_S13 (Or.inr rfl) hbB (Or.inl ha3) h.symm
                    | exact hB2_S13 (Or.inr rfl) haB (Or.inr rfl) h
                    | exact hB2_S13 (Or.inr rfl) hbB (Or.inr rfl) h.symm
                    | exact hq_A (by decide) hb3 h
                    | exact hq_A (by decide) ha3 h.symm
                · rintro a (((haB | ha1) | ha4) | rfl | rfl)
                    b (((hbB | hb1) | hb4) | rfl | rfl) hne h
                  all_goals first
                    | exact absurd rfl hne
                    | exact hB_indep 0 (by omega) haB hbB hne h
                    | exact hA_indep 1 ha1 hb1 hne h
                    | exact hA_indep 4 ha4 hb4 hne h
                    | exact hA1_A4 ha1 hb4 h
                    | exact hA1_A4 hb1 ha4 h.symm
                    | exact hB0_S14 (Or.inl rfl) haB (Or.inl hb1) h
                    | exact hB0_S14 (Or.inl rfl) hbB (Or.inl ha1) h.symm
                    | exact hB0_S14 (Or.inr rfl) haB (Or.inl hb4) h
                    | exact hB0_S14 (Or.inr rfl) hbB (Or.inl ha4) h.symm
                    | exact hB0_S14 (Or.inl rfl) haB (Or.inr rfl) h
                    | exact hB0_S14 (Or.inl rfl) hbB (Or.inr rfl) h.symm
                    | exact hB0_S14 (Or.inr rfl) haB (Or.inr rfl) h
                    | exact hB0_S14 (Or.inr rfl) hbB (Or.inr rfl) h.symm
                    | exact hq_A (by decide) hb1 h
                    | exact hq_A (by decide) ha1 h.symm
                    | exact hq_A (by decide) hb4 h
                    | exact hq_A (by decide) ha4 h.symm
                    | (rw [qZMod_adj_iff] at h; revert h; decide)
                · rintro a ((ha0 | ha2) | rfl | rfl) b ((hb0 | hb2) | rfl | rfl) hne h
                  all_goals first
                    | exact absurd rfl hne
                    | exact hA_indep 0 ha0 hb0 hne h
                    | exact hA_indep 2 ha2 hb2 hne h
                    | exact hA02 ha0 hb2 h
                    | exact hA02 hb0 ha2 h.symm
                    | exact hq_A (by decide) hb0 h
                    | exact hq_A (by decide) ha0 h.symm
                    | exact hq_A (by decide) hb2 h
                    | exact hq_A (by decide) ha2 h.symm
                    | (rw [qZMod_adj_iff] at h; revert h; decide)) (by
                rw [Set.eq_univ_iff_forall]; intro z
                simp only [Finset.mem_univ, Set.mem_iUnion, exists_prop, true_and]
                have hz := huniv0 z; simp only [Set.mem_union] at hz
                rcases hz with ((((((hz | hz) | ⟨j, rfl⟩) | hz) | hz) | hz) | hz) | hz
                · exact ⟨1, Or.inl (Or.inl (Or.inl hz))⟩
                · exact ⟨0, Or.inl (Or.inl hz)⟩
                · rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl
                  exacts [⟨2, Or.inr (Or.inl rfl)⟩, ⟨1, Or.inr (Or.inl rfl)⟩,
                    ⟨2, Or.inr (Or.inr rfl)⟩, ⟨0, Or.inr rfl⟩, ⟨1, Or.inr (Or.inr rfl)⟩]
                · exact ⟨2, Or.inl (Or.inl hz)⟩
                · exact ⟨1, Or.inl (Or.inl (Or.inr hz))⟩
                · exact ⟨2, Or.inl (Or.inr hz)⟩
                · exact ⟨0, Or.inl (Or.inr hz)⟩
                · exact ⟨1, Or.inl (Or.inr hz)⟩)
              simpa using hc3.mono (le_max_left 3 G.cliqueNum)
          · rw [SimpleGraph.isAntiCompleteBetween_def] at hA02; push Not at hA02
            obtain ⟨u₀, hu₀, u₂, hu₂, h02⟩ := hA02
            have hB2_A0' : ∀ {b₂ : V}, b₂ ∈ partB q0 2 → ∀ {a₀ : V}, a₀ ∈ partA q0 0 →
                G.Adj a₀ u₂ → ¬ G.Adj b₂ a₀ := by
              intro b₂ hb₂ a₀ ha₀ ha0u2 hb2a0
              let p := inducedPathFourOfFour ((qZMod_adj_iff q0 0 4).mpr (by decide))
                ((ha₀.2 4).mpr (by decide)).symm ha0u2
                (by rw [G.adj_comm, ha₀.2]; decide) (by rw [G.adj_comm, hu₂.2]; decide)
                (by rw [G.adj_comm, hu₂.2]; decide)
              refine not_isNClique_complete_pathGraph_four hgem p (K := {b₂})
                (isNClique_singleton.mpr rfl) ?_
              intro k w hw; rw [Finset.mem_singleton] at hw; subst hw
              fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
              exacts [((hb₂.2 0).mpr (by decide)).symm, ((hb₂.2 4).mpr (by decide)).symm,
                hb2a0.symm, (clm_bb_succ h2k2 q0 2 hb₂ (Or.inr (Or.inl hu₂))).symm]
            have hA1_A4 : G.IsAntiCompleteBetween (partA q0 1) (partA q0 4) := by
              intro a₁ ha₁ a₄ ha₄ h14
              let p := inducedPathFourOfFour ((ha₄.2 0).mpr (by decide)).symm
                (partA_succ_complete h2k2 q0 4 ha₄
                  (by rw [show (4 : ZMod 5) + 1 = 0 by decide]; exact hu₀))
                h02
                (by rw [G.adj_comm, hu₀.2]; decide) (by rw [G.adj_comm, hu₂.2]; decide)
                (fun h ↦ hA24 hu₂ ha₄ h.symm)
              refine not_isNClique_complete_pathGraph_four hgem p (K := {a₁})
                (isNClique_singleton.mpr rfl) ?_
              intro k w hw; rw [Finset.mem_singleton] at hw; subst hw
              fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
              exacts [((ha₁.2 0).mpr (by decide)).symm, h14.symm,
                partA_succ_complete h2k2 q0 0 hu₀ (by rw [zero_add]; exact ha₁),
                (partA_succ_complete h2k2 q0 1 ha₁
                  (by rw [show (1 : ZMod 5) + 1 = 2 by decide]; exact hu₂)).symm]
            have hA0'_A3 : ∀ {a₀ : V}, a₀ ∈ partA q0 0 → G.Adj a₀ u₂ →
                ∀ {a₃ : V}, a₃ ∈ partA q0 3 → ¬ G.Adj a₀ a₃ := by
              intro a₀ ha₀ ha0u2 a₃ ha₃
              exact not_adj_of_adj_add_two hgem q0 0 ha₀
                (by rw [show (0 : ZMod 5) + 2 = 2 by decide]; exact hu₂)
                (by rw [show (0 : ZMod 5) + 3 = 3 by decide]; exact ha₃) ha0u2
                (partA_succ_complete h2k2 q0 2 hu₂
                  (by rw [show (2 : ZMod 5) + 1 = 3 by decide]; exact ha₃))
            have hA0''_A2 : ∀ {a₀ : V}, a₀ ∈ partA q0 0 → ¬ G.Adj a₀ u₂ →
                ∀ {a₂ : V}, a₂ ∈ partA q0 2 → ¬ G.Adj a₀ a₂ := by
              intro a₀ ha₀ hna0u2 a₂ ha₂ ha0a2
              by_cases hu0a2 : G.Adj u₀ a₂
              · let p := inducedPathFourOfFour ha0a2 hu0a2.symm h02
                  (fun h ↦ hA_indep 0 ha₀ hu₀ (G.ne_of_adj h) h) hna0u2
                  (fun h ↦ hA_indep 2 ha₂ hu₂ (G.ne_of_adj h) h)
                refine not_isNClique_complete_pathGraph_four hgem p (K := {qZMod q0 1})
                  (isNClique_singleton.mpr rfl) ?_
                intro k w hw; rw [Finset.mem_singleton] at hw; subst hw
                fin_cases k <;> dsimp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue]
                exacts [(ha₀.2 1).mpr (by decide), (ha₂.2 1).mpr (by decide),
                  (hu₀.2 1).mpr (by decide), (hu₂.2 1).mpr (by decide)]
              · exact h2k2 ⟨twoK2GraphEmbedding ha0a2 h02
                  (fun h ↦ hA_indep 0 ha₀ hu₀ (G.ne_of_adj h) h) hna0u2
                  (fun h ↦ hu0a2 h.symm)
                  (fun h ↦ hA_indep 2 ha₂ hu₂ (G.ne_of_adj h) h)⟩
            let F3 : Fin 3 → Set V := ![
              partA q0 2 ∪ {a₀ ∈ partA q0 0 | ¬ G.Adj a₀ u₂} ∪ {qZMod q0 0, qZMod q0 2},
              partB q0 0 ∪ partA q0 1 ∪ partA q0 4 ∪ {qZMod q0 1, qZMod q0 4},
              partB q0 2 ∪ {a₀ ∈ partA q0 0 | G.Adj a₀ u₂} ∪ partA q0 3 ∪ {qZMod q0 3}]
            have hc3 := colorable_of_indep_cover Finset.univ F3 (fun i _ ↦ by
              fin_cases i
              · rintro a ((ha2 | ha0) | rfl | rfl) b ((hb2 | hb0) | rfl | rfl) hne h
                all_goals first
                  | exact absurd rfl hne
                  | exact hA_indep 2 ha2 hb2 hne h
                  | exact hA_indep 0 ha0.1 hb0.1 hne h
                  | exact hA0''_A2 hb0.1 hb0.2 ha2 h.symm
                  | exact hA0''_A2 ha0.1 ha0.2 hb2 h
                  | exact hq_A (by decide) hb2 h
                  | exact hq_A (by decide) ha2 h.symm
                  | exact hq_A (by decide) hb0.1 h
                  | exact hq_A (by decide) ha0.1 h.symm
                  | (rw [qZMod_adj_iff] at h; revert h; decide)
              · rintro a (((haB | ha1) | ha4) | rfl | rfl) b (((hbB | hb1) | hb4) | rfl | rfl) hne h
                all_goals first
                  | exact absurd rfl hne
                  | exact hB_indep 0 (by omega) haB hbB hne h
                  | exact hA_indep 1 ha1 hb1 hne h
                  | exact hA_indep 4 ha4 hb4 hne h
                  | exact hA1_A4 ha1 hb4 h
                  | exact hA1_A4 hb1 ha4 h.symm
                  | exact hB0_S14 (Or.inl rfl) haB (Or.inl hb1) h
                  | exact hB0_S14 (Or.inl rfl) hbB (Or.inl ha1) h.symm
                  | exact hB0_S14 (Or.inr rfl) haB (Or.inl hb4) h
                  | exact hB0_S14 (Or.inr rfl) hbB (Or.inl ha4) h.symm
                  | exact hB0_S14 (Or.inl rfl) haB (Or.inr rfl) h
                  | exact hB0_S14 (Or.inl rfl) hbB (Or.inr rfl) h.symm
                  | exact hB0_S14 (Or.inr rfl) haB (Or.inr rfl) h
                  | exact hB0_S14 (Or.inr rfl) hbB (Or.inr rfl) h.symm
                  | exact hq_A (by decide) hb1 h
                  | exact hq_A (by decide) ha1 h.symm
                  | exact hq_A (by decide) hb4 h
                  | exact hq_A (by decide) ha4 h.symm
                  | (rw [qZMod_adj_iff] at h; revert h; decide)
              · rintro a (((haB | ha0) | ha3) | rfl) b (((hbB | hb0) | hb3) | rfl) hne h
                all_goals first
                  | exact absurd rfl hne
                  | exact hB_indep 2 (by omega) haB hbB hne h
                  | exact hA_indep 0 ha0.1 hb0.1 hne h
                  | exact hA_indep 3 ha3 hb3 hne h
                  | exact hB2_A0' haB hb0.1 hb0.2 h
                  | exact hB2_A0' hbB ha0.1 ha0.2 h.symm
                  | exact hB2_S13 (Or.inr rfl) haB (Or.inl hb3) h
                  | exact hB2_S13 (Or.inr rfl) hbB (Or.inl ha3) h.symm
                  | exact hB2_S13 (Or.inr rfl) haB (Or.inr rfl) h
                  | exact hB2_S13 (Or.inr rfl) hbB (Or.inr rfl) h.symm
                  | exact hA0'_A3 ha0.1 ha0.2 hb3 h
                  | exact hA0'_A3 hb0.1 hb0.2 ha3 h.symm
                  | exact hq_A (by decide) hb0.1 h
                  | exact hq_A (by decide) ha0.1 h.symm
                  | exact hq_A (by decide) hb3 h
                  | exact hq_A (by decide) ha3 h.symm) (by
              rw [Set.eq_univ_iff_forall]; intro z
              simp only [Finset.mem_univ, Set.mem_iUnion, exists_prop, true_and]
              have hz := huniv0 z; simp only [Set.mem_union] at hz
              rcases hz with ((((((hz | hz) | ⟨j, rfl⟩) | hz) | hz) | hz) | hz) | hz
              · exact ⟨1, Or.inl (Or.inl (Or.inl hz))⟩
              · exact ⟨2, Or.inl (Or.inl (Or.inl hz))⟩
              · rcases zmod5_eq_cases j with rfl | rfl | rfl | rfl | rfl
                exacts [⟨0, Or.inr (Or.inl rfl)⟩, ⟨1, Or.inr (Or.inl rfl)⟩,
                  ⟨0, Or.inr (Or.inr rfl)⟩, ⟨2, Or.inr rfl⟩, ⟨1, Or.inr (Or.inr rfl)⟩]
              · by_cases hzu2 : G.Adj z u₂
                · exact ⟨2, Or.inl (Or.inl (Or.inr ⟨hz, hzu2⟩))⟩
                · exact ⟨0, Or.inl (Or.inr ⟨hz, hzu2⟩)⟩
              · exact ⟨1, Or.inl (Or.inl (Or.inr hz))⟩
              · exact ⟨0, Or.inl (Or.inl hz)⟩
              · exact ⟨2, Or.inl (Or.inr hz)⟩
              · exact ⟨1, Or.inl (Or.inr hz)⟩)
            simpa using hc3.mono (le_max_left 3 G.cliqueNum)
        · rw [SimpleGraph.isAntiCompleteBetween_def] at hA24; push Not at hA24
          exact h24_case hA24

/-- **Theorem 6 (`\label{thm:2k2gem}`, Brause–Randerath–Schiermeyer–Vumar 2019)**: Every finite
`(2K₂, gem)`-free graph `G` satisfies `χ(G) ≤ max(3, ω(G))`. -/
theorem chromaticNumber_le_max_three_cliqueNum_of_twoK2_gem_free.{u} {V : Type u} [Finite V]
    (G : SimpleGraph V) (h2k2 : G.IsInducedSubgraphFree twoK2Graph)
    (hgem : G.IsInducedSubgraphFree (p4JoinClique 1)) :
    G.chromaticNumber ≤ (max 3 G.cliqueNum : ℕ) := by
  rw [chromaticNumber_le_iff_colorable]
  have aux : ∀ (m : ℕ) {W : Type u} [Finite W] (H : SimpleGraph W), Nat.card W = m →
      H.IsInducedSubgraphFree twoK2Graph → H.IsInducedSubgraphFree (p4JoinClique 1) →
      H.Colorable (max 3 H.cliqueNum) := by
    intro m; induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro W _ H rfl h2k2' hgem'
      obtain ⟨S, hno_comp, hchi, homega⟩ := exists_induce_no_comparable_chromaticNumber_cliqueNum H
      suffices hS : (H.induce S).Colorable (max 3 (H.induce S).cliqueNum) by
        rw [← chromaticNumber_le_iff_colorable, hchi, homega] at hS
        exact chromaticNumber_le_iff_colorable.mp hS
      let G' := H.induce S
      have h2k2S : G'.IsInducedSubgraphFree twoK2Graph := h2k2'.induce S
      have hgemS : G'.IsInducedSubgraphFree (p4JoinClique 1) := hgem'.induce S
      have hcard_le : Nat.card S ≤ Nat.card W := by
        rw [Nat.card_coe_set_eq, ← Set.ncard_univ]
        exact Set.ncard_le_ncard (Set.subset_univ S) (Set.toFinite Set.univ)
      by_cases hah : HasAntiholeGe G' 6
      · obtain ⟨r, hr6, ⟨f⟩⟩ := hasAntiholeGe_six_iff.mp hah
        have hr_le : r ≤ 2 * 1 + 4 := le_two_mul_add_four_of_compl_cycleGraph_embedding hgemS f
        have hr_eq : r = 6 := by omega
        subst hr_eq; exact colorable_of_compl_cycleSix h2k2S hgemS f
      · by_cases hc5 : G'.IsInducedSubgraphFree (cycleGraph 5)
        · have hb := isBerge_of_twoK2_free_of_not_hasAntiholeGe_six_of_cycleGraph_five_free
            h2k2S hah hc5
          exact hb.colorable_cliqueNum.mono (le_max_right 3 G'.cliqueNum)
        · rw [isInducedSubgraphFree_iff, not_isEmpty_iff] at hc5
          obtain ⟨q⟩ := hc5
          exact colorable_of_cycleFive h2k2S hgemS hno_comp q fun H' hlt h2' hg' ↦
            ih (Nat.card _) (hlt.trans_le hcard_le) H' rfl h2' hg'
  exact aux (Nat.card V) G rfl h2k2 hgem

end TwoK2Gem

end Papers.arxiv_2303_18003
